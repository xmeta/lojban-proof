"""Bounded proof sessions using the Lean 4.35.0 reference backend."""
from dataclasses import dataclass
import re
import subprocess
import sys

if __package__:
    from .runner import OutputLimit, run_bounded
else:
    from runner import OutputLimit, run_bounded

TOOLCHAIN = "leanprover/lean4:v4.35.0"
AUDIT = "'sessionProof' does not depend on any axioms"
VARIABLES = {"P": "Prop", "Q": "Prop", "R": "Prop",
             "m": "Nat", "n": "Nat", "k": "Nat"}
OPERATORS = {"->": (1, "Prop", "Prop"), "=": (2, "Nat", "Prop"),
             "+": (3, "Nat", "Nat"), "*": (4, "Nat", "Nat")}
LEMMAS = {"Nat.add_zero", "Nat.zero_add", "Nat.add_succ", "Nat.succ_add",
          "Nat.mul_zero", "Nat.mul_succ", "Nat.add_assoc", "Nat.add_comm",
          "Nat.mul_comm", "Eq.symm", "Eq.trans"}
LOCALS = {"h" + str(i) for i in range(16)} | {"ih"}
MAX_LINE = 1024
MAX_STEPS = 64


def line_tokens(text):
    if len(text) > MAX_LINE or not text.isascii() or not text.isprintable():
        raise ValueError("expected a bounded ASCII line")
    words = text.split()
    if not 1 <= len(words) <= 128:
        raise ValueError("expected 1 to 128 space-separated tokens")
    return words


def statement(text):
    """Parse a typed expression and render only known tokens and operators."""
    tokens = line_tokens(text)
    pos = 0
    used = set()

    def parse(minimum=1, depth=0):
        nonlocal pos
        if depth >= 32 or pos == len(tokens):
            raise ValueError("missing operand or depth limit")
        token = tokens[pos]
        pos += 1
        if token == "(":
            left, kind = parse(1, depth + 1)
            if pos == len(tokens) or tokens[pos] != ")":
                raise ValueError("unclosed group")
            pos += 1
        elif token in VARIABLES:
            used.add(token)
            left, kind = token, VARIABLES[token]
        elif re.fullmatch(r"0|[1-9][0-9]{0,3}", token):
            left, kind = str(int(token)), "Nat"
        else:
            raise ValueError("unknown operand")
        while pos < len(tokens) and tokens[pos] in OPERATORS:
            op = tokens[pos]
            precedence, arg_type, out_type = OPERATORS[op]
            if precedence < minimum:
                break
            pos += 1
            right, other = parse(precedence + (op != "->"), depth + 1)
            if kind != arg_type or other != arg_type:
                raise ValueError("operator type mismatch")
            left, kind = f"({left} {op} {right})", out_type
        return left, kind

    goal, kind = parse()
    if pos != len(tokens) or kind != "Prop":
        raise ValueError("expected a complete proposition")
    params = "".join(f" ({v} : {ty})" for v, ty in VARIABLES.items() if v in used)
    return f"theorem sessionProof{params} : {goal} := by"


def tactic(text):
    words = line_tokens(text)
    if words == ["rfl"]:
        return "rfl"
    if words == ["name_step"]:
        return "rename_i j ih"
    if len(words) == 2:
        cmd, arg = words
        if cmd == "intro" and arg in LOCALS:
            return f"intro {arg}"
        if cmd == "induction" and arg in {"m", "n", "k"}:
            return f"induction {arg}"
        if arg in LOCALS or arg in LEMMAS:
            if cmd in {"apply", "exact"}:
                return f"{cmd} {arg}"
            if cmd in {"rewrite", "rewrite_back"}:
                direction = "← " if cmd == "rewrite_back" else ""
                return f"rewrite [{direction}{arg}]"
    raise ValueError("unsupported tactic or argument")


@dataclass(frozen=True)
class Result:
    status: str
    detail: str


def classify(code, output):
    if code == 0 and output == AUDIT + "\n":
        return Result("VERIFIED", AUDIT)
    if code in (126, 127):
        return Result("UNAVAILABLE", "checker executable unavailable")
    if code and "maximum number of heartbeats" in output:
        return Result("LIMIT", "Lean heartbeat limit")
    if code and ("toolchain" in output and "not installed" in output):
        return Result("UNAVAILABLE", output[:4096])
    lines = output.splitlines()
    errors = [line for line in lines if "error:" in line]
    # Lean reports an incomplete declaration using a recovery placeholder.
    # Never publish that declaration or treat its axiom report as a proof.
    if (code == 1 and len(errors) == 1 and lines[0] == errors[0]
            and errors[0].endswith("error: unsolved goals")
            and lines[-1] == "'sessionProof' depends on axioms: [sorryAx]"
            and "⊢" in output):
        return Result("OPEN", "\n".join(lines[1:-1]))
    return Result("REJECTED", output[:4096])


def check(goal, steps):
    if len(steps) > MAX_STEPS:
        raise ValueError("step limit")
    lines = ["set_option warningAsError true", "set_option maxHeartbeats 100000",
             statement(goal), "  skip"]
    lines.extend("  " + tactic(step) for step in steps)
    lines.append("#print axioms sessionProof")
    try:
        code, output = run_bounded(
            ["elan", "run", TOOLCHAIN, "lean", "--stdin"],
            ("\n".join(lines) + "\n").encode())
    except subprocess.TimeoutExpired:
        return Result("LIMIT", "Lean timeout")
    except OutputLimit:
        return Result("LIMIT", "Lean output limit")
    except OSError as exc:
        return Result("UNAVAILABLE", str(exc))
    return classify(code, output.decode("utf-8", errors="replace"))


class LineLimit(ValueError):
    """An input line over MAX_LINE; `complete` is true if its newline was read."""

    def __init__(self, complete):
        super().__init__("line limit")
        self.complete = complete


def read_line(stream):
    line = stream.readline(MAX_LINE + 2)
    if not line:
        return None
    if len(line.rstrip("\n")) > MAX_LINE:
        raise LineLimit(line.endswith("\n"))
    return line.rstrip("\n")


def discard_line(stream):
    """Skip the unread rest of an over-long line."""
    while (rest := stream.readline(MAX_LINE + 2)) and not rest.endswith("\n"):
        pass


def replay(stream):
    goal = read_line(stream)
    if goal is None:
        raise ValueError("missing goal")
    steps = []
    while (step := read_line(stream)) is not None:
        if len(steps) >= MAX_STEPS:
            raise ValueError("step limit")
        steps.append(step)
    return check(goal, steps)


def interactive(goal):
    steps = []
    current = check(goal, steps)
    while current.status == "OPEN":
        print(current.status, current.detail, sep="\n", flush=True)
        try:
            command = read_line(sys.stdin)
        except LineLimit as exc:
            # Keep the accepted prefix; drop only the rejected input line.
            if not exc.complete:
                discard_line(sys.stdin)
            print("INVALID", exc, file=sys.stderr)
            continue
        if command is None or command == "quit":
            break
        if command == "show":
            print(goal, *steps, sep="\n")
            continue
        if command == "undo":
            candidate = steps[:-1]
        else:
            candidate = steps + [command]
        try:
            result = check(goal, candidate)
        except ValueError as exc:
            print("INVALID", exc, file=sys.stderr)
            continue
        if result.status not in {"OPEN", "VERIFIED"}:
            print(result.status, result.detail, file=sys.stderr)
            continue
        steps, current = candidate, result
    if current.status == "VERIFIED":
        print("Replay:", goal, *steps, sep="\n")
    return current


def main(args):
    try:
        if len(args) == 2 and args[0] == "replay":
            with open(args[1], encoding="utf-8") as stream:
                result = replay(stream)
        elif len(args) == 2 and args[0] == "start":
            result = interactive(args[1])
        else:
            raise ValueError("usage: proof.py start 'GOAL' | replay FILE")
    except (ValueError, OSError) as exc:
        print("INVALID", exc, file=sys.stderr)
        return 2
    print(result.status, result.detail, sep="\n")
    return {"VERIFIED": 0, "OPEN": 3, "LIMIT": 4, "UNAVAILABLE": 5}.get(result.status, 1)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
