"""Recompute a named dependent environment report with a local Rust checker."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

LIMIT = 32 << 20
CHECKER = Path(__file__).resolve().parents[2] / "target/debug/examples" / (
    "trust_check.exe" if sys.platform == "win32" else "trust_check")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def digest(*parts):
    return hashlib.sha256(encode(["LPTRUST1", *parts])).hexdigest()


def number(s):
    require(re.fullmatch(r"0|[1-9][0-9]{0,9}", s) and int(s) <= 0xffffffff, "integer")
    return int(s)


def report(data):
    require(len(data) <= 1 << 20, "input limit")
    text = data.decode("ascii").replace("\r\n", "\n")
    require(re.fullmatch(r"[ -~\n]*", text), "invalid control character")
    lines = text.removesuffix("\n").split("\n")
    require(lines and lines.pop(0) == "LPTRUST1", "schema")
    wire, nodes, records, names = [], [], [], {}
    for line in lines:
        tag, *args = line.split(" ")
        if tag in ("post", "def"):
            require(len(args) == (4 if tag == "post" else 5), "declaration")
            name, version, source, *roots = args
            require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_.-]{0,63}", name)
                    and name not in names, "duplicate or invalid ID")
            require(re.fullmatch(r"[!-~]{1,256}", source), "source")
            indices = [number(x) for x in roots]
            require(max(indices) < len(nodes), "missing root")
            ty = nodes[indices[0]]
            value = nodes[indices[1]] if tag == "def" else None
            record = dict(id=name, version=number(version), source=source,
                          type_hash=ty, value_hash=value)
            record["hash"] = digest(tag, record)
            names[name] = len(records)
            records.append(record)
            wire.append(" ".join([tag, *roots]))
        elif tag == "global":
            require(len(args) == 1 and args[0] in names, "unknown global")
            ordinal = names[args[0]]
            nodes.append(digest(tag, records[ordinal]["hash"]))
            wire.append(f"global {ordinal}")
        else:
            require(tag in ("sort", "var", "pi", "lam", "app"), "node")
            if tag in ("sort", "var"):
                require(len(args) == 1, "leaf")
                nodes.append(digest(tag, number(args[0])))
            else:
                require(len(args) == 2, "binary node")
                a, b = map(number, args)
                require(max(a, b) < len(nodes), "forward edge")
                nodes.append(digest(tag, nodes[a], nodes[b]))
            wire.append(line)
        require(max(len(nodes), len(records)) <= 4096, "arena limit")
    require(records, "empty environment")
    checked = subprocess.run([str(CHECKER)], input="\n".join(wire).encode("ascii"),
                             stdout=subprocess.PIPE, check=True, timeout=30)
    rows = checked.stdout.decode("ascii").splitlines()
    require(len(rows) == len(records), "incomplete audit")
    size = 0
    output = []
    for item, row in zip(records, rows):
        kind, sort, direct, closure, assumptions = row.split("\t")
        item.update(kind=kind, sort=int(sort))
        for key, field in zip(("direct", "transitive", "assumptions"),
                              (direct, closure, assumptions)):
            item[key] = sorted(records[i]["id"] for i in json.loads(field))
        size += len(encode(item)) + 1
        require(size < LIMIT - 128, "report limit")
        output.append(item)
    return encode(dict(schema="LPTRUST1", declarations=sorted(output, key=lambda x: x["id"]))) + b"\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("environment", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    with args.environment.open("rb") as f:
        actual = report(f.read((1 << 20) + 1))
    if args.check:
        with args.check.open("rb") as f:
            require(f.read(len(actual) + 1) == actual, "report mismatch")
        print("TRUST_REPORT_MATCH")
    else:
        sys.stdout.buffer.write(actual)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
