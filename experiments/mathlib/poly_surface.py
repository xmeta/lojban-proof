"""Experimental closed mathematical Lojban profile. No theorem lookup."""
from corpus import require

DIGITS = "no pa re ci vo mu xa ze bi so".split()
# word -> category, constructor, ordered arguments
WORDS = {
    "klesi": ("term", "sort", "u"),
    "basti": ("term", "bound", "index"),
    "cmene": ("term", "global", "ref levels"),
    "kampu": ("term", "pi", "binding domain body"),
    "fancu": ("term", "lam", "binding domain body"),
    "pilno": ("term", "app", "fn arg"),
    "jmina": ("level", "succ", "u"),
    "traji": ("level", "max", "u v"),
    "jimte": ("level", "imax", "u v"),
    "namcu": ("level", "param", "index"),
}
ATOMS = {
    "binding": dict(zip("jarco mipri tagji mupli".split(),
                        "explicit implicit strictImplicit instanceImplicit".split())),
    "ref": dict(zip("dunli pruce stodi kansa banzu frica kancu balvi".split(),
                    "eq eval constFn onFun nonempty injective nat natSucc".split())),
    "level": {"claxu": "zero"},
}
ATOMS["ref"].update({
    "simsa": "funLike", "sumji": "add", "stika": "addConstClass",
    "jorne": "semiconj", "galfi": "coe", "pluja": "hAdd", "sidju": "instHAdd",
})
KINDS = {k: k for k in ("binding", "index", "ref", "levels")}
KINDS.update(dict.fromkeys(("domain", "body", "fn", "arg"), "term"))
KINDS.update(dict.fromkeys(("u", "v"), "level"))


def number(n):
    require(type(n) is int and 0 <= n < 512, "number")
    return "li " + " ".join(DIGITS[int(c)] for c in str(n)) + " boi"


def sentence(term):
    lines = []

    def emit(value, kind, depth):
        require(depth < 48 and len(lines) < 512, "term bound")
        if kind == "index":
            return number(value)
        args = []
        if kind == "levels":
            require(type(value) is list and len(value) <= 3, "levels")
            word = "liste"
            args = [emit(v, "level", depth+1) for v in value]
        elif type(value) is str:
            word = next((w for w, a in ATOMS.get(kind, {}).items() if a == value), None)
            require(word is not None, "unknown atom")
        else:
            require(type(value) is dict and len(value) == 1, "node")
            for word, (category, tag, fields) in WORDS.items():
                if category == kind and tag in value:
                    data = value[tag]
                    require(type(data) is dict and set(data) == set(fields.split()), "fields")
                    args = [emit(data[k], KINDS[k], depth+1) for k in fields.split()]
                    break
            else:
                raise ValueError("unknown constructor")
        ref = number(len(lines))
        lines.append(" ".join([ref, "cu", word, *args]))
        return ref

    emit(term, "term", 0)
    return "\n".join(lines)


def parse(source):
    require(type(source) is str and source.isascii() and len(source) <= 65536, "source")
    lines = source.split("\n")
    require(0 < len(lines) <= 512, "line count")
    stack = []
    for index, line in enumerate(lines):
        prefix = number(index) + " cu "
        require(line.startswith(prefix), "nonsequential identifier")
        word, *tokens = line[len(prefix):].split(" ")
        args = []
        while tokens:
            require(len(args) < 3 and tokens[0] == "li", "argument")
            end = tokens.index("boi")
            require(2 <= end <= 4, "digit count")
            n = int("".join(str(DIGITS.index(d)) for d in tokens[1:end]))
            require(number(n) == " ".join(tokens[:end+1]), "noncanonical number")
            args.append(n)
            tokens = tokens[end+1:]

        def consume(ref, expected):
            if expected == "index":
                return ref
            require(stack and stack[-1][:2] == (ref, expected), "reference or category")
            return stack.pop()[2]

        if word == "liste":
            kind = "levels"
            value = [consume(n, "level") for n in reversed(args)][::-1]
        elif word in WORDS:
            kind, tag, fields = WORDS[word]
            keys = fields.split()
            require(len(keys) == len(args), "arity")
            value = {tag: {k: consume(n, KINDS[k]) for k, n in reversed(list(zip(keys, args)))}}
        else:
            kind = next((k for k, atoms in ATOMS.items() if word in atoms), None)
            require(kind is not None and not args, "atom")
            value = ATOMS[kind][word]
        stack.append((index, kind, value))
    require(len(stack) == 1 and stack[0][1] == "term", "expected one term")
    term = stack[0][2]
    require(sentence(term) == source, "noncanonical document")
    return term
