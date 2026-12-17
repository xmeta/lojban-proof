#!/usr/bin/env python3
"""Validate the design-only IR prototype for AddConstMapClass.semiconj.

This validator checks the JSON design artifact, not Lean code and not a
Lojban conversion.  A successful check means only that the prototype has
the required design fields and selected fixed-profile metadata. Free-form
type/value descriptors are not parsed or type-checked.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
DESIGN_PATH = HERE / "addconstmap-semiconj-ir.json"

SCHEMA = "lojban-proof.addconstmap-semiconj-design.v0"
TARGET = "AddConstMapClass.semiconj"
DESIGN_STATUS = "DESIGN_ONLY_NOT_CONVERSION"
SURFACE_STATUS = "DESIGN_ONLY_NOT_LOWERED"
PROFILE_ID = "addconstmap-semiconj-profile-v0-design"
FIXED_DENOMINATOR = 17

TOP_KEYS = {
    "schema",
    "design_status",
    "target",
    "lojban_conversion",
    "fixed_theorem_denominator",
    "profile",
    "levels",
    "declarations",
    "target_declaration",
}
PROFILE_KEYS = {"id", "surface_status", "required_forms", "forbidden_automation", "unfolding"}
REQUIRED_FORM_KEYS = {
    "universe_declaration",
    "binder_roles",
    "structure_declaration",
    "class_declaration",
    "explicit_dictionary",
    "projection_application",
    "equality_and_refl",
    "transparent_definition",
}
FORBIDDEN_AUTOMATION = {
    "typeclass_search": "FORBIDDEN_EXPLICIT_DICTIONARY_ONLY",
    "coercion_insertion": "FORBIDDEN_EXPLICIT_PROJECTION_ONLY",
    "outparam_solving": "FORBIDDEN_DECLARATION_METADATA_ONLY",
    "universe_inference": "FORBIDDEN_EXPLICIT_LEVEL_ARGUMENTS_ONLY",
}
LEVEL_KEYS = {"target_params", "rules"}

BINDERS = {"explicit", "implicit", "strictImplicit", "instanceImplicit"}
COMMON_DECL_KEYS = {"kind", "name", "level_params"}
DECL_KEYS = {
    "builtin": COMMON_DECL_KEYS | {"type_descriptor"},
    "class": COMMON_DECL_KEYS | {"result_sort", "parameters", "outparam_parameters", "fields"},
    "structure": COMMON_DECL_KEYS | {"result_sort", "parameters", "constructor", "fields"},
    "instance": COMMON_DECL_KEYS | {"type_descriptor", "source_class", "target_class", "field_links"},
    "definition": COMMON_DECL_KEYS | {"type_descriptor", "value_descriptor", "unfolding"},
}

# name -> (kind, exact level parameter list)
REQUIRED_DECLARATIONS = {
    "Eq": ("builtin", ["u"]),
    "Eq.refl": ("builtin", ["u"]),
    "Add": ("class", ["u"]),
    "HAdd": ("class", ["u", "v", "w"]),
    "DFunLike": ("class", ["uF", "uG", "uH"]),
    "FunLike": ("definition", ["uF", "uG", "uH"]),
    "AddConstMapClass": ("class", ["uF", "uG", "uH"]),
    "AddConstMap": ("structure", ["uG", "uH"]),
    "instHAdd": ("instance", ["u"]),
    "Function.Semiconj": ("definition", ["uG", "uH"]),
}
# Fixed-profile conformance, not type checking of descriptor strings.
REQUIRED_METADATA = {
    "Add": {"result_sort": "succ(u)"},
    "HAdd": {"result_sort": "succ(max(max(u,v),w))"},
    "DFunLike": {"result_sort": "max(max(max(1,uF),uG),uH)"},
    "FunLike": {"unfolding": "reducible_definition"},
    "AddConstMapClass": {"result_sort": "0"},
    "AddConstMap": {
        "result_sort": "succ(max(uG,uH))", "constructor": "AddConstMap.mk",
    },
    "instHAdd": {
        "source_class": "Add", "target_class": "HAdd",
        "field_links": ["HAdd.hAdd uses Add.add from the explicit Add dictionary"],
    },
    "Function.Semiconj": {"unfolding": "delta_on_explicit_profile_request"},
}
EXPECTED_STATEMENT_ARGS = [
    "DFunLike.coe.{succ(uF),succ(uG),succ(uH)} F G (fun _ : G => H) instFunLike f",
    "fun x : G => HAdd.hAdd.{uG,uG,uG} G G G (instHAdd.{uG} G instAddG) x a",
    "fun x : H => HAdd.hAdd.{uH,uH,uH} H H H (instHAdd.{uH} H instAddH) x b",
]

REQUIRED_OUTPARAMS = {
    "Add": [],
    "HAdd": ["gamma"],
    "DFunLike": ["alpha", "beta"],
    "AddConstMapClass": ["G", "H", "a", "b"],
}
REQUIRED_PROJECTIONS = {
    "Add": {"Add.add"},
    "HAdd": {"HAdd.hAdd"},
    "DFunLike": {"DFunLike.coe"},
    "AddConstMapClass": {"AddConstMapClass.map_add_const"},
    "AddConstMap": {"AddConstMap.toFun", "AddConstMap.map_add_const'"},
}

TARGET_KEYS = {
    "name",
    "kind",
    "level_params",
    "binders",
    "statement",
    "unfold",
    "equality",
    "proof",
    "original_axioms",
}
EXPECTED_TARGET_BINDERS = [
    ("F", "implicit"),
    ("G", "implicit"),
    ("H", "implicit"),
    ("instFunLike", "instanceImplicit"),
    ("a", "implicit"),
    ("b", "implicit"),
    ("instAddG", "instanceImplicit"),
    ("instAddH", "instanceImplicit"),
    ("instAddConstMap", "instanceImplicit"),
    ("f", "explicit"),
]
STATEMENT_KEYS = {"head", "levels", "args"}
EQUALITY_KEYS = {
    "constructor",
    "level_argument",
    "type_argument",
    "left",
    "right",
    "proof_source",
}
PROOF_KEYS = {"form", "body", "uses_target_theorem"}
PROOF_BODY_KEYS = {"kind", "declaration", "field", "levels", "arguments", "remaining"}
EXPECTED_PROOF_ARGS = [
    "F",
    "G",
    "H",
    "instAddG",
    "instAddH",
    "a",
    "b",
    "instFunLike",
    "instAddConstMap",
    "f",
]
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
DECL_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")


def _reject_constant(value: str) -> Any:
    raise ValueError(f"non-finite JSON constant is not allowed: {value}")


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def load_design(path: Path = DESIGN_PATH) -> dict[str, Any]:
    text = path.read_text(encoding="utf-8")
    data = json.loads(
        text,
        object_pairs_hook=_no_duplicate_keys,
        parse_constant=_reject_constant,
    )
    if not isinstance(data, dict):
        raise ValueError("design root must be a JSON object")
    return data


def _expect_dict(value: Any, where: str) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ValueError(f"{where}: must be an object")
    return value


def _expect_list(value: Any, where: str) -> list[Any]:
    if not isinstance(value, list):
        raise ValueError(f"{where}: must be a list")
    return value


def _expect_keys(obj: dict[str, Any], expected: set[str], where: str) -> None:
    keys = set(obj)
    if keys != expected:
        missing = sorted(expected - keys)
        extra = sorted(keys - expected)
        raise ValueError(f"{where}: key mismatch (missing={missing}, extra={extra})")


def _expect_str(value: Any, where: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{where}: must be a non-empty string")
    return value


def _expect_str_list(value: Any, where: str) -> list[str]:
    items = _expect_list(value, where)
    for index, item in enumerate(items):
        _expect_str(item, f"{where}[{index}]")
    return items


def _check_unique(items: list[str], where: str) -> None:
    if len(items) != len(set(items)):
        raise ValueError(f"{where}: duplicate entries")


def _check_level(text: str, allowed: set[str], where: str) -> None:
    """Check a small universe-level expression grammar."""

    def parse_at(pos: int) -> tuple[int, Any]:
        while pos < len(text) and text[pos].isspace():
            pos += 1
        for name in ("succ", "max", "imax"):
            prefix = name + "("
            if text.startswith(prefix, pos):
                pos += len(prefix)
                pos, first = parse_at(pos)
                if name == "succ":
                    while pos < len(text) and text[pos].isspace():
                        pos += 1
                    if pos >= len(text) or text[pos] != ")":
                        raise ValueError(f"{where}: expected ')' in level expression {text!r}")
                    return pos + 1, None
                while pos < len(text) and text[pos].isspace():
                    pos += 1
                if pos >= len(text) or text[pos] != ",":
                    raise ValueError(f"{where}: expected ',' in level expression {text!r}")
                pos, second = parse_at(pos + 1)
                while pos < len(text) and text[pos].isspace():
                    pos += 1
                if pos >= len(text) or text[pos] != ")":
                    raise ValueError(f"{where}: expected ')' in level expression {text!r}")
                return pos + 1, None
        if pos < len(text) and text[pos].isdigit():
            start = pos
            while pos < len(text) and text[pos].isdigit():
                pos += 1
            if text[start] == "0" and pos - start > 1:
                raise ValueError(f"{where}: leading zero in level literal {text!r}")
            return pos, None
        start = pos
        while pos < len(text) and (text[pos].isalnum() or text[pos] == "_"):
            pos += 1
        ident = text[start:pos]
        if not IDENT_RE.match(ident):
            raise ValueError(f"{where}: invalid level atom in {text!r}")
        if ident not in allowed:
            raise ValueError(f"{where}: undeclared universe parameter {ident!r}")
        return pos, None

    if not isinstance(text, str) or not text.strip():
        raise ValueError(f"{where}: empty level expression")
    end, _ = parse_at(0)
    while end < len(text) and text[end].isspace():
        end += 1
    if end != len(text):
        raise ValueError(f"{where}: trailing text in level expression {text!r}")


def _validate_ident_list(value: Any, where: str) -> list[str]:
    items = _expect_str_list(value, where)
    _check_unique(items, where)
    for index, item in enumerate(items):
        if not IDENT_RE.match(item):
            raise ValueError(f"{where}[{index}]: invalid identifier {item!r}")
    return items


def _validate_parameters(decl: dict[str, Any], where: str) -> set[str]:
    params = _expect_list(decl["parameters"], f"{where}.parameters")
    names: list[str] = []
    for index, raw_param in enumerate(params):
        param = _expect_dict(raw_param, f"{where}.parameters[{index}]")
        _expect_keys(param, {"name", "binder", "type_descriptor"}, f"{where}.parameters[{index}]")
        name = _expect_str(param["name"], f"{where}.parameters[{index}].name")
        if not IDENT_RE.match(name):
            raise ValueError(f"{where}.parameters[{index}]: invalid parameter name {name!r}")
        if param["binder"] not in BINDERS:
            raise ValueError(f"{where}.parameters[{index}]: unknown binder role {param['binder']!r}")
        _expect_str(param["type_descriptor"], f"{where}.parameters[{index}].type_descriptor")
        names.append(name)
    _check_unique(names, f"{where}.parameters")
    return set(names)


def _validate_fields(decl: dict[str, Any], where: str) -> set[str]:
    fields = _expect_list(decl["fields"], f"{where}.fields")
    field_names: list[str] = []
    projections: list[str] = []
    for index, raw_field in enumerate(fields):
        field = _expect_dict(raw_field, f"{where}.fields[{index}]")
        _expect_keys(field, {"name", "projection", "type_descriptor"}, f"{where}.fields[{index}]")
        name = _expect_str(field["name"], f"{where}.fields[{index}].name")
        projection = _expect_str(field["projection"], f"{where}.fields[{index}].projection")
        if not DECL_NAME_RE.match(name):
            raise ValueError(f"{where}.fields[{index}]: invalid field name {name!r}")
        if projection != f"{decl['name']}.{name}":
            raise ValueError(
                f"{where}.fields[{index}]: projection {projection!r} does not match field {name!r}"
            )
        _expect_str(field["type_descriptor"], f"{where}.fields[{index}].type_descriptor")
        field_names.append(name)
        projections.append(projection)
    _check_unique(field_names, f"{where}.fields")
    _check_unique(projections, f"{where}.fields projections")
    return set(projections)


def _validate_declarations(declarations: Any) -> set[str]:
    items = _expect_list(declarations, "declarations")
    names: list[str] = []
    all_projections: set[str] = set()
    for index, raw_decl in enumerate(items):
        decl = _expect_dict(raw_decl, f"declarations[{index}]")
        kind = _expect_str(decl.get("kind"), f"declarations[{index}].kind")
        if kind not in DECL_KEYS:
            raise ValueError(f"declarations[{index}]: unknown declaration kind {kind!r}")
        _expect_keys(decl, DECL_KEYS[kind], f"declarations[{index}]")
        name = _expect_str(decl["name"], f"declarations[{index}].name")
        if not DECL_NAME_RE.match(name):
            raise ValueError(f"declarations[{index}]: invalid declaration name {name!r}")
        level_params = _validate_ident_list(decl["level_params"], f"{where_name(name)}.level_params")
        allowed = set(level_params)
        if kind in {"class", "structure"}:
            _check_level(decl["result_sort"], allowed, f"{where_name(name)}.result_sort")
            param_names = _validate_parameters(decl, where_name(name))
            projections = _validate_fields(decl, where_name(name))
            if projections & all_projections:
                raise ValueError(f"{where_name(name)}: duplicate projection names")
            all_projections |= projections
            if kind == "class":
                outparams = _expect_str_list(
                    decl["outparam_parameters"], f"{where_name(name)}.outparam_parameters"
                )
                _check_unique(outparams, f"{where_name(name)}.outparam_parameters")
                unknown = sorted(set(outparams) - param_names)
                if unknown:
                    raise ValueError(f"{where_name(name)}: outParam parameters not declared: {unknown}")
            else:
                _expect_str(decl["constructor"], f"{where_name(name)}.constructor")
        elif kind == "builtin":
            _expect_str(decl["type_descriptor"], f"{where_name(name)}.type_descriptor")
        elif kind == "instance":
            _expect_str(decl["type_descriptor"], f"{where_name(name)}.type_descriptor")
            _expect_str(decl["source_class"], f"{where_name(name)}.source_class")
            _expect_str(decl["target_class"], f"{where_name(name)}.target_class")
            _expect_str_list(decl["field_links"], f"{where_name(name)}.field_links")
        else:  # definition
            _expect_str(decl["type_descriptor"], f"{where_name(name)}.type_descriptor")
            _expect_str(decl["value_descriptor"], f"{where_name(name)}.value_descriptor")
            _expect_str(decl["unfolding"], f"{where_name(name)}.unfolding")
        names.append(name)
    _check_unique(names, "declarations names")
    return all_projections


def where_name(name: str) -> str:
    return f"declarations[{name}]"


def _validate_profile(profile: Any) -> None:
    obj = _expect_dict(profile, "profile")
    _expect_keys(obj, PROFILE_KEYS, "profile")
    if obj["id"] != PROFILE_ID:
        raise ValueError("profile.id: unexpected profile id")
    if obj["surface_status"] != SURFACE_STATUS:
        raise ValueError("profile.surface_status: must remain design-only")
    forms = _expect_dict(obj["required_forms"], "profile.required_forms")
    _expect_keys(forms, REQUIRED_FORM_KEYS, "profile.required_forms")
    for key, value in forms.items():
        _expect_str(value, f"profile.required_forms.{key}")
    forbidden = _expect_dict(obj["forbidden_automation"], "profile.forbidden_automation")
    _expect_keys(forbidden, set(FORBIDDEN_AUTOMATION), "profile.forbidden_automation")
    if forbidden != FORBIDDEN_AUTOMATION:
        raise ValueError("profile.forbidden_automation: all automation must remain forbidden")
    unfolding = _expect_str_list(obj["unfolding"], "profile.unfolding")
    if unfolding != ["Function.Semiconj"]:
        raise ValueError("profile.unfolding: only Function.Semiconj is listed for the target")


def _validate_levels(levels: Any, target_params: list[str]) -> None:
    obj = _expect_dict(levels, "levels")
    _expect_keys(obj, LEVEL_KEYS, "levels")
    params = _validate_ident_list(obj["target_params"], "levels.target_params")
    if params != target_params:
        raise ValueError("levels.target_params: target universe parameters do not match")
    rules = _expect_str_list(obj["rules"], "levels.rules")
    if len(rules) < 4:
        raise ValueError("levels.rules: needs the core level rules")


def _validate_target(target: Any) -> None:
    obj = _expect_dict(target, "target_declaration")
    _expect_keys(obj, TARGET_KEYS, "target_declaration")
    if obj["name"] != TARGET or obj["kind"] != "theorem":
        raise ValueError("target_declaration: name or kind mismatch")
    params = _validate_ident_list(obj["level_params"], "target_declaration.level_params")
    if params != ["uF", "uG", "uH"]:
        raise ValueError("target_declaration.level_params: expected uF, uG, uH")
    allowed = set(params)

    binders = _expect_list(obj["binders"], "target_declaration.binders")
    actual_binders: list[tuple[str, str]] = []
    for index, raw_binder in enumerate(binders):
        binder = _expect_dict(raw_binder, f"target_declaration.binders[{index}]")
        _expect_keys(
            binder,
            {"name", "binder", "type_descriptor"},
            f"target_declaration.binders[{index}]",
        )
        name = _expect_str(binder["name"], f"target_declaration.binders[{index}].name")
        role = _expect_str(binder["binder"], f"target_declaration.binders[{index}].binder")
        if role not in BINDERS:
            raise ValueError(f"target_declaration.binders[{index}]: unknown binder role {role!r}")
        _expect_str(binder["type_descriptor"], f"target_declaration.binders[{index}].type_descriptor")
        actual_binders.append((name, role))
    if actual_binders != EXPECTED_TARGET_BINDERS:
        raise ValueError("target_declaration.binders: binder order or roles do not match target")

    statement = _expect_dict(obj["statement"], "target_declaration.statement")
    _expect_keys(statement, STATEMENT_KEYS, "target_declaration.statement")
    if statement["head"] != "Function.Semiconj":
        raise ValueError("target_declaration.statement.head: expected Function.Semiconj")
    if _expect_str_list(statement["levels"], "target_declaration.statement.levels") != [
        "uG",
        "uH",
    ]:
        raise ValueError("target_declaration.statement.levels: expected uG, uH")
    args = _expect_str_list(statement["args"], "target_declaration.statement.args")
    if args != EXPECTED_STATEMENT_ARGS:
        raise ValueError("target_declaration.statement.args: fixed ordered spine mismatch")

    unfolding = _expect_str_list(obj["unfold"], "target_declaration.unfold")
    if unfolding != ["Function.Semiconj"]:
        raise ValueError("target_declaration.unfold: expected Function.Semiconj")

    equality = _expect_dict(obj["equality"], "target_declaration.equality")
    _expect_keys(equality, EQUALITY_KEYS, "target_declaration.equality")
    if equality["constructor"] != "Eq" or equality["type_argument"] != "H":
        raise ValueError("target_declaration.equality: expected Eq on H")
    _check_level(equality["level_argument"], allowed, "target_declaration.equality.level_argument")
    if equality["level_argument"] != "succ(uH)":
        raise ValueError("target_declaration.equality.level_argument: expected succ(uH)")
    if equality["proof_source"] != "AddConstMapClass.map_add_const":
        raise ValueError("target_declaration.equality: expected map_add_const proof source")
    for key in ("left", "right"):
        _expect_str(equality[key], f"target_declaration.equality.{key}")

    proof = _expect_dict(obj["proof"], "target_declaration.proof")
    _expect_keys(proof, PROOF_KEYS, "target_declaration.proof")
    if proof["uses_target_theorem"] is not False:
        raise ValueError("target_declaration.proof: target theorem reference is not allowed")
    _expect_str(proof["form"], "target_declaration.proof.form")
    body = _expect_dict(proof["body"], "target_declaration.proof.body")
    _expect_keys(body, PROOF_BODY_KEYS, "target_declaration.proof.body")
    if body["kind"] != "projection":
        raise ValueError("target_declaration.proof.body: expected explicit projection")
    if body["declaration"] != "AddConstMapClass" or body["field"] != "map_add_const":
        raise ValueError("target_declaration.proof.body: expected AddConstMapClass.map_add_const")
    if _expect_str_list(body["levels"], "target_declaration.proof.body.levels") != [
        "uF",
        "uG",
        "uH",
    ]:
        raise ValueError("target_declaration.proof.body.levels: expected uF, uG, uH")
    arguments = _expect_str_list(body["arguments"], "target_declaration.proof.body.arguments")
    if arguments != EXPECTED_PROOF_ARGS:
        raise ValueError("target_declaration.proof.body.arguments: projection spine mismatch")
    _expect_str(body["remaining"], "target_declaration.proof.body.remaining")

    axioms = _expect_list(obj["original_axioms"], "target_declaration.original_axioms")
    if axioms:
        raise ValueError("target_declaration.original_axioms: expected empty baseline axiom list")


def validate_design(design: Any) -> dict[str, Any]:
    obj = _expect_dict(design, "root")
    _expect_keys(obj, TOP_KEYS, "root")
    if obj["schema"] != SCHEMA:
        raise ValueError("schema: unexpected schema identifier")
    if obj["design_status"] != DESIGN_STATUS:
        raise ValueError("design_status: design-only status required")
    if obj["target"] != TARGET:
        raise ValueError("target: expected AddConstMapClass.semiconj")
    if obj["lojban_conversion"] != "NOT_RUN":
        raise ValueError("lojban_conversion: must remain NOT_RUN")
    if type(obj["fixed_theorem_denominator"]) is not int or obj["fixed_theorem_denominator"] != FIXED_DENOMINATOR:
        raise ValueError("fixed_theorem_denominator: expected 17")

    _validate_profile(obj["profile"])
    target_params = _validate_ident_list(
        _expect_dict(obj["target_declaration"], "target_declaration")["level_params"],
        "target_declaration.level_params",
    )
    _validate_levels(obj["levels"], target_params)
    all_projections = _validate_declarations(obj["declarations"])
    decls = {d["name"]: d for d in obj["declarations"]}
    for name, (kind, level_params) in REQUIRED_DECLARATIONS.items():
        if name not in decls:
            raise ValueError(f"declarations: missing required declaration {name}")
        if decls[name]["kind"] != kind or decls[name]["level_params"] != level_params:
            raise ValueError(f"declarations: {name} kind or universe parameters mismatch")
    if set(decls) != set(REQUIRED_DECLARATIONS):
        raise ValueError("declarations: unexpected declaration in fixed profile")
    for name, fields in REQUIRED_METADATA.items():
        for field, expected in fields.items():
            if decls[name][field] != expected:
                raise ValueError(f"declarations: {name}.{field} fixed metadata mismatch")
    for name, expected in REQUIRED_OUTPARAMS.items():
        if decls[name]["outparam_parameters"] != expected:
            raise ValueError(f"declarations: {name} outParam metadata mismatch")
    for name, expected in REQUIRED_PROJECTIONS.items():
        actual = {field["projection"] for field in decls[name]["fields"]}
        if actual != expected:
            raise ValueError(f"declarations: {name} projection set mismatch")
        if not expected <= all_projections:
            raise ValueError(f"declarations: missing projection entries for {name}")
    _validate_target(obj["target_declaration"])

    return {
        "schema": SCHEMA,
        "target": TARGET,
        "design_status": DESIGN_STATUS,
        "surface_status": SURFACE_STATUS,
        "lojban_conversion": "NOT_RUN",
        "conversion_claim": False,
        "fixed_theorem_denominator": FIXED_DENOMINATOR,
        "declarations": len(decls),
        "projections": sorted(all_projections),
        "universe_parameters": target_params,
        "profile": PROFILE_ID,
    }


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    path = Path(args[0]) if args else DESIGN_PATH
    try:
        summary = validate_design(load_design(path))
    except (OSError, ValueError) as exc:
        print(f"INVALID: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
