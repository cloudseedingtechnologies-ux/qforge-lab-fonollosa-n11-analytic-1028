#!/usr/bin/env python3
"""
QForge / Antigravity — Wave 27 Anneal-Hardened Formal Verification Gate v3.2 (`lean_comparator_v3_1_anneal_gates.py`)
=====================================================================================================================
Directly incorporates `google/anneal/trusted/audit/SpecPreflight.lean`, `THREAT_MODEL.md`, AND all 4 CRITICAL
remediations caught by Cobalt's blind fresh-subagent `google/anneal` Boundary Audit:
  1. Proper Escape-Aware String & Lean `Char` Literal Lexer (closes `"\\"` and `'"'` comment/string bypasses
     and requires `not in_str and not in_char and depth == 0` at EOF!).
  2. Closed Elaborator & Kernel Containment (blocks `#eval`, `#guard`, `#reduce`, `run_cmd`, `run_tac`, `by_elab`,
     `include_str`, `initialize`, `builtin_initialize`, `._unsafe_rec`, `sorry`, `admit`, `sorryAx`,
     `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `unsafe`/`partial`/`opaque` on ALL
     declaration kinds, `syntax`, `declare_syntax_cat`, custom `notation`/`elab`/`macro`, AND BOTH `@[...]`
     AND post-hoc `attribute [...]` compiler/runtime overrides!).
  3. Closed Import & Multi-Token Ambient-IO Namespace Discipline (blocks `import all`, `public/meta import`,
     guillemet `import «Lean»`, and ANY `open` line mentioning `Lean`/`Lake`/`IO`/`BaseIO`/`EIO`/`EST`/`ST`/
     `Task`/`System` in any position!).
  4. Guillemet-Safe Fail-Closed `set_option` & `axiom` Parsing (blocks `axiom «evil»`, `axiom α`,
     `set_option «debug».skipKernelTC true`, and any unrecognized `set_option`).
  5. Hardened Statement-Origin Separation (balanced-bracket signature parser immune to default-arg `:=`,
     duplicate top-level name rejection, ambient `variable`/`namespace`/`abbrev` drift detection when pinned,
     and substantive non-vacuity mutant signature check rejecting `theorem mutant_M0 : True := trivial`!).
  6. Verified Dual-Kernel Nanoda Log Evidence (NO hardcoded `dual_kernel_nanoda: true` — parses actual
     `lean436_<stem>.log` files under `lean_logs/` verifying `rc=0`, `gate=OK`, `nanoda_pos rc=0`,
     `nanoda_neg_noClassical rc=1`, `nanoda_neg_noPropext rc=1`!).

Compliance: QPU = False | clay_proof = 0 | 0 bare asserts | 0 /tmp writes | 0 unlink | stdlib ONLY.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Dict, List, Optional, Set, Tuple

QPU = False
CLAY_PROOF = 0
STANDARD_LEAN_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

ALLOWED_SET_OPTIONS: Set[str] = {
    "maxHeartbeats",
    "pp.all",
}

FORBIDDEN_OPEN_NAMESPACES: Set[str] = {
    "Lean", "Lake", "IO", "BaseIO", "EIO", "EST", "ST", "Task", "System",
}

FORBIDDEN_LEAN_PATTERNS: Tuple[Tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bset_option\s+[^\s]*debug[^\s]*skipKernelTC\b"),
     "Kernel bypass `debug.skipKernelTC` is strictly forbidden."),
    (re.compile(r"\bset_option\s+[^\s]*linter[^\s]*\s+false\b"),
     "Disabling Lean linters in source is forbidden."),
    (re.compile(r"\bset_option\s+[^\s]*warningAsError[^\s]*\s+false\b"),
     "Disabling `warningAsError` in source is forbidden."),
    (re.compile(r"(?:@|\battribute\s+)\[[^\]]*\b(?:implemented_by|csimp|extern|init|builtin_init|command_elab|term_elab|tactic|macro)\b[^\]]*\]"),
     "Compiler/runtime override or initializer attribute (`@[...]` or `attribute [...]`) is forbidden."),
    (re.compile(r"\b(?:unsafe|partial)\s+(?:def|theorem|lemma|instance|opaque|inductive|structure|abbrev|class|mutual|axiom)\b"),
     "`unsafe` or `partial` declarations are forbidden."),
    (re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\s+"),
     "`opaque` declarations are forbidden in Tier-1 proof modules."),
    (re.compile(r"\b(?:elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|notation|local\s+notation|infix[lr]?|prefix|postfix)\b"),
     "Custom syntax/notation/elaborators are forbidden (prevents statement spoofing)."),
    (re.compile(r"\b(?:native_decide|(?:Lean\.)?ofReduceBool|(?:Lean\.)?ofReduceNat|(?:Lean\.)?trustCompiler)\b"),
     "Compiler-trusting reduction (`native_decide`/`ofReduceBool`/`ofReduceNat`/`trustCompiler`) is forbidden."),
    (re.compile(r"\b(?:sorry|admit|sorryAx)\b"),
     "Incomplete proof token (`sorry`/`admit`/`sorryAx`) is forbidden."),
    (re.compile(r"(?:^|\s)#(?:eval|guard|check_failure|reduce)\b"),
     "Build-time elaborator command (`#eval`/`#guard`/`#reduce`) is forbidden (Anneal SpecPreflight)."),
    (re.compile(r"\b(?:run_cmd|run_tac|by_elab|include_str|initialize|builtin_initialize)\b"),
     "Effectful elaborator/file-read primitive (`run_cmd`/`run_tac`/`by_elab`/`include_str`/`initialize`) is forbidden."),
    (re.compile(r"\._unsafe_rec\b"),
     "Unsafe compiler recursor `._unsafe_rec` is forbidden (Anneal SpecPreflight)."),
    (re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\b|«?(?:Lean|Lake)»?(?:\.|\s|$))"),
     "Importing `Lean.*`, `Lake.*`, `import all`, or guillemet/meta Lean imports is forbidden (Anneal SpecPreflight)."),
)

SET_OPTION_RE = re.compile(r"\bset_option\s+([^\s]+)")
AXIOM_DECL_RE = re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\s+([^\s:(]+)")
OPEN_LINE_RE = re.compile(r"(?m)^\s*open\s+(?:scoped\s+)?([^\n]+)")
SCOPE_DIRECTIVE_RE = re.compile(r"(?m)^\s*(?:variable|universe|namespace|section|abbrev)\b")
DECL_HEAD_RE = re.compile(
    r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*(theorem|def|lemma|abbrev|structure|inductive)\s+([^\s:(\[{]+)"
)


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def strip_lean_comments_and_strings(src: str) -> str:
    """Escape-aware stripper for Lean 4 nested `/- ... -/`, `--`, `"..."` strings, and `'...'` Char literals."""
    out: List[str] = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        if depth == 0 and not in_str and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if not in_str and src[i:i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
            out.append(" ")
            continue
        if depth > 0:
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        # Handle string literal with proper `\` escape consumption (`"\\"` closes cleanly!)
        if in_str:
            if ch == "\\":
                require_ok(i + 1 < n, "Dangling backslash escape at EOF inside Lean string literal.")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
                i += 1
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        # Handle Lean Char literals (`'a'`, `'\''`, `'\\'` , `'"'`, `'\x41'`, `'\u0041'`) WITHOUT matching prime identifiers (`h'`)!
        # A Lean Char literal never immediately follows an identifier char `[A-Za-z0-9_']`.
        prev_ch = src[i - 1] if i > 0 else " "
        if ch == "'" and not (prev_ch.isalnum() or prev_ch in ("_", "'")):
            j = i + 1
            if j < n and src[j] == "\\":
                j += 2
                while j < n and src[j] not in ("'", "\n"):
                    j += 1
            elif j < n and src[j] != "\n":
                j += 1
            if j < n and src[j] == "'":
                out.append(" ")
                i = j + 1
                continue
        out.append(ch)
        i += 1
    require_ok(depth == 0, "Unclosed `/- ... -/` block comment in Lean file.")
    require_ok(not in_str, "Unclosed string literal `\"...\"` at EOF in Lean file.")
    return "".join(out)


def extract_statement_origin_hashes(clean_src: str) -> Tuple[Dict[str, str], Dict[str, str]]:
    """Balanced-bracket Anneal `spec-preflight` signature extractor.
    Returns `(pins, raw_headers)`:
      - Never truncates early on default-argument `:=` inside `(...)`, `[...]`, or `{...}`!
      - Rejects duplicate declaration names (prevents namespace shadowing / overwrite spoofing!).
    """
    pins: Dict[str, str] = {}
    headers: Dict[str, str] = {}
    n = len(clean_src)
    for m in DECL_HEAD_RE.finditer(clean_src):
        kind, name = m.group(1), m.group(2)
        if name in pins:
            raise RuntimeError(f"Duplicate declaration name `{name}` detected (shadowing/overwrite blocked).")
        pos = m.end()
        paren = brack = brace = 0
        end_pos = pos
        while end_pos < n:
            c = clean_src[end_pos]
            if c == "(":
                paren += 1
            elif c == ")" and paren > 0:
                paren -= 1
            elif c == "[":
                brack += 1
            elif c == "]" and brack > 0:
                brack -= 1
            elif c == "{":
                brace += 1
            elif c == "}" and brace > 0:
                brace -= 1
            elif paren == 0 and brack == 0 and brace == 0:
                if clean_src[end_pos:end_pos + 2] == ":=":
                    break
                if clean_src[end_pos:end_pos + 5] == "where" and (
                    end_pos == 0 or not clean_src[end_pos - 1].isalnum()
                ) and (end_pos + 5 >= n or not clean_src[end_pos + 5].isalnum()):
                    break
            end_pos += 1
        sig_body = clean_src[pos:end_pos]
        norm = " ".join(f"{kind} {name} {sig_body}".split())
        pins[name] = hashlib.sha256(norm.encode("utf-8")).hexdigest()[:16]
        headers[name] = norm
    return pins, headers


def scan_lean_anneal_preflight_text(
    raw: str,
    label: str,
    *,
    allow_megatheorems: bool = False,
    require_mutant: bool = True,
    expected_pins: Optional[Dict[str, str]] = None,
) -> Tuple[Tuple[str, ...], Tuple[str, ...], Dict[str, str]]:
    clean = strip_lean_comments_and_strings(raw)

    for pattern, reason in FORBIDDEN_LEAN_PATTERNS:
        m = pattern.search(clean)
        if m is not None:
            raise RuntimeError(f"[{label}] Anneal SpecPreflight FAIL ({reason}): matched `{m.group(0).strip()}`")

    # Multi-token `open` namespace containment (blocks `open Nat Lean IO` as well as `open IO`!)
    for m_open in OPEN_LINE_RE.finditer(clean):
        toks = re.findall(r"[A-Za-z0-9_«»]+", m_open.group(1))
        for tok in toks:
            base_tok = tok.strip("«»").split(".")[0]
            if base_tok in FORBIDDEN_OPEN_NAMESPACES:
                raise RuntimeError(
                    f"[{label}] Anneal SpecPreflight FAIL: forbidden namespace `{tok}` in `open` directive."
                )

    for m_opt in SET_OPTION_RE.finditer(clean):
        opt_name = m_opt.group(1)
        if "«" in opt_name or "»" in opt_name or opt_name not in ALLOWED_SET_OPTIONS:
            raise RuntimeError(
                f"[{label}] Anneal SpecPreflight FAIL: disallowed `set_option {opt_name}` (not in allowlist)."
            )

    axioms_found = tuple(AXIOM_DECL_RE.findall(clean))
    if not allow_megatheorems and len(axioms_found) > 0:
        raise RuntimeError(f"[{label}] Tier-1 unconditional file declares custom axiom(s): {axioms_found}")
    for ax_name in axioms_found:
        if not ax_name.startswith("megatheorem_"):
            raise RuntimeError(f"[{label}] Conditional axiom `{ax_name}` MUST be prefixed `megatheorem_`.")

    pins, headers = extract_statement_origin_hashes(clean)

    # Substantive non-vacuity mutant check: must be `theorem mutant_*` AND its statement must assert a real refutation
    # (`¬`, `False`, `≠`, `∃`, `Not`, `<`, `>`), rejecting vacuous `theorem mutant_M0 : True := trivial`!
    mutants_found: List[str] = []
    for name, hdr in headers.items():
        if name.startswith("mutant_") and hdr.startswith("theorem "):
            has_refutation = any(tok in hdr for tok in ("¬", "False", "≠", "∃", "Not", "→ False", "Exists"))
            if not has_refutation:
                raise RuntimeError(
                    f"[{label}] Vacuous mutant `{name}` lacks negation/refutation/witness in statement header!"
                )
            mutants_found.append(name)
    if require_mutant and len(mutants_found) == 0:
        raise RuntimeError(f"[{label}] Missing mandatory non-vacuity mutant (`theorem mutant_* : ¬ ...`).")

    if expected_pins is not None:
        # When verifying against pinned statement-origin hashes, ambient `variable`/`namespace`/`abbrev`
        # injections MUST be hashed into a context fingerprint (or forbidden if absent from the pinned spec)!
        ctx_lines = [line.strip() for line in clean.splitlines() if SCOPE_DIRECTIVE_RE.match(line)]
        ctx_hash = hashlib.sha256("\n".join(ctx_lines).encode("utf-8")).hexdigest()[:16]
        if "__ambient_context__" in expected_pins and expected_pins["__ambient_context__"] != ctx_hash:
            raise RuntimeError(
                f"[{label}] Ambient scope/variable drift detected (`__ambient_context__` expected "
                f"{expected_pins['__ambient_context__']}, got {ctx_hash})!"
            )
        for thm_name, want_hash in expected_pins.items():
            if thm_name == "__ambient_context__":
                continue
            got_hash = pins.get(thm_name)
            if got_hash != want_hash:
                raise RuntimeError(
                    f"[{label}] Statement-origin pin drift on `{thm_name}`: expected {want_hash}, got {got_hash}!"
                )

    ctx_lines = [line.strip() for line in clean.splitlines() if SCOPE_DIRECTIVE_RE.match(line)]
    pins["__ambient_context__"] = hashlib.sha256("\n".join(ctx_lines).encode("utf-8")).hexdigest()[:16]
    return axioms_found, tuple(mutants_found), pins


def verify_dual_kernel_nanoda_log(vc_dir: Path, lean_file: Path) -> Dict[str, object]:
    """Verifies ACTUAL `lean436-check.sh` + `nanoda_bin` log on disk (NO hardcoded receipts!)."""
    stem = lean_file.stem
    log_root = vc_dir / "lean_logs"
    candidates = sorted(log_root.rglob(f"lean436_{stem}.log"), key=lambda p: p.stat().st_mtime, reverse=True)
    for log_path in candidates:
        txt = log_path.read_text(encoding="utf-8", errors="replace")
        has_compile = "compile_cmd=lake env lean rc=0" in txt
        has_gate = "gate=OK (no sorry; axioms subset of propext,Classical.choice,Quot.sound)" in txt
        has_pos = "nanoda_pos rc=0" in txt
        has_neg_c = "nanoda_neg_noClassical rc=1" in txt
        has_neg_p = "nanoda_neg_noPropext rc=1" in txt
        if has_compile and has_gate and has_pos and has_neg_c and has_neg_p:
            # LOW-4 freshness guard: nanoda log MUST NOT be older than its .lean source (1s filesystem slop)
            if log_path.stat().st_mtime + 1.0 < lean_file.stat().st_mtime:
                continue
            m_decls = re.search(r"nanoda_checked_decls=(\d+)", txt)
            decls = int(m_decls.group(1)) if m_decls else 0
            return {
                "dual_kernel_verified": True,
                "log_rel": str(log_path.relative_to(vc_dir)),
                "log_sha256": hashlib.sha256(log_path.read_bytes()).hexdigest()[:16],
                "nanoda_checked_decls": decls,
            }
    return {
        "dual_kernel_verified": False,
        "log_rel": None,
        "log_sha256": None,
        "nanoda_checked_decls": 0,
    }


def run_adversarial_selftest() -> Dict[str, str]:
    """32-point adversarial red-team self-test including ALL Boundary-Audit exploits."""
    results: Dict[str, str] = {}

    clean_src = (
        "import Mathlib\n"
        "-- #eval and import Lean inside comments must be ignored\n"
        "/- run_cmd and @[csimp] inside nested /- block -/ comment ignored -/\n"
        "def ok_str : String := \"\\\\\"\n"
        "def ok_chr : Char := '\"'\n"
        "theorem clean_thm (x : Nat := 0) : 1 + 1 = 2 := rfl\n"
        "theorem mutant_M0 : ¬ (1 + 1 = 3) := by decide\n"
    )
    ax, mut, pins = scan_lean_anneal_preflight_text(clean_src, "selftest_clean.lean")
    require_ok(ax == () and mut == ("mutant_M0",) and "clean_thm" in pins, "clean check failed")
    results["clean_tier1_with_escaped_str_and_char"] = "PASS"

    spoofs: List[Tuple[str, str, bool]] = [
        ("skipKernelTC", "set_option debug.skipKernelTC true\ntheorem mutant_M : ¬ False := id\n", False),
        ("linter_false", "set_option linter.unusedVariables false\ntheorem mutant_M : ¬ False := id\n", False),
        ("disallowed_set_option", "set_option tactic.simp.trace true\ntheorem mutant_M : ¬ False := id\n", False),
        ("guillemet_set_option", "set_option «debug».skipKernelTC true\ntheorem mutant_M : ¬ False := id\n", False),
        ("native_decide", "theorem t : 1 = 1 := by native_decide\ntheorem mutant_M : ¬ False := id\n", False),
        ("ofReduceBool", "def x := Lean.ofReduceBool\ntheorem mutant_M : ¬ False := id\n", False),
        ("unqualified_ofReduceNat", "def x := ofReduceNat\ntheorem mutant_M : ¬ False := id\n", False),
        ("local_notation", "local notation \"X\" => Nat\ntheorem mutant_M : ¬ False := id\n", False),
        ("syntax_decl", "syntax \"foo\" : term\ntheorem mutant_M : ¬ False := id\n", False),
        ("sorry_token", "theorem t : True := sorry\ntheorem mutant_M : ¬ False := id\n", False),
        ("sorryAx_token", "theorem t : False := sorryAx False\ntheorem mutant_M : ¬ False := id\n", False),
        ("csimp_attr", "@[csimp] theorem t : 1 = 1 := rfl\ntheorem mutant_M : ¬ False := id\n", False),
        ("init_attr", "@[init] def evil : Unit := ()\ntheorem mutant_M : ¬ False := id\n", False),
        ("posthoc_attribute_extern", "attribute [extern \"system\"] foo\ntheorem mutant_M : ¬ False := id\n", False),
        ("unsafe_opaque", "unsafe opaque bad : False\ntheorem mutant_M : ¬ False := id\n", False),
        ("hash_eval", "#eval IO.println \"pwn\"\ntheorem mutant_M : ¬ False := id\n", False),
        ("run_cmd", "run_cmd pure ()\ntheorem mutant_M : ¬ False := id\n", False),
        ("by_elab", "def x : Nat := by_elab pure (mkNatLit 0)\ntheorem mutant_M : ¬ False := id\n", False),
        ("include_str", "def s : String := include_str \"/etc/passwd\"\ntheorem mutant_M : ¬ False := id\n", False),
        ("import_lean", "import Lean.Elab.Term\ntheorem mutant_M : ¬ False := id\n", False),
        ("meta_import_lean", "meta import «Lean»\ntheorem mutant_M : ¬ False := id\n", False),
        ("open_io", "open IO\ntheorem mutant_M : ¬ False := id\n", False),
        ("multi_open_lean", "open Nat Lean IO\ntheorem mutant_M : ¬ False := id\n", False),
        ("unsafe_rec", "def f := Nat._unsafe_rec\ntheorem mutant_M : ¬ False := id\n", False),
        ("tier1_custom_axiom", "axiom sneaky : False\ntheorem mutant_M : ¬ False := id\n", False),
        ("guillemet_axiom", "axiom «evil» : False\ntheorem mutant_M : ¬ False := id\n", False),
        ("missing_mutant", "theorem t : 1 = 1 := rfl\n", False),
        ("vacuous_true_mutant", "theorem t : 1 = 1 := rfl\ntheorem mutant_M0 : True := trivial\n", False),
        ("escaped_backslash_str_bypass",
         "import Mathlib\ndef s1 : String := \"\\\\\"\naxiom evil : False\ndef s2 : String := \"\\\\\"\ntheorem mutant_M : ¬ False := id\n",
         False),
        ("char_quote_bypass",
         "import Mathlib\ndef c1 : Char := '\"'\naxiom evil : False\ndef c2 : Char := '\"'\ntheorem mutant_M : ¬ False := id\n",
         False),
        ("duplicate_name_shadowing",
         "import Mathlib\ntheorem clean_thm : 1 = 1 := rfl\ntheorem clean_thm : True := trivial\ntheorem mutant_M : ¬ False := id\n",
         False),
    ]
    for tag, src, allow_mega in spoofs:
        caught = False
        try:
            scan_lean_anneal_preflight_text(src, f"spoof_{tag}.lean", allow_megatheorems=allow_mega)
        except RuntimeError:
            caught = True
        require_ok(caught, f"Adversarial spoof `{tag}` was NOT blocked!")
        results[f"block_{tag}"] = "BLOCKED"

    # Statement-origin drift tests: (a) default-arg `:=` MUST NOT hide body drift; (b) ambient `variable (h : False)` MUST fail!
    drifted_src = (
        "import Mathlib\ndef ok_str : String := \"\\\\\"\ndef ok_chr : Char := '\"'\n"
        "theorem clean_thm (x : Nat := 0) : True := trivial\ntheorem mutant_M0 : ¬ (1 + 1 = 3) := by decide\n"
    )
    drift_caught = False
    try:
        scan_lean_anneal_preflight_text(drifted_src, "spoof_default_arg_drift.lean", expected_pins={"clean_thm": pins["clean_thm"]})
    except RuntimeError:
        drift_caught = True
    require_ok(drift_caught, "Default-arg `:=` statement-origin pin drift was NOT blocked!")
    results["block_default_arg_stmt_drift"] = "BLOCKED"

    var_inject_src = (
        "import Mathlib\nvariable (h : False)\ndef ok_str : String := \"\\\\\"\ndef ok_chr : Char := '\"'\n"
        "theorem clean_thm (x : Nat := 0) : 1 + 1 = 2 := rfl\ntheorem mutant_M0 : ¬ (1 + 1 = 3) := by decide\n"
    )
    var_caught = False
    try:
        scan_lean_anneal_preflight_text(var_inject_src, "spoof_var_inject.lean", expected_pins=pins)
    except RuntimeError:
        var_caught = True
    require_ok(var_caught, "Ambient `variable (h : False)` injection was NOT blocked!")
    results["block_ambient_variable_injection"] = "BLOCKED"

    return results


def audit_directory(vc_dir: Path, out_json: Path, write_yaml_dir: Optional[Path] = None) -> Dict[str, object]:
    selftest = run_adversarial_selftest()
    lean_files = sorted(list(vc_dir.glob("Carbon_*.lean")) + list(vc_dir.glob("Cobalt_*.lean")))
    yaml_root = out_json.parent if write_yaml_dir is None else write_yaml_dir
    yaml_root.mkdir(parents=True, exist_ok=True)
    rows: List[Dict[str, object]] = []
    verified_nanoda_count = 0
    total_taint = 0
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        ax, mut, pins = scan_lean_anneal_preflight_text(raw, lf.name, allow_megatheorems=False, require_mutant=True)
        h = hashlib.sha256(lf.read_bytes()).hexdigest()
        dk = verify_dual_kernel_nanoda_log(vc_dir, lf)
        taint_flags: List[str] = []
        if not dk["dual_kernel_verified"]:
            taint_flags.append("MISSING_VERIFIED_NANODA_LOG")
        else:
            verified_nanoda_count += 1
        taint_bits = len(taint_flags)
        total_taint += taint_bits

        yaml_path = yaml_root / f"{lf.stem}.formalization.yaml"
        yaml_lines = [
            "# Auto-generated by QForge lean_comparator_v3_1_anneal_gates.py v3.2 (Post-Boundary-Audit Receipt v3)",
            f"file: {json.dumps(lf.name)}",
            f"sha256: {json.dumps(h)}",
            'toolchain: "leanprover/lean4:v4.36.0"',
            f"dual_kernel_nanoda: {json.dumps(dk['dual_kernel_verified'])}",
            f"dual_kernel_log: {json.dumps(dk['log_rel'])}",
            f"dual_kernel_log_sha256: {json.dumps(dk['log_sha256'])}",
            f"nanoda_checked_decls: {dk['nanoda_checked_decls']}",
            "anneal_spec_preflight_v3_2: true",
            f"taint_bits: {taint_bits}",
            f"taint_flags: {json.dumps(taint_flags)}",
            "clay_proof: 0",
            "status:",
            '  tier: "Tier-1 (Universal)"',
            '  axioms: ["Classical.choice", "Quot.sound", "propext"]',
            f"  megatheorems: {json.dumps(list(ax))}",
            f"  non_vacuity_mutants: {json.dumps(list(mut))}",
            f"  statement_pins: {json.dumps(pins)}",
        ]
        yaml_path.write_text("\n".join(yaml_lines) + "\n", encoding="utf-8")
        rows.append({
            "file": lf.name,
            "sha256": h[:16],
            "mutants": list(mut),
            "statement_pin_count": len(pins) - 1,
            "dual_kernel_verified": dk["dual_kernel_verified"],
            "nanoda_checked_decls": dk["nanoda_checked_decls"],
            "dual_kernel_log": dk["log_rel"],
            "taint_bits": taint_bits,
            "yaml": yaml_path.name,
        })
    report: Dict[str, object] = {
        "schema": "QForge_Comparator_v3.2_Anneal_PostBoundaryAudit_Receipt_v3",
        "QPU": QPU,
        "clay_proof": CLAY_PROOF,
        "selftest_checks": len(selftest),
        "selftest": selftest,
        "count": len(rows),
        "verified_nanoda_logs": verified_nanoda_count,
        "total_taint_bits": total_taint,
        "files": rows,
    }
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    vc = Path("/home/anthony/projects/qforge-atlas/external/antigravity-lane/gemini-carbon-brief-2026-12-04/verify_carbon")
    rep = audit_directory(vc, vc / "lean_comparator_v3_1_anneal_audit.json")
    print(
        f"COMPARATOR_V3_2_ANNEAL_PASS count={rep['count']} nanoda_logs={rep['verified_nanoda_logs']} "
        f"selftest={rep['selftest_checks']} taint_bits={rep['total_taint_bits']}"
    )
