#!/usr/bin/env python3
"""Build and inspect the finite model-checking development.
Full verification combines the Lean build with the selected axiom reports.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from check_package import check_package, imports

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = {"sorry", "admit", "axiom", "native_decide", "unsafe"}


def scrub_lean(text: str) -> str:
    """Mask nested block/line comments and quoted strings, keeping newlines.
    The scanner preserves line numbers without elaborating the source.
    """
    out: list[str] = []
    i = 0
    depth = 0
    string = False
    line = False
    while i < len(text):
        pair = text[i:i + 2]
        ch = text[i]
        if line:
            out.append("\n" if ch == "\n" else " ")
            line = ch != "\n"
            i += 1
        elif depth:
            if pair == "/-":
                depth += 1; out.extend("  "); i += 2
            elif pair == "-/":
                depth -= 1; out.extend("  "); i += 2
            else:
                out.append("\n" if ch == "\n" else " "); i += 1
        elif string:
            if ch == "\\" and i + 1 < len(text):
                out.extend("  "); i += 2
            elif ch == '"':
                string = False; out.append(" "); i += 1
            else:
                out.append("\n" if ch == "\n" else " "); i += 1
        elif pair == "--":
            line = True; out.extend("  "); i += 2
        elif pair == "/-":
            depth = 1; out.extend("  "); i += 2
        elif ch == '"':
            string = True; out.append(" "); i += 1
        else:
            out.append(ch); i += 1
    if depth or string:
        raise ValueError("Unclosed block comment or string in Lean source")
    return "".join(out)


def parse_axioms(text: str, expected: list[str]) -> dict[str, list[str]]:
    reports: dict[str, list[list[str]]] = {}
    with_axioms = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S)
    without_axioms = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    for name, payload in with_axioms.findall(text):
        values = [x.strip() for x in payload.split(",") if x.strip()]
        reports.setdefault(name, []).append(values)
    for name in without_axioms.findall(text):
        reports.setdefault(name, []).append([])
    result: dict[str, list[str]] = {}
    for name in expected:
        matches = reports.get(name, [])
        if len(matches) != 1:
            raise ValueError(f"Expected one axiom report for {name}; found {len(matches)}")
        extra = set(matches[0]) - ALLOWED
        if extra:
            raise ValueError(f"Forbidden axiom dependencies for {name}: {sorted(extra)}")
        result[name] = sorted(matches[0])
    return result


def check_lock() -> None:
    check_package(ROOT)


def check_inspection(entry: str, expected: list[str]) -> None:
    pattern = r"^\s*#(check|print\s+axioms)\s+@?([\w.]+)\s*$"
    queries = [(" ".join(kind.split()), name)
               for kind, name in re.findall(pattern, scrub_lean(entry), re.M)]
    names = [name for kind, name in queries if kind == "check"]
    if sorted(names) != sorted(expected) or len(set(names)) != len(names):
        raise ValueError("Signature checks must cover the inventory exactly once")
    if queries != [(kind, name) for name in names for kind in ("check", "print axioms")]:
        raise ValueError("Each signature check must be followed by its own axiom query")


def check_claims(claims: list[dict], modules: dict[str, str],
                 graph: dict[str, list[str]]) -> int:
    """Compare cited files and axioms with the compiled declarations."""
    if not claims or len({c["id"] for c in claims}) != len(claims):
        raise ValueError("Expected distinct claim identifiers in a nonempty map")
    count = 0
    for claim in claims:
        if not claim["evidence"]:
            raise ValueError(f"Missing evidence for {claim['id']}")
        for item in claim["evidence"]:
            name = item["declaration"]
            if name not in graph or name not in modules:
                raise ValueError(f"Unverified declaration in claim map: {name}")
            path = "Lean/" + modules[name].replace(".", "/") + ".lean"
            if item["path"] != path:
                raise ValueError(f"Wrong source for {name}: expected {path}")
            if sorted(item["selected_axioms"]) != sorted(graph[name]):
                raise ValueError(f"Stale axiom list in claim map: {name}")
            count += 1
    return count


def static_checks() -> dict[str, object]:
    check_lock()
    sources = sorted((ROOT / "Lean").rglob("*.lean"))
    if not sources:
        raise ValueError("No Lean sources")
    for p in sources:
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z_0-9]*\b", scrub_lean(p.read_text())))
        rejected = tokens & FORBIDDEN
        if rejected:
            raise ValueError(f"Forbidden source construct in {p.name}: {sorted(rejected)}")
    expected = json.loads((ROOT / "docs/EXPECTED_AXIOMS.json").read_text())
    check_inspection((ROOT / "Lean/Verification/Results.lean").read_text(), expected)
    return {"lean_source_count": len(sources), "selected_reports": len(expected),
            "source_hashes": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in sources},
            "scope": "Source scan, report inventory and dependency declarations only."}


def compare_dependencies(reported: dict[str, list[str]],
                         direct: dict[str, list[str]]) -> list[str]:
    """Check the graph independently and record incomplete imported reports."""
    if not reported or reported.keys() != direct.keys():
        raise ValueError("Dependency graph coverage mismatch")
    incomplete = []
    for name, deps in direct.items():
        unexpected = set(deps) - ALLOWED
        if unexpected:
            raise ValueError(f"Unapproved graph dependencies of {name}: {sorted(unexpected)}")
        if not set(reported[name]).issubset(deps):
            raise ValueError(f"Dependency graph omits reported axioms of {name}")
        if set(reported[name]) != set(deps):
            incomplete.append(name)
    return sorted(incomplete)


def audit_dependencies(root: Path, out: Path, entries: list[Path],
                       reported: dict[str, list[str]], report: dict) -> None:
    inventory = out / "selected-names.json"
    inventory.write_text(json.dumps(sorted(reported)), encoding="utf-8")
    modules = sorted({m for path in entries for m in imports(path)})
    command = ["lake", "env", "lean", "--run", "scripts/CheckDependencies.lean",
               str(inventory.resolve()), *modules]
    proc = subprocess.run(command, cwd=root, capture_output=True, text=True, encoding="utf-8")
    (out / "dependencies.stderr").write_text(proc.stderr, encoding="utf-8")
    report["dependency_command"] = command
    if proc.returncode:
        raise RuntimeError(f"Dependency traversal failed: {proc.stderr or proc.stdout}")
    evidence = json.loads(proc.stdout)
    direct = evidence["axioms"]
    origins = evidence["modules"]
    (out / "dependencies.json").write_text(json.dumps(direct, sort_keys=True) + "\n")
    (out / "declaring-modules.json").write_text(json.dumps(origins, sort_keys=True) + "\n")
    incomplete = compare_dependencies(reported, direct)
    if origins.keys() != direct.keys():
        raise ValueError("Declaring module coverage mismatch")
    claims = json.loads((root / "docs/MAIN_RESULT_CLAIMS.json").read_text())["claims"]
    report["claim_references"] = check_claims(claims, origins, direct)
    report["graph_axioms"] = direct
    report["incomplete_imported_reports"] = incomplete
    print(f"Dependency graph: {len(direct)} checked, {len(incomplete)} incomplete imported reports")
    for name in incomplete:
        print(f"Graph adds {name}: {sorted(set(direct[name]) - set(reported[name]))}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    out = args.out or ROOT / "evidence/runs" / stamp
    out.mkdir(parents=True, exist_ok=True)
    report: dict[str, object] = {"time_utc": stamp, "status": "STARTED",
                               "lean_checked": False,
                               "compiler_source": "vendor/ATL_LEAN", "commands": []}

    def save() -> None:
        (out / "RESULT.json").write_text(json.dumps(report, indent=2) + "\n")

    def run(cmd: list[str], name: str) -> subprocess.CompletedProcess[str]:
        p = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, check=False)
        (out / f"{name}.log").write_text(p.stdout)
        report["commands"].append({"argv": cmd, "exit_code": p.returncode,
                                   "log": f"{name}.log"})  # type: ignore[union-attr]
        save()
        print(f"{' '.join(cmd)}: exit code {p.returncode}", flush=True)
        if name in {"build", "axioms"} or p.returncode:
            print(p.stdout, end="" if p.stdout.endswith("\n") else "\n", flush=True)
        if p.returncode:
            raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}")
        return p
    try:
        report["static_checks"] = static_checks()
        if args.static_only:
            report["status"] = "STATIC_ONLY_NOT_LEAN_CHECKED"
            save(); print(report["status"]); return 0
        missing = [x for x in ("lean", "lake", "git") if not shutil.which(x)]
        if missing:
            report["status"] = "ENVIRONMENT_BLOCKED"
            report["missing_executables"] = missing
            save(); print(f"ENVIRONMENT_BLOCKED: {', '.join(missing)}", file=sys.stderr); return 2
        version = run(["lean", "--version"], "lean-version").stdout
        if not re.search(r"\bversion 4\.33\.1\b", version):
            raise ValueError("Actual Lean version is not the pinned 4.33.1")
        run(["lake", "build", "ATLWeakGames"], "build")
        # Check the bundled source and actual public package revisions.
        report["checked_package"] = check_package(ROOT, check_used_dependencies=True)
        inspected = run(["lake", "env", "lean", "Lean/Verification/Results.lean"], "axioms").stdout
        expected = json.loads((ROOT / "docs/EXPECTED_AXIOMS.json").read_text())
        report["axiom_reports"] = parse_axioms(inspected, expected)
        print(f"Selected axiom reports accepted: {len(report['axiom_reports'])}", flush=True)
        audit_dependencies(ROOT, out, [ROOT / "Lean/Verification/Results.lean"],
                           report["axiom_reports"], report)
        report["status"] = "LEAN_CHECKED_SELECTED_LAYER"
        report["lean_checked"] = True
        save(); print(report["status"]); return 0
    except (OSError, ValueError, RuntimeError, KeyError, TypeError) as exc:
        report["status"] = "FAILED"
        report["error"] = str(exc)
        save(); print(str(exc), file=sys.stderr); return 1


if __name__ == "__main__":
    raise SystemExit(main())
