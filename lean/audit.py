"""Check that the axiom report refers to exactly these sources.

Run 'python audit.py --prepare' after editing the set of declarations.
Use 'python audit.py' to run the audit with Lake after a successful build.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LOG = ROOT / "verification"
FILES = sorted((ROOT / "Divergence").glob("*.lean"))
DECL = re.compile(r"^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive) ([^\s({\[:]+)", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def names():
    for file in FILES:
        code = file.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b", code):
            raise SystemExit(f"Inspect {file.name} for unverified terms")
        # Several files contribute to the same namespace in the saddle proof.
        namespace = "Saddle" if file.stem.startswith("Saddle") else file.stem
        assert f"namespace Divergence.{namespace}" in code
        for row in DECL.finditer(code):
            local = row[2]
            if namespace == "Saddle" and file.stem == "Saddle" and local in ("bounds", "Q"):
                local = "Cone." + local
            yield f"Divergence.{namespace}.{local}", row[1], code[:row.start()].count("\n")+1, file.stem

def digest():
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in [*FILES, ROOT/"Divergence.lean", ROOT/"Audit.lean", ROOT/"lakefile.toml",
                      ROOT/"lean-toolchain"]}

def validate(log):
    results = {}
    if re.search(r"error:|sorryAx|admit", log):
        raise SystemExit("Audit contained errors")
    for name, kind, line, module in names():
        if name in results:
            raise ValueError("Duplicate Lean declaration: " + name)
        m = re.search("'" + re.escape(name) +
            r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
        if not m:
            raise SystemExit("Missing report for " + name)
        axioms = [a.strip() for a in (m[1] or "").split(",") if a.strip()]
        if set(axioms) - ALLOWED:
            raise SystemExit(f"Unexpected dependency in {name}: {axioms}")
        results[name] = {"kind":kind, "line":line, "module":module, "axioms":axioms}
    if not results:
        raise SystemExit("No declarations found")
    return results

def main():
    LOG.mkdir(exist_ok=True)
    audit = "import Divergence\n\n" + "".join(
        f"#print axioms {n}\n" for n, _, _, _ in names())
    if "--prepare" in sys.argv:
        (ROOT/"Audit.lean").write_text(audit, encoding="utf-8", newline="\n")
        return
    if (ROOT/"Audit.lean").read_text(encoding="utf-8") != audit:
        raise SystemExit("Rerun with --prepare to refresh Audit.lean")
    if "--read" in sys.argv:
        text = Path(sys.argv[sys.argv.index("--read")+1]).read_text(encoding="utf-8-sig")
    else:
        subprocess.run(["lake", "build"], cwd=ROOT, check=True)
        text = subprocess.check_output(["lake", "env", "lean", "Audit.lean"],
            cwd=ROOT, encoding="utf-8")
    result = validate(text)
    (LOG/"axioms.txt").write_text(text, encoding="utf-8", newline="\n")
    (LOG/"audit.json").write_text(json.dumps(
        {"files":digest(), "declarations":result}, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"{len(result)} audited declarations, including "
          f"{sum(d['kind'] in ('theorem','lemma') for d in result.values())} theorems.")

if __name__ == "__main__":
    main()
