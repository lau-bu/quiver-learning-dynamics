"""Replay the data calculation and check the separate BoolQ axiom report.

Run after lake build and python audit.py. The second invocation checks
the theorem specializing NumEnd.corollary to the literal input file.
Use --validate for a quick comparison of saved hashes and dependencies.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re
import subprocess

import audit
import check_boolq

ROOT = audit.ROOT
B = check_boolq.B
LOG = B / "lean.txt"
MANIFEST = B / "verification.json"
EXTRA = "passed._native.native_decide.ax_1_1"
SOURCES = ["BoolQRows.lean", "BoolQExample.lean", "CheckRows.lean",
           "verification/boolq/rows.txt", "verification/audit.json"]


def report(log):
    if not __debug__:
        raise RuntimeError("Run without -O to validate the report")
    results = {}
    for name in ("passed", "fitting", "corollary_nine"):
        key = "Divergence.BoolQRows." + name
        found = re.search("'" + re.escape(key) + r"' depends on axioms:\s*\[([^\]]+)\]", log)
        assert found is not None, key
        deps = [x.strip() for x in found[1].split(",")]
        expected = audit.ALLOWED | (set() if name == "fitting" else {EXTRA})
        assert set(deps) == expected, (key, deps)
        results[key] = deps
    assert not re.search(r"error:|warning:|sorryAx|admit", log)
    assert (ROOT / "BoolQRows.lean").read_text("utf8").count("native_decide") == 1
    assert "native_decide" not in (ROOT / "BoolQExample.lean").read_text("utf8")
    library = json.loads((ROOT / "verification/audit.json").read_text("utf8"))
    assert library["files"] == audit.digest(), "Rebuild the kernel library audit first"
    assert "Divergence.NumEnd.corollary" in library["declarations"]
    return {"files": {f: sha256((ROOT / f).read_bytes()).hexdigest() for f in SOURCES},
            "axioms": results, "compiler_evaluation": EXTRA}


def validate():
    data = report(LOG.read_text("utf8"))
    assert data == json.loads(MANIFEST.read_text("utf8")), "Stale BoolQ verification"
    return data


def run(*args):
    print("Running lake env lean", *args, flush=True)
    return subprocess.check_output(["lake", "env", "lean", *args], cwd=ROOT, encoding="utf8")


def record(check, example):
    log = check.strip() + "\n" + example.strip() + "\n"
    result = report(log)
    LOG.write_text(log, encoding="utf8", newline="\n")
    MANIFEST.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validate", action="store_true", help="Check the saved release")
    args = parser.parse_args()
    check_boolq.check()
    if not args.validate:
        record(run("-o", ".lake/build/lib/lean/BoolQRows.olean", str(ROOT / "BoolQRows.lean")),
               run("BoolQExample.lean"))
    validate()
    print("Corollary 12 uses the standard library audit principles and one compiled Boolean.")
