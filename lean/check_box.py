"""Recheck the Gaussian enclosure and its application to the BoolQ fitting data."""
from hashlib import sha256
import argparse
import json
import re

import audit
import check_case

ROOT = audit.ROOT
OUT = ROOT / "verification/box"
LOG = OUT / "lean.txt"
MANIFEST = OUT / "verification.json"
SOURCES = ["BoxCheck.lean", "PaperCheck.lean", "BoxExample.lean", "BoolQRows.lean",
           "verification/boolq/rows.txt", "verification/boolq/verification.json",
           "verification/audit.json"]
EXTRA = "bounds._native.native_decide.ax_1_1"


def report(log):
    if not __debug__:
        raise RuntimeError("Run without -O to validate the report")
    check_case.validate()
    assert not re.search(r"error:|warning:|sorryAx|admit", log)
    assert (ROOT / "BoxCheck.lean").read_text("utf8").count("native_decide") == 1
    assert (ROOT / "PaperCheck.lean").read_text("utf8").count("native_decide") == 1
    assert "native_decide" not in (ROOT / "BoxExample.lean").read_text("utf8")
    results = {}
    expected = {"Divergence.BoxCheck.bounds": {"propext", EXTRA},
                "Divergence.PaperCheck.bounds": {"propext", EXTRA},
                "Divergence.BoxExample.alternate": audit.ALLOWED | {"BoxCheck." + EXTRA},
                "Divergence.BoxExample.run16": audit.ALLOWED | {
                    "BoolQRows." + check_case.EXTRA, "PaperCheck." + EXTRA}}
    for key, allowed in expected.items():
        found = re.search("'" + re.escape(key) + r"' depends on axioms:\s*\[([^\]]+)\]", log)
        assert found is not None, key
        deps = [x.strip() for x in found[1].split(",")]
        assert set(deps) == allowed, (key, deps)
        results[key] = deps
    return {"files": {f: sha256((ROOT / f).read_bytes()).hexdigest() for f in SOURCES},
            "axioms": results}


def record(check, example):
    log = check.strip() + "\n" + example.strip() + "\n"
    OUT.mkdir(parents=True, exist_ok=True)
    LOG.write_text(log, encoding="utf8", newline="\n")
    data = report(log)
    MANIFEST.write_text(json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n")


def validate():
    data = report(LOG.read_text("utf8"))
    assert data == json.loads(MANIFEST.read_text("utf8")), "Stale probability verification"
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validate", action="store_true", help="Check the saved release")
    args = parser.parse_args()
    if not args.validate:
        check_case.validate()
        first = check_case.run("-o", ".lake/build/lib/lean/BoxCheck.olean", "BoxCheck.lean")
        second = check_case.run("-o", ".lake/build/lib/lean/PaperCheck.olean", "PaperCheck.lean")
        record(first.strip() + "\n" + second,
               check_case.run("BoxExample.lean"))
    validate()
    print("Proposition 13 verified with 4,096 cells and the fitting rows. The 8,192-strip check agrees.")
