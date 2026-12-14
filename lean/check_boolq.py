"""Cross-check the exported integers and the original experiment reports.

The independent proof of the numerical bounds is in BoolQRows.lean,
NumEnd.lean and their imports. See check_case.py to replay that proof.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
B = ROOT / "verification" / "boolq"


def load(name):
    return json.loads((B / name).read_text(encoding="utf8"),
                      parse_float=lambda s: Q.from_float(float(s)))


def rows(source, features=None):
    """Check the exact real inputs, optionally against the original NumPy file."""
    raw = (B / "rows.txt").read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == "f0d7cb783da1aa124c90cf460ca9dfcbb23869c66eb3eebbfd140f82fed10c39"
    lines = raw.decode("ascii").splitlines()
    assert len(lines) == 7544
    assert all(len(line.split(" ")) == 4 and
               " ".join(str(int(x)) for x in line.split(" ")) == line for line in lines)
    assert ("\n".join(lines) + "\n").encode("ascii") == raw
    if features is not None:
        import numpy as np
        assert hashlib.sha256(features.read_bytes()).hexdigest() == source
        with np.load(features, allow_pickle=False) as npz:
            a = npz["A4"][npz["split"] == "fit"]
        assert a.shape == (7544, 4)
        for line, row in zip(lines, a):
            for z, x in zip(map(int, line.split()), row):
                n, d = float(x).as_integer_ratio()
                assert z*d == n*(1 << 100)
        print("All 30,176 scaled integers match the binary floating-point inputs exactly.")
    print("Fitting rows SHA-256", digest)


def check(features=None):
    if not __debug__:
        raise RuntimeError("Use python without -O to run the checks")
    c, r, a = map(load, ("corridor.json", "replay.json", "start16_compact.json"))
    for name in ("corridor.json", "replay.json"):
        k = "language/feature_reconstruction/start16_certificate/" + name
        assert hashlib.sha256((B / name).read_bytes()).hexdigest() == a["sha256"][k]
    source = a["sha256"]["language/feature_reconstruction/lowdim_features.npz"]
    rows(source, features)
    assert c["data_sha256"] == r["data_sha256"] == source
    assert c["rows"] == a["rows"] == 7544
    text = (ROOT / "Divergence" / "BoolQ.lean").read_text(encoding="utf8")
    proof = text.split("theorem recorded :", 1)[1].split(":= by", 1)[0]
    coordinates = list(map(Q, re.findall(r"ℝ := (\d+/\d+)", proof)))
    assert len(coordinates) == 6
    for i, step in enumerate(("0", "20000")):
        assert coordinates[3*i:3*i+3] == r["states"][step] == a["starts"][step]["chart"]
    for key, lower in {"lower_a":".037", "upper_a":".354", "lower_w":".033",
                       "upper_w":".419", "dz_over_a":".427"}.items():
        assert c["margins"][key] > Q(lower)
    for key, lower, upper in [("M_at_07","1.16896769","1.16896770"),
                               ("half_Mprime_at_07",".84435394",".84435395")]:
        lo, hi = c[key]
        assert Q(lower) <= lo <= hi <= Q(upper)
    l, u = c["covariance_lower"], c["covariance_upper"]
    for i,j,mid in [(0,2,-511629), (0,3,-199889), (1,2,-54738), (1,3,-196772),
                    (2,2,1176094), (2,3,470551), (3,3,907434)]:
        assert Q(mid-1,10**6) <= l[i][j] <= u[i][j] <= Q(mid+1,10**6)
    assert max(u[0][0],u[1][1]) + max(abs(l[0][1]),abs(u[0][1])) < Q("1.32")
    left, right = a["arc"]
    assert min(left["lower_m"], right["lower_m"]) > Q(".55")
    assert left["left_endpoint_half_angular_derivative"][0] > Q(".080")
    assert right["left_endpoint_half_angular_derivative"][1] < Q("-.270")
    print("Both recorded triples and all required reported bounds agree.")
    print("Feature data SHA-256", source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--features", type=Path, help="Original lowdim_features.npz (needs NumPy)")
    check(parser.parse_args().features)
