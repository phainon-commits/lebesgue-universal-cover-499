"""Verify the finite inequalities in PROOF.md and the area enclosure.

Run with Python 3.10+ using: python -I -S -B -W error check.py
No network, file writes, third-party packages, or floating-point arithmetic.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
import area
import geometry


NAMES = ("a", "b0", "c0", "tan_half_delta", "epsilon")
NUMBER = re.compile(r"[0-9]+(?:\.[0-9]+)?\Z")
CELLS, ORDER = 256, 8
HALF_TAN_GAMMA = Fraction("0.05371")


def unique(pairs):
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("duplicate JSON key")
    return data


def rational(value):
    if type(value) is not str or len(value) > 120 or not NUMBER.fullmatch(value):
        raise ValueError("expected a nonnegative exact decimal string")
    return Fraction(value)


def decode(payload):
    data = json.loads(payload, object_pairs_hook=unique)
    if not isinstance(data, dict) or set(data) != {"parameters", "claimed_upper_bound"}:
        raise ValueError("invalid certificate fields")
    par = data["parameters"]
    if not isinstance(par, dict) or set(par) != set(NAMES):
        raise ValueError("invalid parameter fields")
    values = {key: rational(par[key]) for key in NAMES}
    target = rational(data["claimed_upper_bound"])
    return data, values, target


def check_reported_margins(geom, integral):
    """Verify the extra rounded inequalities printed in the manuscript.

    The inequalities used to prove the general geometric implications
    are checked before this extra audit of the stated numerical margins.
    All strings here denote rational numbers, including the small ones.
    """
    floor_limits = {
        "dual val(U)": "0.000000000000000996",
        "dual val(R)": "0.000025",
        "cap D1": "-0.12040",
        "cap q_min": "0.06160",
        "cap C": "6.03",
        "cap rate": "0.9956",
        "second zero intercept": "0.000000005",
        "second zero gain": "0.8375",
        "second zero slope": "0.00051",
        "return chord projection gap": "0.00374",
        "v translation exceeds epsilon": "0.00032",
    }
    ceiling_limits = {
        "cap fraction": "0.12478",
        "cap end": "0.99891",
        "cap D1": "-0.12039",
    }
    for name, limit in floor_limits.items():
        if Fraction(geom[name][0]) <= Fraction(limit):
            raise ValueError("paper lower margin not proved: " + name)
    for name, limit in ceiling_limits.items():
        if Fraction(geom[name][1]) >= Fraction(limit):
            raise ValueError("paper upper margin not proved: " + name)
    curves = {"-dx": "0.01284", "-dy": "0.00602", "curvature determinant": "0.00000203",
              "branch N": "0.3608", "branch L": "0.05181"}
    for name, limit in curves.items():
        if Fraction(integral["curve sign lower bounds"][name]) <= Fraction(limit):
            raise ValueError("paper curve margin not proved: " + name)
    if Fraction(integral["summed curve integration remainder bound"]) >= Fraction(111, 10**32):
        raise ValueError("paper integration remainder not proved")
    return len(ceiling_limits) + len(floor_limits) + len(curves) + 1


def verify(payload, full=False):
    data, params, target = decode(payload)
    report = {}
    numbers = [geometry.Interval.of(params[key]) for key in NAMES[:4]]
    geometry.verify(*numbers, report, params["epsilon"], HALF_TAN_GAMMA)
    discrete = geometry.verify_exit_logic()
    signed_rows = geometry.verify_return_symmetries()
    enclosure, integral = area.verify(params, CELLS, ORDER, params["epsilon"])
    if Fraction(enclosure.hi, area.SCALE) >= target:
        if Fraction(enclosure.lo, area.SCALE) >= target:
            raise ValueError("area is at least the proposed upper bound")
        raise ValueError("area threshold not separated")
    margins = check_reported_margins(report, integral)
    summary = {
        "status": "PASS: finite checks and strict area inequality",
        "certificate": data,
        "area_interval": enclosure.render(),
        "angle_half_tangents": {"gamma": str(HALF_TAN_GAMMA)},
        "geometry_report_fields": len(report),
        "sign_enumeration": discrete,
        "signed_permutations_checked": len(signed_rows),
        "manuscript_margins_checked": margins,
        "curve_cells": CELLS,
        "remainder_order": ORDER,
        "selected_geometry": {k: report[k] for k in (
            "top successive normals 3-4", "dual val(U)", "dual val(R)",
            "cap fraction", "cap D1", "cap end", "cap q_min", "cap rate",
            "second zero intercept", "second zero gain", "second zero slope",
            "return norm squared gap", "return chord projection gap", "return contact gap",
            "v translation exceeds epsilon", "third centered limit", "third excludes lower pair")},
        "area_details": integral,
        "scope": "Analytic implications and universality require the accompanying proof.",
    }
    if full:
        summary["geometry"] = report
        summary["signed_permutations"] = signed_rows
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=ROOT / "certificate.json",
                        help="path to exact-decimal JSON, or - to read from stdin")
    parser.add_argument("--full", action="store_true", help="emit all endpoint reports")
    args = parser.parse_args()
    try:
        if str(args.certificate) == "-":
            data = sys.stdin.buffer.read().decode("utf-8-sig")
        else:
            data = args.certificate.read_text(encoding="utf-8-sig")
        print(json.dumps(verify(data, args.full), indent=2, ensure_ascii=True))
    except (ValueError, TypeError, OSError, ArithmeticError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
