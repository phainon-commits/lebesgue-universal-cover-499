"""Exhaust the actual two edge polynomials from a sealed .838800 fresh replay.

Run under research_guard.py with python -B -I -S -W error -X utf8. Arguments
--package and --checked identify the unpacked package and its checked-*.json.
Only stdout is written. This supplements the two full proof paths and does
not replace either one. It shares edge.py's geometry and integer polynomial.
"""

import argparse
import collections
import contextlib
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import types

Q = 1 << 55
D = 2 * Q
LEVEL = 838800
GUARD = 839083
DOMAIN = "f2070928b27abbf47914b42616c95200bd1b72deb307df1422796c2ed982ee37"
CERT = "lower/dominio_838300.h8c"
RAW = "minimum retained"
PATCH = "minimum on patch"
UNIT = (0, 32, 0, 0)
STEPS = ("cutoff_exact.py cutoff29.py lower_all.py review_engine.py review_extra.py "
         "frontier_check_test.py frontier_twin_test.py audit.py audit.json review_multi.py "
         "direct_test.py twin.py edge.py edge_negative.py preflight27.py preflight27.py "
         "frontier_twin.py direct.py negative.py").split()
# Strict95 / edition208, in import order. Never execute a package-supplied
# module on the strength of that package's own checksum manifest alone.
CODE = {
    "guard66.py": "23bf7c4e86dc227ee3557138b4cc8d0225385211a35f2d49a006fcbe6fbc2f08",
    "lower/blocks.py": "17ebfc7f6b9e20451d0fe885e7ce8762cd3c68fdbf2d3134987668e323e6d37c",
    "lower/bodies.py": "628b92c9909791949b00fe76f6fbd2ab388ab406c18ca388130d16be0a8fd50f",
    "reviewer/frontier_check.py": "9bfa9828ca8da76e712332ca52ead85514b42bea418c008e88b3eb7afa4d3c91",
    "reviewer/frontier_twin.py": "65311ce8d8a0eff1ceae8c527b59474dc2c86a776c198cfe2a1821f43093cb81",
    "reviewer/direct.py": "d425eda30555f6c29882617b84ad6306af3c61aca96a1077c537bfd37a3351ef",
    "reviewer/edge.py": "fdd34cc2c5589dbd9357feb8c67b5d0004922f4cae1bdec9866aaa68cdd88f55",
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def strict_json(raw):
    def unique(items):
        result = dict(items)
        require(len(result) == len(items), "duplicate JSON key")
        return result

    def invalid(name):
        raise ValueError("nonfinite JSON number " + name)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def same(a, b):
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def stop():
    signal = os.getenv("RESEARCH_GUARD_STOP_FILE")
    if signal and Path(signal).exists():
        raise SystemExit(75)


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(4 << 20):
            stop()
            h.update(chunk)
    return h.hexdigest()


def packet(root, name):
    path = root / name
    require(path.resolve(strict=True) == path and root in path.parents and path.is_file(),
            "noncanonical package input " + name)
    return path


def read_manifest(root, receipt):
    manifest = packet(root, "SHA256SUMS.txt").read_bytes()
    require(sha(manifest) == receipt["manifest_sha256"], "different replay manifest")
    hashes = {}
    for line in manifest.decode("utf8").splitlines():
        digest, name = line.split("  ", 1)
        require(re.fullmatch("[0-9a-f]{64}", digest) and name not in hashes, "manifest entry")
        hashes[name] = digest
    require(hashes[CERT] == DOMAIN and all(hashes[k] == v for k, v in CODE.items()),
            "different H8C or reviewed source versions")
    return hashes


def read_bound(root, hashes, name):
    raw = packet(root, name).read_bytes()
    require(sha(raw) == hashes[name], "package file changed " + name)
    return raw


@contextlib.contextmanager
def modules(root, hashes):
    # Load only the exact inspected Python bytes and isolate the imports. No DLL,
    # temporary trace, working replay directory, or production locator is used.
    active = {}
    original = sys.path.copy()
    try:
        for relative, digest in CODE.items():
            raw = read_bound(root, hashes, relative)
            require(sha(raw) == digest, "unreviewed Python module")
            name = Path(relative).stem
            require(name not in sys.modules, "preloaded package module " + name)
            module = types.ModuleType(name)
            module.__file__ = str(root / relative)
            active[name] = sys.modules[name] = module
            exec(compile(raw, module.__file__, "exec"), module.__dict__)
            sys.path[:] = original
            if name == "guard66":
                module.require_guard()
        yield types.SimpleNamespace(**active)
    finally:
        sys.path[:] = original
        for name in active:
            del sys.modules[name]


def sample_cases(receipt, release, original):
    require(same(receipt["continuation"], {"enabled": False, "raw_blocks": 0, "stages": []}),
            "a fresh replay is required")
    steps = receipt["steps"]
    require([x["name"] for x in steps] == STEPS and steps[7]["args"] == ["traces", "--fresh"]
            and receipt["compiler"]["checked_arithmetic"] is True, "expected checked 19-step replay")
    main, edge, direct = (steps[j]["result"] for j in (11, 12, 17))
    n = release["numerator"]
    require(type(n) is int and LEVEL*D < n*10**6 and n <= GUARD*D//10**6 + 1
            and same(release, dict(lower=LEVEL, guard=GUARD, numerator=n, denominator=D,
                                   certificate_sha256=DOMAIN, rows=335273)), "release bounds")
    require(direct["full"] is True and direct["sample"] is None
            and same([receipt["verified_numerator"], receipt["direct_numerator"],
                      direct["numerator"], original["verified_numerator"]], [n]*4)
            and same(steps[17]["args"], ["--numerator", n])
            and same(steps[11]["args"], ["traces", "patch", LEVEL])
            and same([receipt["denominator"], main["twice_den"], edge["denominator"],
                      direct["denominator"]], [D]*4), "published numerator or denominator")
    main_n = main["verified_numerator"]
    require(all(type(x) is int for x in (main_n, main["min_patch"], main["raw_min"]))
            and n <= main_n == min(main["min_patch"], main["raw_min"])
            and same(main_n, receipt["primary_numerator"]) and main["domain"] == DOMAIN
            and main["target"] == LEVEL and main["retained"] > 0
            and main["inputs"]["patches"] == original["inputs"]["patches"],
            "fresh primary minima")
    samples = {v["case"]: v for v in edge["checked"]}
    require(len(edge["checked"]) == 3 and set(samples) == {RAW, PATCH, "repeated trial"},
            "expected two minima and one historical regression")
    selected = {}
    for case, arg, goal in ((PATCH, main["where"], main["min_patch"]),
                            (RAW, [*main["raw_arg"], 0], main["raw_min"])):
        row = samples[case]
        key = [row["block"], row["leaf"], row["depth"]]
        require(all(type(i) is int for i in key) and 0 <= key[0] < 55 and key[1] > 0
                and 0 <= key[2] <= 60 and same(key, arg), "wrong " + case + " location")
        require(same([row["primary_numerator"], row["requested_numerator"]], [goal, goal])
                and type(row["python_numerator"]) is int and row["python_numerator"] >= goal
                and re.fullmatch("[0-9a-f]{64}", row["sha256"]), "wrong sample threshold")
        require(row["op"] in (("raw",) if case == RAW else ("B", "W", "D")), "sample kind")
        selected[case] = row
    require(main["where"][:2] != main["raw_arg"], "same original leaf in both categories")
    return selected, main


def cut(box, axis, side):
    require(type(axis) is int and 0 <= axis < len(box), "invalid split")
    l, h, e, k = box[axis]
    require(e < 32, "split depth")
    return box[:axis] + ((l, h, e+1, 2*k+side),) + box[axis+1:]


def prefix(records, root, keys):
    """Stop at the last requested area ordinal. Branch, link, cutoff don't count."""
    stack = [(root, 0)]
    results = {}
    last = max(keys)
    ordinal = 0
    for number, (op, data) in enumerate(records, 1):
        if not number % 4096:
            stop()
        require(stack, "raw tree overrun")
        box, depth = stack.pop()
        if 0 <= op < 14:
            stack.append((cut(box, op, 1), depth+1))
            stack.append((cut(box, op, 0), depth+1))
        elif op not in (14, 15):
            require(33 <= op <= 96 and data[0] == op, "raw witness tag")
            ordinal += 1
            if ordinal in keys:
                results[ordinal] = (box, data, depth)
            if ordinal == last:
                break
    require(set(results) == set(keys), "missing raw leaf")
    return results


def patch_rows(stream, keys, expected):
    """Hash the selected block's whole stream, but decode only the relevant row."""
    digest = hashlib.sha256()
    found = {}
    previous = 0
    count = 0
    while raw := stream.readline((16 << 20)+1):
        if not count % 1024:
            stop()
        count += 1
        digest.update(raw)
        match = re.match(rb"\s*\[\s*([1-9][0-9]*)\s*,", raw)
        require(len(raw) <= 16 << 20 and raw.endswith(b"\n") and match, "malformed patch line")
        i = int(match[1])
        require(i > previous, "patch order")
        previous = i
        if i in keys:
            item = strict_json(raw)
            require(type(item) is list and len(item) == 2 and same(item[0], i)
                    and type(item[1]) is list and item[1], "missing patch tree")
            found[i] = item[1]
    require(digest.hexdigest() == expected, "changed patch file")
    return found


def locate(row, box, original, slots, tree):
    """Descend via the claimed subbox, independent of ReplayTwin and its caches."""
    require(len(box) == 14 and len(slots) == 6, "original leaf layout")
    path = []
    trial = None
    if row["case"] == RAW:
        require(tree is None and row["op"] == "raw", "retained leaf unexpectedly patched")
        data = original
    else:
        while True:
            require(type(tree) is list and tree and len(path) <= 60, "patch path")
            label = tree[0]
            if type(label) is int:
                require(len(tree) == 3 and 0 <= label < len(box), "split shape")
                # A strict descendant still stores the very same base interval.
                l, h, e, k = box[label]
                a, b, d, j = row["box"][label]
                require(all(type(v) is int for v in (a, b, d, j)) and (l, h) == (a, b)
                        and e < d <= 32 and 0 <= j < 1 << d and j >> (d-e) == k,
                        "sample lies outside this split")
                bit = (j >> (d-e-1)) & 1
                path.append([label, bit])
                box = cut(box, label, bit)
                tree = tree[1+bit]
            elif label in ("U", "T"):
                require(len(tree) == 3 and trial is None and type(tree[1]) is int,
                        "invalid or nested extra slot")
                s = tree[1]
                if label == "U":
                    require(s in (4, 5), "bad reused slot")
                    trial = slots[s]
                    j = 8 if s == 4 else 11
                    box += box[j:j+3]
                else:
                    require(4 <= s < 24, "bad seventh trial")
                    trial = s
                    box += (UNIT,)*3
                path.append([label, s])
                tree = tree[2]
            else:
                require(label == row["op"] and label in ("B", "W", "D")
                        and len(tree) == (1 if label == "D" else 2), "terminal operation")
                data = original if label == "D" else bytes.fromhex(tree[1])
                if label == "B":
                    require(trial is not None, "B without seventh trial")
                    slots += (trial,)
                else:
                    # Locate in edge.py records the full 17-D box even for a
                    # six-slot W/D under T/U. Area ignores those last three axes.
                    trial = None
                break
    require(len(path) == row["depth"] and same(trial, row["trial"])
            and same(box, row["box"]) and sha(data) == row["sha256"],
            "sample identity, box or witness digest")
    return slots, box, data, path


def witnesses(root, hashes, main, cases, code):
    cert = packet(root, CERT)
    require(file_hash(cert) == DOMAIN == hashes[CERT], "H8C identity")
    meta, blocks = code.direct.table(cert)
    sizes = code.direct.body_limits(meta)
    with contextlib.chdir(root / "lower"):
        catalog = code.bodies.bodies()
    require(len(catalog) == 24 and [len(p) for p, g, s in catalog] == sizes
            and sum(sizes) == 11200, "trial catalog")
    outputs = {}
    with cert.open("rb") as f:
        records = code.direct.rawblocks(f, blocks)
        for block, (start, length, expanded) in enumerate(records):
            group = {row["leaf"]: row for row in cases.values() if row["block"] == block}
            if not group:
                f.seek(length, 1)
                continue
            stop()
            end = f.tell()+length
            stream = code.direct.nodes(f, length, expanded)
            with contextlib.closing(stream):
                raw = prefix(stream, start, group)
            f.seek(end)
            name = f"f{block:02d}.jsonl"
            rel = "lower/patch/" + name
            require(hashes[rel] == main["inputs"]["patches"][name], "patch manifest mismatch")
            with packet(root, rel).open("rb") as patch:
                trees = patch_rows(patch, group, hashes[rel])
            base_slots = (0, 1, 2, 3) + blocks[block][0]
            for key, row in group.items():
                box, original, depth = raw[key]
                ids, area_box, data, path = locate(row, box, original, base_slots, trees.get(key))
                proof = check_area(code.edge, catalog, ids, area_box, data, row)
                proof.update(case=row["case"], block=block, leaf=key, op=row["op"],
                             slots=ids, trial=row["trial"], depth=len(path), path=path,
                             raw_depth=depth, raw_box=box, box=area_box,
                             raw_sha256=sha(original), witness_sha256=sha(data),
                             patch_file_sha256=hashes[rel])
                outputs[row["case"]] = proof
        require(f.read(9) == b"H8CFIN1\n" and set(outputs) == {PATCH, RAW},
                "H8C footer or missing samples")
    return outputs


def evaluate(poly, negatives):
    """Direct evaluation in the original, uncompressed edge.py bit positions."""
    return sum(-v if (k & negatives).bit_count() % 2 else v for k, v in poly.items())


def exhaustive(poly):
    """Enumerate every assignment once; no lower bounds, cutoff or dominance."""
    require(all(type(m) is int and 0 <= m < 1 << 28 and m.bit_count() <= 2
                and type(v) is int for m, v in poly.items()), "non-quadratic data")
    mask = 0
    for key, value in poly.items():
        if value:
            mask |= key
    bits = [1 << j for j in range(mask.bit_length()) if mask >> j & 1]
    d = len(bits)
    require(d <= 22, "too many active variables")
    # h_i = linear_i + sum_j pair_ij * sign_j, with no diagonal.
    links = [[(j, poly[b | c]) for j, c in enumerate(bits)
              if i != j and poly.get(b | c)] for i, b in enumerate(bits)]
    fields = [poly.get(b, 0)+sum(q for _, q in links[i]) for i, b in enumerate(bits)]
    signs = [1]*d
    energy = sum(poly.values())
    low = total = energy
    high = energy
    squares = energy*energy
    visited = ties = 1
    minimizer = negative = 0
    for step in range(1, 1 << d):
        if not step % 8192:
            stop()
        # The only bit changed by reflected Gray code between step-1 and step.
        i = (step & -step).bit_length()-1
        delta = -2*signs[i]
        signs[i] = -signs[i]
        negative ^= bits[i]
        energy += delta*fields[i]
        for j, pair in links[i]:
            fields[j] += delta*pair
        if energy < low:
            low, minimizer, ties = energy, negative, 1
        elif energy == low:
            ties += 1
        if energy > high:
            high = energy
        visited += 1
        total += energy
        squares += energy*energy
    require(negative == (bits[-1] if bits else 0) and energy == evaluate(poly, negative),
            "wrong Gray endpoint")
    return dict(active_mask=mask, dimension=d, visited=visited, ties=ties,
                argmin_negative_mask=minimizer, minimum=low, maximum=high,
                sum_values=total, sum_squares=squares)


def verify_walk(poly, result):
    bits = 0
    for mask, v in poly.items():
        if v:
            bits |= mask
    count = 1 << bits.bit_count()
    require(result["active_mask"] == bits and result["dimension"] == bits.bit_count()
            and result["visited"] == count and 1 <= result["ties"] <= count,
            "incomplete cube")
    # Distinct signed monomials are orthogonal over the Boolean cube.
    require(result["sum_values"] == count*poly.get(0, 0)
            and result["sum_squares"] == count*sum(v*v for v in poly.values()),
            "wrong first or second moment")
    arg = result["argmin_negative_mask"]
    require(arg >= 0 and arg & ~bits == 0 and evaluate(poly, arg) == result["minimum"],
            "invalid minimizing assignment")


def check_area(edge, catalog, slots, box, data, row):
    area = edge.Area(catalog, slots, box)
    poly = collections.Counter()
    columns = weight = 0
    for w, parts, changes in edge.data_rows(data, row["op"] == "B"):
        columns += 1
        weight += w
        # Counter + and - would silently delete negative coefficients.
        for mask, v in area.fan(parts, changes).items():
            poly[mask] += w*v
    require(weight > 0 and same([columns, area.inserts], [row["columns"], row["inserts"]]),
            "column or insertion count")
    allowed = 48 | (((1 << (4*len(slots))) - 1) & ~255)
    require(all(not v or m & ~allowed == 0 for m, v in poly.items()), "forbidden slot variable")
    walk = exhaustive(poly)
    verify_walk(poly, walk)
    reference, calls = edge.cube(poly)
    require(reference == walk["minimum"] and same(calls, row["sign_nodes"]),
            "different pre-division minimum or search trace")
    require(edge.Q == Q and edge.F2 == (200*Q*(1 << 256))**2, "polynomial scale")
    divisor = weight*edge.F2
    n, remainder = divmod(walk["minimum"]*Q, divisor)
    require(same(n, row["python_numerator"]) and n >= row["requested_numerator"],
            "integer numerator mismatch")
    terms = sorted((k, v) for k, v in poly.items() if v)
    # Include the nonzero coefficients so the exact sign check can be reviewed
    # separately. Integers in this JSON require an arbitrary-precision reader.
    return dict(columns=columns, inserts=area.inserts, total_weight=weight,
                coefficients=terms, exhaustive=walk, reference_minimum=reference,
                reference_search_nodes=calls, divisor=divisor, remainder=remainder,
                python_numerator=n, requested_numerator=row["requested_numerator"],
                surplus=n-row["requested_numerator"])


def check(root, receipt_path):
    require(sys.dont_write_bytecode and sys.flags.isolated and sys.flags.no_site,
            "run with python -B -I -S")
    root = root.resolve(strict=True)
    receipt_path = receipt_path.resolve(strict=True)
    require(root.drive.upper() == "E:" and receipt_path.parent == root
            and re.fullmatch(r"checked-[0-9]{8}T[0-9]{12}Z\.json", receipt_path.name),
            "explicit E-drive package and its checked-*.json required")
    raw = receipt_path.read_bytes()
    receipt = strict_json(raw)
    hashes = read_manifest(root, receipt)
    release = strict_json(read_bound(root, hashes, "release.json"))
    original = strict_json(read_bound(root, hashes, "lower/original.json"))
    selected, main = sample_cases(receipt, release, original)
    with modules(root, hashes) as code:
        proofs = witnesses(root, hashes, main, selected, code)
    require(raw == receipt_path.read_bytes() and hashes == read_manifest(root, receipt),
            "replay receipt or manifest changed")
    stop()
    return dict(status="PASS", scope="two edge samples, exhaustive active signs",
                package=root.name, checked=receipt_path.name, checked_sha256=sha(raw),
                checker_sha256=file_hash(Path(__file__)), source_sha256=CODE,
                manifest_sha256=receipt["manifest_sha256"], certificate_sha256=DOMAIN,
                published_numerator=release["numerator"], primary_numerator=main["verified_numerator"],
                denominator=D, target=LEVEL, checked_cases=proofs,
                total_assignments=sum(v["exhaustive"]["visited"] for v in proofs.values()))


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="milliseconds")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--package", type=Path, required=True)
    args.add_argument("--checked", type=Path, required=True)
    opt = args.parse_args()
    start = now()
    info = check(opt.package, opt.checked)
    print(json.dumps(dict(info, start_utc=start, end_utc=now()), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
