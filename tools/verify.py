"""Check source closure and permitted axioms. Replay project modules one at a time."""
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def fail(message):
    raise SystemExit(message)


def sources():
    files = sorted((ROOT / "LebesgueCover").glob("*.lean")) + [ROOT / "Solution.lean"]
    files += sorted((ROOT / "Extension4854").glob("*.lean"))
    paths = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in files}
    graph = {}
    for name, p in paths.items():
        src = p.read_text("utf8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe|extern|implemented_by|run_tac|elab|macro|initialize)\b", src):
            fail("Review disallowed construct in " + name)
        imports = re.findall(r"(?m)^(?:(?:public|meta)\s+)*import (?:all )?([\w.]+)", src)
        if any(dep not in paths and not dep.startswith("Mathlib.") for dep in imports):
            fail("Unexpected import in " + name)
        graph[name] = [dep for dep in imports if dep in paths]
    order = []
    def visit(name, stack):
        if name in order: return
        if name in stack: fail("Cycle at " + name)
        for dep in graph[name]: visit(dep, stack + [name])
        order.append(name)
    for name in ("Solution","LebesgueCover.Audit",
                 "Extension4854.UAudit","Extension4854.UAuditContact82"):
        visit(name, [])
    if set(paths) != set(order): fail("Unreachable source files: " + str(set(paths)-set(order)))
    return [(n, paths[n], graph[n]) for n in order]

def parse_axioms(source, text):
    result = {}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in re.findall(r"(?m)^#print axioms ([\w.]+)", source):
        prefix = r"(?:\w+\.)*" if "." not in name else ""
        pat = "'" + prefix + re.escape(name) + r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        found = re.search(pat, text)
        if not found: fail("No axiom audit result for " + name)
        used = [n.strip() for n in (found.group(1) or "").split(",") if n.strip()]
        if not set(used) <= allowed: fail("Unexpected axioms " + name + " " + repr(used))
        result[found.group(0).split("\'")[1]] = sorted(used)
    return result

def run(*cmd, capture=False):
    result = subprocess.run(cmd, cwd=ROOT, text=True, encoding="utf8",
                            stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT if capture else None)
    if capture:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def download(todo):
    """Fetch the pinned dependency trees without their entire git histories."""
    pkgs = json.loads((ROOT / "lake-manifest.json").read_text("utf8"))["packages"]
    for p in pkgs:
        directory = ROOT / ".lake" / "packages" / p["name"]
        if not directory.exists():
            run("git", "init", "-q", str(directory))
            run("git", "-C", str(directory), "remote", "add", "origin", p["url"])
            run("git", "-C", str(directory), "fetch", "--depth=1", "--no-tags", "origin", p["rev"])
            run("git", "-C", str(directory), "checkout", "--detach", "FETCH_HEAD")
        if run("git", "-C", str(directory), "rev-parse", "HEAD", capture=True).strip() != p["rev"]:
            fail("Wrong version of " + p["name"])
    imports = {i for _, p, _ in todo for i in
               re.findall(r"(?m)^(?:(?:public|meta)\s+)*import (?:all )?(Mathlib\.[\w.]+)", p.read_text("utf8"))}
    if not imports:
        fail("No Mathlib imports")
    print("Direct Mathlib imports:", *sorted(imports), flush=True)
    run("lake", "exe", "cache", "get", *sorted(imports))


def audit(todo):
    expected = {"C13b.polygon499_full", "Solution.lebesgue_499", "Solution.lebesgue_499_pairwise",
                "C13b.lebesgue_499_from_definition", "C13b.polygon499_raw",
                "C13b.lebesgue_499_real", "C13b.ZG.universal_cover_499", "C13b.volume_499_lt",
                "C13b.lebesgue_499_euclidean","C13b.polygon499_ncard","C13b.polygon499_extremePoints",
                "C13b.hull499_eq", "C13b.area499_exact", "C13b.polygon499_vertices",
                "C13b.polygon499_edges", "C13b.lebesgue_499_sharp_witness",
                "C13b.ZG.reject_multiplier", "C13b.ZG.reject_offset", "C13b.ZG.reject_reversal"}
    expected.update({
        "C13b.UCheck.count4854",
        "C13b.UCheck.area4854",
        "C13b.UCheck.planes4854_ready",
        "C13b.exactPoly_volume_lt_fraction",
        "C13b.ZG.Fine.place_balanced",
        "C13b.ZG.Fine.universal_cover",
        "C13b.certified_list_universal",
        "C13b.closedCertified",
        "C13b.universal_cover_4854",
        "C13b.volume_4854_lt",
        "C13b.polygon4854_raw",
        "C13b.polygon4854_ediam",
        "C13b.polygon4854_euclidean",
        "C13b.lebesgue_4854_lt",
        "C13b.lebesgue_4854_from_definition",
        "C13b.lebesgue_4854_real",
        "C13b.lebesgue_4854_euclidean",
        "Solution4854.lebesgue_4854",
        "Solution4854.lebesgue_4854_pairwise",
        "C13b.Contact82.width_eq",
        "C13b.Contact82.support_cut",
        "C13b.Contact82.cut_universal",
        "C13b.Contact82.cut_convex_universal",
    })
    seen = {}
    for _, p, _ in todo:
        source = p.read_text("utf8")
        if "#print axioms" in source:
            text = run("lean", "-j1", "-s65536", "-DwarningAsError=true",
                       str(p.relative_to(ROOT)), capture=True)
            seen.update(parse_axioms(source, text))
    if not expected <= seen.keys():
        fail("Incomplete audit: " + str(expected - seen.keys()))
    print("PASS:", len(seen), "declarations audited for axioms")


def replay(todo):
    for i, (name, _, _) in enumerate(todo, 1):
        print(f"[{i}/{len(todo)}]", name, flush=True)
        start = time.monotonic()
        output = run("leanchecker", "-v", name, capture=True)
        if ("replaying " + name) not in output.splitlines():
            fail("No replay confirmation for " + name)
        print(f"OK in {time.monotonic() - start:.1f}s", flush=True)
    print("PASS:", len(todo), "project modules replayed in their import environments")


if __name__ == "__main__":
    todo = sources()
    command = sys.argv[1:]
    if command == ["--list"]:
        print("\n".join(name for name, _, _ in todo))
    elif command == ["--cache"]:
        download(todo)
    elif command == ["--audit"]:
        audit(todo)
    elif command == ["--replay"]:
        replay(todo)
    else:
        fail("Expected --list, --cache, --audit or --replay")
