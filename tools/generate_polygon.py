"""Generate and independently replay the exact polygon data in Lean."""

import argparse
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "data" / "polygon.json"
TARGET = ROOT / "LebesgueCover" / "Poly499.lean"
GRID = 10**12
SCALE = 10**24
ONE = 10**48
TARGET_NUM = 84408099
TARGET_DEN = 100000000
SPAN = (0, 79, 346)
CHUNK_SIZE = 50


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def edge_plane(a, b):
    return (
        (b[1] - a[1]) * GRID * SCALE,
        (a[0] - b[0]) * GRID * SCALE,
        cross(a, b) * SCALE,
    )


def intersect(a, b):
    return (
        a[2] * b[1] - a[1] * b[2],
        a[0] * b[2] - a[2] * b[0],
        cross(a, b),
    )


def within_bound(doubled_area, num, den):
    return doubled_area * den < 2 * GRID**2 * num


def verify(vertices, planes, expected_area):
    if (len(vertices), len(set(vertices)), len(planes)) != (499, 499, 499):
        raise ValueError("Expected 499 distinct vertices and 499 planes")

    min_strict_slack = None
    strict_checks = 0
    vertex_numerators = []
    for i, plane in enumerate(planes):
        a, b, c = plane
        j = (i + 1) % len(vertices)
        if c <= 0:
            raise ValueError(f"The origin fails strict half-plane membership at edge {i}")
        for k, (x, y) in enumerate(vertices):
            slack = c * GRID - a * x - b * y
            if k in (i, j):
                if slack != 0:
                    raise ValueError(f"Endpoint {k} fails incidence at edge {i}")
            else:
                if slack <= 0:
                    raise ValueError(f"Vertex {k} fails strict membership at edge {i}")
                strict_checks += 1
                if min_strict_slack is None or slack < min_strict_slack:
                    min_strict_slack = slack

        nx, ny, det = intersect(planes[i - 1], plane)
        x, y = vertices[i]
        if det <= 0 or nx * GRID != x * det or ny * GRID != y * det:
            raise ValueError(f"Invalid adjacent intersection at vertex {i}")
        vertex_numerators.append((nx, ny, det))

    a, b, c = (vertex_numerators[i] for i in SPAN)
    if not all(cross(p, q) > 0 for p, q in [(a, b), (b, c), (c, a)]):
        raise ValueError("Invalid spanning triple")

    doubled_area = sum(cross(v, vertices[(i + 1) % len(vertices)])
                       for i, v in enumerate(vertices))
    if doubled_area != expected_area or not within_bound(doubled_area, TARGET_NUM, TARGET_DEN):
        raise ValueError("Shoelace area or its strict bound failed")
    if within_bound(doubled_area, doubled_area, 2 * GRID**2):
        raise ValueError("Strict-bound check accepted equality")

    doubled_area_upper = 0
    for i, p in enumerate(vertex_numerators):
        q = vertex_numerators[(i + 1) % len(vertex_numerators)]
        numerator = cross(p, q)
        if numerator <= 0:
            raise ValueError(f"Invalid fan triangle at edge {i}")
        denominator = p[2] * q[2]
        doubled_area_upper += (numerator * ONE + denominator - 1) // denominator
    if doubled_area_upper * TARGET_DEN >= TARGET_NUM * 2 * ONE:
        raise ValueError("Area checker bound failed")

    return {
        "vertex_count": len(vertices),
        "unique_vertex_count": len(set(vertices)),
        "endpoint_checks": 2 * len(vertices),
        "strict_membership_checks": strict_checks,
        "adjacent_intersection_checks": len(vertices),
        "spanning_indices_zero_based": SPAN,
        "minimum_strict_grid_determinant": min_strict_slack // (GRID * SCALE),
        "doubled_grid_area": doubled_area,
        "doubled_area_upper_times_one": doubled_area_upper,
        "equality_at_strict_bound_rejected": True,
    }


def edge_planes(vertices):
    return [edge_plane(v, vertices[(i + 1) % len(vertices)]) for i, v in enumerate(vertices)]


def negative_cases(vertices, planes, expected_area):
    reversed_vertices = vertices[::-1]
    a, b, c = planes[0]
    mutations = [
        ("reversed_vertices", reversed_vertices, edge_planes(reversed_vertices),
         "The origin fails strict half-plane membership at edge 0"),
        ("altered_first_offset", vertices, [(a, b, c + 1)] + planes[1:],
         "Endpoint 0 fails incidence at edge 0"),
        ("deleted_vertex", vertices[:-1], planes[:-1],
         "Expected 499 distinct vertices and 499 planes"),
    ]
    results = {}
    for label, changed_vertices, changed_planes, expected_error in mutations:
        try:
            verify(changed_vertices, changed_planes, expected_area)
        except ValueError as error:
            if str(error) != expected_error:
                raise ValueError(f"{label} failed an unexpected check") from error
            results[label] = str(error)
        else:
            raise ValueError(f"Accepted {label}")
    return results


def lean_data(namespace, definition, element_type, rows):
    names, blocks = [], []
    for offset in range(0, len(rows), CHUNK_SIZE):
        name = f"part{offset // CHUNK_SIZE}"
        names.append(f"{namespace}.{name}")
        entries = ",\n".join("  (" + ", ".join(map(str, row)) + ")"
                             for row in rows[offset:offset + CHUNK_SIZE])
        blocks.append(f"def {name} : List {element_type} := [\n{entries}\n]")
    chunks = "\n\n".join(blocks)
    name_rows = ",\n   ".join(", ".join(names[i:i + 3]) for i in range(0, len(names), 3))
    return (f"namespace {namespace}\n\n{chunks}\n\nend {namespace}\n\n"
            f"def {definition} : List {element_type} :=\n"
            f"  [{name_rows}].flatten")


def render_lean(vertices, planes, source_sha256):
    return f"""/-
Generated by work/area499/generate.py from outputs/Lebesgue-cover/polygon.json.
The source JSON has SHA-256 {source_sha256}.
-/

module

public import LebesgueCover.PolygonSound

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

/-- Denominator of the integer coordinates in the source vertex list. -/
def gridDen499 : Int := {GRID}

/-- Positive rescaling shared by both normal coordinates and the offset. -/
def planeScale499 : Int := {SCALE}

/-- A source vertex interpreted as a point in the Euclidean plane. -/
noncomputable def point499 (v : Int × Int) : Plane :=
  ⟨(v.1 : ℝ) / (gridDen499 : ℝ), (v.2 : ℝ) / (gridDen499 : ℝ)⟩

{lean_data('Vertices499Data', 'vertices499', '(Int × Int)', vertices)}

/-- The outward half-plane determined by two consecutive source vertices. -/
def edgePlane499 (a b : Int × Int) : ExactPlane :=
  ((b.2 - a.2) * gridDen499 * planeScale499,
   (a.1 - b.1) * gridDen499 * planeScale499,
   (a.1 * b.2 - a.2 * b.1) * planeScale499)

theorem mem_exactPlaneSet_edgePlane499 (a b : Int × Int) (z : Plane) :
    z ∈ exactPlaneSet (edgePlane499 a b) ↔
      0 ≤ cross2 (point499 b - point499 a) (z - point499 a) := by
  have hfactor : 0 < (gridDen499 : ℝ) ^ 2 * (planeScale499 : ℝ) / (ONE : ℝ) :=
    div_pos (by norm_num [gridDen499, planeScale499]) one_pos_R
  have hformula : planeOff (edgePlane499 a b) - dot2 (planeVec (edgePlane499 a b)) z =
      ((gridDen499 : ℝ) ^ 2 * (planeScale499 : ℝ) / (ONE : ℝ)) *
        cross2 (point499 b - point499 a) (z - point499 a) := by
    unfold planeOff planeVec edgePlane499 point499 dot2 cross2
    simp only [Complex.sub_re, Complex.sub_im]
    unfold gridDen499 planeScale499
    push_cast
    ring
  change dot2 (planeVec (edgePlane499 a b)) z ≤ planeOff (edgePlane499 a b) ↔ _
  rw [← sub_nonneg, hformula, mul_nonneg_iff_of_pos_left hfactor]

{lean_data('Planes499Data', 'planes499', 'ExactPlane', planes)}

theorem vertices499_length : vertices499.length = 499 := by decide +kernel

theorem planes499_length : planes499.length = 499 := by decide +kernel

theorem planes499_from_vertices :
    planes499 = List.zipWith edgePlane499 vertices499
      (vertices499.tail ++ [vertices499.headD (0, 0)]) := by decide +kernel

/-- The area's finite certificate uses the vertices at positions {SPAN[0]}, {SPAN[1]}, and {SPAN[2]} for spanning. -/
theorem area499_ok : checkKPolyArea {SPAN[0]} {SPAN[1]} {SPAN[2]} planes499 = true := by decide +kernel

theorem volume_499_lt :
    volume (exactPolySet planes499) < ENNReal.ofReal (84408099 / 100000000 : ℝ) :=
  exactPoly_volume_lt area499_ok

end C13b
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the Lean module")
    args = parser.parse_args()
    source = SOURCE.read_bytes()
    if hashlib.sha256(source).hexdigest() != "022a058a19bdd8add01a1e5d143788d7f1ab93de4ab5f45cf5969d4289b871d0":
        raise ValueError("The supplied polygon.json differs from the original witness")
    data = json.loads(source)
    if data["denominator"] != GRID:
        raise ValueError("Unexpected vertex denominator")
    if any(len(point) != 2 or any(type(coordinate) is not int for coordinate in point)
           for point in data["vertices"]):
        raise ValueError("Each vertex must contain two integer coordinates")

    vertices = [tuple(point) for point in data["vertices"]]
    planes = edge_planes(vertices)
    expected_area = data["doubled_grid_area"]
    result = verify(vertices, planes, expected_area)
    result["expected_rejections"] = negative_cases(vertices, planes, expected_area)
    sha256 = hashlib.sha256(source).hexdigest()
    lean = render_lean(vertices, planes, sha256)
    if args.write:
        TARGET.write_text(lean, encoding="utf-8", newline="\n")
    elif TARGET.read_text(encoding="utf-8") != lean:
        raise ValueError("Generated Lean module differs from the checked-in file")
    print(json.dumps({"source_sha256": sha256, **result}, indent=2))


if __name__ == "__main__":
    main()
