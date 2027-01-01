# Lebesgue convex universal covers

This branch stages a reproducibility archive for the new bounds. The base commit contains the earlier Lean proofs for 499 and 4,854 supporting lines. Those unconditional results concern different witnesses.

The first check here is a small Lean control for a new integer area calculation, with a square split across two blocks. Passing it does not certify the new polygons or the universal covering bounds. The tagged release will identify the exact proof scope, data and checked commit.

The lower-bound modules include the actual H8C root-box argument and a conditional reduction. The geometric leaf data remain separate proof obligations.

The two proposed upper bounds have [integer half-planes and an interval proof](Upper218/README.md)
and [a separate geometry and area verifier](UpperReview/README.md).
The generated Lean reports check a rational sum and orientation predicates.
The remaining hypotheses in UpperPlacement include simultaneous placement,
the real endpoint conditions, outward rounding and the area comparison.
The two upper-bound jobs keep these checks distinct.
