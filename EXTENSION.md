# Two Lean 4 proofs for Lebesgue's universal covering problem

## The area bound

[The two statements in UAudit](Extension4854/UAudit.lean) take the infimum over
convex sets in the Euclidean plane that contain an isometric copy of every set of
diameter at most one. They use Lebesgue measure and allow orientation reversal.
The proposed strict bound is

    0.844080985481988250776728067498377050139070577582

The first theorem uses metric extended diameter and extended nonnegative area.
The second uses pairwise distances and takes the infimum in the reals.
[UConclusion](Extension4854/UConclusion.lean) also gives the result on Euclidean
two-space. The integer certificates specify 4,854 rational half-planes.
This counts the input inequalities. The area bound does not require a proof
that each inequality defines a distinct exposed edge.
[UErrors](Extension4854/UErrors.lean) and
[UAreaCheck](Extension4854/UAreaCheck.lean) include negative tests.

## A general contact inequality

[UContact82](Extension4854/UContact82.lean) is independent of the 4,854-plane
witness. If a universal cover has projection bounds b and h in directions t
and d, it may be intersected with the half-planes

    <t + s d, x> <= ||t + s d|| + b - ||t|| + s h       for all s >= 0.

To see why one placement works for the entire family, first complete a test set
to a body of constant width one and place it in the given cover. Its support
function H satisfies H(u) + H(-u) = ||u||. Apply subadditivity at
-t = -(t + s d) + s d. The same argument also preserves convexity of the cover.

## Reproduce

Use the pinned Lean and mathlib versions of the base repository. Run the steps
in [the manual workflow](.github/workflows/verify.yml) on this branch. The
original workflow name refers to the 499-gon. Its default Lake build, axiom
audit, and one-by-one kernel replay now cover all modules in both extensions.

    python3 -I -B -S tools/verify.py --list
    python3 -I -B -S tools/verify.py --cache
    ulimit -s 131072
    lake build
    lake env python3 -I -B -S tools/verify.py --audit
    lake env python3 -I -B -S tools/verify.py --replay

The two new audit roots list 23 required declarations. For each declaration
the transitive axiom check permits only propext, Classical.choice and Quot.sound.
See the repository license, notices and individual file headers for attribution.
