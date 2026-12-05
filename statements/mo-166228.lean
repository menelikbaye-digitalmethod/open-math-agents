import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic

/-!
# Probability of 4 Points being in Convex Configuration

Source: https://mathoverflow.net/questions/166228
Credit: @yhay81

The question describes a preprocessing step for convex hulls: partition the points into groups
of four and, in each group, delete the points that are not corners of the convex hull of that
group. A comment claims that every point that is not a vertex of the convex hull of the whole
set is eliminated in the first iteration. The asker replies with a counterexample: with the
groups `G₁ = {(0,0), (1,0), (1,1), (0,1)}` and `G₂ = {(2,0), (3,0), (3,1), (2,1)}`, no point
is eliminated in the first step, but none of `(1,0)`, `(1,1)`, `(2,0)`, `(2,1)` is a corner of
the convex hull of `G₁ ∪ G₂`. That example is formalized here, in `ℝ × ℝ`, with "`p` is a
corner of the convex hull of `T`" read as: `p ∈ T` and `p` is not in the convex hull of the
other points of `T`.

Not stated here: the questions asked (the probability that four random points are in convex
position, Sylvester's four point problem, and the behaviour of the procedure on random point
sets).
-/

namespace OMA.S_mo_166228

/-- `p` is a corner of the convex hull of `T`: it lies in `T` and not in the convex hull of
the other points of `T`. -/
def IsCorner (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  p ∈ T ∧ p ∉ convexHull ℝ (T \ {p})

/-- The first group of four points. -/
def G₁ : Set (ℝ × ℝ) := {(0, 0), (1, 0), (1, 1), (0, 1)}

/-- The second group of four points. -/
def G₂ : Set (ℝ × ℝ) := {(2, 0), (3, 0), (3, 1), (2, 1)}

/-- No point of either group is eliminated in the first step, yet `(1,0)`, `(1,1)`, `(2,0)`
and `(2,1)` are not corners of the convex hull of `G₁ ∪ G₂`. -/
theorem main :
    (∀ p ∈ G₁, IsCorner G₁ p) ∧ (∀ p ∈ G₂, IsCorner G₂ p) ∧
      ∀ p ∈ ({(1, 0), (1, 1), (2, 0), (2, 1)} : Set (ℝ × ℝ)), ¬ IsCorner (G₁ ∪ G₂) p := by
  sorry

end OMA.S_mo_166228
