import Mathlib

/-! # Coordinate mirror descent
Source: https://mathoverflow.net/questions/136817

A counterexample to convergence of alternating exact block minimization under
joint convexity alone. We use the affine coordinate `u ↦ (u,1-u)` on the
simplex of probability vectors on two points, so its domain is `[0,1]`.
Every interior diagonal point is a strict minimum in each block separately,
but has a strictly worse value than the feasible origin. Thus even exact
block solves cannot escape these nonglobal fixed points.
-/
namespace OMA.S_mo_136817

theorem main :
    ∃ f : ℝ × ℝ → ℝ,
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        (∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ t → f (t,t) < f (u,t)) ∧
        (∀ v ∈ Set.Icc (0 : ℝ) 1, v ≠ t → f (t,t) < f (t,v)) ∧
        f (0,0) < f (t,t) := by sorry

end OMA.S_mo_136817
