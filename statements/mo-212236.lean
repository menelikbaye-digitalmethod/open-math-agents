import Mathlib

namespace OMA.S_mo_212236

/-- https://mathoverflow.net/questions/212236
For the Euclidean-cone special case, any nonnegative concave positively
homogeneous function on a real vector space vanishes. This applies to
cones over round spheres; it does not settle arbitrary Alexandrov cones. -/
theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (hc : ConcaveOn ℝ Set.univ f) (hn : ∀ x, 0 ≤ f x) (hh : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x),
    ∀ x, f x = 0 := by
  sorry

end OMA.S_mo_212236
