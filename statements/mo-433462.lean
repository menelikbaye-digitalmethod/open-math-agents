import Mathlib

/-!
# Can subsolutions touch tangentially?

Source: https://mathoverflow.net/questions/433462
Credit: @yhay81

The question reports the claim, heard in a lecture, that subsolutions cannot
touch, not even tangentially. In one dimension, for the simplest operator
`y ↦ y''`, a subsolution on `[-1, 1]` is a `C²` function with `y'' ≥ 0`. The
claim stated here is: if `u` and `v` are such subsolutions with `u ≤ v` on
`[-1, 1]`, then either `u < v` at every interior point, or `u = v` on all of
`[-1, 1]`.
-/

namespace OMA.S_mo_433462

theorem main :
    ∀ u v : ℝ → ℝ, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ iteratedDeriv 2 u x) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ iteratedDeriv 2 v x) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, u x ≤ v x) →
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, u x < v x) ∨ (∀ x ∈ Set.Icc (-1 : ℝ) 1, u x = v x) := by
  sorry

end OMA.S_mo_433462
