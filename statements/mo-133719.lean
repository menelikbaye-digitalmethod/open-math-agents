import Mathlib

open scoped Manifold ContDiff

namespace OMA.S_mo_133719

/-- A section of the trivial real line bundle on the unit circle can be smooth on
an open submanifold and extend continuously to its closure without extending smoothly
to the whole circle. -/
theorem main :
    ∃ (U : Set Circle) (f : Circle → ℝ),
      IsOpen U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ f U ∧
      Continuous f ∧
      ¬ ∃ g : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g ∧ Set.EqOn g f (closure U) := by
  sorry

end OMA.S_mo_133719
