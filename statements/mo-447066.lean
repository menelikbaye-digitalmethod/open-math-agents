import Mathlib

/-!
# Multiplication on the Schwartz space

Source: https://mathoverflow.net/questions/447066

Is the pointwise multiplication map `(f, g) ↦ f * g : 𝒮(ℝ, ℂ)² → 𝒮(ℝ, ℂ)` surjective,
where `𝒮(ℝ, ℂ)` is the space of complex-valued Schwartz functions on `ℝ`?
-/

namespace OMA.S_mo_447066

/-- Every complex-valued Schwartz function on `ℝ` is a pointwise product of two complex-valued
Schwartz functions on `ℝ`. -/
theorem main :
    ∀ h : SchwartzMap ℝ ℂ, ∃ f g : SchwartzMap ℝ ℂ, ∀ x : ℝ, f x * g x = h x := by
  sorry

end OMA.S_mo_447066
