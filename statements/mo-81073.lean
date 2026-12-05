import Mathlib

namespace OMA.S_mo_81073

/-- Rounding the coefficients in any finite real lattice generating family
    gives a covering-radius bound of half the sum of the generator norms.
    The number-field embedding and a choice of basis are not formalized here.
    Source: https://mathoverflow.net/questions/81073
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (b : Fin n → V) (t : Fin n → ℝ),
    ∃ z : Fin n → ℤ,
      ‖∑ i, (t i - (z i : ℝ)) • b i‖ ≤ (∑ i, ‖b i‖) / 2 := by
  sorry

end OMA.S_mo_81073
