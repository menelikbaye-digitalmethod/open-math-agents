import OMAStatements.S_mo_68354
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro c₁₁ c₁₂ c₂₂
  constructor
  · rintro ⟨a, b, ha, hb, h1, h2, h3⟩
    subst h1 h2 h3
    refine ⟨by positivity, by positivity, by positivity, by ring⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Real.sqrt c₁₁, Real.sqrt c₂₂, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sq_sqrt h1, ?_, Real.sq_sqrt h3⟩
    rw [← Real.sqrt_mul h1, ← h4, Real.sqrt_sq h2]
