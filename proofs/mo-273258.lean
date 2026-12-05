import OMAStatements.S_mo_273258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273258.main := by
  intro k hk
  dsimp
  constructor
  · intro P hP
    constructor
    · exact div_nonneg hP (by linarith)
    · apply (div_lt_iff₀ (by linarith : 0 < k + P)).2
      linarith
  constructor
  · field_simp <;> norm_num
  constructor
  · intro P Q hP hPQ
    apply (div_lt_div_iff₀ (by linarith : 0 < k + P) (by linarith : 0 < k + Q)).2
    nlinarith
  · intro ε hε
    refine ⟨2 * k / ε, ?_⟩
    intro P hP
    have hpos : 0 < 2 * k / ε := by positivity
    have hden : 0 < k + P := by linarith
    apply (lt_div_iff₀ hden).2
    have hbound := (div_le_iff₀ hε).1 hP
    nlinarith [mul_pos hk hε]
