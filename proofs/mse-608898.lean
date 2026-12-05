import OMAStatements.S_mse_608898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_608898.main := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro j
  constructor
  · rintro ⟨t, h0, h98, h⟩
    have h1 : (1 : ℚ) < 50 * j := by linarith
    have h2 : (50 : ℚ) * j < 4803 := by linarith
    have h3 : (1 : ℤ) < 50 * j := by exact_mod_cast h1
    have h4 : (50 : ℤ) * j < 4803 := by exact_mod_cast h2
    constructor <;> omega
  · rintro ⟨h1, h96⟩
    have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast h1
    have hj96 : (j : ℚ) ≤ 96 := by exact_mod_cast h96
    refine ⟨(50 * (j : ℚ) - 1) / 49, ?_, ?_, ?_⟩
    · apply div_pos _ (by norm_num)
      linarith
    · rw [div_lt_iff₀ (by norm_num)]
      linarith
    · field_simp
      ring
