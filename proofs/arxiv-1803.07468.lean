import OMAStatements.S_arxiv_1803_07468
import Mathlib

open OMA.S_arxiv_1803_07468

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_07468.main := by
  constructor
  · rintro D N K L S hD hDN ⟨hL, hS, hK, h1, h2⟩
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    subst h2
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hK
      linear_combination (-S ^ 2 - (S + L) * (S * (K - 1) + L) + 1) * h1 - S * (S * (K - 1) + L) * hL2
    · by_contra hc
      have hS1 : S = 1 := by omega
      subst hS1
      rcases hL with rfl | rfl
      · have : K * D = K * 1 := by linarith
        have := mul_left_cancel₀ hK this
        omega
      · nlinarith
    · linear_combination (S + L) * h1
  · intro D N K L S hD hDN hL hS0 e1 e2
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    have hS : 0 < S := by
      rcases hS0.lt_or_eq with h | h
      · exact h
      · subst h
        have : D * (N - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> omega
    have hK : K ≠ 0 := by
      rintro rfl
      have : N * S = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> omega
    have hSL : S + L ≠ 0 := by
      intro h
      rw [h, mul_zero, mul_zero] at e2
      rcases mul_eq_zero.1 e2.symm with h | h <;> omega
    have hD0 : D ≠ 0 := by omega
    have key : D * (K * D * (S + L)) = D * (S * (S * K * (S + L) - S ^ 2 + 1)) := by
      linear_combination (D - S ^ 2) * e2 - S * e1
    have key2 := mul_left_cancel₀ hD0 key
    have hKD : K * D = S * (S * (K - 1) + L) := by
      apply mul_left_cancel₀ hSL
      linear_combination key2 - S * hL2
    refine ⟨hL, hS, hK, hKD, ?_⟩
    apply mul_left_cancel₀ (ne_of_gt hS)
    linear_combination -e2 + (S + L) * hKD
