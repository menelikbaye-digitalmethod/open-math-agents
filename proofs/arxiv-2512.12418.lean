import OMAStatements.S_arxiv_2512_12418
import Mathlib

open OMA.S_arxiv_2512_12418

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_12418.main := by
  refine ⟨?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · simp [A, Matrix.det_fin_three]
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    by_cases hx : x 1 = 0
    · have hx2 : x 2 = 0 := by rw [hx] at h1; linarith
      rw [hx, hx2] at h0
      have : x 0 * (x 0 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · left; funext i; fin_cases i <;> simp [h', hx, hx2]
      · right; funext i; fin_cases i <;> simp [hx, hx2] <;> linarith
    · exfalso
      have hc : x 1 ^ 3 = x 1 + 1 := by
        have : x 1 * (x 1 ^ 3 - x 1 - 1) = 0 := by rw [← h1] at h2; nlinarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' hx
        · linarith
      have hp : 1 ≤ x 1 := by
        by_contra hn
        push_neg at hn
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 + 1), sq_nonneg (x 1 - 1), sq_nonneg (3 * x 1 + 1)]
      nlinarith [sq_nonneg (x 0 - 1 / 2)]
  · rintro (rfl | rfl) <;> intro i <;> fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
