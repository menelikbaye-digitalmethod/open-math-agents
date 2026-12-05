import OMAStatements.S_mo_89818
import Mathlib

namespace OMA.P89818

open OMA.S_mo_89818

theorem main : ∀ α : ℝ, 0 < α →
    (∀ A Q P M : ℝ, A < 0 → 0 < Q → A * P + P * A + Q = 0 →
      (A - α) * M + M * (A - α) + Q = 0 → 0 < M ∧ M < P) ∧
    ∀ c : ℝ, c < 1 → ∃ A Q P M : ℝ, A < 0 ∧ 0 < Q ∧ 0 < P ∧ 0 < M ∧
      A * P + P * A + Q = 0 ∧ (A - α) * M + M * (A - α) + Q = 0 ∧ c * P < M := by
  intro α hα
  constructor
  · intro A Q P M hA hQ hP hM
    have hm : 0 < M := by
      by_contra! hn
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show A - α ≤ 0 by linarith) hn]
    refine ⟨hm, ?_⟩
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr hn),
      mul_pos hα hm]
  · intro c hc
    let t := α / (1 - c)
    have ht : 0 < t := div_pos hα (by linarith)
    have htc : t * (1 - c) = α := div_mul_cancel₀ _ (by linarith)
    have hd : 0 < t + α := by linarith
    refine ⟨-t, 2*t, 1, t/(t+α), by linarith, by linarith, one_pos,
      div_pos ht hd, by ring, ?_, ?_⟩
    · field_simp [hd.ne']; ring
    · rw [lt_div_iff₀ hd]
      nlinarith [mul_pos (sub_pos.mpr hc) hα]

end OMA.P89818

theorem OMA.solution : type_of% @OMA.S_mo_89818.main := OMA.P89818.main
