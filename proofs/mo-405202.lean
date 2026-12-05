import OMAStatements.S_mo_405202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405202.main := by
  intro F G hF hG x hx
  obtain ⟨hF1, hF2⟩ := hF x hx
  obtain ⟨hG1, hG2⟩ := hG x hx
  rw [hx]
  simp only [one_pow]
  set c : ℝ := inner ℝ (F x) (G x) with hc
  constructor
  · have hsq : ‖-(1 : ℝ) • F x + (2 * c) • G x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hF1, hG1, RCLike.conj_to_real]
      have e : inner ℝ (G x) (F x) = c := by rw [hc, real_inner_comm]
      rw [e]
      ring
    have h0 : 0 ≤ ‖-(1 : ℝ) • F x + (2 * c) • G x‖ := norm_nonneg _
    nlinarith [hsq, h0]
  · simp only [inner_add_left, inner_smul_left, hF2, hG2, RCLike.conj_to_real]
    ring
