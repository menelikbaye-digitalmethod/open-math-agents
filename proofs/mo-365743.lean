import OMAStatements.S_mo_365743
import Mathlib
open OMA.S_mo_365743

theorem OMA.solution : type_of% @OMA.S_mo_365743.main := by
  intro n z v w hz
  have h := (inner_self_ne_zero (𝕜 := ℂ)).2 hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [horizontal, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ h, sub_self]
  · intro c d e hc
    have hc' : (starRingEnd ℂ) c ≠ 0 := by simpa using hc
    have hor (x : EuclideanSpace ℂ (Fin (n+1))) (b : ℂ) : horizontal (c • z) (c • x + b • z) = c • horizontal z x := by
      unfold horizontal
      rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, smul_sub, smul_smul, smul_smul]
      have eq : ((starRingEnd ℂ) c * (c * inner ℂ z x + b * inner ℂ z z) / ((starRingEnd ℂ) c * (c * inner ℂ z z))) * c = b + c * (inner ℂ z x / inner ℂ z z) := by field_simp; ring
      rw [eq, add_smul]; abel
    unfold fs
    rw [hor, hor, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    field_simp
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have val : fs z v v = ((‖horizontal z v‖ ^ 2 / ‖z‖ ^ 2 : ℝ) : ℂ) := by simp [fs, inner_self_eq_norm_sq_to_K]
    rw [val, Complex.ofReal_re]
    constructor
    · rintro hp ⟨a, rfl⟩
      rw [horizontal, inner_smul_right, mul_div_cancel_right₀ _ h, sub_self] at hp
      simpa using hp
    · intro hv
      have hh : horizontal z v ≠ 0 := fun he => hv ⟨_, sub_eq_zero.mp he⟩
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hh)) (sq_pos_of_pos hn)
  · intro U
    have hor (x : EuclideanSpace ℂ (Fin (n+1))) : horizontal (U z) (U x) = U (horizontal z x) := by simp [horizontal]
    simp [fs, hor]
