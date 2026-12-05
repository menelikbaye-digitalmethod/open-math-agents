import OMAStatements.S_mo_409283
import Mathlib
open OMA.S_mo_409283
theorem OMA.solution : type_of% @OMA.S_mo_409283.main := by
  intro E _ _ R u v h
  have hv : v ≠ 0 := by
    intro hz
    have hh := h.eq_zero_of_pair (s := 0) (t := 1) (by simp [hz])
    norm_num at hh
  have hb : 0 < inner ℝ v v := by rw [real_inner_self_eq_norm_sq]; positivity
  let w := (inner ℝ v v) • u + (-(inner ℝ u v)) • v
  have hw : w ≠ 0 := by
    intro hz
    exact hb.ne' (h.eq_zero_of_pair hz).1
  have hp : 0 < inner ℝ w w := by rw [real_inner_self_eq_norm_sq]; positivity
  dsimp [w] at hp
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v] at hp
  have hd : 0 < inner ℝ u u * inner ℝ v v - (inner ℝ u v)^2 := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hb.le hn
    nlinarith
  unfold sectional
  exact ⟨div_pos_iff_of_pos_right hd, by rw [div_lt_iff₀ hd, zero_mul], by simp [neg_div], by simp⟩
