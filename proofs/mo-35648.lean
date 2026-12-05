import OMAStatements.S_mo_35648
import Mathlib

namespace OMA.S_mo_35648
open Filter Finset

lemma rr_bd (m i : ℕ) (h : i < m) : 0 ≤ reverseRatio m i ∧ reverseRatio m i ≤ 1 := by
  unfold reverseRatio
  have h1 : (i:ℝ) + 1 ≤ m := by exact_mod_cast h
  have hB : (0:ℝ) < 2 * m - 1 - i := by have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have a1 : ((m:ℝ) - i) / (2 * m - 1 - i) ≤ 1 := by
    rw [div_le_one hB]; linarith
  have a0 : 0 ≤ ((m:ℝ) - i) / (2 * m - 1 - i) := div_nonneg (by linarith) hB.le
  have b1 : ((m:ℝ) - i) / (2 * m - 1 - i) * ((i:ℝ) + 1 / 2) ≤ (i:ℝ) + 1 := by
    nlinarith
  have b0 : 0 ≤ ((m:ℝ) - i) / (2 * m - 1 - i) * ((i:ℝ) + 1 / 2) := by positivity
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; exact b1

lemma gs_bd (m : ℕ) (hm : 1 ≤ m) : gaussSeries m 4 ≤ 2/3 * 16 ^ m := by
  unfold gaussSeries
  rw [if_neg (by omega)]
  have hterm : ∀ j ∈ range (m+1), (4:ℝ) ^ m / 2 * (∏ i ∈ range j, reverseRatio m i) * 4 ^ (m - j)
      ≤ (16:ℝ) ^ m / 2 * (1/4) ^ j := by
    intro j hj
    have hj' : j ≤ m := by simp at hj; omega
    have hp : (∏ i ∈ range j, reverseRatio m i) ≤ 1 :=
      Finset.prod_le_one (fun i _ => (rr_bd m i (by simp at *; omega)).1)
        (fun i hi => (rr_bd m i (by simp at *; omega)).2)
    have hp0 : 0 ≤ (∏ i ∈ range j, reverseRatio m i) :=
      Finset.prod_nonneg (fun i hi => (rr_bd m i (by simp at *; omega)).1)
    have e : (16:ℝ) ^ m / 2 * (1/4) ^ j = (4:ℝ) ^ m / 2 * 1 * 4 ^ (m - j) := by
      have : (4:ℝ)^m = 4^(m-j) * 4^j := by rw [← pow_add]; congr 1; omega
      have h16 : (16:ℝ)^m = 4^m * 4^m := by rw [← mul_pow]; norm_num
      rw [h16, one_div, inv_pow]
      conv_lhs => rw [this]
      field_simp
      exact this.symm
    rw [e]
    have : (0:ℝ) ≤ 4 ^ m / 2 := by positivity
    have : (0:ℝ) ≤ 4 ^ (m-j) := by positivity
    gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have g := geom_sum_eq (show (1/4:ℝ) ≠ 1 by norm_num) (m+1)
  have hs : ∑ i ∈ range (m+1), (1/4:ℝ)^i ≤ 4/3 := by
    rw [g]
    have : (0:ℝ) ≤ (1/4)^(m+1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; nlinarith
  have : (0:ℝ) ≤ 16 ^ m / 2 := by positivity
  nlinarith

theorem sol : ¬ (type_of% @main) := by
  intro h
  have h4 := h 4 (Or.inr (by norm_num))
  have := (h4.isLittleO).def (show (0:ℝ) < 1/4 by norm_num)
  rw [Filter.eventually_atTop] at this
  obtain ⟨N, hN⟩ := this
  have := hN (N+1) (by omega)
  have hb := gs_bd (N+1) (by omega)
  simp only [Pi.sub_apply, Real.norm_eq_abs] at this
  have e : |4 * (4:ℝ)| = 16 := by norm_num
  rw [e] at this
  have hp : (0:ℝ) < 16 ^ (N+1) := by positivity
  rw [abs_of_pos hp] at this
  have := (abs_le.mp (by simpa using this)).1
  linarith

end OMA.S_mo_35648

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_35648.main) := OMA.S_mo_35648.sol
