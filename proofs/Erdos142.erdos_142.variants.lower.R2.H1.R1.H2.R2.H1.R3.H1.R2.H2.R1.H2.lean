import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1
import Mathlib
namespace E142SparseShift
open Erdos142 Finset
lemma roth_le_r_three (L : ℕ) : rothNumberNat L ≤ r 3 L := by
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec L
  have hS : t.image (· + 1) ⊆ Finset.Icc 1 L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hy)
    simp only [Finset.mem_Icc]; omega
  have hSc : (t.image (· + 1)).card = t.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have hfS : ((t.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
    rintro ⟨a, d, hd, hmem⟩
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    simp only [Finset.mem_image] at h0 h1 h2
    obtain ⟨x0, hx0, e0⟩ := h0
    obtain ⟨x1, hx1, e1⟩ := h1
    obtain ⟨x2, hx2, e2⟩ := h2
    have := threeAPFree_iff_eq_right.mp hfree (Finset.mem_coe.mpr hx0)
      (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) (by omega)
    omega
  have := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS hfS
  rw [← hcard, ← hSc]; exact this
lemma behrend_r3 (n : ℕ) : (n : ℝ) * Real.exp (-4 * √(Real.log n)) ≤ (r 3 n : ℝ) :=
  Behrend.roth_lower_bound.trans (by exact_mod_cast roth_le_r_three n)
lemma cube_bound (n a : ℕ) (hn : 0 < n) (ha : 4 * a ^ 3 < n ^ 2) : (1 + a) ^ 3 ≤ 8 * n ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  · have h1 : (1 + a) ^ 3 ≤ (2 * a) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (2 * a) ^ 3 = 8 * a ^ 3 := by ring
    omega
lemma key (m n a : ℕ) (hn : 0 < n) (hcross : 2 ^ m * r 3 n = n) (ha : 4 * a ^ 3 < n ^ 2) :
    (1 + (a : ℝ)) ≤ 2 * Real.exp 48 * n * ((1 : ℝ) / 2 ^ m) ^ ((1 : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcr : (2 : ℝ) ^ m * (r 3 n : ℝ) = n := by exact_mod_cast hcross
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hρ : (1 : ℝ) / 2 ^ m = (r 3 n : ℝ) / n := by
    rw [div_eq_div_iff h2m.ne' hn'.ne']
    linarith
  have hpow : ((1 : ℝ) / 2 ^ m) ^ ((1 : ℝ) + 1) = ((r 3 n : ℝ) / n) ^ 2 := by
    rw [hρ, show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  set s : ℝ := √(Real.log n) with hs
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hss : s ^ 2 = Real.log n := Real.sq_sqrt hlog
  have hnexp : (n : ℝ) = Real.exp (s ^ 2) := by rw [hss, Real.exp_log hn']
  have hB : (n : ℝ) * Real.exp (-4 * s) ≤ (r 3 n : ℝ) := behrend_r3 n
  have he0 : 0 < Real.exp (-4 * s) := Real.exp_pos _
  have hρe : Real.exp (-4 * s) ≤ (r 3 n : ℝ) / n := by
    rw [le_div_iff₀ hn']
    linarith
  have hX : 2 * Real.exp 48 * n * Real.exp (-4 * s) ^ 2 ≤
      2 * Real.exp 48 * n * ((r 3 n : ℝ) / n) ^ 2 := by
    have := pow_le_pow_left₀ he0.le hρe 2
    have hc : 0 ≤ 2 * Real.exp 48 * (n : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left this hc
  refine le_trans ?_ hX
  by_contra hnot
  have hlt := lt_of_not_ge hnot
  have hX0 : 0 ≤ 2 * Real.exp 48 * n * Real.exp (-4 * s) ^ 2 := by positivity
  have hcube := pow_lt_pow_left₀ hlt hX0 (by norm_num : (3 : ℕ) ≠ 0)
  have hnat : ((1 : ℝ) + a) ^ 3 ≤ 8 * (n : ℝ) ^ 2 := by exact_mod_cast cube_bound n a hn ha
  have hexp : (n : ℝ) * Real.exp 48 ^ 3 * Real.exp (-4 * s) ^ 6 =
      Real.exp (s ^ 2 + 3 * 48 + 6 * (-4 * s)) := by
    rw [Real.exp_add, Real.exp_add, ← hnexp]
    have h3 : Real.exp (3 * 48) = Real.exp 48 ^ 3 := by
      have := Real.exp_nat_mul 48 3
      push_cast at this
      exact this
    have h6 : Real.exp (6 * (-4 * s)) = Real.exp (-4 * s) ^ 6 := by
      have := Real.exp_nat_mul (-4 * s) 6
      push_cast at this
      exact this
    rw [h3, h6]
  have hone : 1 ≤ (n : ℝ) * Real.exp 48 ^ 3 * Real.exp (-4 * s) ^ 6 := by
    rw [hexp]
    apply Real.one_le_exp
    nlinarith [sq_nonneg (s - 12)]
  have hXc : (2 * Real.exp 48 * n * Real.exp (-4 * s) ^ 2) ^ 3 =
      8 * (n : ℝ) ^ 2 * ((n : ℝ) * Real.exp 48 ^ 3 * Real.exp (-4 * s) ^ 6) := by ring
  have hn2 : 0 ≤ 8 * (n : ℝ) ^ 2 := by positivity
  have : 8 * (n : ℝ) ^ 2 ≤ (2 * Real.exp 48 * n * Real.exp (-4 * s) ^ 2) ^ 3 := by
    rw [hXc]
    exact le_mul_of_one_le_right hn2 hone
  linarith
end E142SparseShift
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1.H2 := by
  refine ⟨1, 2 * Real.exp 48, one_pos, ?_, ?_⟩
  · have := Real.one_le_exp (show (0 : ℝ) ≤ 48 by norm_num)
    linarith
  · intro m n hn hcross _ A _ _ hsparse _
    refine ⟨1, one_pos, by omega, ?_⟩
    intro s _ _
    have hcard : ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + 1 ∈ A ∧
        x + 1 + s ∈ A ∧ x + 1 + 2 * s ∈ A).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hkey := E142SparseShift.key m n A.card (by omega) hcross hsparse
    linarith
