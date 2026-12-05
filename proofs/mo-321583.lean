import OMAStatements.S_mo_321583
import Mathlib

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  constructor
  · intro hq
    have hq0 : 0 < q := by linarith
    set r := q⁻¹ with hr
    have hr1 : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0)]
      exact inv_lt_one_of_one_lt₀ hq
    have key : (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) =
        fun n : ℕ+ => -((n : ℝ) ^ a * r ^ (n : ℕ) / (1 - r ^ (n : ℕ))) := by
      funext n
      have hn : (1 : ℝ) < q ^ (n : ℕ) := one_lt_pow₀ hq (PNat.ne_zero n)
      have h1 : (1 : ℝ) - q ^ (n : ℕ) ≠ 0 := by linarith
      have h2 : (1 : ℝ) - r ^ (n : ℕ) ≠ 0 := by
        rw [hr, inv_pow]
        have : (q ^ (n : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
        linarith
      have hqn : q ^ (n : ℕ) ≠ 0 := by positivity
      have h3 : q ^ (n : ℕ) - 1 ≠ 0 := by linarith
      have h4 : -1 + q ^ (n : ℕ) ≠ 0 := by linarith
      rw [hr, inv_pow] at h2 ⊢
      field_simp
      ring
    rw [key]
    have hs : Summable (fun n : ℕ+ => (n : ℝ) ^ a * r ^ (n : ℕ) / (1 - r ^ (n : ℕ))) :=
      (summable_norm_pow_mul_geometric_div_one_sub a hr1).comp_injective PNat.coe_injective
    refine ⟨hs.neg, ?_⟩
    rw [tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr1 a]
  · intro hq0 hq1
    have hr1 : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hs
      have ht := hs.tendsto_cofinite_zero
      have hev : ∀ᶠ n in Filter.cofinite, (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) n < 1 :=
        ht.eventually (gt_mem_nhds one_pos)
      obtain ⟨n, hn⟩ := hev.exists
      simp only at hn
      have hqn : q ^ (n : ℕ) < 1 := pow_lt_one₀ hq0.le hq1 (PNat.ne_zero n)
      have hqn0 : 0 < q ^ (n : ℕ) := by positivity
      have hna : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast n.pos)
      have hd : 0 < 1 - q ^ (n : ℕ) := by linarith
      rw [div_lt_one hd] at hn
      linarith
    · intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hqn : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      have hd : (1 : ℝ) - q ^ n ≠ 0 := by linarith
      field_simp
      ring
    · exact (summable_norm_pow_mul_geometric_div_one_sub a hr1).comp_injective PNat.coe_injective
    · exact tsum_pow_div_one_sub_eq_tsum_sigma hr1 a
