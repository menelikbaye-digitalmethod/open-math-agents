import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1

open Filter Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1.H2 := by
  rintro f hf0 hanti ⟨M, hM⟩
  have hs := summable_of_sum_range_le hf0 hM
  refine squeeze_zero (g := fun n => 2 * ∑' k, f (k + n / 2))
    (fun n => mul_nonneg n.cast_nonneg (hf0 n)) (fun n => ?_) ?_
  · have := ((summable_nat_add_iff (n / 2)).2 hs).sum_le_tsum (range (n - n / 2)) fun _ _ => hf0 _
    have : ((n - n / 2 : ℕ) : ℝ) * f n ≤ ∑ k ∈ range (n - n / 2), f (k + n / 2) := by
      rw [show ((n - n / 2 : ℕ) : ℝ) * f n = ∑ _ ∈ range (n - n / 2), f n by simp]
      exact sum_le_sum fun k hk => hanti (by have := mem_range.1 hk; omega)
    have : (n : ℝ) ≤ 2 * (n - n / 2 : ℕ) := by exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
    nlinarith [hf0 n]
  · simpa using ((tendsto_sum_nat_add f).comp (Nat.tendsto_div_const_atTop two_ne_zero)).const_mul 2
