import OMAStatements.S_mo_115751

open BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_115751.main := by
  intro n d m a ha F A b x z
  have hsquare (i : Fin (n + 1)) :
      (Real.sqrt (a i) * max (F x i) 0) ^ 2 = a i * (max (F x i) 0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (ha i).le]
  constructor
  · rintro ⟨hx, hz⟩
    refine ⟨fun i => Real.sqrt (a i) * max (F x i) 0, hx, ?_, ?_⟩
    · exact fun i => mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
    · simpa only [hsquare] using hz
  · rintro ⟨u, hx, hu, hz⟩
    refine ⟨hx, le_trans (Finset.sum_le_sum fun i _ => ?_) hz⟩
    rw [← hsquare]
    by_cases hi : 0 ≤ F x i
    · rw [max_eq_left hi]
      have hn := mul_nonneg (Real.sqrt_nonneg (a i)) hi
      have h := hu i
      nlinarith [mul_nonneg (sub_nonneg.mpr h)
        (add_nonneg (hn.trans h) hn)]
    · rw [max_eq_right (le_of_not_ge hi), mul_zero, zero_pow (by decide)]
      exact sq_nonneg _
