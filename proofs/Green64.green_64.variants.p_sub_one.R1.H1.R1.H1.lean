import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H1_R1

-- Step Green64.green_64.variants.p_sub_one.R1.H1.R1.H1: hypothesis H1 of reduction Green64.green_64.variants.p_sub_one.R1.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  rcases h (N + 1) with ⟨q, hNq, hq3, hq, hq2⟩ | ⟨q, r, hN, hq3, hqr, hq, hr, hp⟩
  · refine ⟨q, ⟨hq.odd_of_ne_two (by omega), hq2, ?_⟩, by omega⟩
    simp [ArithmeticFunction.cardFactors_apply_prime hq]
  · refine ⟨q * r, ⟨(hq.odd_of_ne_two (by omega)).mul (hr.odd_of_ne_two (by omega)), hp, ?_⟩,
      by omega⟩
    simp [ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hq, ArithmeticFunction.cardFactors_apply_prime hr]
