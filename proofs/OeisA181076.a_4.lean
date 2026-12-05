import FormalConjectures.OEIS.«181076»

open PowerSeries OeisA181076

theorem OMA.solution : type_of% @OeisA181076.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2,3,4}) fun d ↦ Not.imp_symm fun h ↦ by
      simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 rfl : X ∣ hannaLog _) d) 4 (by simp at h; omega)]]
  norm_num [pow_succ, coeff_mul, hannaLog]
  decide +kernel
