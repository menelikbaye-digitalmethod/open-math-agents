import FormalConjectures.OEIS.«158110»

open PowerSeries OeisA158110 Finset

theorem OMA.solution : type_of% @OeisA158110.a_2 := by
  rw [a, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2}) fun d ↦ Not.imp_symm fun h ↦ by
      simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd
        (X_dvd_iff.2 rfl : X ∣ logSeries 2 3) d) 2 (by grind)]]
  norm_num [pow_succ, coeff_mul, Nat.antidiagonal_succ, logSeries]
