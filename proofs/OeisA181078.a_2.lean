import FormalConjectures.OEIS.«181078»

open PowerSeries OeisA181078 Finset

theorem OMA.solution : type_of% @OeisA181078.a_2 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2}) ?_] <;>
    (try rintro (_|_|_|d) h) <;> norm_num [pow_succ, coeff_mul, Nat.antidiagonal_succ,
      hannaLog, sum_Icc_succ_top] at *
