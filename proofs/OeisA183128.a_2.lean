import FormalConjectures.OEIS.«183128»

open PowerSeries OeisA183128 Finset

theorem OMA.solution : type_of% @OeisA183128.a_2 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2}) ?_] <;>
    (try rintro (_|_|_|d) h) <;> simp [pow_succ, coeff_mul, Nat.antidiagonal_succ,
      hannaLog] at * <;> decide +kernel

