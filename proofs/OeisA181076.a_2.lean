import FormalConjectures.OEIS.«181076»

open PowerSeries OeisA181076 Finset

theorem OMA.solution : type_of% @OeisA181076.a_2 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2}) ?_] <;>
    (try rintro (_|_|_|d) h) <;> simp [pow_succ, coeff_mul, Nat.antidiagonal_succ,
      hannaLog] at * <;> decide +kernel

