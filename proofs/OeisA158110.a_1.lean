import FormalConjectures.OEIS.«158110»

open OeisA158110 PowerSeries

theorem OMA.solution : type_of% @OeisA158110.a_1 := by
  rw [a, coeff_subst' (.of_constantCoeff_zero' rfl), finsum_eq_single _ 1] <;>
    simp +contextual [coeff_exp, logSeries, coeff_one_pow] <;> omega
