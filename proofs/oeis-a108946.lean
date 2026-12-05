import OMAStatements.S_oeis_a108946
import Mathlib

open OMA.S_oeis_a108946 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108946.main) := by
  intro h
  have e : signedSeries = X^2+X+1 - C 4 * (X * signedSeries) + C 4 * (X^3 * signedSeries) + X^4 * signedSeries := by
    rw [signedSeries, map_ofNat]
    linear_combination (X^2+X+1) * PowerSeries.mul_inv_cancel ((1-X)*(X+1)*(X^2+4*X+1) : ℚ⟦X⟧) (by simp)
  have := (h 0).2.1
  simp [c, a, deviation, deviationSeries] at this
  iterate (rw [e] at this; norm_num [coeff_X_pow_mul', coeff_X] at this)
