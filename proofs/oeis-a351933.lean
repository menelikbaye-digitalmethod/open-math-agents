import OMAStatements.S_oeis_a351933
import Mathlib
/-! Differentiate the exponential series to get a polynomial ODE, then compare coefficients. -/
open PowerSeries OMA.S_oeis_a351933 in
theorem OMA.solution : type_of% @OMA.S_oeis_a351933.main := by
  intro n hn
  have t := map_ofNat (C (R:=ℚ))
  have h := congrArg (coeff (n-1)) (show (4-4*X^2+X^4)*d⁄dX ℚ series=(4+2*X^2)*series by
    rw [series, argument, denominator, derivative_subst (.mul_left (.mul_right .X')), derivative_exp]
    simp [Derivation.leibniz,←t]
    simp only [t]
    grind [PowerSeries.mul_inv_cancel (2-X^2:ℚ⟦X⟧) (by simp[←t])])
  obtain ⟨_|k,rfl⟩ := Nat.exists_eq_add_of_le' hn <;>
  simp [coeff_derivative,coeff_X_pow_mul', ←t,mul_assoc,sub_mul,add_mul] at h <;>
  simp [a,Nat.factorial_succ] <;> grind
