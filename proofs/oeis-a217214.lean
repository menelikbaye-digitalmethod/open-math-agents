import OMAStatements.S_oeis_a217214
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a217214.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have root_ode : 2*(1-4*X)*(d⁄dX ℚ S) + 4*S = 0 := by
    linear_combination S*h1 - (2*d⁄dX ℚ S)*hS
  have nonzero : (2*(1-4*X)^3 : ℚ⟦X⟧) ≠ 0 :=
    fun e => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff e
  have h : d⁄dX ℚ G * (X - 15*X^2 + 83*X^3 - 196*X^4 + 138*X^5 + 88*X^6) +
      G * (1 - 14*X + 71*X^2 - 154*X^3 + 146*X^4 - 44*X^5) =
      8*X^3 + 72*X^4 - 240*X^5 - 44*X^6 := by
    apply mul_left_cancel₀ nonzero
    linear_combination
      (2*(1-4*X)*(1-11*X+39*X^2-40*X^3-22*X^4))*h2 -
      (2*((1-4*X)*(-11+78*X-120*X^2-88*X^3)-2*(1-11*X+39*X^2-40*X^3-22*X^4)))*hG -
      (1-11*X+39*X^2-40*X^3-22*X^4)^2*root_ode
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (-423*X^2 - 423*X^3 + 17801*X^4 - 37364*X^5) + d⁄dX ℚ G * (872*X + 3510*X^2 + 4478*X^3 - 47462*X^4) + G * (1718 + 6074*X - 22460*X^2 + 14390*X^3) = 3592*X^3 + 33072*X^4 :=
    mul_left_cancel₀ (show (-1 + 11*X - 39*X^2 + 40*X^3 + 22*X^4 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-1718 - 5306*X + 39510*X^2)*h + (423*X + 2115*X^2 - 9341*X^3)*d1)
  have h := congrArg (coeff (m+5)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
