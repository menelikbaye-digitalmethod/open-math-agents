import OMAStatements.S_oeis_a117187
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a117187.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-4*X^6 + 16*X^8)*G = 2*X^2 + 2*X^3 - 8*X^4 - 8*X^5 + (-2*X^2 - 2*X^3 + 4*X^4 + 4*X^5)*S := by
    linear_combination (2*X^4 - 8*X^6 - 2*X^4*S)*h3 + (X^2 + X^3 - 4*X^4 - 4*X^5 + (-X^2 - X^3)*S + (X^4 - 4*X^6)*S*G - X^4*S^2*G)*h2 + (X^2 + X^3 + 4*X^6*G + X^4*S*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X + X^2 - 6*X^3 - 6*X^4 + 8*X^5 + 8*X^6) + G * (4 + 3*X - 24*X^2 - 18*X^3 + 24*X^4 + 16*X^5) = 4 + 8*X + 4*X^2 :=
    mul_left_cancel₀ (show (X^7*(16 - 64*X^2) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X^2 - 4*X^3 + 24*X^4 + 24*X^5 - 32*X^6 - 32*X^7)*e2 - (-8*X - 12*X^2 + 80*X^3 + 104*X^4 - 160*X^5 - 192*X^6)*hD + (4*X^4 + 8*X^5 - 12*X^6 - 32*X^7 + 32*X^9 + 16*X^10)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (31*X^2 + 37*X^3 - 124*X^4 - 148*X^5) + d⁄dX ℚ G * (143*X + 135*X^2 - 944*X^3 - 984*X^4) + G * (-48 - 95*X - 1240*X^2 - 1080*X^3) = -48 :=
    mul_left_cancel₀ (show (-1 - X + 2*X^2 + 2*X^3 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (12 + 50*X)*h + (-31*X - 37*X^2)*d1)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
