import OMAStatements.S_oeis_a278023
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a278023.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-4*X + 12*X^2 + 16*X^3 - 4*X^4 + 16*X^5)*G = 2*X - 6*X^2 - 8*X^3 + 4*X^4 - 16*X^5 + (-2*X - 2*X^2 + 4*X^3)*S := by
    linear_combination (1 - 4*X + (-1 - 2*X^2)*S)*h2 + (2*X^2 + 4*X^4 + (4*X + 4*X^2 + 4*X^4)*G + (1 + 2*X^2)*S*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 2*X - 9*X^2 + 3*X^3 + 5*X^4 - 6*X^5 + 8*X^6) + G * (-2 - 9*X^2 - 16*X^3 - 12*X^4 + 12*X^5) = 1 + 3*X^2 + 14*X^3 + 12*X^4 - 12*X^5 :=
    mul_left_cancel₀ (show (X^2*(16 - 64*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 12*X^2 + 24*X^3 - 32*X^4)*e2 - (-4 + 16*X + 64*X^2 - 112*X^3)*hD + (4*X^2 + 8*X^3 - 12*X^4 - 16*X^5 + 16*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (3*X^3 - 9*X^4 - 12*X^5 + 3*X^6 - 12*X^7) + (d⁄dX ℚ) (d⁄dX ℚ G) * (-3*X^2 - 12*X^3 - 54*X^4 + 24*X^5 - 126*X^6) + d⁄dX ℚ G * (2*X + 6*X^2 - 26*X^3 + 38*X^4 - 314*X^5) + G * (-4*X + 4*X^2 + 6*X^3 - 156*X^4) = 2*X - 2*X^2 - 6*X^3 + 156*X^4 :=
    mul_left_cancel₀ (show (1 + 2*X - 3*X^2 - 4*X^3 + 4*X^4 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (2*X + 2*X^2 - 22*X^3)*h + (-3*X^2 - 6*X^3 + 18*X^4)*d1 + (3*X^3 + 3*X^4 - 6*X^5)*d2)
  have h := congrArg (coeff (m+5)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
