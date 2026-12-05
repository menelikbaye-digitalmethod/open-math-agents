import OMAStatements.S_oeis_a247173
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a247173.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-4*X^2 + 8*X^3 + 36*X^4 + 16*X^5 - 28*X^6 - 24*X^7 - 4*X^8)*G = 2*X - 6*X^2 - 12*X^3 + 4*X^4 + 10*X^5 + 2*X^6 + (-2*X - 2*X^2 + 6*X^3 + 10*X^4 + 4*X^5)*S := by
    linear_combination ((-2*X - 2*X^2)*S)*h2 + (2*X + 2*X^2 + (4*X^2 + 8*X^3 + 4*X^4)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 5*X^2 + 14*X^4 + X^5 - 9*X^6 - 2*X^7) + G * (1 - 6*X + 8*X^3 - 3*X^4 - 6*X^5 - 2*X^6) = 1 - 4*X + 10*X^2 - 4*X^3 - X^4 :=
    mul_left_cancel₀ (show (X^2*(16 - 192*X^2 - 384*X^3 - 160*X^4 + 256*X^5 + 320*X^6 + 128*X^7 + 16*X^8) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 12*X^2 + 36*X^3 - 36*X^4 - 116*X^5 - 28*X^6 + 76*X^7 + 52*X^8 + 8*X^9)*e2 - (-4 + 16*X + 92*X^2 - 104*X^3 - 484*X^4 - 176*X^5 + 404*X^6 + 328*X^7 + 56*X^8)*hD + (4*X^2 + 8*X^3 - 20*X^4 - 64*X^5 - 20*X^6 + 104*X^7 + 148*X^8 + 80*X^9 + 16*X^10)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (-3*X^2 + 9*X^3 + 18*X^4 - 6*X^5 - 15*X^6 - 3*X^7) + d⁄dX ℚ G * (-2*X + 24*X^2 + 48*X^3 - 40*X^4 - 82*X^5 - 20*X^6) + G * (4 + 2*X + 4*X^2 - 32*X^3 - 40*X^4 - 14*X^5) = 4 + 4*X - 12*X^2 - 4*X^3 :=
    mul_left_cancel₀ (show (-1 + 2*X : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-4)*h + (3*X)*d1)
  have h := congrArg (coeff (m+5)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
