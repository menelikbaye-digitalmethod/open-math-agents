import OMAStatements.S_oeis_a273905
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a273905.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^2 - 8*X^3 - 4*X^4 + 12*X^6 + 8*X^7 + 4*X^8)*G = -2*X + 8*X^3 + 8*X^4 - 4*X^5 - 16*X^6 - 16*X^7 - 8*X^8 - 2*X^9 + (2*X - 4*X^3 - 4*X^4 - 2*X^5)*S := by
    linear_combination (2*X - 2*X^2 - 2*X^3 - 2*X^4)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 4*X^3 - 2*X^5 - X^9) + G * (-1 + 2*X + 2*X^2 + 4*X^4 - 6*X^5 + 2*X^6 + X^8) = -3*X^2 - 6*X^3 - X^4 + 4*X^5 + X^6 - 2*X^7 - X^8 :=
    mul_left_cancel₀ (show (X^2*(-16 + 32*X + 48*X^2 - 32*X^3 - 128*X^4 - 96*X^5 + 64*X^6 + 160*X^7 + 144*X^8 + 64*X^9 + 16*X^10) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (4*X - 24*X^3 - 8*X^4 + 36*X^5 + 32*X^6 - 16*X^8 - 4*X^9 - 8*X^11 - 8*X^12 - 4*X^13)*e2 - (4 - 56*X^2 - 32*X^3 + 132*X^4 + 160*X^5 + 16*X^6 - 96*X^7 - 36*X^8 - 56*X^10 - 64*X^11 - 36*X^12)*hD + (4*X^2 - 16*X^4 - 16*X^5 + 8*X^6 + 32*X^7 + 32*X^8 + 16*X^9 + 4*X^10)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+9)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
