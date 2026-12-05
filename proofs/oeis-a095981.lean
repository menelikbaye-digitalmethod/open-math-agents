import OMAStatements.S_oeis_a095981
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a095981.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^4 - 8*X^5 + 4*X^6)*G = 2*X^2 - 6*X^3 + 2*X^4 + 4*X^5 - 2*X^6 + (-2*X^2 + 2*X^3)*S := by
    linear_combination (-2*X^2 + 2*X^3)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 5*X^2 + 6*X^3 + 4*X^4 - 13*X^5 + 9*X^6 - X^7 - X^8) + G * (2 - 9*X + 12*X^2 - X^3 - 9*X^4 + 6*X^5 - 2*X^6) = 4*X^2 - 9*X^3 + 6*X^4 - X^5 + X^6 :=
    mul_left_cancel₀ (show (X^5*(-16 + 32*X - 16*X^2) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X^2 + 20*X^3 - 24*X^4 - 16*X^5 + 52*X^6 - 36*X^7 + 4*X^8 + 4*X^9)*e2 - (-8*X + 52*X^2 - 80*X^3 - 52*X^4 + 220*X^5 - 176*X^6 + 24*X^7 + 24*X^8)*hD + (4*X^4 - 8*X^5 + 4*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+7)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
