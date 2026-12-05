import OMAStatements.S_oeis_a239204
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a239204.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (64*X^6)*G = 8*X^3 - 32*X^4 - 8*X^5 + (-8*X^3 + 8*X^4)*S := by
    linear_combination (8*X^3)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 7*X^2 + 7*X^3 - X^4) + G * (3 - 17*X + 11*X^2 - X^3) = 3 - X :=
    mul_left_cancel₀ (show (X^8*(-1024) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-16*X^3 + 112*X^4 - 112*X^5 + 16*X^6)*e2 - (-48*X^2 + 400*X^3 - 496*X^4 + 80*X^5)*hD + (64*X^6 - 128*X^7 + 64*X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
