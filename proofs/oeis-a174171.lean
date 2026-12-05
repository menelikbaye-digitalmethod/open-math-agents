import OMAStatements.S_oeis_a174171
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a174171.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^4)*G = 2*X^2 - 2*X^3 - 4*X^4 + (-2*X^2)*S := by
    linear_combination (2*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 2*X^2 + 7*X^3 - 4*X^4 - 4*X^5) + G * (-2 + 3*X + 7*X^2 - 2*X^3) = -2 - 4*X^2 :=
    mul_left_cancel₀ (show (X^5*(16) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X^2 + 8*X^3 + 28*X^4 - 16*X^5 - 16*X^6)*e2 - (-8*X + 20*X^2 + 84*X^3 - 56*X^4 - 64*X^5)*hD + (4*X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
