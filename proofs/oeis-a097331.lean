import OMAStatements.S_oeis_a097331
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a097331.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^2)*G = 2*X + 4*X^2 + (-2*X)*S := by
    linear_combination (1 - 1*S)*h2 + (-1 + G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 4*X^3) + G * (1) = 1 + 2*X :=
    mul_left_cancel₀ (show (X^2*(-16) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 16*X^3)*e2 - (-4 + 32*X^2)*hD + (4*X^2)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X + X^2 - 4*X^3 - 4*X^4) + G * (1 + X) = 1 + 3*X + 2*X^2 :=
    by linear_combination (1 + X)*h
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
