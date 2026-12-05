import OMAStatements.S_oeis_a114194
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a114194.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-24*X^3 + 32*X^4 - 8*X^5)*G = 8*X^2 + 4*X^3 + (-8*X^2 + 4*X^3)*S := by
    linear_combination (8*X^2 + 4*X^3 + (-8*X^2 + 4*X^3)*S)*h3 + ((4*X^2 - X^4)*G + (-4*X^2 + 4*X^3 - X^4)*S*G)*h2 + ((4*X^2 - 4*X^3 + X^4)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-6*X - 37*X^2 + 82*X^3 - 47*X^4 + 8*X^5) + G * (-6 - 8*X + 74*X^2 - 54*X^3 + 12*X^4) = -6 + 16*X + 2*X^2 :=
    mul_left_cancel₀ (show (X^4*(-64) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-16*X^2 - 120*X^3 + 64*X^4)*e2 - (-32*X - 296*X^2 + 224*X^3)*hD + (64*X^4 - 64*X^5 + 16*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
