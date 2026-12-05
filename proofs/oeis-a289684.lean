import OMAStatements.S_oeis_a289684
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a289684.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-16*X^2 + 64*X^3 + 64*X^4)*G = -8*X^2 + 16*X^3 + 32*X^4 + (-8*X^2)*S := by
    linear_combination (-8*X^2 + 16*X^3 + 32*X^4 - 8*X^2*S)*h3 + ((-2 + 4*X + 8*X^2)*G + (-4*X + 8*X^2 + 16*X^3)*G*c + (-4*X - 8*X^2)*S*G - 4*X*S*G*c + 2*S^2*G)*h2 + ((2 + 4*X + 8*X^2)*G - 2*S*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 8*X + 12*X^2 + 16*X^3) + G * (-2 + 24*X^2) = -2*X + 12*X^2 :=
    mul_left_cancel₀ (show (X^4*(256) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-16*X^2 + 64*X^3)*e2 - (-32*X + 160*X^2)*hD + (64*X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X - 8*X^2 + 12*X^3 + 16*X^4) + G * (-2*X + 24*X^3) = -2*X^2 + 12*X^3 :=
    by linear_combination (X)*h
  have h := congrArg (coeff (m+4)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
