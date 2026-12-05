import OMAStatements.S_oeis_a276068
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a276068.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^2 - 16*X^3 + 16*X^4)*G = 2*X - 10*X^2 + 14*X^3 - 2*X^4 - 4*X^5 + (-2*X + 6*X^2 - 4*X^3)*S := by
    linear_combination (2*X - 4*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 6*X^2 - 10*X^3 + 4*X^4 - X^5 + 2*X^6) + G * (-1 + 5*X - 7*X^2 - X^3 - 2*X^5) = -3*X^2 + 5*X^3 - 3*X^4 + X^5 :=
    mul_left_cancel₀ (show (X^2*(16 - 80*X + 128*X^2 - 64*X^3) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 28*X^2 - 64*X^3 + 56*X^4 - 20*X^5 + 12*X^6 - 8*X^7)*e2 - (-4 + 48*X - 160*X^2 + 184*X^3 - 76*X^4 + 48*X^5 - 40*X^6)*hD + (4*X^2 - 24*X^3 + 52*X^4 - 48*X^5 + 16*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+7)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
