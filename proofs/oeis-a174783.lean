import OMAStatements.S_oeis_a174783
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a174783.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-4 + 24*X^2 - 36*X^4 + 16*X^6)*G = 2 - 10*X^2 + 8*X^4 + (-2 - 4*X + 2*X^2 + 4*X^3)*S := by
    linear_combination ((-2 + 2*X^2)*S)*h2 + (2 - 2*X^2 + (4 - 8*X^2 + 4*X^4)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 5*X^2 + 4*X^4) + G * (-2 - 2*X + 2*X^2 + 8*X^3) = 1 :=
    mul_left_cancel₀ (show (16 + 32*X - 96*X^2 - 192*X^3 + 144*X^4 + 288*X^5 - 64*X^6 - 128*X^7 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-4 - 8*X + 20*X^2 + 40*X^3 - 16*X^4 - 32*X^5)*e2 - (-8 + 24*X + 88*X^2 - 48*X^3 - 128*X^4)*hD + (4 + 16*X + 8*X^2 - 32*X^3 - 28*X^4 + 16*X^5 + 16*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X - 5*X^3 + 4*X^5) + G * (-2*X - 2*X^2 + 2*X^3 + 8*X^4) = X :=
    by linear_combination (X)*h
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
