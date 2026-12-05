import OMAStatements.S_oeis_a190788
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a190788.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-1 + 2*X + 4*X^2 - 8*X^3 + 4*X^4)*G = -1 + 2*X + 3*X^2 - 8*X^3 + 4*X^4 + (-X + X^2)*S := by
    linear_combination (X + (1 - X)*S)*h2 + (-1 + 2*X - X^2 + (1 - 2*X + X^2)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 3*X^2 - 6*X^3 + 24*X^4 - 4*X^5 - 44*X^6 + 48*X^7 - 16*X^8) + G * (-1 + 2*X + 2*X^2 - 4*X^3 - 4*X^4 - 8*X^5 + 32*X^6 - 16*X^7) = -1 + 2*X + 3*X^2 - 4*X^3 - 4*X^4 - 12*X^5 + 32*X^6 - 16*X^7 :=
    mul_left_cancel₀ (show (2 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2*X + 2*X^2 + 8*X^3 - 8*X^4)*e2 - (-2 + 4*X + 16*X^2 - 24*X^3)*hD + (X^2 - 2*X^3 + X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+8)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
