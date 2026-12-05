import OMAStatements.S_oeis_a158495
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a158495.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4 - 16*X + 16*X^2)*G = 2 - 12*X + 16*X^2 + (2 - 4*X)*S := by
    linear_combination (2 - 4*X)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 6*X + 8*X^2) + G * (4*X) = -1 + 4*X :=
    mul_left_cancel₀ (show (16 - 64*X + 64*X^2 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (4 - 24*X + 32*X^2)*e2 - (-16 + 48*X)*hD + (4 - 16*X + 16*X^2)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X - 6*X^2 + 8*X^3) + G * (4*X^2) = -X + 4*X^2 :=
    by linear_combination (X)*h
  have h := congrArg (coeff (m+3)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
