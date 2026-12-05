import OMAStatements.S_oeis_a166078
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a166078.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4 - 24*X + 52*X^2 - 48*X^3 + 16*X^4)*G = 6 - 24*X + 30*X^2 - 12*X^3 + (-2 + 6*X - 4*X^2)*S := by
    linear_combination (2 - 6*X + 4*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-1 - 4*X + 19*X^2 - 14*X^3) + G * (6 + 4*X - 14*X^2) = 6 :=
    mul_left_cancel₀ (show (16 - 112*X + 304*X^2 - 400*X^3 + 256*X^4 - 64*X^5 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-4 - 12*X + 92*X^2 - 132*X^3 + 56*X^4)*e2 - (120*X - 288*X^2 + 168*X^3)*hD + (4 - 24*X + 52*X^2 - 48*X^3 + 16*X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X + 4*X^2 - 19*X^3 + 14*X^4) + G * (-6*X - 4*X^2 + 14*X^3) = -6*X :=
    by linear_combination (-X)*h
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
