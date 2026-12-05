import OMAStatements.S_oeis_a189176
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a189176.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^2 - 32*X^3 + 64*X^4)*G = 2*X - 18*X^2 + 48*X^3 - 32*X^4 + (-2*X + 18*X^2 - 40*X^3)*S := by
    linear_combination (2*X - 8*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 9*X^2 + 20*X^3) + G * (1 - 6*X + 10*X^2) = 1 - 2*X - 5*X^2 :=
    mul_left_cancel₀ (show (X^2*(-16 + 192*X - 768*X^2 + 1024*X^3) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 52*X^2 - 224*X^3 + 320*X^4)*e2 - (-4 + 96*X - 600*X^2 + 1120*X^3)*hD + (4*X^2 - 72*X^3 + 484*X^4 - 1440*X^5 + 1600*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+3)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
