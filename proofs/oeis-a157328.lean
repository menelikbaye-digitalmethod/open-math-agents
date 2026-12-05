import OMAStatements.S_oeis_a157328
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a157328.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (32*X^2 + 64*X^3)*G = 48*X^2 + (-16*X^2)*S := by
    linear_combination (48*X^2 - 16*X^2*S)*h3 + (12*X^2*G - 4*X^2*S*G)*h2 + (4*X^2*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 14*X - 32*X^2) + G * (10 - 16*X) = 12 :=
    mul_left_cancel₀ (show (X^4*(-1024) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-32*X^2 + 512*X^3)*e2 - (-64*X + 1280*X^2)*hD + (256*X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X - 14*X^2 - 32*X^3) + G * (10*X - 16*X^2) = 12*X :=
    by linear_combination (X)*h
  have h := congrArg (coeff (m+2)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
