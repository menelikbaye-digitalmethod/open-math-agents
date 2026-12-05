import OMAStatements.S_oeis_a202020
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a202020.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (16*X^4 - 64*X^5 + 80*X^6 - 32*X^7 + 4*X^8)*G = 4*X^2 - 24*X^3 + 42*X^4 - 24*X^5 + 4*X^6 + (-4*X^2 + 8*X^3 - 2*X^4)*S := by
    linear_combination (4*X^2 - 8*X^3 + 2*X^4)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (2*X - 20*X^2 + 57*X^3 - 56*X^4 + 12*X^5) + G * (4 - 36*X + 108*X^2 - 124*X^3 + 36*X^4) = 4 - 12*X + 12*X^2 :=
    mul_left_cancel₀ (show (X^5*(-64 + 256*X - 320*X^2 + 128*X^3 - 16*X^4) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-8*X^2 + 80*X^3 - 228*X^4 + 224*X^5 - 48*X^6)*e2 - (-16*X + 208*X^2 - 752*X^3 + 912*X^4 - 240*X^5)*hD + (16*X^4 - 64*X^5 + 80*X^6 - 32*X^7 + 4*X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
