import OMAStatements.S_oeis_a141222
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a141222.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-4*X^2 + 48*X^3 - 192*X^4 + 256*X^5)*G = 2*X - 24*X^2 + 96*X^3 - 128*X^4 + (-2*X + 16*X^2 - 40*X^3 + 32*X^4)*S := by
    linear_combination ((-2*X + 8*X^2)*S)*h2 + (2*X - 16*X^2 + 32*X^3 + (4*X^2 - 32*X^3 + 64*X^4)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 6*X^2 + 8*X^3) + G * (1 - 8*X + 4*X^2) = 1 + 2*X :=
    mul_left_cancel₀ (show (X^2*(16 - 288*X + 2048*X^2 - 7168*X^3 + 12288*X^4 - 8192*X^5) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 48*X^2 - 208*X^3 + 384*X^4 - 256*X^5)*e2 - (-4 + 88*X - 560*X^2 + 1376*X^3 - 1152*X^4)*hD + (4*X^2 - 64*X^3 + 416*X^4 - 1408*X^5 + 2624*X^6 - 2560*X^7 + 1024*X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+2)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
