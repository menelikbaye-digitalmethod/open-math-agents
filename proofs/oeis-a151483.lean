import OMAStatements.S_oeis_a151483
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a151483.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (1024*X^6)*G = -32*X^3 + 256*X^4 - 128*X^5 + (32*X^3 - 192*X^4)*S := by
    linear_combination (32*X^3)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 4*X^2 - 12*X^3) + G * (3 - 4*X - 12*X^2) = 3 :=
    mul_left_cancel₀ (show (X^8*(65536 - 393216*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (64*X^3 - 640*X^4 + 768*X^5 + 4608*X^6)*e2 - (192*X^2 - 2432*X^3 + 3840*X^4 + 23040*X^5)*hD + (1024*X^6 - 12288*X^7 + 36864*X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+2)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
