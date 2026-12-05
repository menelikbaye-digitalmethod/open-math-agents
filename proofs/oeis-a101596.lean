import OMAStatements.S_oeis_a101596
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a101596.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (65536*X^8)*G = 2048*X^4 - 16384*X^5 + 16384*X^6 + (-2048*X^4 + 8192*X^5)*S := by
    linear_combination (65536*X^8)*h3 + (256*X^4 + 1024*X^5*c + 4096*X^6*c^2 + 16384*X^7*c^3 - 768*X^4*S - 2048*X^5*S*c - 4096*X^6*S*c^2 + 768*X^4*S^2 + 1024*X^5*S^2*c - 256*X^4*S^3)*h2 + (1792*X^4 - 2048*X^5 - 1024*X^4*S + 256*X^4*S^2)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 12*X^2 + 32*X^3) + G * (4 - 40*X + 80*X^2) = 4 :=
    mul_left_cancel₀ (show (X^11*(-268435456) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4096*X^4 + 49152*X^5 - 131072*X^6)*e2 - (-16384*X^3 + 229376*X^4 - 720896*X^5)*hD + (4194304*X^8 - 33554432*X^9 + 67108864*X^10)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+2)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
