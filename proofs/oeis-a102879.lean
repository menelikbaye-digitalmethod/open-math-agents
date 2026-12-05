import OMAStatements.S_oeis_a102879
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a102879.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-1 + 4*X - 2*X^2 + 4*X^3 - X^4)*G = 0 + (-1 + X^2)*S := by
    linear_combination (-1*S)*h2 + (G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-1 + 4*X - X^2 + X^4 - 4*X^5 + X^6) + G * (2 - 4*X + 12*X^2 - 4*X^3 + 2*X^4) = 0 :=
    mul_left_cancel₀ (show (-2 + 8*X - 4*X^2 + 8*X^3 - 2*X^4 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2 + 8*X - 2*X^2 + 2*X^4 - 8*X^5 + 2*X^6)*e2 - (4 - 8*X^2 + 8*X^3 - 28*X^4 + 8*X^5)*hD + (1 - 2*X^2 + X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (X^2 - 4*X^3 + 2*X^4 - 4*X^5 + X^6) + d⁄dX ℚ G * (-2*X + 2*X^2 + 2*X^3 - 10*X^4 + 4*X^5) + G * (4*X - 4*X^2 + 4*X^3) = 0 :=
    mul_left_cancel₀ (show (-1 + X^2 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2*X)*h + (X^2)*d1)
  have h := congrArg (coeff (m+4)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
