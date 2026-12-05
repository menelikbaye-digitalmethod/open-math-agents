import OMAStatements.S_oeis_a025577
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a025577.main := by
  intro T G t1 _ t2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  obtain ⟨S, hs⟩ : ∃ S, S = (1 - 3*X)*T := ⟨_, rfl⟩
  have h1 : S^2 = 1 - 2*X - 3*X^2 := by rw [hs]; linear_combination (1 - 3*X)*t1
  have h2 : (1 - 4*X + 3*X^2)*G - X*S = 0 := by rw [hs]; linear_combination (1 - 3*X)*t2
  have hD : (1 - 8*X + 22*X^2 - 24*X^3 + 9*X^4)*G = 0 + (X - 4*X^2 + 3*X^3)*S := by
    linear_combination (1 - 4*X + 3*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 3*X^2 - X^3 + 3*X^4) + G * (-1 + 5*X^2) = 0 :=
    mul_left_cancel₀ (show (2 - 22*X + 92*X^2 - 180*X^3 + 162*X^4 - 54*X^5 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (2*X - 12*X^2 + 16*X^3 + 12*X^4 - 18*X^5)*e2 - (2 - 22*X + 46*X^2 + 30*X^3 - 72*X^4)*hD + (X^2 - 8*X^3 + 22*X^4 - 24*X^5 + 9*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
