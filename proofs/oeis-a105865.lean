import OMAStatements.S_oeis_a105865
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a105865.main := by
  intro T G t1 _ t2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  obtain ⟨S, hs⟩ : ∃ S, S = (1 - 2*X^2)*T := ⟨_, rfl⟩
  have h1 : S^2 = 1 - 4*X - 4*X^2 + 8*X^3 + 4*X^4 := by rw [hs]; linear_combination (1 - 2*X^2)*t1
  have h2 : -1 + 2*X^2 + (2*X - 4*X^3)*G + S = 0 := by rw [hs]; linear_combination (1 - 2*X^2)*t2
  have hD : (4*X^2 - 16*X^4 + 16*X^6)*G = 2*X - 8*X^3 + 8*X^5 + (-2*X + 4*X^3)*S := by
    linear_combination (2*X - 4*X^3)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 4*X^2 - 4*X^3 + 8*X^4 + 4*X^5) + G * (1 - 2*X - 4*X^2 + 12*X^3 + 4*X^4) = 1 + 2*X^2 :=
    mul_left_cancel₀ (show (X^2*(-16 + 96*X^2 - 192*X^4 + 128*X^6) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 16*X^2 + 24*X^3 - 64*X^4 - 48*X^5 + 64*X^6 + 32*X^7)*e2 - (-4 + 24*X + 56*X^2 - 192*X^3 - 176*X^4 + 288*X^5 + 160*X^6)*hD + (4*X^2 - 16*X^4 + 16*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
