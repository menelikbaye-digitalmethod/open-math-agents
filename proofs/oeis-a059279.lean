import OMAStatements.S_oeis_a059279
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a059279.main := by
  intro T G t1 _ t2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  obtain ⟨S, hs⟩ : ∃ S, S = (1 - 2*X)*T := ⟨_, rfl⟩
  have h1 : S^2 = 1 - 8*X + 16*X^2 - 8*X^3 := by rw [hs]; linear_combination (1 - 2*X)*t1
  have h2 : -1 + 2*X + (2*X - 4*X^2)*G + S = 0 := by rw [hs]; linear_combination (1 - 2*X)*t2
  have hD : (4*X^2 - 16*X^3 + 16*X^4)*G = 2*X - 8*X^2 + 8*X^3 + (-2*X + 4*X^2)*S := by
    linear_combination (2*X - 4*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 8*X^2 - 16*X^3 + 8*X^4) + G * (-1 + 6*X - 12*X^2 + 4*X^3) = -1 + 2*X - 2*X^2 :=
    mul_left_cancel₀ (show (X^2*(16 - 96*X + 192*X^2 - 128*X^3) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 40*X^2 - 128*X^3 + 160*X^4 - 64*X^5)*e2 - (-4 + 64*X - 288*X^2 + 464*X^3 - 224*X^4)*hD + (4*X^2 - 16*X^3 + 16*X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
