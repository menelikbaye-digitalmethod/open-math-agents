import OMAStatements.S_oeis_a189053
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a189053.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (1 - 17*X^2 + 108*X^4 - 304*X^6 + 320*X^8)*G = X - 8*X^3 + 16*X^5 + (1 - 8*X^2 + 16*X^4)*S := by
    linear_combination (1 - 8*X^2 + 16*X^4 + (X - 4*X^3)*S)*h2 + (X - 4*X^3 + (X^2 - 8*X^4 + 16*X^6)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 13*X^2 + 56*X^4 - 80*X^6) + G * (-14*X + 116*X^3 - 240*X^5) = 1 :=
    mul_left_cancel₀ (show (2 - 32*X^2 + 192*X^4 - 512*X^6 + 512*X^8 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (2 - 24*X^2 + 96*X^4 - 128*X^6)*e2 - (-40*X + 320*X^3 - 640*X^5)*hD + (1 - 16*X^2 + 96*X^4 - 256*X^6 + 256*X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X + X^2 - 13*X^3 - 13*X^4 + 56*X^5 + 56*X^6 - 80*X^7 - 80*X^8) + G * (-14*X^2 - 14*X^3 + 116*X^4 + 116*X^5 - 240*X^6 - 240*X^7) = X + X^2 :=
    by linear_combination (X + X^2)*h
  have h := congrArg (coeff (m+7)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
