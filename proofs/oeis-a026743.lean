import OMAStatements.S_oeis_a026743
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a026743.main := by
  intro T G t1 _ t2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  obtain ⟨S, hs⟩ : ∃ S, S = (1 - 2*X)*T := ⟨_, rfl⟩
  have h1 : S^2 = 1 - 4*X^2 := by rw [hs]; linear_combination (1 - 2*X)*t1
  have h2 : -1 + 3*X^2 + 4*X^4 + (2 - 4*X - 8*X^2 + 16*X^3 - 2*X^4 + 4*X^5)*G + (-1 + 3*X^2)*S = 0 := by rw [hs]; linear_combination (1 - 2*X)*t2
  have hD : (4 - 16*X - 16*X^2 + 128*X^3 - 72*X^4 - 224*X^5 + 256*X^6 - 128*X^7 + 132*X^8 - 16*X^9 + 16*X^10)*G = 2 - 4*X - 14*X^2 + 28*X^3 + 14*X^4 - 28*X^5 + 38*X^6 - 76*X^7 + 8*X^8 - 16*X^9 + (2 - 4*X - 14*X^2 + 28*X^3 + 22*X^4 - 44*X^5 + 6*X^6 - 12*X^7)*S := by
    linear_combination (2 - 4*X - 8*X^2 + 16*X^3 - 2*X^4 + 4*X^5)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-1 + 11*X^2 - 39*X^4 + 41*X^6 + 12*X^8) + G * (2 + 2*X - 14*X^2 - 4*X^3 + 22*X^4 - 22*X^5 + 6*X^6 + 24*X^7) = -2*X - 4*X^2 + 12*X^3 + 24*X^4 - 6*X^5 - 12*X^6 :=
    mul_left_cancel₀ (show (-16 + 96*X - 64*X^2 - 640*X^3 + 1312*X^4 + 320*X^5 - 2816*X^6 + 2560*X^7 - 1552*X^8 + 1120*X^9 - 192*X^10 + 128*X^11 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (4 - 8*X - 44*X^2 + 88*X^3 + 156*X^4 - 312*X^5 - 164*X^6 + 328*X^7 - 48*X^8 + 96*X^9)*e2 - (-8 - 72*X + 232*X^2 + 512*X^3 - 1336*X^4 - 808*X^5 + 1944*X^6 - 336*X^7 + 768*X^8)*hD + (4 - 16*X - 40*X^2 + 224*X^3 + 60*X^4 - 1136*X^5 + 544*X^6 + 2368*X^7 - 2052*X^8 - 1264*X^9 + 1528*X^10 - 1056*X^11 + 1092*X^12 - 144*X^13 + 144*X^14)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h : d⁄dX ℚ G * (X - 11*X^3 + 39*X^5 - 41*X^7 - 12*X^9) + G * (-2*X - 2*X^2 + 14*X^3 + 4*X^4 - 22*X^5 + 22*X^6 - 6*X^7 - 24*X^8) = 2*X^2 + 4*X^3 - 12*X^4 - 24*X^5 + 6*X^6 + 12*X^7 :=
    by linear_combination (-X)*h
  have h := congrArg (coeff (m+8)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
