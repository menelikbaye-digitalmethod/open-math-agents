import OMAStatements.S_oeis_a182879
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a182879.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-1 + 6*X - 9*X^2 + 2*X^3 - 18*X^4 + 30*X^5 + 7*X^6 + 30*X^7 - 18*X^8 + 2*X^9 - 9*X^10 + 6*X^11 - X^12)*G = 0 + (-X + 2*X^2 - X^3 + 7*X^4 - X^5 + 3*X^6 - 4*X^7 + X^8)*S := by
    linear_combination ((-1 + 2*X + X^2 + 2*X^3 - X^4)*S)*h2 + ((1 - 4*X + 2*X^2 + 11*X^4 + 2*X^6 - 4*X^7 + X^8)*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 2*X^2 - X^3 + 7*X^4 - X^5 + 3*X^6 - 4*X^7 + X^8) + G * (1 + X + 8*X^2 - 3*X^3 + 7*X^5 - 7*X^6 + 2*X^7) = 0 :=
    mul_left_cancel₀ (show (-2 + 16*X - 40*X^2 + 32*X^3 - 52*X^4 + 176*X^5 - 96*X^6 + 48*X^7 - 326*X^8 + 48*X^9 - 96*X^10 + 176*X^11 - 52*X^12 + 32*X^13 - 40*X^14 + 16*X^15 - 2*X^16 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2*X + 8*X^2 - 8*X^3 + 18*X^4 - 38*X^5 + 4*X^6 - 48*X^7 + 30*X^8 - 10*X^9 + 20*X^10 - 12*X^11 + 2*X^12)*e2 - (-2 + 14*X - 22*X^2 + 68*X^3 - 162*X^4 + 22*X^5 - 286*X^6 + 204*X^7 - 74*X^8 + 166*X^9 - 110*X^10 + 20*X^11)*hD + (X^2 - 4*X^3 + 6*X^4 - 18*X^5 + 31*X^6 - 24*X^7 + 71*X^8 - 38*X^9 + 55*X^10 - 64*X^11 + 31*X^12 - 26*X^13 + 22*X^14 - 8*X^15 + X^16)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (310*X^2 - 882*X^3 + 214*X^4 - 358*X^5 + 834*X^6 - 262*X^7) + d⁄dX ℚ G * (-781*X + 1199*X^2 - 1833*X^3 - 2965*X^4 + 3875*X^5 - 1433*X^6) + G * (781 - 716*X - 1199*X^2 - 2644*X^3 + 2885*X^4 - 1294*X^5) = 0 :=
    mul_left_cancel₀ (show (-1 - 2*X^2 + X^3 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-781 + 1187*X)*h + (310*X - 262*X^2)*d1)
  have h := congrArg (coeff (m+5)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
