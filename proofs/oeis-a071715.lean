import OMAStatements.S_oeis_a071715
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a071715.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (65536*X^16)*G = 32768*X^9 - 262144*X^10 + 655360*X^11 - 491520*X^12 - 65536*X^13 + 65536*X^14 + (-32768*X^9 + 196608*X^10 - 327680*X^11 + 98304*X^12 + 65536*X^13)*S := by
    linear_combination (65536*X^16)*h3 + (256*X^9 + 4096*X^12 + (512*X^10 + 8192*X^13)*c + (1024*X^11 + 16384*X^14)*c^2 + (2048*X^12 + 32768*X^15)*c^3 + 4096*X^13*c^4 + 8192*X^14*c^5 + 16384*X^15*c^6 + 32768*X^16*c^7 + (-1792*X^9 - 12288*X^12)*S + (-3072*X^10 - 16384*X^13)*S*c + (-5120*X^11 - 16384*X^14)*S*c^2 - 8192*X^12*S*c^3 - 12288*X^13*S*c^4 - 16384*X^14*S*c^5 - 16384*X^15*S*c^6 + (5376*X^9 + 12288*X^12)*S^2 + (7680*X^10 + 8192*X^13)*S^2*c + 10240*X^11*S^2*c^2 + 12288*X^12*S^2*c^3 + 12288*X^13*S^2*c^4 + 8192*X^14*S^2*c^5 + (-8960*X^9 - 4096*X^12)*S^3 - 10240*X^10*S^3*c - 10240*X^11*S^3*c^2 - 8192*X^12*S^3*c^3 - 4096*X^13*S^3*c^4 + 8960*X^9*S^4 + 7680*X^10*S^4*c + 5120*X^11*S^4*c^2 + 2048*X^12*S^4*c^3 - 5376*X^9*S^5 - 3072*X^10*S^5*c - 1024*X^11*S^5*c^2 + 1792*X^9*S^6 + 512*X^10*S^6*c - 256*X^9*S^7)*h2 + (32512*X^9 - 132096*X^10 + 126976*X^11 + 12288*X^12 - 16384*X^13 + (-30720*X^9 + 73728*X^10 - 32768*X^11 - 16384*X^12)*S + (25344*X^9 - 30720*X^10 + 4096*X^11 + 4096*X^12)*S^2 + (-16384*X^9 + 8192*X^10)*S^3 + (7424*X^9 - 1024*X^10)*S^4 - 2048*X^9*S^5 + 256*X^9*S^6)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 10*X^2 + 34*X^3 - 43*X^4 + 10*X^5 + 8*X^6) + G * (7 - 62*X + 182*X^2 - 192*X^3 + 36*X^4 + 20*X^5) = 7 - 22*X + 20*X^2 + 4*X^3 :=
    mul_left_cancel₀ (show (X^24*(-4294967296) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-65536*X^9 + 655360*X^10 - 2228224*X^11 + 2818048*X^12 - 655360*X^13 - 524288*X^14)*e2 - (-589824*X^8 + 6422528*X^9 - 23724032*X^10 + 32505856*X^11 - 8126464*X^12 - 7077888*X^13)*hD + (1073741824*X^18 - 12884901888*X^19 + 60129542144*X^20 - 135291469824*X^21 + 141733920768*X^22 - 38654705664*X^23 - 33285996544*X^24 + 12884901888*X^25 + 4294967296*X^26)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (891*X^2 + 891*X^3 - 20160*X^4 + 9360*X^5) + d⁄dX ℚ G * (13952*X - 35780*X^2 - 117884*X^3 + 91616*X^4) + G * (47768 - 288532*X - 82428*X^2 + 147140*X^3) = 47768 + 20068*X :=
    mul_left_cancel₀ (show (-1 + 6*X - 10*X^2 + 3*X^3 + 2*X^4 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-6824 + 13830*X + 3014*X^2)*h + (-891*X - 4455*X^2 + 2340*X^3)*d1)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
