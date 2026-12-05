import OMAStatements.S_oeis_a172063
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172063.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-32768*X^12 + 114688*X^13 + 65536*X^14)*G = 8192*X^6 - 57344*X^7 + 98304*X^8 + 8192*X^9 - 32768*X^10 + (-8192*X^6 + 40960*X^7 - 32768*X^8 - 24576*X^9)*S := by
    linear_combination (-4096*X^12 + 16384*X^13 - 12288*X^12*S)*h3 + (-128*X^6 + 512*X^7 + (-256*X^7 + 1024*X^8)*c + (-512*X^8 + 2048*X^9)*c^2 + (-1024*X^9 + 4096*X^10)*c^3 + (-2048*X^10 + 8192*X^11)*c^4 + (-4096*X^11 + 16384*X^12)*c^5 + (256*X^6 - 2560*X^7)*S + (256*X^7 - 4096*X^8)*S*c - 6144*X^9*S*c^2 + (-1024*X^9 - 8192*X^10)*S*c^3 + (-4096*X^10 - 8192*X^11)*S*c^4 - 12288*X^11*S*c^5 + (640*X^6 + 5120*X^7)*S^2 + (1536*X^7 + 6144*X^8)*S^2*c + (3072*X^8 + 6144*X^9)*S^2*c^2 + (5120*X^9 + 4096*X^10)*S^2*c^3 + 6144*X^10*S^2*c^4 + (-2560*X^6 - 5120*X^7)*S^3 + (-3584*X^7 - 4096*X^8)*S^3*c + (-4096*X^8 - 2048*X^9)*S^3*c^2 - 3072*X^9*S^3*c^3 + (3200*X^6 + 2560*X^7)*S^4 + (2816*X^7 + 1024*X^8)*S^4*c + 1536*X^8*S^4*c^2 + (-1792*X^6 - 512*X^7)*S^5 - 768*X^7*S^5*c + 384*X^6*S^6)*h2 + (8320*X^6 - 24576*X^7 + 8192*X^9 + 36864*X^12*G + (-8576*X^6 + 9728*X^7 + 6144*X^8)*S + (7936*X^6 - 512*X^7 - 2048*X^8)*S^2 + (-5376*X^6 - 1536*X^7)*S^3 + (2176*X^6 + 512*X^7)*S^4 - 384*X^6*S^5)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-2*X + 17*X^2 - 39*X^3 + 2*X^4 + 37*X^5 + 12*X^6) + G * (-12 + 95*X - 192*X^2 - 24*X^3 + 160*X^4 + 54*X^5) = -12 - 3*X :=
    mul_left_cancel₀ (show (X^17*(-268435456 + 1073741824*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-16384*X^6 + 147456*X^7 - 393216*X^8 + 212992*X^9 + 196608*X^10)*e2 - (-98304*X^5 + 999424*X^6 - 2981888*X^7 + 1785856*X^8 + 1867776*X^9)*hD + (67108864*X^12 - 671088640*X^13 + 2214592512*X^14 - 2281701376*X^15 - 939524096*X^16 + 1610612736*X^17 + 603979776*X^18)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (2*X^3 - 7*X^4 - 4*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (24*X^2 - 101*X^3 - 70*X^4) + d⁄dX ℚ G * (56*X - 392*X^2 - 338*X^3) + G * (-392*X - 432*X^2) = 0 :=
    mul_left_cancel₀ (show (1 - 10*X + 33*X^2 - 34*X^3 - 14*X^4 + 24*X^5 + 9*X^6 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (X - 4*X^2 + 3*X^3)*h + (-4*X + 15*X^2 - 8*X^3 - 3*X^4)*d1 + (-X^2 + 5*X^3 - 4*X^4 - 3*X^5)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
