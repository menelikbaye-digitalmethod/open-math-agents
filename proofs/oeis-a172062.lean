import OMAStatements.S_oeis_a172062
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172062.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-8192*X^10 + 28672*X^11 + 16384*X^12)*G = 2048*X^5 - 12288*X^6 + 14336*X^7 + 8192*X^8 + (-2048*X^5 + 8192*X^6 - 2048*X^7 - 4096*X^8)*S := by
    linear_combination (-1024*X^10 + 4096*X^11 - 3072*X^10*S)*h3 + (-64*X^5 + 256*X^6 + (-128*X^6 + 512*X^7)*c + (-256*X^7 + 1024*X^8)*c^2 + (-512*X^8 + 2048*X^9)*c^3 + (-1024*X^9 + 4096*X^10)*c^4 + (64*X^5 - 1024*X^6)*S - 1536*X^7*S*c + (-256*X^7 - 2048*X^8)*S*c^2 + (-1024*X^8 - 2048*X^9)*S*c^3 - 3072*X^9*S*c^4 + (384*X^5 + 1536*X^6)*S^2 + (768*X^6 + 1536*X^7)*S^2*c + (1280*X^7 + 1024*X^8)*S^2*c^2 + 1536*X^8*S^2*c^3 + (-896*X^5 - 1024*X^6)*S^3 + (-1024*X^6 - 512*X^7)*S^3*c - 768*X^7*S^3*c^2 + (704*X^5 + 256*X^6)*S^4 + 384*X^6*S^4*c - 192*X^5*S^5)*h2 + (2112*X^5 - 4096*X^6 - 2048*X^7 + 9216*X^10*G + (-2176*X^5 + 768*X^6 + 1024*X^7)*S + (1792*X^5 + 512*X^6)*S^2 + (-896*X^5 - 256*X^6)*S^3 + 192*X^5*S^4)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-2*X + 15*X^2 - 26*X^3 - 13*X^4 + 18*X^5 + 8*X^6) + G * (-10 + 70*X - 104*X^2 - 72*X^3 + 52*X^4 + 28*X^5) = -10 - 2*X :=
    mul_left_cancel₀ (show (X^14*(-16777216 + 67108864*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4096*X^5 + 32768*X^6 - 69632*X^7 + 8192*X^8 + 32768*X^9)*e2 - (-20480*X^4 + 188416*X^5 - 454656*X^6 + 57344*X^7 + 278528*X^8)*hD + (4194304*X^10 - 33554432*X^11 + 75497472*X^12 - 16777216*X^13 - 62914560*X^14 + 16777216*X^15 + 16777216*X^16)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (6*X^3 - 21*X^4 - 12*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (62*X^2 - 268*X^3 - 190*X^4) + d⁄dX ℚ G * (120*X - 890*X^2 - 814*X^3) + G * (-720*X - 896*X^2) = 0 :=
    mul_left_cancel₀ (show (1 - 8*X + 18*X^2 - 4*X^3 - 15*X^4 + 4*X^5 + 4*X^6 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (2*X - 6*X^2 + 2*X^3)*h + (-10*X + 28*X^2 - 4*X^3 - 2*X^4)*d1 + (-3*X^2 + 12*X^3 - 3*X^4 - 6*X^5)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
