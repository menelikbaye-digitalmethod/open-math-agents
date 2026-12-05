import OMAStatements.S_oeis_a118447
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a118447.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-64 + 1280*X - 10240*X^2 + 40960*X^3 - 81920*X^4 + 65536*X^5)*G = 64*X - 768*X^2 + 3072*X^3 - 4096*X^4 + (-64*X + 384*X^2 - 2048*X^4)*S := by
    linear_combination ((-8 + 64*X - 128*X^2)*S)*h2 + (64*X - 512*X^2 + 1024*X^3 + (64 - 1024*X + 6144*X^2 - 16384*X^3 + 16384*X^4)*G + (24 - 160*X + 128*X^2 + 512*X^3)*S + (-16 + 128*X - 256*X^2)*S^2 + (64 - 768*X + 3072*X^2 - 4096*X^3)*S^2*G + (-8 + 64*X - 128*X^2)*S^3 + (64 - 512*X + 1024*X^2)*S^4*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 10*X^2 + 24*X^3 + 32*X^4 - 128*X^5) + G * (-1 - 2*X + 60*X^2 - 128*X^3 - 64*X^4) = 4*X^2 - 4*X^3 :=
    mul_left_cancel₀ (show (8192 - 163840*X + 1310720*X^2 - 5242880*X^3 + 10485760*X^4 - 8388608*X^5 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-128*X + 1280*X^2 - 3072*X^3 - 4096*X^4 + 16384*X^5)*e2 - (-128 + 2304*X - 7680*X^2 - 16384*X^3 + 73728*X^4)*hD + (4096*X^2 - 49152*X^3 + 147456*X^4 + 262144*X^5 - 1572864*X^6 + 4194304*X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (-X^3 + 8*X^4 - 16*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (X^2 + 22*X^3 - 104*X^4) + d⁄dX ℚ G * (-2*X - 2*X^2 - 128*X^3) + G * (2 + 2*X - 16*X^2) = 0 :=
    mul_left_cancel₀ (show (1 - 4*X - 12*X^2 + 32*X^3 + 64*X^4 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2 + 6*X + 48*X^2)*h + (2*X - 6*X^2 - 32*X^3)*d1 + (-X^2 + 2*X^3 + 8*X^4)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
