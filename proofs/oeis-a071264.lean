import OMAStatements.S_oeis_a071264
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a071264.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (16384*X^14)*G = 8192*X^8*(1 - 7*X + 14*X^2 - 6*X^3 - 3*X^4) + 8192*X^8*(-1 + 5*X - 6*X^2 + X^4)*S := by
    linear_combination (16384*X^14)*h3 + (128*X^8 + 2048*X^11 + (256*X^9 + 4096*X^12)*c + (512*X^10 + 8192*X^13)*c^2 + 1024*X^11*c^3 + 2048*X^12*c^4 + 4096*X^13*c^5 + 8192*X^14*c^6 + (-768*X^8 - 4096*X^11)*S + (-1280*X^9 - 4096*X^12)*S*c - 2048*X^10*S*c^2 - 3072*X^11*S*c^3 - 4096*X^12*S*c^4 - 4096*X^13*S*c^5 + (1920*X^8 + 2048*X^11)*S^2 + 2560*X^9*S^2*c + 3072*X^10*S^2*c^2 + 3072*X^11*S^2*c^3 + 2048*X^12*S^2*c^4 - 2560*X^8*S^3 - 2560*X^9*S^3*c - 2048*X^10*S^3*c^2 - 1024*X^11*S^3*c^3 + 1920*X^8*S^4 + 1280*X^9*S^4*c + 512*X^10*S^4*c^2 - 768*X^8*S^5 - 256*X^9*S^5*c + 128*X^8*S^6)*h2 + (8064*X^8 - 25088*X^9 + 14336*X^10 + 6144*X^11 + (-7296*X^8 + 11776*X^9 - 2048*X^10 - 2048*X^11)*S + (5376*X^8 - 3584*X^9)*S^2 + (-2816*X^8 + 512*X^9)*S^3 + 896*X^8*S^4 - 128*X^8*S^5)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [z] at e1 e2
  have h : d⁄dX ℚ G * (X - 9*X^2 + 26*X^3 - 24*X^4 - X^5 + 4*X^6) + G * (6 - 47*X + 114*X^2 - 84*X^3 - 2*X^4 + 6*X^5) = 6 - 19*X + 18*X^2 + 3*X^3 :=
    mul_left_cancel₀ (show (X^21*(-268435456) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination 16384*X^8*(-1 + 9*X - 26*X^2 + 24*X^3 + X^4 - 4*X^5)*e2 - 16384*X^7*(-8 + 79*X - 250*X^2 + 252*X^3 + 12*X^4 - 50*X^5)*hD + 67108864*X^16*(1 - 10*X + 37*X^2 - 60*X^3 + 34*X^4 + 10*X^5 - 12*X^6 + X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (8587*X^3 + 8587*X^4 - 171740*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (140241*X^2 - 326438*X^3 - 1401802*X^4) + d⁄dX ℚ G * (562482*X - 3342738*X^2 - 2079428*X^3) + G * (370002 - 3729936*X - 116472*X^2) = 370002 :=
    mul_left_cancel₀ (show (1 - 10*X + 37*X^2 - 60*X^3 + 34*X^4 + 10*X^5 - 12*X^6 + X^8 : ℚ⟦X⟧) ≠ 0 from (isUnit_iff_constantCoeff.mpr (by simp)).ne_zero) (by linear_combination (61667 - 194832*X - 179785*X^2 + 1006770*X^3 - 232299*X^4 - 306572*X^5)*h + (71545*X - 372222*X^2 + 828061*X^3 - 859812*X^4 - 37197*X^5 + 229172*X^6)*d1 + (8587*X^2 - 163153*X^4 + 257610*X^5 - 8587*X^6 - 42935*X^7)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
