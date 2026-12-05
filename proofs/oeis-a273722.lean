import OMAStatements.S_oeis_a273722
import Mathlib
open PowerSeries
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273722.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-4*X^2 + 16*X^3 - 8*X^4 - 4*X^6)*G = 2*X - 14*X^2 + 30*X^3 - 20*X^4 + 6*X^5 - 6*X^6 + 2*X^7 + (-2*X + 10*X^2 - 12*X^3 + 2*X^4 - 2*X^5)*S := by
    linear_combination (-2*X*S)*h2 + (2*X - 6*X^2 + 2*X^3 + 4*X^2*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 9*X^2 + 28*X^3 - 35*X^4 + 18*X^5 - 11*X^6 + 8*X^7 - X^8 + X^9) + G * (1 - 6*X + 8*X^2 + 4*X^3 - 6*X^4 + 2*X^5 + 2*X^6 - X^8) = 7*X^6 - 4*X^7 - X^8 :=
    mul_left_cancel₀ (show (X^2*(16 - 64*X + 32*X^2 + 16*X^4) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 36*X^2 - 112*X^3 + 140*X^4 - 72*X^5 + 44*X^6 - 32*X^7 + 4*X^8 - 4*X^9)*e2 - (-4 + 64*X - 288*X^2 + 472*X^3 - 296*X^4 + 208*X^5 - 168*X^6 + 24*X^7 - 28*X^8)*hD + (4*X^2 - 40*X^3 + 148*X^4 - 248*X^5 + 192*X^6 - 88*X^7 + 52*X^8 - 8*X^9 + 4*X^10)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  have d3 := congrArg (d⁄dX ℚ) d2
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2 d3
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G))) * (-4*X^4 + 16*X^5 - 8*X^6 - 4*X^8) + (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (28*X^3 - 56*X^4 - 28*X^7) + (d⁄dX ℚ) (d⁄dX ℚ G) * (-71*X^2 + 124*X^3 - 10*X^4 + 8*X^5 - 35*X^6) + d⁄dX ℚ G * (-28*X - 138*X^2 + 20*X^3 + 4*X^4) + G * (378 + 28*X - 34*X^2 - 4*X^3) = 0 :=
    mul_left_cancel₀ (show (1 - 15*X + 93*X^2 - 308*X^3 + 591*X^4 - 681*X^5 + 510*X^6 - 309*X^7 + 159*X^8 - 52*X^9 + 21*X^10 - 3*X^11 + X^12 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (378 - 4592*X + 20840*X^2 - 42400*X^3 + 39016*X^4 - 20164*X^5 + 14234*X^6 - 2700*X^7 + 1560*X^8)*h + (-203*X + 2362*X^2 - 10119*X^3 + 19462*X^4 - 17104*X^5 + 8686*X^6 - 5779*X^7 + 1010*X^8 - 559*X^9)*d1 + (44*X^2 - 480*X^3 + 1924*X^4 - 3472*X^5 + 2880*X^6 - 1408*X^7 + 884*X^8 - 144*X^9 + 76*X^10)*d2 + (-4*X^3 + 40*X^4 - 148*X^5 + 248*X^6 - 192*X^7 + 88*X^8 - 52*X^9 + 8*X^10 - 4*X^11)*d3)
  have h := congrArg (coeff (m+6)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
