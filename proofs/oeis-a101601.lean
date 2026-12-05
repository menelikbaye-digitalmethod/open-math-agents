import OMAStatements.S_oeis_a101601
import Mathlib

/-!
Proof. S ^ 2 = R, and the generating function G satisfies D G = A + B S with polynomials A, B, D.
Differentiating both identities and eliminating S and its derivative gives one first order linear
equation T : p1 G' + p0 G = q with polynomial coefficients, namely the combination
2 R B (D G)' - (2 R B' + B R') (D G - A - B S) + B^2 S (S^2)' - 2 B^2 S' (S^2 - R).
The stated recurrence is the coefficient of X^(m + K) in a polynomial multiple of T (and of the
derivatives of T when the coefficients of the recurrence have degree above one in n); where the
multiplier is a rational function, its denominator is cancelled first.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a101601.main := by
  intro S c G hS _ hc h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (216*X^3)*G = 4 - 36*X + (-4 + 12*X)*S := by
    linear_combination (216*X^3)*h3 + (1 - 2*S + S^2 + 6*X*c - 6*X*S*c + 36*X^2*c^2)*hc + (3 - S)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (-1728*X^3 + 25920*X^4 - 62208*X^5)*derivative ℚ G + (-5184*X^2 + 62208*X^3 - 93312*X^4)*G = -5184*X^2 := by
    linear_combination (-8 + 120*X - 288*X^2)*h2 - (72 - 432*X)*hG + (16 - 96*X + 144*X^2)*S*h1 - (32 - 192*X + 288*X^2)*derivative ℚ S*hS
  have key : 1728*(X*derivative ℚ G) - 25920*(X*(X*derivative ℚ G)) + 62208*(X^2*(X*derivative ℚ G)) + 5184*G - 62208*(X*G) + 93312*(X^2*G) = 5184 := by
    refine mul_left_cancel₀ (a := X^2) (pow_ne_zero _ X_ne_zero) ?_
    linear_combination (-1)*T
  have h := congrArg (coeff (m+2)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(1728)
