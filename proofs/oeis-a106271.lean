import OMAStatements.S_oeis_a106271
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
theorem OMA.solution : type_of% @OMA.S_oeis_a106271.main := by
  intro S c G hS _ hc h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k) := (map_ofNat C k).symm
  have hG : (2*X - 2*X^2)*G = -1 + 4*X + (1)*S := by
    linear_combination (2*X)*h3 + (S)*hc + (-1)*hS
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T : (4*X - 20*X^2 + 16*X^3)*derivative ℚ G + (4 - 16*X + 24*X^2)*G = 4 - 16*X := by
    linear_combination (2 - 8*X)*h2 - (-4)*hG + (1)*S*h1 - (2)*derivative ℚ S*hS
  have key : 4*(X*derivative ℚ G) - 20*(X*(X*derivative ℚ G)) + 16*(X^2*(X*derivative ℚ G)) + 4*G - 16*(X*G) + 24*(X^2*G) = 4 - 16*X := by
    linear_combination (1)*T
  have h := congrArg (coeff (m+2)) key
  simp [e, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/(4)
