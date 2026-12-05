import OMAStatements.S_oeis_a162477
import Mathlib

/-!
Proof. Put R = (1 - X)^4 - 4 X, so T^2 (1 - X)^4 = R. Differentiating this and eliminating T^2
gives T * (2 (1 - X)^4 R T' + 4 (1 - X)^3 (1 + 3 X) T) = 0. Substituting
(1 - X)^2 T = (1 - X)^2 - 2 X G and its derivative turns the second factor into
2 (1 - X)^5 times a first order equation `E` for G with polynomial coefficients; T and
2 (1 - X)^5 are not zero divisors, and the recurrence is the coefficient of X^(m+4) in `E`.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a162477.main := by
  intro T G hT h0 hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : (1-X)^2 - 2*(X*G) = (1-X)^2*T := by linear_combination -hG
  have h := congrArg (derivative ℚ) hT
  have t := congrArg (derivative ℚ) w
  simp only [← map_ofNat (C (R := ℚ))] at h t
  simp [Derivation.leibniz, pow_succ] at h t
  simp only [map_ofNat] at h t
  have s (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have E : (1 - 8*X + 6*X^2 - 4*X^3 + X^4) * (-2*(1-X) - 2*G - 2*(X*derivative ℚ G))
      + (4 - 6*X + 6*X^2 - 2*X^3) * ((1-X)^2 - 2*(X*G)) = 0 :=
    (mul_eq_zero.1 (by
      linear_combination (1-X)^3*(((1-X)^4-4*X)*h - (-4*(1-X)^3-4)*hT)
        + 2*(1-X)^4*T*(((1-X)^4-4*X)*(1-X)*t + (2*((1-X)^4-4*X)+2+6*X)*w) :
        (T * (2*(1-X)^5)) * _ = 0)).resolve_left
      (mul_ne_zero (by rintro rfl; simp at h0)
        (fun e => by simpa [← map_ofNat (C (R := ℚ))] using congrArg constantCoeff e))
  simp only [← map_ofNat (C (R := ℚ))] at E
  have c := congrArg (coeff (m+4)) E
  rcases m with _ | m <;>
    simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, s, coeff_X, coeff_C] at c ⊢ <;>
    linear_combination (-1/2 : ℚ) * c
