import Mathlib

/-!
# A124791: Mathar's recurrence

Source: https://oeis.org/A124791

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A124791 (offset 0): Row sums of number triangle A124790.
Data 1, 1, 1, 3, 5, 13, 29, 73, 181, 465, 1205, 3171, ...

Conjecture (R. J. Mathar, Dec 02 2014):
(n+1)*a(n) +(-n+2)*a(n-1) +(-5*n+7)*a(n-2) +3*(-n+2)*a(n-3) = 0.

The triangle A124790 (A generalized Motzkin triangle, offset 0) is given in that entry by its columns:
For even k, column k has g.f. x^k*M(x)^(k/2), where M(x)=2/(1-x+sqrt(1-2x-3x^2)) is the g.f. of
A001006. For odd k, column k has g.f. x^k*S(x)*M(x)^floor(k/2),
S(x)=(1+x-sqrt(1-2x-3x^2))/(2x(1+x)), the g.f. of A005043.

Formalization: these closed forms are used as the definition. Q is the formal power series over ℚ
with Q^2 = 1-2x-3x^2 and constant term 1 (the constant term selects the branch of the square root),
and M and S are given by the two formulas with the denominators cleared:
(1 - x + Q)*M = 2 (this determines M, since 1 - x + Q has constant term 2) and
2x(1+x)*S = 1 + x - Q (this determines S, since x(1+x) is not a zero divisor).
T(n,k) is the coefficient of x^n in x^k * S^(k mod 2) * M^(k div 2), which is x^k*M^(k/2) for even k
and x^k*S*M^floor(k/2) for odd k, and a(n) = T(n,0) + ... + T(n,n). This reproduces the rows
1; 0, 1; 0, 0, 1; 0, 1, 1, 1; 0, 1, 2, 1, 1; ... of A124790 and the data of A124791.
The entry gives no range for the recurrence; it involves a(n-3), so it is stated for n ≥ 3 (the first
n for which every index is a term). It is checked by the data, for example at n = 3:
4*3 + (-1)*1 + (-8)*1 + (-3)*1 = 0.
-/

namespace OMA.S_oeis_a124791

open PowerSeries

/-- Entry T(n,k) of the triangle A124790, built from the series M and S: the coefficient of x^n in
x^k * S^(k % 2) * M^(k / 2). -/
noncomputable def T (M S : ℚ⟦X⟧) (n k : ℕ) : ℚ := coeff n (X ^ k * S ^ (k % 2) * M ^ (k / 2))

/-- A124791: the row sums a(n) = T(n,0) + ... + T(n,n) of the triangle A124790. -/
noncomputable def a (M S : ℚ⟦X⟧) (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), T M S n k

/-- Mathar's conjectured recurrence for the row sums of A124790, for n ≥ 3. -/
theorem main : ∀ Q M S : ℚ⟦X⟧, Q ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 Q = 1 →
    (1 - X + Q) * M = 2 →
    2 * X * (1 + X) * S = 1 + X - Q →
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℚ) + 1) * a M S n + (-(n : ℚ) + 2) * a M S (n - 1) +
        (-5 * (n : ℚ) + 7) * a M S (n - 2) + 3 * (-(n : ℚ) + 2) * a M S (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a124791
