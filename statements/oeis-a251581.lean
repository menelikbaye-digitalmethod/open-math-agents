import Mathlib

/-!
# A251581: G.f. satisfies A(x) = A(x^2 + 2*x^3)/(1-x)

Source: https://oeis.org/A251581
-- Credit: @julianibarz

Statement:
Conjecture: limit of a(n+1)/a(n) = 2.
Here a(n) is the coefficient of x^n in the power series A(x) with A(0) = 1 satisfying
A(x) = A(x^2 + 2*x^3)/(1-x).

Conventions:
- Offset 0: a(0) = 1, a(1) = 1, a(2) = 2, a(3) = 4, a(4) = 6, a(5) = 14, ...
- The functional equation fixes A only up to a constant factor; the OEIS normalization
  is A(0) = 1 (as in the PARI program, which starts from 1 + x).
- Coefficientwise: since (x^2 + 2*x^3)^j = x^(2j) (1 + 2x)^j, the coefficient of x^m in
  A(x^2 + 2*x^3) is substCoeff a m = sum over j with 2j at most m of
  a(j) * C(j, m - 2j) * 2^(m - 2j). Dividing by (1-x) takes partial sums, so the equation
  says a(n) = sum_{m = 0}^{n} substCoeff a m, i.e. a(n+1) = a(n) + substCoeff a (n+1).
  For m at least 1 the term substCoeff a m only uses a(j) with j at most m/2 < m, so this
  determines the sequence; table n lists a(0), ..., a(n) computed by this recursion.
- All a(n) are positive, so the ratio a(n+1)/a(n) is taken in the reals without issue.
-/

namespace OMA.S_oeis_a251581

/-- Coefficient of x^m in A(x^2 + 2*x^3), where f j is the coefficient of x^j in A. -/
def substCoeff (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1),
    if 2 * j ≤ m then f j * Nat.choose j (m - 2 * j) * 2 ^ (m - 2 * j) else 0

/-- The list [a(0), ..., a(n)]. -/
def table : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := table n
    L ++ [L.getD n 0 + substCoeff (fun j => L.getD j 0) (n + 1)]

/-- A251581(n). -/
def a (n : ℕ) : ℕ := (table n).getD n 0

/-- Conjecture: a(n+1)/a(n) tends to 2. -/
theorem main : Filter.Tendsto (fun n => (a (n + 1) : ℝ) / a n) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a251581
