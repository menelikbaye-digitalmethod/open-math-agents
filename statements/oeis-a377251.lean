import Mathlib

/-!
# OEIS A377251: G.f. A(x) with A(x) = 1/A(-x A(x)) and [x^(2n+1)] A(x)^n = 0

Source: https://oeis.org/A377251
Credit: Sudharsan Rajendiran

A377251 (offset 0) has g.f. `A(x)` satisfying `A(x) = 1/A(-x*A(x))` such that
`[x^(2n+1)] A(x)^n = 0` for `n ≥ 0`, with `A(0) = A'(0) = 1`. The entry (Paul D. Hanna) lists two
conjectured properties:
(2.d) `[x^(2n+2)] A(x)^n = -[x^(2n+3)] A(x)^n` for `n ≥ 0`;
(2.e) `[x^(2n+2k+1)] (1+x)^k * A(x)^n = 0` for `n ≥ 0`, `k ≥ 0`.
We state both as a conjunction.

Conventions: `A` is a formal power series over `ℚ`, taken as a hypothesis together with its defining
conditions: `coeff 0 A = 1`, `coeff 1 A = 1`, `A * A(-x A(x)) = 1` (written with
`PowerSeries.subst (-X * A) A`, the substitution of `-X * A`, which has zero constant term, into
`A`), and `[x^(2n+1)] A^n = 0` for all `n`. These conditions determine `A` uniquely: comparing
the coefficient of `x^m` in `A * A(-x A(x)) = 1`, the term `a(m)` enters as `(1 + (-1)^m) a(m)`
plus earlier terms, which fixes the even-indexed terms, while `[x^(2n+1)] A^n = n a(2n+1) +`
(earlier terms) fixes the odd-indexed terms for `n ≥ 1`. The series of A377251 satisfies them
(checked numerically for the 26 listed terms, together with both conjectures in that range).
-/

namespace OMA.S_oeis_a377251

/-- The defining conditions of the g.f. of A377251. -/
def IsGF (A : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 A = 1 ∧ PowerSeries.coeff 1 A = 1 ∧
    A * PowerSeries.subst (-PowerSeries.X * A) A = 1 ∧
    ∀ n : ℕ, PowerSeries.coeff (2 * n + 1) (A ^ n) = 0

open PowerSeries in
theorem main : ∀ A : PowerSeries ℚ, IsGF A →
    (∀ n : ℕ, coeff (2 * n + 2) (A ^ n) = -coeff (2 * n + 3) (A ^ n)) ∧
    (∀ n k : ℕ, coeff (2 * n + 2 * k + 1) ((1 + X) ^ k * A ^ n) = 0) := by
  sorry

end OMA.S_oeis_a377251
