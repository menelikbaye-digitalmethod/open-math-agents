import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# OEIS A328610: the even-degree derivative numerators of (1-x)/(1-x-x^2) split into two factors of equal degree

Source: https://oeis.org/A328610

A328610 is the "irregular triangular array read by rows: the rows show the coefficients of the
first of two factors of even-degree polynomials described in Comments".

Conjecture (comment by Clark Kimberling, Oct 24 2019): "Let p(n) denote the polynomial
(1/n!)*(numerator of n-th derivative of (1-x)/(1-x-x^2)). It is conjectured in A326925 that if
n = 2k, then p(n) = f(k)*g(k), where f(k) and g(k) are polynomials of degree k. Row k of the
present array shows the coefficients of f(k)."

Conventions.
* The definitions `derivative`, `f`, `row` are those of the merged statement `oeis-a326925`:
  `row n` is `(1/n!)` times the numerator (in lowest terms, as given by `RatFunc.num`) of the
  `n`-th derivative of `(1-x)/(1-x-x^2)`, for `n ≥ 0`.
* Indexing. A326925 has offset 1 and calls its `n`-th row "this polynomial of degree n"; its first
  polynomials are `1 - x` (the function itself, derivative order 0), `2x - x^2` (first derivative),
  `1 + 3x^2 - x^3`, ... So the polynomial of degree `n` is `row (n - 1)`, and the polynomial `p(2k)`
  of even degree `2k` in the conjecture is `row (2k - 1)`, for `k ≥ 1` (rows of A328610 are indexed
  from `k = 1`: `-2 + x`, `1 + x^2`, `1 + 3x + x^3`, ..., the first factors of the degree 2, 4, 6,
  ... polynomials listed in A326925).
* `RatFunc.num` normalises the denominator to be monic, so `row n` is `(-1)^(n+1)` times the
  polynomial printed in A326925; a nonzero constant factor does not affect the existence of a
  factorisation into two polynomials of degree `k`.
* The factors are taken in `ℚ[X]`. Only the factorisation claim of this comment is stated; the
  stronger statement of A326925 (irreducibility of the two factors) is the separate problem
  `oeis-a326925`.
* `2 * k - 1` is natural-number subtraction; it is exact because `k ≥ 1`.
* Data check. `row` is not computable. The quotient-rule recursion `P 0 = 1 - x`,
  `P (n+1) = ((1-x-x^2) * (P n)' - (n+1) * (1-x-x^2)' * P n) / (n+1)` was run in Python: it
  reproduces the first 7 rows of A326925, and for `k = 1..9` the product of row `k` of A328610 and
  row `k` of A328611 equals `P (2k-1)`. The accompanying proof file proves `row n = C c * P n` for
  a nonzero constant `c`, which is the machine-checked link between `row` and this recursion.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a328610

open Polynomial

/-- The derivative of a rational function, computed from its reduced numerator and denominator. -/
noncomputable def derivative (r : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (r.num.derivative * r.denom - r.num * r.denom.derivative) /
    (algebraMap ℚ[X] (RatFunc ℚ) r.denom)^2

/-- The rational function `(1 - x)/(1 - x - x^2)`. -/
noncomputable def f : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (1-X) / algebraMap ℚ[X] (RatFunc ℚ) (1-X-X^2)

/-- `(1/n!)` times the numerator of the `n`-th derivative of `(1 - x)/(1 - x - x^2)`;
a polynomial of degree `n + 1`. -/
noncomputable def row (n : ℕ) : ℚ[X] :=
  C ((n.factorial : ℚ)⁻¹) * (derivative^[n] f).num

/-- The polynomial of even degree `2k` is a product of two polynomials of degree `k`. -/
theorem main :
    ∀ k : ℕ, 0 < k →
      ∃ p q : ℚ[X], row (2 * k - 1) = p * q ∧ p.natDegree = k ∧ q.natDegree = k := by
  sorry

end OMA.S_oeis_a328610
