import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# OEIS A328611: second factors of the even-degree derivative numerators of (1-x)/(1-x-x^2)

Source: https://oeis.org/A328611

A328611 is the "irregular triangular array read by rows: row n gives the coefficients of the
second of two factors of even-degree polynomials described in Comments". Its first rows are
`0, -1` (that is `-x`), `1, 4, -1` (that is `1 + 4x - x^2`), `3, 3, 6, -1`, `4, 12, 6, 8, -1`.

Conjecture (comment by Clark Kimberling, Oct 24 2019): "Let p(n) denote the polynomial
(1/n!)*(numerator of n-th derivative of (1-x)/(1-x-x^2)). It is conjectured in A326925 that if
n = 2k, then p(n) = f(k)*g(k), where f(k) and g(k) are polynomials of degree k. Row k of the
present array shows the coefficients of f(k)."

Remarks on the source.
* The comment is word for word the comment of A328610, including its last sentence: the rows of
  A328611 are in fact the second factors `g(k)` (the first factors `f(k)` are the rows of A328610).
  The conjecture itself is the same sentence in both entries, so the theorem below coincides with
  the statement `oeis-a328610`; it is recorded here because it is the conjecture attached to
  A328611.

Conventions.
* The definitions `derivative`, `f`, `row` are those of the merged statement `oeis-a326925`:
  `row n` is `(1/n!)` times the numerator (in lowest terms, as given by `RatFunc.num`) of the
  `n`-th derivative of `(1-x)/(1-x-x^2)`, for `n ≥ 0`.
* Indexing. A326925 has offset 1 and calls its `n`-th row "this polynomial of degree n"; its first
  polynomials are `1 - x` (derivative order 0), `2x - x^2` (first derivative), `1 + 3x^2 - x^3`,
  ... So the polynomial of degree `n` is `row (n - 1)`, and the polynomial `p(2k)` of even degree
  `2k` in the conjecture is `row (2k - 1)`, for `k ≥ 1` (the rows of A328611 are indexed from
  `k = 1`). `2 * k - 1` is natural-number subtraction; it is exact because `k ≥ 1`.
* `RatFunc.num` normalises the denominator to be monic, so `row n` is `(-1)^(n+1)` times the
  polynomial printed in A326925; a nonzero constant factor does not affect the existence of a
  factorisation into two polynomials of degree `k`.
* The factors are taken in `ℚ[X]`. Only the factorisation claim of this comment is stated; the
  stronger statement of A326925 (irreducibility of the two factors) is the separate problem
  `oeis-a326925`.
* Data check. `row` is not computable. The quotient-rule recursion `P 0 = 1 - x`,
  `P (n+1) = ((1-x-x^2) * (P n)' - (n+1) * (1-x-x^2)' * P n) / (n+1)` was run in Python: it
  reproduces the first 7 rows of A326925, and for `k = 1..9` the product of row `k` of A328610 and
  row `k` of A328611 (the 9 rows shown in the entry) equals `P (2k-1)`. The accompanying proof file
  proves `row n = C c * P n` for a nonzero constant `c`, which is the machine-checked link between
  `row` and this recursion.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a328611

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

end OMA.S_oeis_a328611
