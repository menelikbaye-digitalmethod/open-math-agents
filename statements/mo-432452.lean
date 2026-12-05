import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# Divisibility by 24 of Fourier coefficients of eta function expressions

Source: https://mathoverflow.net/questions/432452
Credit: @xor2k

The posing sentences, quoted from the question:

'I have a collection of series $f(p) = \sum_{n=0}^{\infty} c_n p^n$ with integer coefficients
constructed out of the Dedekind eta function $\eta$, and this collection (experimentally)
exhibits the property that $24 | n c_n$.  For instance,
$$\begin{split} f(p) &= \frac{p}{2\eta(p)^{24}} + \frac{3p\eta(p^2)^{48}}{2\eta(p)^{24}\eta(p^4)^{24}}\\
&= 2 + 48 p + 576 p^2 + 4672 p^3 + 29628 p^4 + 161856 p^5 + \dots \end{split}$$
(in this particular case, $48 | n c_n$).  I am wondering how one would prove such statements.'

and from the edit: 'The statement is equivalent to 24 dividing $df/dp$. Taking a derivative and
using the differential identities for eta functions, one can show divisibility by 12. But I fail
to show divisibility by 24 or 48.'

What is stated here. The collection of series is not given in the post; the only explicit
object is the displayed series `f`, and the only precise claim about it is the parenthetical
one: `48 ∣ n * c_n` for the coefficients `c_n` of that `f` (the post reports it as an
experimental observation and asks for a proof). That claim, for every `n ≥ 0`, together with the
integrality of the `c_n` which the post presupposes, is `main`. The general question (how to
prove such statements for the whole collection) is not a precise claim and is not stated.

Reading choices.

* `η(p) = p^(1/24) * ∏_{m ≥ 1} (1 - p^m)` with `p` the nome (the usual `q`), so that
  `η(p)^24 = p * ∏ (1 - p^m)^24`, `η(p^2)^48 = p^4 * ∏ (1 - p^(2m))^48`,
  `η(p^4)^24 = p^4 * ∏ (1 - p^(4m))^24`. The powers of `p` cancel exactly and
  `f = 1 / (2 * A^24) + 3 * B^48 / (2 * A^24 * C^24)` with `A = ∏ (1 - p^m)`,
  `B = ∏ (1 - p^(2m))`, `C = ∏ (1 - p^(4m))`, a formal power series in `p` with constant term `2`,
  in agreement with the expansion `2 + 48 p + ...` displayed in the post.
* Formal power series over `ℚ` (`PowerSeries ℚ`), with Mathlib's inverse of power series.
* The infinite products are replaced by finite truncations: `euler N k = ∏_{m=1}^{N} (1 - X^(k*m))`
  and `c n` is the coefficient of `X^n` in the expression built from the products truncated at
  `N = n`. This is the coefficient of the infinite-product series, because every dropped factor
  `1 - X^(k*m)` with `m > n` is congruent to `1` modulo `X^(n+1)`, and coefficient `n` of sums,
  products and inverses depends only on the factors modulo `X^(n+1)`.
* The claim is stated for all `n : ℕ` (index range `n ≥ 0` as in the post; `n = 0` is trivial).
  Since `c n` is defined as a rational number, the claim reads: `c n` is an integer `z`, and
  `48 ∣ n * z` in `ℤ`.

Numeric check (python, exact rationals, the same truncated definition): `c 0 .. c 7` are
`2, 48, 576, 4672, 29628, 161856, 812896, 3886848`, the first six being the values in the post;
truncation at `N = n` and at `N = n + 7` give the same `c n` as the full product for `n ≤ 60`;
all `c n` are integers with `48 ∣ n * c n` for `n ≤ 160`. The constant `48` is sharp (`c 1 = 48`).

The dump of the source page used here (ending April 2024) contains no answers to this question;
later answers were not available. Nothing on the page settles the claim.
-/

namespace OMA.S_mo_432452

open PowerSeries

/-- The truncated Euler product `∏_{m=1}^{N} (1 - X^(k*m))`. -/
noncomputable def euler (N k : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 N, (1 - X ^ (k * m))

/-- The series `f` of the post, `1 / (2 A^24) + 3 B^48 / (2 A^24 C^24)`, with the three products
truncated at `N`. -/
noncomputable def f (N : ℕ) : PowerSeries ℚ :=
  C (1 / 2 : ℚ) * (euler N 1 ^ 24)⁻¹ +
    C (3 / 2 : ℚ) * euler N 2 ^ 48 * (euler N 1 ^ 24)⁻¹ * (euler N 4 ^ 24)⁻¹

/-- The coefficient `c_n` of `p^n` in `f` (truncation at `N = n` does not change it). -/
noncomputable def c (n : ℕ) : ℚ := coeff n (f n)

/-- The claim of the post: the `c n` are integers and `48 ∣ n * c n`. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, c n = (z : ℚ) ∧ (48 : ℤ) ∣ (n : ℤ) * z := by
  sorry

end OMA.S_mo_432452
