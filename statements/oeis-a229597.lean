import Mathlib

/-!
# OEIS A229597: the limit L(e) of iterated continued fraction transforms of e

Source: https://oeis.org/A229597
Credit: Sudharsan Rajendiran

For `x > 0` with convergents `p(i)/q(i)`, `i >= 0`, the continued fraction transform (A229350) is
the number `f(x) = [p(0)/q(0), p(1)/q(1), p(2)/q(2), ...]`, i.e. the infinite continued fraction
`p(0)/q(0) + 1/(p(1)/q(1) + 1/(p(2)/q(2) + ...))` whose terms are the convergents of `x`. Let
`L(x) = lim f(n,x)` with `f(0,x) = x` and `f(n,x) = f(f(n-1,x))`. A229597 is the decimal expansion
of `L(e) = 2.34840747...`. Clark Kimberling conjectured (Sep 2013): if `x` is an irrational number
between `2` and `3`, then `L(x) = L(e)`.

Formalization conventions.
* The `i`-th convergent of `x` is `(GenContFract.of x).convs i` (index `0` is `floor x`).
* The value of the continued fraction with terms `t 0, t 1, ...` is the limit of its finite
  truncations `t 0 + 1/(t 1 + 1/(... + 1/t n))`, taken with `limUnder` (for positive terms with
  divergent sum, such as the convergents of `x > 0`, the limit exists by Seidel's theorem).
* The conjecture is stated as: there is a real `c` such that the iterates `f^[n] e` tend to `c`
  (this `c` is `L(e)`), and for every irrational `x` with `2 < x < 3` the iterates `f^[n] x` also
  tend to `c`. We checked numerically that the iterates of `e`, `sqrt 5`, `pi - 1` and
  `sqrt 87 / 3.2` all approach `2.34840747027923...`.
* The entry prints `f(e) = 2.9991459...`; the correct value (A229594, and our computation) is
  `2.2999145...`. This does not affect the statement.
-/

namespace OMA.S_oeis_a229597

open Filter

/-- The `i`-th convergent of `x`. -/
noncomputable def conv (x : ℝ) (i : ℕ) : ℝ := (GenContFract.of x).convs i

/-- `cfv t d k`: the finite continued fraction `t k + 1/(t (k+1) + 1/(... + 1/t (k+d)))`. -/
noncomputable def cfv (t : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => t k
  | d + 1, k => t k + 1 / cfv t d (k + 1)

/-- The continued fraction transform `f(x) = [p(0)/q(0), p(1)/q(1), ...]` (A229350). -/
noncomputable def f (x : ℝ) : ℝ := limUnder atTop (fun n => cfv (conv x) n 0)

theorem main :
    ∃ c : ℝ, Tendsto (fun n => f^[n] (Real.exp 1)) atTop (nhds c) ∧
      ∀ x : ℝ, Irrational x → 2 < x → x < 3 →
        Tendsto (fun n => f^[n] x) atTop (nhds c) := by
  sorry

end OMA.S_oeis_a229597
