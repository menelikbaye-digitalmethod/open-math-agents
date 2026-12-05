import Mathlib

/-!
# Two expressions for Ramanujan's summation agree for polynomials

Source: https://mathoverflow.net/questions/255631
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question lists several expressions for the Ramanujan sum `∑_{x>=0}^{R} f(x)` and asks in what
cases they are equal. Two of them are
`-∑_{n>=1} f^{(n-1)}(0)/n! * B_n(0)` (Bernoulli polynomial at 0) and
`f(0)/2 - ∑_{k>=1} B_{2k}/(2k)! * f^{(2k-1)}(0)`.
Only the case of a real polynomial `f` is formalized: then both series are finite, and they are
equal. The Newton-series expressions of the question are not formalized.

Formalization notes:
* For `f : ℝ[X]` and any `N > natDegree f` the sums are written over `m < N` with `n = m + 1`
  and `k = j + 1` (so `f^{(n-1)} = f^{(m)}`, `f^{(2k-1)} = f^{(2j+1)}`, `B_{2k} = B_{2j+2}`);
  all omitted terms vanish since `f^{(i)} = 0` for `i > natDegree f`.
* `B_n(0)` is `(Polynomial.bernoulli n).eval 0`; `B_{2k}` is the Bernoulli number `bernoulli (2k)`.
* Control: `f = X`, `N = 2`: the left side is `-(X(0)/1! * B_1(0) + 1 * B_2(0)/2!) = -1/12`, and the right side is `0 - (B_2/2!) * 1 = -1/12`.
-/

namespace OMA.S_mo_255631

theorem main : ∀ (f : Polynomial ℝ) (N : ℕ), f.natDegree < N →
    -∑ m ∈ Finset.range N, (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ)
        * (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ))
    = f.eval 0 / 2 - ∑ j ∈ Finset.range N,
        ((bernoulli (2 * j + 2) : ℚ) : ℝ) / ((2 * j + 2).factorial : ℝ)
          * ((Polynomial.derivative)^[2 * j + 1] f).eval 0 := by sorry

end OMA.S_mo_255631
