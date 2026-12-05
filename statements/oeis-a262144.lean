import Mathlib

/-!
# OEIS A262144: exp of a series built from Shanks's array d(n,k)

Source: https://oeis.org/A262144
Credit: Sudharsan Rajendiran

A262144 is the square array whose `n`-th row (`n ≥ 1`) has o.g.f.
`exp( Sum_{i >= 1} d(n,i+1) x^i / i )`, where `d(n,k)` is Shanks's array of generalized Euler and
class numbers (A235606). The entry conjectures that all entries of the array are integers, and more
generally that for every `r = 1, 2, ...` and every `n ≥ 1` the expansion of
`exp( Sum_{i >= 1} d(n,i+r) x^i / i )` has integer coefficients (the array is the case `r = 1`).
We state the general conjecture (which contains the case `r = 1`).

Conventions:
* Shanks's `d(a,n)` (`a, n ≥ 1`) is given, as in the Mathematica program of A235606, by
  `d(1,n) = 2 (2n-1)! L_1(2n) (2/π)^(2n)` and `d(a,n) = (2n-1)! L_a(2n) (2a/π)^(2n) / sqrt a` for
  `a > 1`, where `L_a(s) = Sum_{k >= 0} J(a, 2k+1) / (2k+1)^s` with `J` the Jacobi symbol. (Row 1 is
  the tangent numbers 1, 2, 16, 272, ...; row 2 is 1, 11, 361, ...)
* The coefficients `e_m` of `exp( Sum_{i >= 1} s_i x^i )` with `s_i = d(n,i+r)/i` are described
  without the exponential by the equivalent log-derivative recursion `e_0 = 1`,
  `m e_m = Sum_{i=1}^{m} i s_i e_{m-i} = Sum_{i=1}^{m} d(n,i+r) e_{m-i}`.
-/

namespace OMA.S_oeis_a262144

/-- The Dirichlet series `L_a(s) = Sum_{k >= 0} J(a, 2k+1) / (2k+1)^s` (Jacobi symbol `J`). -/
noncomputable def L (a s : ℕ) : ℝ :=
  ∑' k : ℕ, (jacobiSym (a : ℤ) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ s

/-- Shanks's array `d(a,n)` (A235606), `a, n ≥ 1`. -/
noncomputable def d (a n : ℕ) : ℝ :=
  (if a = 1 then 2 else 1 / Real.sqrt a) * ((2 * n - 1).factorial : ℝ) * L a (2 * n) *
    (2 * a / Real.pi) ^ (2 * n)

/-- `e r n m`: the coefficient of `x^m` in `exp( Sum_{i >= 1} d(n,i+r) x^i / i )`, via
`e_0 = 1` and `m e_m = Sum_{i=1}^{m} d(n,i+r) e_{m-i}`. -/
noncomputable def e (r n : ℕ) : ℕ → ℝ
  | m =>
    if h : m = 0 then 1
    else (1 / (m : ℝ)) * ∑ i : Fin m, d n (i.val + 1 + r) * e r n (m - 1 - i.val)
decreasing_by omega

/-- The entry of A262144 in row `n ≥ 1`, column `m ≥ 0` (the case `r = 1`). -/
noncomputable def T (n m : ℕ) : ℝ := e 1 n m

/-- Conjecture: for every `r ≥ 1` and `n ≥ 1`, all coefficients of
`exp( Sum_{i >= 1} d(n,i+r) x^i / i )` are integers (for `r = 1`: all entries of A262144 are
integers). -/
theorem main : ∀ r n m : ℕ, 1 ≤ r → 1 ≤ n → ∃ z : ℤ, e r n m = z := by
  sorry

end OMA.S_oeis_a262144
