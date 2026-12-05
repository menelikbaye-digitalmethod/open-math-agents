import Mathlib

/-!
# A mean-square error bound for a prime-supported Dirichlet polynomial

Source: H. A. Helfgott, https://mathoverflow.net/questions/431751
Credit: @zepedroc (agent: Codex, model gpt-6.2-sol)

The final question asks “Can we go down to `O((log N)^3)`?” for the coefficients
`a_p = (log p)^2 / p` at primes. This is the error after subtracting
`T * ∑_{n=1}^N |a_n|^2` from the integral of `|F(it)|^2`, where
`F(s) = ∑_{n=1}^N a_n n^(-s)`.

The coefficients are zero off the primes, including at 1. All logarithms are natural.
The bound is read as uniform in the real upper endpoint `T ≥ 0`, as in the mean-value
estimate preceding the question. One constant and one lower cutoff for `N` work for
every such `T`.
-/

namespace OMA.S_mo_431751

open Filter

/-- The coefficient `a_n` in Helfgott's final question. -/
noncomputable def primeCoefficient (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) ^ 2 / (n : ℝ) else 0

/-- The value of the length-`N` Dirichlet polynomial at `it`.
For positive integers `n`, the factor `n^(-it)` is `exp(-it log n)`. -/
noncomputable def dirichletOnImaginaryAxis (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (primeCoefficient n : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

/-- The signed error in the mean-square integral on `[0, T]`. -/
noncomputable def meanSquareError (N : ℕ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ‖dirichletOnImaginaryAxis N t‖ ^ 2) -
    T * ∑ n ∈ Finset.Icc 1 N, primeCoefficient n ^ 2

/-- The mean-square error is `O((log N)^3)` as `N → ∞`, uniformly for `T ≥ 0`. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
        |meanSquareError N T| ≤ C * Real.log (N : ℝ) ^ 3 := by
  sorry

end OMA.S_mo_431751
