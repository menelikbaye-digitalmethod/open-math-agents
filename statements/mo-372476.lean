import Mathlib

/-!
# A quartic from Van der Pol's identity at odd arguments

Source: https://mathoverflow.net/questions/372476 (2020).
Credit: @yhay81

Touchard's form of Van der Pol's recurrence for the sum of divisors `σ(n)` shows that an odd
perfect number `n` is a root of the quartic
`f(x) = x^4 - x^3 + 12 a₀ x^2 - 60 a₁ x + 60 a₂`, where
`aᵢ = ∑_{k=1}^{(n-1)/2} k^i σ(k) σ(n-k)`. Computations suggested that `f(m) > 0` for every odd
`m > 1`, where the coefficients `aᵢ` are those for `n = m`; that is, `f(m, m) > 0`.

Here `σ` is `ArithmeticFunction.sigma 1`, `a n i` is the sum `aᵢ` for `n`, and `f n x` is the
quartic for `n` evaluated at the integer `x`.
-/

namespace OMA.S_mo_372476

/-- `aᵢ = ∑_{k=1}^{(n-1)/2} k^i σ(k) σ(n-k)`. -/
def a (n i : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 ((n - 1) / 2),
    k ^ i * ArithmeticFunction.sigma 1 k * ArithmeticFunction.sigma 1 (n - k)

/-- The quartic `x^4 - x^3 + 12 a₀ x^2 - 60 a₁ x + 60 a₂` built from `n`. -/
def f (n : ℕ) (x : ℤ) : ℤ :=
  x ^ 4 - x ^ 3 + 12 * (a n 0 : ℤ) * x ^ 2 - 60 * (a n 1 : ℤ) * x + 60 * (a n 2 : ℤ)

/-- For every odd `m > 1`, `f(m, m) > 0`. -/
theorem main : ∀ m : ℕ, Odd m → 1 < m → 0 < f m m := by
  sorry

end OMA.S_mo_372476
