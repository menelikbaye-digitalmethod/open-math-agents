import Mathlib

/-!
# Can two integers have the same value of the Lagarias ratio?

Source: https://mathoverflow.net/questions/401719
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (მამუკა ჯიბლაძე, MathOverflow 401719, 2021). For `n ≥ 2` let
`L(n) = (σ(n) - H_n) / (exp(H_n) log(H_n))`, where `σ` is the sum of divisors and `H_n` is the
`n`-th harmonic number. By Lagarias, the Riemann hypothesis is equivalent to `L(n) ≤ 1` for all
`n ≥ 2`, and `limsup L(n) ≥ 1`. The asker studies the least sequence `a₁ = 2, a₂, …` along which
`L` is nondecreasing, observes that `L(12) ≈ 0.98724` and that the first colossally abundant number
`C_k` with a larger value is `C₅₈ ≈ 5.946 · 10⁷⁶`, and asks: is `L(C_k)` increasing from `C₂₉` on;
is `2, 4, 6, 12, C₅₈, C₅₉, …` the least such sequence; is `C₅₈` the least `n` with `L(n) > L(12)`;
can there be `m ≠ n` with `L(m) = L(n)`; and how can this be checked by computer?

Formalized here: the fourth question. `main` states that `L` is injective on the integers `n ≥ 2`. A
disproof is a pair `m ≠ n`, both at least `2`, with `L(m) = L(n)`.

For `m ≠ n` the difference `H_n - H_m` is a nonzero rational, so `L(m) = L(n)` would mean
`exp(H_n - H_m) = q · log(H_m) / log(H_n)` for a rational `q`; Schanuel's conjecture rules this out,
but no unconditional proof is known. The other questions are finite computations, or are settled
numerically: a high-precision computation gives `L(C₂₆₀) ≈ 0.9967777 > L(C₂₆₁) ≈ 0.9967740`, so
`L(C_k)` does not keep increasing from `C₂₉` on.

Conventions:
* `σ(n)` is `ArithmeticFunction.sigma 1 n` and `H_n` is `harmonic n`, a rational number cast to `ℝ`.
* `L(n)` is defined for every `n`, but `main` only compares values at `n ≥ 2`, where `H_n > 1` and
  the denominator is positive.
-/

namespace OMA.S_mo_401719

/-- `L(n) = (σ(n) - H_n) / (exp(H_n) log(H_n))`, with `σ` the sum of divisors and `H_n` the `n`-th
harmonic number. -/
noncomputable def L (n : ℕ) : ℝ :=
  (((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) - (harmonic n : ℝ)) /
    (Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ))

/-- Distinct integers `m, n ≥ 2` have distinct values `L(m) ≠ L(n)`. -/
theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → L m = L n → m = n := by
  sorry

end OMA.S_mo_401719
