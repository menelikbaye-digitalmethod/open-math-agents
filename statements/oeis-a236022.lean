import Mathlib

/-!
# OEIS A236022: the gamma-deviation from primality separates composite numbers

Source: https://oeis.org/A236022 (OEIS Foundation, CC BY-SA 4.0). See also A236025.

For `n` with `τ(n) > 1`, the gamma-deviation from primality is
`γ(n) = log₂(n + 1) - log_{τ(n)} σ(n)`, where `σ(n)` (A000203) is the sum and `τ(n)` (A000005)
the number of divisors of `n`. A236022 lists the composite numbers sorted by increasing `γ`:
4, 9, 6, 8, 10, 25, 14, 15, 12, 22, 16, 21, 49, ...

Conjecture (COMMENT section of the entry): every natural number `n` has a unique value of `γ(n)`.

Conventions.
* The conjecture cannot be meant literally for every natural number: `γ(p) = 0` for every prime
  `p` (as the entry notes), and `γ(1)` would be a logarithm to base `τ(1) = 1`. The sequence sorts
  the composite numbers, so the conjecture is read as: distinct composite numbers have distinct
  values of `γ`. This is what makes the sorted order of the sequence well defined.
* A composite number is an `n > 1` that is not prime.
* `log_b x` is `Real.logb b x = log x / log b`.
* Checked numerically outside Lean: sorting the composite numbers up to `200000` by this `γ` gives
  the 63 data terms of the entry as its first 63 entries, with no ties among those composites.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_oeis_a236022

/-- The gamma-deviation from primality `γ(n) = log₂(n + 1) - log_{τ(n)} σ(n)`. -/
noncomputable def gamma (n : ℕ) : ℝ :=
  Real.logb 2 ((n : ℝ) + 1) -
    Real.logb (n.divisors.card : ℝ) (ArithmeticFunction.sigma 1 n : ℝ)

/-- The conjecture in A236022: no two distinct composite numbers have the same value of `γ`. -/
theorem main :
    ∀ m n : ℕ, 1 < m → ¬ m.Prime → 1 < n → ¬ n.Prime → gamma m = gamma n → m = n := by
  sorry

end OMA.S_oeis_a236022
