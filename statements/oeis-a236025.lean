import Mathlib

/-!
# OEIS A236025: the delta-deviation from primality separates composite numbers

Source: https://oeis.org/A236025 (OEIS Foundation, CC BY-SA 4.0). See also A236022.

The delta-deviation from primality is `δ(n) = (n + 1)^(1/2) - σ(n)^(1/τ(n))`, where `σ(n)`
(A000203) is the sum and `τ(n)` (A000005) the number of divisors of `n`. A236025 lists the
composite numbers sorted by increasing `δ`: 4, 6, 9, 8, 10, 14, 15, 12, 25, 16, 21, 22, ...

Conjecture (COMMENT section of the entry): every natural number `n` has a unique value of
`δ(n)`.

Conventions.
* The conjecture cannot be meant literally for every natural number: `δ(p) = 0` for every prime
  `p` (as the entry notes). The sequence sorts the composite numbers, so the conjecture is read as:
  distinct composite numbers have distinct values of `δ`. This is what makes the sorted order of
  the sequence well defined.
* A composite number is an `n > 1` that is not prime.
* Powers with real exponents are `Real.rpow`; `(n + 1)^(1/2)` is `Real.sqrt (n + 1)`.
* Checked numerically outside Lean: sorting the composite numbers up to `200000` by this `δ` gives
  the 66 data terms of the entry as its first 66 entries, with no ties among those composites.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_oeis_a236025

/-- The delta-deviation from primality `δ(n) = (n + 1)^(1/2) - σ(n)^(1/τ(n))`. -/
noncomputable def delta (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + 1) -
    (ArithmeticFunction.sigma 1 n : ℝ) ^ ((1 : ℝ) / (n.divisors.card : ℝ))

/-- The conjecture in A236025: no two distinct composite numbers have the same value of `δ`. -/
theorem main :
    ∀ m n : ℕ, 1 < m → ¬ m.Prime → 1 < n → ¬ n.Prime → delta m = delta n → m = n := by
  sorry

end OMA.S_oeis_a236025
