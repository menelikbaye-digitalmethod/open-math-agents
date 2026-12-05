import Mathlib

/-!
# A382485: a(n) = ceiling(n/d^2) where d is the largest divisor of n not exceeding sqrt(n)

Source: https://oeis.org/A382485

For `n ≥ 1`, let `d` be the largest divisor of `n` with `d ≤ √n`, and set `a(n) = ⌈n / d^2⌉`.
Conjecture (OEIS A382485): there exists a positive constant `k` (approximately `1.2`) such that
`a(n)` has average order `k * n / log n`.
-/

namespace OMA.S_oeis_a382485

open Asymptotics Filter

/-- The largest divisor `d` of `n` satisfying `d ^ 2 ≤ n`. -/
noncomputable def largestDivisorLeSqrt (n : ℕ) : ℕ :=
  sSup {d : ℕ | d ∣ n ∧ d ^ 2 ≤ n}

/-- `a n = ⌈n / d^2⌉`, where `d` is the largest divisor of `n` not exceeding `√n` (OEIS A382485). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / ((largestDivisorLeSqrt n : ℝ) ^ 2))

/-- Conjecture (OEIS A382485): there exists a constant `k > 0` such that `a(n)` has average order
`k * n / log n`. Note that replacing the Hardy–Wright averaging convention by `(1 / N) ∑_{n=1}^N a(n)`
scales `k` by a positive constant factor, which is absorbed into the existential quantifier on `k`. -/
theorem main :
    ∃ k : ℝ, 0 < k ∧
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / (N : ℝ)) ~[atTop]
        fun N : ℕ => k * (N : ℝ) / Real.log (N : ℝ) := by
  sorry

end OMA.S_oeis_a382485
