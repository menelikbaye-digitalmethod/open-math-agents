import Mathlib

/-!
# A102820: Number of primes between 2*prime(n) and 2*prime(n+1)

Source: https://oeis.org/A102820
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

a(n) = number of primes between 2*prime(n) and 2*prime(n+1), where prime(n) is the n-th prime.
Conjecture: The asymptotic proportions of 0's, 1's, ..., k's, ... are 1/3, 2/9, ..., 2^k/3^(k+1), ...
-/

namespace OMA.S_oeis_a102820

open Filter Topology

/-- Number of primes strictly between `2 * prime(n)` and `2 * prime(n + 1)` (0-indexed). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (2 * Nat.nth Nat.Prime n) (2 * Nat.nth Nat.Prime (n + 1))).filter Nat.Prime).card

theorem main :
    ∀ k : ℕ,
      Tendsto
        (fun N : ℕ => (((Finset.range N).filter (fun n => a n = k)).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1))) := by
  sorry

end OMA.S_oeis_a102820
