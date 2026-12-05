import Mathlib

/-!
# OEIS A349366: conjectured scale of prime gaps

Source: https://oeis.org/A349366 (OEIS Foundation, CC BY-SA 4.0).

The entry concerns primes counted in intervals whose width is governed by `(log p)^2`.
Its comment records two conjectures: prime gaps are `o((log p)^2)`, but for every
`ε > 0` they are infinitely often larger than `(log p)^(2 - ε)`.

Formalization notes:
* `Nat.nth Nat.Prime n` is the `n`-th prime with zero-based indexing.
* `primeGap n` is the gap from that prime to the next prime.
* The second clause formalizes “infinitely often” as unbounded occurrences along `ℕ`.
-/

namespace OMA.S_oeis_a349366

/-- The gap between consecutive primes. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- Prime gaps are little-o of the squared logarithm, but come within any positive power
saving of that scale infinitely often. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (primeGap n : ℝ) / (Real.log (Nat.nth Nat.Prime n)) ^ 2)
      Filter.atTop (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      (Real.log (Nat.nth Nat.Prime n)) ^ (2 - ε) < (primeGap n : ℝ) := by
  sorry

end OMA.S_oeis_a349366
