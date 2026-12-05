import OMAReductions.R_oeis_a227908_R1
import Mathlib

-- Reduction oeis-a227908.R1.H2.R1 of the step oeis-a227908.R1.H2 (A227908: Goldbach pairs
-- p + q = 2n with (p-1)^2 + q^2 also prime).
-- Credit: @kernl
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Split the open range n > 643 into a finite kernel-checkable prefix and the open tail

* `H1`: the range `644 ≤ n ≤ 1000000`. A finite statement: for each such n exhibit primes
  p, q with p + q = 2n and (p-1)^2 + q^2 prime. Checkable by a computed witness table
  (Goldbach pairs are verified far beyond 10^6, and the extra prime condition is a finite
  filter on those pairs).
* `H2`: the open tail `n > 1000000`. The hard core, isolated in a single step.
-/

namespace OMA.R_oeis_a227908_R1_H2_R1

/-- The finite range: a computation over 644 ≤ n ≤ 1000000. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 16, 292} : Finset ℕ) → 643 < n → n ≤ 1000000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ∉ ({1, 16, 292} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227908_R1.H2 := by
  intro h1 h2 n hn hset h643
  by_cases h : n ≤ 1000000
  · exact h1 n hn hset h643 h
  · exact h2 n (by omega) hset

end OMA.R_oeis_a227908_R1_H2_R1
