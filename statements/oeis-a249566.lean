import Mathlib

/-!
# A249566: Numbers n such that A182134(n) = 4, i.e., there exist exactly four primes p with prime(n) < p < prime(n)^(1+1/n).

Source: https://oeis.org/A249566
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A249566 (Robert Price, Nov 01 2014), Farideh
Firoozbakht, Nov 01 2014: Conjecture: The sequence is infinite.

Conventions:
* The sequence has offset 1 (data 17, 19, 24, 26, 32, 33, 35, 36, 37, 38, 40, 42, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The primes p with prime(n) < p < prime(n)^(1+1/n) are compared in the real numbers, with the
  real power `(prime(n) : ℝ) ^ (1 + 1 / (n : ℝ))`; `Set.ncard` counts them (the set is finite).
  The terms are positive integers n.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a249566

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- n is a term of A249566. -/
def T (n : ℕ) : Prop :=
  0 < n ∧ Set.ncard {p : ℕ | p.Prime ∧ pr n < p ∧ (p : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))} = 4

/-- The conjecture recorded in A249566. -/
theorem main : Set.Infinite {n : ℕ | T n} := by
  sorry

end OMA.S_oeis_a249566
