import Mathlib

/-!
# A291657: Primes p such that p is a primitive root modulo prime(p).

Source: https://oeis.org/A291657
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A291657 (Zhi-Wei Sun, Aug 28 2017): The conjecture in
A291615 implies that the current sequence has infinitely many terms.

Conventions:
* The sequence has offset 1 (data 2, 3, 7, 11, 13, 41, 71, 79, 83, 107, 109, 131, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* An integer g is a primitive root modulo a prime P when its residue class has multiplicative
  order P - 1 in `ZMod P` (`orderOf`).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a291657

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a term of A291657. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ orderOf ((p : ℕ) : ZMod (pr p)) = pr p - 1

/-- The conjecture recorded in A291657. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a291657
