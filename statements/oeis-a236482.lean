import Mathlib

/-!
# A236482: Primes p with p + 2, prime(p) + 2, prime(prime(p)) + 2 and prime(prime(prime(p))) + 2 all prime.

Source: https://oeis.org/A236482
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236482 (Zhi-Wei Sun, Jan 26 2014): According to the
general conjecture in A236481, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 41609, 1119047, 1928621, 2348579, 2371709, 3406727, 4098569,
  4204817, 4438997, 5561819, 6161159, 6293297, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a236482

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a term of A236482. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (pr p + 2).Prime ∧ (pr (pr p) + 2).Prime ∧
    (pr (pr (pr p)) + 2).Prime

/-- The conjecture recorded in A236482. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a236482
