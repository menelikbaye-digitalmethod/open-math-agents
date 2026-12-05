import Mathlib

/-!
# A236484: Primes p with p + 2, prime(p) + 2, prime(prime(p)) + 2, prime(prime(prime(p))) + 2, prime(prime(prime(prime(p)))) + 2 all prime.

Source: https://oeis.org/A236484
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236484 (Zhi-Wei Sun, Jan 27 2014): By the general
conjecture in A236481, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 2371709, 3406727, 8890667, 45809639, 57219497, 58674437,
  73793831, 78934589, 159935561, 207223409, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a236484

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a term of A236484. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (pr p + 2).Prime ∧ (pr (pr p) + 2).Prime ∧
    (pr (pr (pr p)) + 2).Prime ∧ (pr (pr (pr (pr p))) + 2).Prime

/-- The conjecture recorded in A236484. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a236484
