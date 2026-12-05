import Mathlib

/-!
# A236509: Primes p with p + 2, p + 6 and prime(p) + 6 all prime.

Source: https://oeis.org/A236509
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236509 (Zhi-Wei Sun, Jan 27 2014): According to the
conjecture in A236508, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 5, 11, 107, 227, 311, 347, 821, 857, 1091, 1607, 1997, 2657,
  ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a236509

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a term of A236509. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (pr p + 6).Prime

/-- The conjecture recorded in A236509. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a236509
