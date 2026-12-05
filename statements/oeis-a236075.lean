import Mathlib

/-!
# A236075: Odd primes p with prime(2*p) - 2*prime(p) and prime(p) - 2*prime((p-1)/2) both prime.

Source: https://oeis.org/A236075
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236075 (Zhi-Wei Sun, Jan 19 2014): By the conjecture
in A236074, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 5, 29, 79, 101, 103, 109, 353, 487, 821, 1367, 1811, 2111, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* Subtractions are truncated natural-number subtractions; whenever a difference would be negative
  the truncated value 0 is not prime, in agreement with the intended reading (a negative number is
  not a prime).
* (p-1)/2 is an exact division for odd p.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a236075

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a term of A236075. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ (pr (2 * p) - 2 * pr p).Prime ∧ (pr p - 2 * pr ((p - 1) / 2)).Prime

/-- The conjecture recorded in A236075. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a236075
