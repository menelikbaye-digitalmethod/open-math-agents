import Mathlib

/-!
# A235914: Odd primes p = 2*m + 1 with m*(m-1) - prime(m) and m*(m+1) - prime(m) both prime.

Source: https://oeis.org/A235914
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235914 (Zhi-Wei Sun, Jan 16 2014): By the conjecture
in A235912, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 13, 17, 23, 29, 31, 43, 73, 89, 181, 229, 313, 367, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* Subtractions are truncated natural-number subtractions; whenever a difference would be negative
  the truncated value 0 is not prime, in agreement with the intended reading (a negative number is
  not a prime).
* An odd prime p = 2*m + 1 is a prime p for which such an m exists (m >= 1 automatically).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a235914

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a term of A235914. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ m : ℕ, p = 2 * m + 1 ∧ (m * (m - 1) - pr m).Prime ∧ (m * (m + 1) - pr m).Prime

/-- The conjecture recorded in A235914. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a235914
