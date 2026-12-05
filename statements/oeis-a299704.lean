import Mathlib

/-!
# A299704: List of primes prime(r) such that prime(r)-prime(r-1)=30, prime(r-1)-prime(r-2)=8 and prime(r-2)-prime(r-3)=6.

Source: https://oeis.org/A299704
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A299704 (David James Sycamore, Feb 17 2018):
Conjecture: Sequence has infinitely many terms.

Conventions:
* The sequence has offset 1 (data 4327, 91621, 111697, 123001, 190027, 240997, 243517, 244291,
  300277, 309667, 315937, 317827, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The differences are written without subtraction; r >= 4 so that prime(r-3) is defined.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a299704

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a term of A299704. -/
def T (p : ℕ) : Prop :=
  ∃ r : ℕ, 4 ≤ r ∧ p = pr r ∧ pr r = pr (r - 1) + 30 ∧ pr (r - 1) = pr (r - 2) + 8 ∧
    pr (r - 2) = pr (r - 3) + 6

/-- The conjecture recorded in A299704. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a299704
