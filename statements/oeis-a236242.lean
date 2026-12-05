import Mathlib

/-!
# A236242: Numbers m with C(2*m, m) + prime(m) prime, where C(2*m, m) = (2*m)!/(m!)^2.

Source: https://oeis.org/A236242
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236242 (Zhi-Wei Sun, Jan 20 2014): According to the
conjecture in A236241, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 5, 6, 7, 8, 12, 13, 19, 69, 91, 102, 116, 119, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* C(2*m, m) is `Nat.centralBinom m`. The terms are positive integers (prime(m) is defined for m >=
  1).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a236242

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- m is a term of A236242. -/
def T (m : ℕ) : Prop :=
  0 < m ∧ (Nat.centralBinom m + pr m).Prime

/-- The conjecture recorded in A236242. -/
theorem main : Set.Infinite {m : ℕ | T m} := by
  sorry

end OMA.S_oeis_a236242
