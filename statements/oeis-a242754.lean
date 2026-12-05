import Mathlib

/-!
# A242754: Positive integers k such that k*p == 1 (mod prime(k)) for some prime p < prime(k).

Source: https://oeis.org/A242754
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A242754 (Zhi-Wei Sun, May 22 2014): According to the
conjecture in A242753, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 2, 3, 4, 6, 7, 10, 11, 13, 17, 18, 21, 31, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* k*p == 1 (mod prime(k)) is the Mathlib congruence `Nat.ModEq`.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a242754

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- k is a term of A242754. -/
def T (k : ℕ) : Prop :=
  0 < k ∧ ∃ p : ℕ, p.Prime ∧ p < pr k ∧ k * p ≡ 1 [MOD pr k]

/-- The conjecture recorded in A242754. -/
theorem main : Set.Infinite {k : ℕ | T k} := by
  sorry

end OMA.S_oeis_a242754
