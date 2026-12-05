import Mathlib

/-!
# A259488: Positive integers k with prime(k)+2 and prime(prime(k))+2 both prime.

Source: https://oeis.org/A259488
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A259488 (Zhi-Wei Sun, Jun 28 2015): This implies that
the current sequence has infinitely many terms.

Conventions:
* The sequence has offset 1 (data 2, 3, 7, 13, 296, 343, 395, 405, 408, 463, 469, 473, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a259488

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- k is a term of A259488. -/
def T (k : ℕ) : Prop :=
  0 < k ∧ (pr k + 2).Prime ∧ (pr (pr k) + 2).Prime

/-- The conjecture recorded in A259488. -/
theorem main : Set.Infinite {k : ℕ | T k} := by
  sorry

end OMA.S_oeis_a259488
