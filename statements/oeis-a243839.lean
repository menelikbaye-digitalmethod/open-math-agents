import Mathlib

/-!
# A243839: Positive integers n such that prime(n+i) is a primitive root modulo prime(n+j) for any distinct i and j among 0, 1, 2, 3.

Source: https://oeis.org/A243839
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A243839 (Zhi-Wei Sun, Jun 12 2014): According to the
general conjecture in A243837, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 8560, 9719, 19228, 20509, 32117, 32352, 44512, 48086, 56967,
  63104, 72233, 72538, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* An integer g is a primitive root modulo a prime P when its residue class has multiplicative
  order P - 1 in `ZMod P` (`orderOf`).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a243839

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- n is a term of A243839. -/
def T (n : ℕ) : Prop :=
  0 < n ∧ ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → i ≠ j →
    orderOf ((pr (n + i) : ℕ) : ZMod (pr (n + j))) = pr (n + j) - 1

/-- The conjecture recorded in A243839. -/
theorem main : Set.Infinite {n : ℕ | T n} := by
  sorry

end OMA.S_oeis_a243839
