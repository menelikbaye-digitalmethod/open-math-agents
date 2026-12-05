import Mathlib

/-!
# A085450: a(n) is the smallest m > 1 such that m divides Sum_{k=1..m} prime(k)^n.

Source: https://oeis.org/A085450
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A085450 (Farideh Firoozbakht, Aug 14 2003), first
conjecture (Alexander Adamchuk): Conjectures: a(n) exists for all n; a(n) >= 17.

Conventions:
* The sequence has offset 1 (data 23, 19, 25, 2951, 25, 4357, 25, 43, 281525, 269, 25, 37, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* a(n) exists says that some m > 1 divides prime(1)^n + ... + prime(m)^n. Only the first
  conjecture is formalized (the bound a(n) >= 17 is a separate claim). The range is n >= 1 (the
  offset).
-/

namespace OMA.S_oeis_a085450

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A085450. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, pr k ^ n := by
  sorry

end OMA.S_oeis_a085450
