import Mathlib

/-!
# A243901: Positive integers n such that p_{n+i} is a quadratic residue modulo p_{n+j} for any distinct i and j among 0, 1, ..., 6.

Source: https://oeis.org/A243901
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A243901 (Zhi-Wei Sun, Jun 14 2014): Conjecture: For any
integer m > 0, there are infinitely many positive integers n such that p_{n+i} is a quadratic
residue modulo p_{n+j} for any distinct i and j among 0, 1, ..., m.

Conventions:
* The sequence has offset 1 (data 178633, 2355662, 4892172, 5702347, 9256159, 9572343, 13837265,
  15147032, 15429648, 15822376, 16603935, 20925043, ...).
* p_k is the k-th prime with p_1 = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth Nat.Prime 0
  = 2`), p_k is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below is p_k.
* `p_{n+i} is a quadratic residue modulo p_{n+j}` says that the residue class of p_{n+i} is a
  square in `ZMod p_{n+j}` (`IsSquare`); for distinct i, j the two primes are distinct, so this
  class is nonzero.
* The terms of the sequence itself are the n for m = 6.
-/

namespace OMA.S_oeis_a243901

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A243901. -/
theorem main : ∀ m : ℕ, 0 < m → Set.Infinite {n : ℕ | 0 < n ∧ ∀ i j : ℕ, i ≤ m → j ≤ m → i ≠ j →
    IsSquare ((pr (n + i) : ℕ) : ZMod (pr (n + j)))} := by
  sorry

end OMA.S_oeis_a243901
