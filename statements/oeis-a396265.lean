import Mathlib

/-!
# A396265: A126706 \ {12, 24} is contained in A396265

Source: https://oeis.org/A396265

Credit: @max-otc

Conjecture: every positive integer that is neither squarefree nor a prime power, other than 12 and 24, is a term of A396265.
Here A396265 is the set of k such that there is r with 0 < r < k, gcd(r,k) > 1, rad(r) not dividing k, and rad(r+m*k) dividing k for some m ≥ 0.
Conventions: rad n is the product of the prime factors of n. r ranges over positive integers, and m over naturals, as in the comment on A396265.
-/

namespace OMA.S_oeis_a396265

/-- The squarefree kernel (radical) of n: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- k is a term of A396265. -/
def InA396265 (k : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r < k ∧ 1 < Nat.gcd r k ∧ ¬ (rad r ∣ k) ∧
    ∃ m : ℕ, rad (r + m * k) ∣ k

theorem main : ∀ k : ℕ, 0 < k → ¬ Squarefree k → ¬ IsPrimePow k →
    k ≠ 12 → k ≠ 24 → InA396265 k := by
  sorry

end OMA.S_oeis_a396265
