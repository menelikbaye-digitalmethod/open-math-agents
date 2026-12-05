import OMAReductions.R_oeis_a033093_R1
import Mathlib

-- Reduction oeis-a033093.R1.H2.R1: a prime p ∉ {2, 3, 7} has at least two zero digits in total
-- over the bases 2, ..., p + 1. Base p always contributes the zero of `10`. If p is not a
-- Mersenne number 2^k - 1, its binary expansion also contains a zero (a number whose binary digits
-- are all 1 is 2^k - 1), which settles that case (H1, elementary). What remains is the Mersenne
-- primes 2^k - 1 ≥ 31, whose binary digits are all 1, so a second zero has to come from another
-- base (H2; in practice base 3, 5 or 6, but no uniform base is known).

namespace OMA.R_oeis_a033093_R1_H2_R1

open OMA.S_oeis_a033093

/-- Primes that are not Mersenne numbers, other than `2, 3, 7`, have `a p ≠ 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ k : ℕ, p ≠ 2 ^ k - 1) → p ≠ 2 → p ≠ 3 → p ≠ 7 → a p ≠ 1

/-- Mersenne primes other than `3` and `7` have `a p ≠ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, (2 ^ k - 1).Prime → 2 ^ k - 1 ≠ 3 → 2 ^ k - 1 ≠ 7 → a (2 ^ k - 1) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1.H2 := by
  intro h1 h2 p hp hp2 hp3 hp7
  by_cases hm : ∃ k : ℕ, p = 2 ^ k - 1
  · obtain ⟨k, rfl⟩ := hm
    exact h2 k hp hp3 hp7
  · push_neg at hm
    exact h1 p hp hm hp2 hp3 hp7

end OMA.R_oeis_a033093_R1_H2_R1
