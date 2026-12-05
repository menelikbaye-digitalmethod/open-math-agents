import Mathlib

/-!
# The alternating three-digit block sum of a power

Source: Pieter Post, OEIS A390112, October 25, 2025.
https://oeis.org/A390112

The entry conjectures the existence of an exponent at least two for every
nonnegative input except the positive powers of 1000. The sequence has
offset zero and gives the value two at both zero and one.
-/

namespace OMA.S_oeis_a390112

/-- The signed sum of blocks from least to most significant. -/
def alternating : List ℕ → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) - alternating ds

/-- Absolute alternating sum of the base-1000 digits of a number. -/
def blockSum (m : ℕ) : ℕ := (alternating (Nat.digits 1000 m)).natAbs

theorem main : ∀ n : ℕ, (∀ k : ℕ, 0 < k → n ≠ 1000 ^ k) →
    ∃ b : ℕ, 2 ≤ b ∧ blockSum (n ^ b) = n := by
  sorry

end OMA.S_oeis_a390112
