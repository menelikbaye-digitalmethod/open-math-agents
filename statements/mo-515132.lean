import Mathlib

/-!
# Prime entries on the axes and diagonals of the Ulam spiral

Marco Ripà asks whether the prime-axis sum divides the prime-diagonal product exactly
at radii 18 and 19. A positive answer also gives the finiteness asked about in the post.

[MathOverflow question 515132](https://mathoverflow.net/questions/515132)

Credit: @caprest
-/

namespace OMA.S_mo_515132

open scoped BigOperators

/-- The four entries on the central row and column in ring `k ≥ 1`. -/
def axisEntries (k : ℕ) : Finset ℕ :=
  {4 * k ^ 2 - 3 * k + 1, 4 * k ^ 2 - k + 1,
   4 * k ^ 2 + k + 1, 4 * k ^ 2 + 3 * k + 1}

/-- The four corner entries in ring `k ≥ 1`, one on each diagonal ray. -/
def diagonalEntries (k : ℕ) : Finset ℕ :=
  {4 * k ^ 2 - 2 * k + 1, 4 * k ^ 2 + 1,
   4 * k ^ 2 + 2 * k + 1, 4 * k ^ 2 + 4 * k + 1}

def axisPrimeSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ((axisEntries k).filter Nat.Prime).sum id

def diagonalPrimeProduct (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ((diagonalEntries k).filter Nat.Prime).prod id

theorem main :
    ∀ n : ℕ, 0 < n → (axisPrimeSum n ∣ diagonalPrimeProduct n ↔ n = 18 ∨ n = 19) := by
  sorry

end OMA.S_mo_515132
