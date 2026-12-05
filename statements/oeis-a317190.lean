import Mathlib

/-!
# OEIS A317190: The main diagonal of an infinite Sudoku-type array

Sources: https://oeis.org/A317190, https://oeis.org/A274528, and https://oeis.org/A269526

Fill cells by increasing r + c, and within each antidiagonal take the
cells with smaller column index first. At each cell take the least
nonnegative value not already used on its row, column, or either diagonal.
The conjecture says the main diagonal is a permutation of the naturals.
-/

namespace OMA.S_oeis_a317190

def Forbidden (a : ℕ → ℕ → ℕ) (r c v : ℕ) : Prop :=
  (∃ s < r, a s c = v) ∨ (∃ t < c, a r t = v) ∨
    (∃ d : ℕ, 0 < d ∧ d ≤ r ∧ d ≤ c ∧ a (r - d) (c - d) = v) ∨
    (∃ d : ℕ, 0 < d ∧ d ≤ c ∧ a (r + d) (c - d) = v)

theorem main :
    ∃ a : ℕ → ℕ → ℕ,
      (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) ∧
      Function.Bijective (fun n : ℕ => a n n) := by
  sorry

end OMA.S_oeis_a317190
