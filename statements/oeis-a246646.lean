import Mathlib.Data.Finset.Defs

/-!
# OEIS A246646: coverage of the sieved Collatz table

Source: https://oeis.org/A246646
Credit: @gjervis-max

Rows are indexed from one. The column index in this file is the number of
iterations from the seed, so it is one less than the column in the OEIS table.
The first row consists of 2 and 1. Every later row includes the first value
that has already occurred in an earlier row, and stops there.
-/

namespace OMA.S_oeis_a246646

/-- The Terras Collatz map used in A246646. -/
def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The value reached after `k` applications of the map from `x`. -/
def orbit (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => step (orbit x k)

/-- The cell at the given row and iteration count exists and contains `x`. -/
def HasValue (seed length : ℕ → ℕ) (x : ℕ) (cell : ℕ × ℕ) : Prop :=
  0 < cell.1 ∧ cell.2 < length cell.1 ∧ orbit (seed cell.1) cell.2 = x

/-- The value `x` occurs before row `r`. -/
def Earlier (seed length : ℕ → ℕ) (r x : ℕ) : Prop :=
  ∃ cell : ℕ × ℕ, cell.1 < r ∧ HasValue seed length x cell

/-- The first row is fixed. Each later row starts at the least unused positive
integer and ends at the first value found in an earlier row. -/
def IsSievedTable (seed length : ℕ → ℕ) : Prop :=
  seed 1 = 2 ∧ length 1 = 2 ∧
    ∀ r : ℕ, 1 < r →
      0 < seed r ∧ ¬ Earlier seed length r (seed r) ∧
      (∀ x : ℕ, 0 < x → ¬ Earlier seed length r x → seed r ≤ x) ∧
      1 < length r ∧
      Earlier seed length r (orbit (seed r) (length r - 1)) ∧
      (∀ k : ℕ, k + 1 < length r → ¬ Earlier seed length r (orbit (seed r) k))

/-- Every positive integer appears, and a later row's terminal value has
exactly two occurrences in the table. -/
theorem main : ∃ seed length : ℕ → ℕ, IsSievedTable seed length ∧
    (∀ x : ℕ, 0 < x → ∃ cell : ℕ × ℕ, HasValue seed length x cell) ∧
    (∀ r : ℕ, 1 < r →
      ∃ first second : ℕ × ℕ, first ≠ second ∧
        ∀ cell : ℕ × ℕ,
          HasValue seed length (orbit (seed r) (length r - 1)) cell ↔
            cell = first ∨ cell = second) := by
  sorry

end OMA.S_oeis_a246646
