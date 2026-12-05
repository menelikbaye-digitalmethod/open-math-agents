import Mathlib

/-!
# A399908: The first entry and least omitted value in greedy quasi-barrycades

Source: https://oeis.org/A399908
Least omitted values: https://oeis.org/A399907
Construction: https://arxiv.org/abs/2609.18476
Credit: @retiredrats

Use the cutoff in the OEIS statement: row four in one-based indexing.
-/

namespace OMA.S_oeis_a399908

/-- The sum of the first k entries of row r. -/
def partialSum (rows : ℕ → ℕ → ℕ) (r k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, rows r j

/-- A new term is positive, unused in this row, and avoids all earlier
nonempty partial sums. -/
def allowed (rows : ℕ → ℕ → ℕ) (r k m : ℕ) : Prop :=
  0 < m ∧ (∀ j < k, rows r j ≠ m) ∧
    ∀ s < r, ∀ j : ℕ, 0 < j →
      partialSum rows r k + m ≠ partialSum rows s j

def greedy (rows : ℕ → ℕ → ℕ) : Prop :=
  ∀ r k, IsLeast {m : ℕ | allowed rows r k m} (rows r k)

/-- From row four onward, the first term is one greater than the least omitted
positive integer. The rows and their entries are indexed from zero. -/
theorem main :
    ∃ rows : ℕ → ℕ → ℕ, greedy rows ∧
      ∀ r : ℕ, 3 ≤ r →
        ∃ m : ℕ, IsLeast {v : ℕ | 0 < v ∧ v ∉ Set.range (rows r)} m ∧
          rows r 0 = m + 1 := by
  sorry

end OMA.S_oeis_a399908
