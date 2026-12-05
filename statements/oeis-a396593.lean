import Mathlib

namespace OMA.S_oeis_a396593

/-- The Gilbreath difference array with zero-based columns. Column 0
starts with 2 and column 1 starts with 3. -/
noncomputable def diff : ℕ → ℕ → ℕ
  | 0, n => Nat.nth Nat.Prime n
  | k + 1, n => (diff k n - diff k (n + 1)) + (diff k (n + 1) - diff k n)

/-- Under Gilbreath's conjecture, the second column after the initial row
contains only 0 and 2. On any adjacent 0-or-2 inputs the update is XOR,
with 2 representing the bit 1. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → diff k 0 = 1) →
      (∀ k : ℕ, 1 ≤ k → diff k 1 = 0 ∨ diff k 1 = 2) ∧
      (∀ k n : ℕ, (diff k n = 0 ∨ diff k n = 2) →
        (diff k (n + 1) = 0 ∨ diff k (n + 1) = 2) →
          diff (k + 1) n = (diff k n + diff k (n + 1)) % 4) := by
  sorry

end OMA.S_oeis_a396593
