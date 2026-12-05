import Mathlib

namespace OMA.S_mo_242388

abbrev Assignment (n : ℕ) := Fin n → Fin n

def load {n : ℕ} (g : Assignment n) (j : Fin n) : ℕ :=
  Fintype.card {x // g x = j}

def eventCount {n : ℕ} (b k : ℕ) (g : Assignment n) : ℕ :=
  if b ≤ Fintype.card {j // 0 < load g j ∧ k ≤ load g j} then 1 else 0

/-- Maps are indexed from the last transfer back to the first transfer. -/
def destination {n : ℕ} : (i : ℕ) → (Fin i → Assignment n) → Assignment n
  | 0, _ => id
  | i + 1, s => s 0 ∘ destination i (fun j => s j.succ)

/-- Counts for a labeled assignment, computed from the current fiber sizes. -/
def weightedCount {n : ℕ} (b k : ℕ) : ℕ → Assignment n → ℕ
  | 0, g => eventCount b k g
  | i + 1, g => ∑ y : Assignment n, (∏ j, load g (y j)) * weightedCount b k i y

theorem main : ∀ (n i b k : ℕ), 0 < n →
    ((∑ s : Fin i → Assignment n, eventCount b k (destination i s) : ℕ) : ℚ) /
        (Fintype.card (Fin i → Assignment n) : ℚ) =
      (weightedCount (n := n) b k i id : ℚ) / (n : ℚ) ^ (n * i) := by sorry

end OMA.S_mo_242388
