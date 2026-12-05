import Mathlib

namespace OMA.S_oeis_a329423

/-- A prime label moves left, while a nonprime label moves right. -/
def nextPosition (i d : ℕ) : ℕ :=
  if d.Prime then i - d else i + d

/-- A candidate label must be unused and lead to a positive unvisited position.
The initial label 1 is prescribed separately. -/
def available (position label : ℕ → ℕ) (t d : ℕ) : Prop :=
  1 < d ∧ (∀ s < t, label s ≠ d) ∧
    0 < nextPosition (position t) d ∧
    ∀ s ≤ t, position s ≠ nextPosition (position t) d

/-- At each step after the first, choose the largest available prime or,
if there is no such prime, the smallest available composite. -/
def greedyChoice (position label : ℕ → ℕ) (t : ℕ) : Prop :=
  available position label t (label t) ∧
    if (label t).Prime then
      ∀ d, available position label t d → d.Prime → d ≤ label t
    else
      (∀ d, available position label t d → ¬d.Prime) ∧
      ∀ d, available position label t d → label t ≤ d

/-- The walk defining OEIS A329423 covers every positive position, and its
labels form a permutation of the positive integers. -/
theorem main :
    ∃ position label : ℕ → ℕ,
      position 0 = 1 ∧ label 0 = 1 ∧
      (∀ t, position (t + 1) = nextPosition (position t) (label t)) ∧
      (∀ t, greedyChoice position label (t + 1)) ∧
      (∀ i : ℕ, 0 < i → ∃ t, position t = i) ∧
      (∀ d : ℕ, 0 < d → ∃ t, label t = d) := by
  sorry

end OMA.S_oeis_a329423
