import Mathlib

namespace OMA.S_arxiv_2302_11067

/-- Move one occupant from each of the adjacent rooms `i` and `i + 1` to the nearest empty
room on its outward side. -/
def Move (s t : ℤ → ℕ) : Prop :=
  ∃ i l r : ℤ,
    0 < s i ∧ 0 < s (i + 1) ∧ l < i ∧ i + 1 < r ∧ s l = 0 ∧ s r = 0 ∧
    (∀ j : ℤ, l < j → j < i → 0 < s j) ∧
    (∀ j : ℤ, i + 1 < j → j < r → 0 < s j) ∧
    ∀ j : ℤ, t j =
      s j - (if j = i ∨ j = i + 1 then 1 else 0) + (if j = l ∨ j = r then 1 else 0)

/-- Theorem 7 of Tanya Khovanova and Rich Wang, *Ending States of a Special Variant
of the Chip-Firing Algorithm* (https://arxiv.org/abs/2302.11067). From a clusteron
occupying at least two consecutive rooms, every reachable terminal state has at most
one occupant per room. The two-room minimum is the hypothesis explained in Section 4. -/
theorem main :
    ∀ (s t : ℤ → ℕ) (a b : ℤ), a < b →
      (∀ j : ℤ, 0 < s j ↔ a ≤ j ∧ j ≤ b) →
      Relation.ReflTransGen Move s t →
      (∀ j : ℤ, t j = 0 ∨ t (j + 1) = 0) →
      ∀ j : ℤ, t j ≤ 1 := by
  sorry

end OMA.S_arxiv_2302_11067
