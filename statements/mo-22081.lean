import Mathlib

namespace OMA.S_mo_22081

noncomputable def cluster {α : Type*} [Fintype α] (P : Setoid α) (x : α) : Finset α := by
  classical
  exact Finset.univ.filter (P.r x)

noncomputable def overlap {α : Type*} [Fintype α] (P Q : Setoid α) (x : α) : ℚ := by
  classical
  exact ((cluster P x ∩ cluster Q x).card : ℚ) / (cluster P x).card

theorem main : ∀ (α : Type*) [Fintype α],
    ∃ score : Setoid α → Setoid α → ℚ, ∀ P Q,
      score P Q = (if Fintype.card α = 0 then 1 else
        (∑ x, overlap P Q x) / (Fintype.card α : ℚ)) ∧
      0 ≤ score P Q ∧ score P Q ≤ 1 ∧
      ((score P Q = 1 ∧ score Q P = 1) ↔ P = Q) := by
  sorry

end OMA.S_mo_22081
