import OMAStatements.S_mo_306694
import Mathlib

open OMA.S_mo_306694

namespace M1_306694

instance instDecHasLength (a b n : ℕ) : Decidable (HasLength a b n) := by
  unfold HasLength; infer_instance

lemma key : ∀ j : Fin 5, (0 < recB j ∧ recB j < recA j ∧ HasLength (recA j) (recB j) (j + 2)) ∧
    (∀ a < recA j, ∀ b < a, 0 < b → ¬ HasLength a b (j + 2)) ∧
    (∀ b < recB j, 0 < b → ¬ HasLength (recA j) b (j + 2)) := by
  decide

end M1_306694

theorem OMA.solution : type_of% @OMA.S_mo_306694.main := by
  intro j
  obtain ⟨h1, h2, h3⟩ := M1_306694.key j
  refine ⟨⟨⟨recB j, h1⟩, ?_⟩, ⟨h1, ?_⟩⟩
  · rintro a ⟨b, hb0, hba, hl⟩
    by_contra h
    exact h2 a (by omega) b hba hb0 hl
  · rintro b ⟨hb0, hba, hl⟩
    by_contra h
    exact h3 b (by omega) hb0 hl
