import OMAStatements.S_mo_491048
import Mathlib
open OMA.S_mo_491048

theorem OMA.solution : type_of% @OMA.S_mo_491048.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Unit, inferInstance, fun _ _ => True, ?_, ?_, ?_, ?_⟩
    · intro a b _; exact Subsingleton.elim _ _
    · intro x; exact ⟨(), fun y => iff_of_true trivial (Subsingleton.elim _ _)⟩
    · intro x; exact ⟨(), fun y => iff_of_true trivial (Or.inl trivial)⟩
    · refine ⟨(), fun y => iff_of_true trivial ?_⟩
      rintro ⟨e, h⟩; exact False.elim (h () trivial)
  · intro D r h
    refine ⟨?_, h.2.2.1⟩
    intro x
    obtain ⟨s, hs⟩ := h.2.1 x
    exact ⟨s, (hs x).2 rfl⟩
  · intro D r h he
    obtain ⟨s, hs⟩ := h.2.2.2
    have hn : ¬ r s s := fun hp => (hs s).1 hp he hp
    exact hn ((hs s).2 (fun _ => hn))
