import OMAStatements.S_mo_78829
import Mathlib

open OMA.S_mo_78829

theorem OMA.solution : type_of% @OMA.S_mo_78829.main := by
  refine ⟨fun E ⟨h1, h2⟩ => ?_, ⟨{(0, 1), (1, 2), (2, 0)}, by unfold admissible; decide, rfl⟩⟩
  obtain ⟨y0, hy0⟩ := h2 0
  obtain ⟨y1, hy1⟩ := h2 1
  obtain ⟨y2, hy2⟩ := h2 2
  have hsub : ({(0, y0), (1, y1), (2, y2)} : Finset (Fin 3 × Fin 3)) ⊆ E := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hc : ({(0, y0), (1, y1), (2, y2)} : Finset (Fin 3 × Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp
  have := Finset.card_le_card hsub
  omega
