import OMAStatements.S_mo_262462
import Mathlib
open OMA.S_mo_262462
theorem OMA.solution : type_of% @OMA.S_mo_262462.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, _, hf⟩ := h Unit Unit Unit (fun _ _ => False) (fun _ _ => False) () () (by intro x hx; exact False.elim hx)
    exact hf
  · intro h
    have hv := h Unit Bool Unit (fun _ _ => True) (fun _ _ => True) () false ⟨(), (by intro x _; cases x; rfl), trivial⟩ true trivial
    cases hv
  · intro B A k x y h
    obtain ⟨a, hx, hy⟩ := h
    exact hy x hx
