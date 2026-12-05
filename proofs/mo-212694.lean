import OMAStatements.S_mo_212694
import Mathlib

open OMA.S_mo_212694

theorem OMA.solution : type_of% @OMA.S_mo_212694.main := by
  intro M inst pole
  refine ⟨fun A => { rel := fun x y => x.val = y.val ∨ x.val * y.val ∈ pole
                     refl := fun x => Or.inl rfl
                     symm := ?_ }, ?_, ?_⟩
  · intro x y h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mul_comm x.val y.val ▸ h)
  · intro A x y h
    exact ⟨fun p => p.elim (fun e => (h (Subtype.ext e)).elim) id, Or.inr⟩
  · intro A B x y u v hx hy
    change (x.val = y.val ∨ x.val * y.val ∈ pole) ↔ (u.val = v.val ∨ u.val * v.val ∈ pole)
    rw [hx, hy]
