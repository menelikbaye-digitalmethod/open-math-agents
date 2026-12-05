import OMAStatements.S_mo_466308
import Mathlib
open OMA.S_mo_466308
private theorem transport {α : Type*} (A : α → α → Prop) (m : Mode)
    (b : Bool) (e p : Equiv.Perm α) :
    HasIdentity (fun i j => A (e i) (e j)) m b p ↔
      HasIdentity A m b (e * p * e⁻¹) := by
  unfold HasIdentity
  constructor
  · intro h i j
    have h' := h (e.symm i) (e.symm j)
    cases m <;> cases b <;> simpa [action, Equiv.Perm.mul_apply] using h'
  · intro h i j
    have h' := h (e i) (e j)
    cases m <;> cases b <;> simpa [action, Equiv.Perm.mul_apply] using h'

theorem OMA.solution : type_of% @OMA.S_mo_466308.main := by
  intro n A m b
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e * Fin.revPerm * e⁻¹, Equiv.Perm.cycleType_conj, (transport A m b e Fin.revPerm).mp he⟩
  · rintro ⟨p, hp, h⟩
    have hc : IsConj (Fin.revPerm : Equiv.Perm (Fin n)) p :=
      Equiv.Perm.isConj_iff_cycleType_eq.mpr hp.symm
    obtain ⟨e, he⟩ := isConj_iff.mp hc
    refine ⟨e, (transport A m b e Fin.revPerm).mpr ?_⟩
    simpa [he] using h
