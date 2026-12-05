import OMAStatements.S_mo_349309
import Mathlib
open OMA.S_mo_349309

theorem OMA.solution : type_of% @OMA.S_mo_349309.main := by
  intro C H dag inv ⟨obj, sur, ⟨E⟩⟩
  obtain ⟨X,hX⟩ := sur 1
  obtain ⟨Y,hY⟩ := sur 2
  have e : Stoch (obj X) (obj Y) ≃ Stoch (obj Y) (obj X) :=
    (E X Y).symm.trans ((Equiv.mk dag dag (fun f => inv f) (fun f => inv f)).trans (E Y X))
  rw [hX,hY] at e
  have uniq (f g : Stoch 2 1) : f = g := by
    apply Subtype.ext
    ext i j
    fin_cases i
    have h := f.property.2 j
    have k := g.property.2 j
    simp at h k
    exact h.trans k.symm
  let d (i : Fin 2) : Stoch 1 2 := ⟨fun j _ => if j = i then 1 else 0, by
    constructor
    · intro j k; by_cases h : j = i <;> simp [h]
    · intro j; simp⟩
  have h := e.injective (uniq (e (d 0)) (e (d 1)))
  have k := congrArg (fun f : Stoch 1 2 => f.val 0 0) h
  norm_num [d] at k
