import OMAStatements.S_mo_285521
import Mathlib

open OMA.S_mo_285521 in
theorem OMA.solution : type_of% @OMA.S_mo_285521.main := fun V A =>
  ⟨{ toFun := fun x => ⟨fun s => {v | x v = s}, fun v => ⟨x v, rfl, fun _ h => h.symm⟩⟩
     invFun := fun P v => (P.2 v).choose
     left_inv := fun x => funext fun v => (⟨x v, rfl, fun _ h => h.symm⟩ : ∃! s, x v = s).choose_spec.1.symm
     right_inv := fun P => Subtype.ext <| funext fun s => Set.ext fun v =>
       ⟨by rintro rfl; exact (P.2 v).choose_spec.1, fun h => ((P.2 v).choose_spec.2 s h).symm⟩ },
   fun _ _ _ => Iff.rfl, fun σ x y => by
    show (∀ s, {v | y v = s} = σ '' {v | x v = s}) ↔ _
    simp only [Equiv.image_eq_preimage_symm]
    exact ⟨fun h => funext fun v => ((Set.ext_iff.1 (h (y v)) v).1 rfl).symm, by rintro rfl s; rfl⟩⟩
