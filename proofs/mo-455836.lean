import OMAStatements.S_mo_455836
import Mathlib
open OMA.S_mo_455836
 theorem OMA.solution : type_of% @OMA.S_mo_455836.main := by
  intro X Y _ _ y
  constructor
  · intro f
    exact ⟨⟨⟨Sum.elim f (fun _ => y), continuous_sum_dom.mpr ⟨f.continuous, continuous_const⟩⟩, rfl⟩, rfl⟩
  · intro f g
    constructor
    · rintro ⟨H, _⟩
      exact ⟨H.compContinuousMap ⟨Sum.inl, continuous_inl⟩⟩
    · rintro ⟨H⟩
      let F : C(unitInterval × (X ⊕ Unit),Y) := ⟨(Sum.elim H (fun _ => y)) ∘ Homeomorph.prodSumDistrib, (continuous_sum_dom.mpr ⟨(by simpa using H.continuous), (by fun_prop)⟩).comp Homeomorph.prodSumDistrib.continuous⟩
      refine ⟨⟨F, ?_, ?_⟩, fun _ => rfl⟩
      · rintro (x | ⟨⟩)
        · exact H.map_zero_left x
        · exact f.property.symm
      · rintro (x | ⟨⟩)
        · exact H.map_one_left x
        · exact g.property.symm
