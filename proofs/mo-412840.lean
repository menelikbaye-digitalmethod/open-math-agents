import OMAStatements.S_mo_412840
import Mathlib

open OMA.S_mo_412840

theorem OMA.solution : type_of% @OMA.S_mo_412840.main := by
  intro h
  have hp : IsProperMap (fun _ : Bool => ()) := continuous_const.isProperMap
  have hj := (h Bool Unit (fun _ => ()) continuous_const).mp hp
  have := hj Bool (fun i => {i}) (fun i => isOpen_discrete _)
  have hl : () ∈ ⋃₀ {U : Set Unit | IsOpen U ∧ (fun _ : Bool => ()) ⁻¹' U ⊆ ⋃ i, {i}} := by
    refine ⟨Set.univ, ⟨isOpen_univ, ?_⟩, Set.mem_univ _⟩
    intro b _
    exact Set.mem_iUnion.mpr ⟨b, rfl⟩
  rw [this] at hl
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hl
  obtain ⟨U, ⟨_, hU⟩, hxU⟩ := hi
  have : (!i) ∈ ({i} : Set Bool) := hU (show () ∈ U from hxU)
  simp at this

