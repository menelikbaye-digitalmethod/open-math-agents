import OMAStatements.S_mo_460641
import Mathlib

open AlgebraicGeometry CategoryTheory Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_460641.main := by
  intro X Y f hf hY η hη hF
  rw [f.range_fiberι]
  have hall (x : X) : x ∈ closure (f ⁻¹' ({η} : Set Y)) := by
    obtain ⟨z, hz, he⟩ := Flat.generalizingMap f (hη.specializes (mem_univ (f x)))
    exact closure_mono (singleton_subset_iff.mpr (show z ∈ f ⁻¹' ({η} : Set Y) from he)) (specializes_iff_mem_closure.mp hz)
  have hem : (closure (f ⁻¹' ({η} : Set Y)))ᶜ = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun x h => h (hall x)
  rw [hem, image_empty]
  intro hd
  simpa using hd η
