import OMAStatements.S_mo_514710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_514710.main := by
  constructor
  · intro p
    refine ⟨{u : Unit // p}, ?_⟩
    apply propext
    simp
  · intro h
    obtain ⟨I, hI⟩ := h ({true} : Set Bool)
    have ht : true ∈ (⨆ (_ : I), (⊤ : Set Bool)) := by
      rw [← hI]
      simp
    have hex : Nonempty I := by
      simpa using ht
    obtain ⟨i⟩ := hex
    have hf : false ∈ (⨆ (_ : I), (⊤ : Set Bool)) := by
      exact (le_iSup (fun _ : I => (⊤ : Set Bool)) i) (by trivial)
    rw [← hI] at hf
    simpa using hf
