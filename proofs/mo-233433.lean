import OMAStatements.S_mo_233433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233433.main := by
  intro u v hu hv
  obtain ⟨i, hi⟩ := hv.2 u hu.1
  obtain ⟨j, hj⟩ := hu.2 v hv.1
  constructor
  · refine ⟨i.length, ?_⟩
    intro p x hp
    refine ⟨i ++ p, ?_, ?_⟩
    · rwa [hi p]
    · simp [Nat.add_comm]
  · refine ⟨j.length, ?_⟩
    intro p x hp
    refine ⟨j ++ p, ?_, ?_⟩
    · rwa [hj p]
    · simp [Nat.add_comm]
