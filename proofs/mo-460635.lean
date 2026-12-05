import OMAStatements.S_mo_460635
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_460635

theorem OMA.solution : type_of% @OMA.S_mo_460635.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h Unit Unit Unit empty (identity Unit) with ⟨L, k, _, _⟩
    exact Empty.elim (k ()).1.1
  · intro h
    rcases h Unit Unit Unit empty (identity Unit) with ⟨L, k, _, _⟩
    exact Empty.elim (k ()).1.2
  · intro C _ _ _ S X Y Z l r PiR PiL hR hL
    rcases hR with ⟨hR⟩
    rcases hL with ⟨hL⟩
    exact ⟨⟨hR.comp (Over.mapPullbackAdj _)⟩,
      ⟨hL.comp (Over.mapPullbackAdj _)⟩⟩
