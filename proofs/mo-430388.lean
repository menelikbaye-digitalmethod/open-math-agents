import OMAStatements.S_mo_430388
import Mathlib
open OMA.S_mo_430388
 theorem OMA.solution : type_of% @OMA.S_mo_430388.main := by
  let X : Bool → Path := fun b => if b then ⟨-1,0,1⟩ else ⟨1,0,-1⟩
  let Y : Bool → Path := fun b => if b then ⟨1,0,1⟩ else ⟨-1,0,-1⟩
  refine ⟨X, Y, ?_, ?_⟩
  · intro t ht f
    by_cases h : t ≤ 1/2
    · simp only [pos, if_pos h]
      exact add_comm _ _
    · simp only [pos, if_neg h]
      rfl
  · norm_num [X,Y,levelTwo]
