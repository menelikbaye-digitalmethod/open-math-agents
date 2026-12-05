import OMAStatements.S_mo_173506
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_173506.main := by
  intro C D _ _ J K f _ g adj _ P hP
  let e := ((f.op.lanAdjunction _).leftAdjointUniq (adj.op.whiskerLeft _)).app P
  have h : Presheaf.IsSheaf K (g.op ⋙ P) := g.op_comp_isSheaf_of_isSheaf K J P hP
  exact (Presheaf.isSheaf_of_iso_iff e).mpr h
