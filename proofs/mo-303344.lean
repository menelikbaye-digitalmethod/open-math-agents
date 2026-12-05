import OMAStatements.S_mo_303344
import Mathlib
open OMA.S_mo_303344
private def x : G := Equiv.swap 0 1
private def y : G := Equiv.swap 1 2
private def z : G := Equiv.swap 0 2
private def elems : List G := [1,x,y,z,x*y,y*x]
private theorem allElems : (Finset.univ : Finset G) = elems.toFinset := by
  symm
  apply Finset.eq_univ_of_card
  rw [Fintype.card_perm, Fintype.card_fin]
  decide
private theorem expandSum (f : G → ℚ) : ∑ p, f p = f 1 + (f x + (f y + (f z + (f (x*y) + f (y*x))))) := by
  rw [allElems]
  simp (disch := decide) only [elems, List.toFinset_cons, List.toFinset_nil, Finset.sum_insert, Finset.sum_empty, add_zero]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_303344.main := by
  intro odd
  have h : spinCount odd ≤ spinCount (fun _ _ => false) := by
    unfold spinCount
    gcongr with a _ b _
    split <;> simp_all
    split <;> norm_num
  apply ne_of_lt (lt_of_le_of_lt h _)
  unfold spinCount completedCount
  simp only [expandSum, completed]
  simp (disch := decide) only [if_pos, if_neg]
  norm_num
