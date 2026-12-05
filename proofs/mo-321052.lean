import OMAStatements.S_mo_321052
import Mathlib
open OMA.S_mo_321052
private def e : I → V := fun i j => if i = j then 1 else 0
private def s : P := Equiv.swap 1 2
private def f : I → V := fun i => e (s i)
private theorem same : diagonal f f = diagonal e e := by
  funext a b
  unfold diagonal
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft s)
  intro p
  rfl
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321052.main) := by
  rintro ⟨F,h⟩
  have H := (h e e).symm.trans (same ▸ h f f)
  have k := congrFun (congrFun H id) id
  change young e id * young e id = young f id * young f id at k
  norm_num [young, pureCoord, e, f, s, Fin.prod_univ_three, Equiv.swap_apply_def, Equiv.Perm.mul_apply] at k
  grind
