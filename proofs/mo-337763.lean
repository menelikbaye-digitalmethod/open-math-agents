import OMAStatements.S_mo_337763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337763.main := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, ?_⟩
  intro h
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have he := congrArg
    (fun f : Equiv.Perm (Fin 3) →* MulAut (MulAut (Equiv.Perm (Fin 3))) =>
      f a (MulAut.conj b) a (0 : Fin 3)) h
  change (MulAut.conj (MulAut.conj a) (MulAut.conj b)) a 0 =
    (MulAut.conj b) a 0 at he
  have hn : (MulAut.conj (MulAut.conj a) (MulAut.conj b)) a 0 ≠
      (MulAut.conj b) a 0 := by
    decide
  exact hn he
