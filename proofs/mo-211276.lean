import OMAStatements.S_mo_211276
import Mathlib

-- At l = 1 the additive permutations of Fin 3 are even, so their closure excludes a swap.
open Equiv OMA.S_mo_211276 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211276.main) := by
  intro h
  have hs : ∀ p : Perm (Fin 3), IsAdditive 1 p → p.sign = 1 := by
    unfold IsAdditive
    decide +kernel
  have := (Subgroup.closure_le Perm.sign.ker).2 (fun p hp => hs p hp)
    ((h 1).ge (Subgroup.mem_top (swap 0 1)))
  simp [MonoidHom.mem_ker, Units.ext_iff] at this
