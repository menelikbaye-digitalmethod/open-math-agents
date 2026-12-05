import OMAStatements.S_mo_258600
import Mathlib

open Matrix OMA.S_mo_258600 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258600.main) := by
  intro h
  obtain ⟨M,e⟩ := h ℤ (ZMod 8) (Int.castRingHom _) (ZMod.ringHom_surjective _) 2 one_lt_two
    ⟨!![3,0;0,1],!![3,0;0,1],by decide,by decide⟩
  have t := congrArg (fun A => det A.val) e
  simp [glMap,det_fin_two_of] at t
  change det ((Int.castRingHom _).mapMatrix M.val) = 3 at t
  rw [←RingHom.map_det] at t
  rcases Int.isUnit_iff.1 ((isUnit_iff_isUnit_det _).1 M.isUnit) with a|a <;>
    rw [a] at t <;> revert t <;> decide
