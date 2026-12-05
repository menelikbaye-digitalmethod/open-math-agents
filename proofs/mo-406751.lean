import OMAStatements.S_mo_406751
import Mathlib

/-!
Proof of mo-406751. `S.val.map π` is the value of the finset `S.map π`, which equals
`S.image π` because `π` is injective; equality of the multisets is equality of the finsets.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  have key : S.val.map π = (S.image π).val := by
    have := Finset.map_eq_image π.toEmbedding S
    rw [Equiv.coe_toEmbedding] at this
    rw [← this]
    rfl
  rw [Multiset.map_id', key]
  constructor
  · intro h
    exact (Finset.val_inj.1 h).symm
  · intro h
    rw [h]
