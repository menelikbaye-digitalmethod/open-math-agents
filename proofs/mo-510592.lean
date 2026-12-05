import OMAStatements.S_mo_510592
-- Credit: @uchiha-asha

/-!
Mathlib constructs the comparison isomorphism `WittVector.equiv p : 𝕎 (ZMod p) ≃+* ℤ_[p]`
(`Mathlib/RingTheory/WittVector/Compare.lean`): the maps `𝕎 (ZMod p) → ZMod (p ^ k)` are
compatible and lift to `ℤ_[p]` by its universal property.
-/

theorem OMA.solution : type_of% @OMA.S_mo_510592.main := fun p _ => ⟨WittVector.equiv p⟩
