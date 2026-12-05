import OMAStatements.S_mo_107286
import Mathlib
open CategoryTheory Abelian OMA.S_mo_107286
theorem OMA.solution : type_of% @OMA.S_mo_107286.main := by
  intro C _ _ _ n hn V S h t
  change h.extClass.comp t.cls _ = 0 ↔ _
  constructor
  · intro hz
    exact Ext.contravariant_sequence_exact₁ h V t.cls (by omega) hz
  · rintro ⟨e, he⟩
    rw [← he]
    simp
