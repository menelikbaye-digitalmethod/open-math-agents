import OMAStatements.S_mo_132646
import Mathlib
open CategoryTheory MonoidalCategory
theorem OMA.solution : type_of% @OMA.S_mo_132646.main := by
  intro V D _ _ _ _ _ _ F G U a b A
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have c : (F ⋙ tensorLeft A ⋙ G) ⊣ (U ⋙ ihom A ⋙ G) := a.comp ((Closed.adj (X := A)).comp b)
  let d := Closed.adj (X := G.obj A)
  constructor
  · rintro ⟨e⟩
    exact ⟨Adjunction.rightAdjointUniq d (c.ofNatIsoLeft e.symm)⟩
  · rintro ⟨e⟩
    exact ⟨Adjunction.leftAdjointUniq d (c.ofNatIsoRight e.symm)⟩
