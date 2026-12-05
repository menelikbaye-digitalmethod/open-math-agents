import OMAStatements.S_mo_482014
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_482014.main := by
  intro C inst T A
  refine ⟨⟨Iso.symm, Iso.symm, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ?_, ?_, ?_⟩
  · intro g h d
    ext
    simp
  · intro d e
    refine ⟨d.symm.trans e, ?_, ?_⟩
    · ext
      simp
    · intro g hg
      have h := congrArg (fun x : T ≅ A => d.inv ≫ x.hom) hg
      ext
      simpa using h
  · intro g d
    rfl
