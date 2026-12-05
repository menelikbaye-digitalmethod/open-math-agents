import OMAStatements.S_mo_271198

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_271198.main := by
  let A := Discrete Empty
  let B := Discrete PUnit.{1}
  let F := functorOfIsEmpty A AddCommGrpCat.{0}
  let G := functorOfIsEmpty A B
  let Z := (Functor.const B).obj (0 : AddCommGrpCat.{0})
  let η : F ⟶ G ⋙ Z := (Functor.isEmptyExt _ _).hom
  let ε : G ⋙ Z ⟶ F := (Functor.isEmptyExt _ _).hom
  refine ⟨A, inferInstance, B, inferInstance, AddCommGrpCat, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, F, G,
    ⟨fun {X _} => isEmptyElim X⟩, ⟨fun {X _} => isEmptyElim X⟩,
    ⟨fun {X _} => isEmptyElim X⟩, ⟨fun {X _} => isEmptyElim X⟩,
    Z, Z, η, ε, ?_, ?_, ⟨Iso.refl _⟩⟩
  · have h : IsInitial Z := Functor.isInitialConst B HasZeroObject.zeroIsInitial
    refine ⟨⟨IsInitial.ofUniqueHom (fun Y => StructuredArrow.homMk (h.to Y.right) ?_) ?_⟩⟩
    · apply NatTrans.ext
      funext X
      exact isEmptyElim X
    · intro Y f
      apply StructuredArrow.hom_ext
      exact h.hom_ext _ _
  · have h : IsTerminal Z := Functor.isTerminalConst B HasZeroObject.zeroIsTerminal
    refine ⟨⟨IsTerminal.ofUniqueHom (fun Y => CostructuredArrow.homMk (h.from Y.left) ?_) ?_⟩⟩
    · apply NatTrans.ext
      funext X
      exact isEmptyElim X
    · intro Y f
      apply CostructuredArrow.hom_ext
      exact h.hom_ext _ _
