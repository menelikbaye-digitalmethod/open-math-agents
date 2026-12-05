import OMAStatements.S_mo_119513

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_119513.main := by
  intro C _ _ _ _ X₁ X₁' X₂ X₂' e₁ e₂ f
  let H := OMA.S_mo_119513.squareHomotopy e₁ e₂ f
  let φ := CochainComplex.mappingCone.trianglehMapOfHomotopy H
  have h₁ : IsIso φ.hom₁ :=
    HomotopyCategory.quotient_inverts_homotopyEquivalences C (ComplexShape.up ℤ) e₁.hom ⟨e₁, rfl⟩
  have h₂ : IsIso φ.hom₂ :=
    HomotopyCategory.quotient_inverts_homotopyEquivalences C (ComplexShape.up ℤ) e₂.hom ⟨e₂, rfl⟩
  have h₃ : IsIso φ.hom₃ :=
    isIso₃_of_isIso₁₂ φ
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (HomotopyCategory.mappingCone_triangleh_distinguished (e₁.inv ≫ f ≫ e₂.hom))
      h₁ h₂
  have h₃' : IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      (CochainComplex.mappingCone.mapOfHomotopy H)) := h₃
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective
    (inv ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      (CochainComplex.mappingCone.mapOfHomotopy H)))
  exact ⟨{
    hom := CochainComplex.mappingCone.mapOfHomotopy H
    inv := g
    homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ (by simp [hg])
    homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ (by simp [hg]) }, rfl⟩
