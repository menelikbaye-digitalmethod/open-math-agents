import OMAStatements.S_mo_343185
import Mathlib
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
theorem OMA.solution : type_of% @OMA.S_mo_343185.main := by
  intro B inst X Y f g eta eps
  have hl : leftZigzag eta eps = (eta ▷ f) ≫ (α_ f g f).hom ≫ (f ◁ eps) := by
    unfold leftZigzag bicategoricalComp
    bicategory
  have hr : rightZigzag eta eps = (g ◁ eta) ≫ (α_ g f g).inv ≫ (eps ▷ g) := by
    unfold rightZigzag bicategoricalComp
    bicategory
  suffices H : (∃ A : Bicategory.Adjunction f g, A.unit = eta ∧ A.counit = eps) ↔ ((λ_ f).inv ≫ leftZigzag eta eps ≫ (ρ_ f).hom = 𝟙 f) ∧ ((ρ_ g).inv ≫ rightZigzag eta eps ≫ (λ_ g).hom = 𝟙 g) by
    simpa only [hl, hr, Category.assoc] using H
  constructor
  · rintro ⟨A, rfl, rfl⟩
    simp [A.left_triangle, A.right_triangle]
  · rintro ⟨h,k⟩
    refine ⟨⟨eta, eps, ?_, ?_⟩, rfl, rfl⟩
    · simpa using congrArg (fun z => (λ_ f).hom ≫ z ≫ (ρ_ f).inv) h
    · simpa using congrArg (fun z => (ρ_ g).hom ≫ z ≫ (λ_ g).inv) k
