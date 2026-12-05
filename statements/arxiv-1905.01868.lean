import Mathlib.CategoryTheory.Adjunction.FullyFaithful

open CategoryTheory

namespace OMA.S_arxiv_1905_01868

universe u₁ u₂ u₃ v₁ v₂ v₃

-- Raptis and Steimle, Theorem 2.10, in its categorical form.
-- The categories are the homotopy categories of bivariant theories,
-- covariant theories, and excisive covariant theories, respectively.
-- The two adjunctions express the coassembly and assembly universal
-- properties. The counit of restriction and coextension is invertible
-- because restricting a coextension recovers its covariant theory.
-- The assembly unit is invertible because the excisive theories form a full subcategory.
theorem main :
    ∀ {B : Type u₁} {C : Type u₂} {E : Type u₃}
      [Category.{v₁} B] [Category.{v₂} C] [Category.{v₃} E]
      {rest : B ⥤ C} {extend : C ⥤ B} {incl : E ⥤ C} {approx : C ⥤ E}
      (coassembly : rest ⊣ extend) (assembly : incl ⊣ approx),
    IsIso coassembly.counit → IsIso assembly.unit →
    ∀ {X Y : B} {W : E}, (incl.obj W ≅ rest.obj X) →
    ∀ τ : X ⟶ Y,
      ∃! lift : extend.obj (rest.obj X) ⟶ extend.obj (incl.obj (approx.obj (rest.obj Y))),
        coassembly.unit.app X ≫ lift ≫ extend.map (assembly.counit.app (rest.obj Y)) =
          τ ≫ coassembly.unit.app Y := by
  sorry

end OMA.S_arxiv_1905_01868
