import Mathlib

/-! Source: https://mathoverflow.net/questions/405775 -/

namespace OMA.S_mo_405775

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory

universe u v u' v'

/-- An enriched representing object, with its universal weighted cone, is terminal in the ordinary category of weighted cones. This holds for the global-element category of any enriched cone presheaf. -/
theorem main : ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (C : Type u') [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P),
    let F := P ⋙ coyoneda.obj (op (𝟙_ V))
    Nonempty (IsTerminal (op (F.elementsMk (op L)
      (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L))))) := by sorry

end OMA.S_mo_405775
