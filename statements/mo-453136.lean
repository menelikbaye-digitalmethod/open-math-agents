import Mathlib

/-! # Morphisms whose direct-image structure algebra is finitely generated
https://mathoverflow.net/questions/453136
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_453136

/-- A finite morphism to the base can test sections of a finite-type morphism:
it suffices that restriction along the testing map be injective (schematic dominance). -/
theorem main : ∀ {X Y Z : Scheme} (f : X ⟶ Y) (g : Z ⟶ X)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsLocallyNoetherian Y] [IsFinite (g ≫ f)],
    (∀ V : X.Opens, Function.Injective (g.app V).hom) →
    ∀ U : Y.Opens, IsAffineOpen U → (f.app U).hom.FiniteType := by
  sorry

end OMA.S_mo_453136
