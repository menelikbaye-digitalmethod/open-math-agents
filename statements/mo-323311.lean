import Mathlib

/-! # Berthelot’s comparison theorem and functoriality
Source: https://mathoverflow.net/questions/323311

We use the comparison theorem as input, in its natural form for maps of
*lifted pairs*. `L` indexes lifts, `C` their special fibers, `red` is
reduction, `F` is crystalline derived sections, and `G` is de Rham derived
sections on lifts. With coefficients, morphisms include coefficient maps.
The comparison on lifts does not presuppose any de Rham action for a
special-fiber map without a lift. We extend de Rham pullback to ALL maps
between the reductions, uniquely subject to naturality of comparison.
-/
namespace OMA.S_mo_323311
open CategoryTheory
universe v w z u t s

theorem main : ∀ {L : Type s} [Category.{z} L] {C : Type u} [Category.{v} C]
    {D : Type t} [Category.{w} D] (red : L ⥤ C) (F : Cᵒᵖ ⥤ D) (G : Lᵒᵖ ⥤ D)
    (comparison : red.op ⋙ F ≅ G),
    ∃! pb : ∀ {X Y : Lᵒᵖ}, (red.op.obj X ⟶ red.op.obj Y) → (G.obj X ⟶ G.obj Y),
      (∀ X, @pb X X (𝟙 _) = 𝟙 _) ∧
      (∀ (X Y Z : Lᵒᵖ) (f : red.op.obj X ⟶ red.op.obj Y) (g : red.op.obj Y ⟶ red.op.obj Z),
        @pb X Z (f ≫ g) = @pb X Y f ≫ @pb Y Z g) ∧
      (∀ (X Y : Lᵒᵖ) (h : X ⟶ Y), @pb X Y (red.op.map h) = G.map h) ∧
      (∀ (X Y : Lᵒᵖ) (f : red.op.obj X ⟶ red.op.obj Y),
        comparison.hom.app X ≫ @pb X Y f = F.map f ≫ comparison.hom.app Y) := by sorry
end OMA.S_mo_323311
