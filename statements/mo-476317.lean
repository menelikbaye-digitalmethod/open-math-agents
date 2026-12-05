import Mathlib
/-!
# Deligne/Milne Tannakian Categories, prop. 1.17
Source: https://mathoverflow.net/questions/476317
Credit: @Aryan-Poonacha
The question asks: Are we somehow just tensoring the diagram one writes up
for the kernel of the map from the unit to the dual of U with X?
There is no further ask in the question. It had no accepted answer on 2026-11-29.
Nulhomologous answered yes and pointed to the canonical map and adjointness
in comments on 2024-08-04. The displayed isomorphism is due to Deligne and
Milne, Tannakian Categories, Proposition 1.17. Only the Lean formalization
is this submission's own.
The mono i represents the subobject U of the unit. The exact pairing chooses its dual D.
The map d is dual to i under the unit identification, so its kernel is U⊥.
-/
namespace OMA.S_mo_476317

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u

theorem main :
    ∀ {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [SymmetricCategory C] [RigidCategory C] (U D X : C) [ExactPairing U D]
    (i : U ⟶ 𝟙_ C) [Mono i],
    let d : 𝟙_ C ⟶ D := (η_ U D) ≫ (i ▷ D) ≫ (λ_ D).hom
    let h := (λ_ X).inv ≫ (d ▷ X)
    ∃ e : ((kernel d) ⊗ X) ≅ kernel h,
      e.hom ≫ kernel.ι h = ((kernel.ι d) ▷ X) ≫ (λ_ X).hom := by
  sorry

end OMA.S_mo_476317
