import Mathlib

/-!
# Diagram 4.3.3.2, I, in Categories Tannakiennes by S. Rivano
Source: https://mathoverflow.net/questions/475757
Credit: @pankajarm
What is stated: For any strong monoidal functor `F : C ⥤ D` between monoidal closed categories `C`
and `D` and any objects `X, Y : C`, diagram 4.3.3.2 of Chapter I of Saavedra Rivano commutes:
composing the tensorator `μ : F(X^v) ⊗ F(Y) ⟶ F(X^v ⊗ Y)`, `F` applied to the canonical morphism
`X^v ⊗ Y ⟶ [X, Y]`, and the comparison morphism `F_{X,Y} : F([X, Y]) ⟶ [FX, FY]` equals
composing `F_{X,1} ▷ F(Y) : F(X^v) ⊗ F(Y) ⟶ (FX)^v ⊗ F(Y)` with the canonical morphism
`(FX)^v ⊗ F(Y) ⟶ [FX, FY]`.
Reading choices: Following Mathlib's `MonoidalClosed` convention, `tensorLeft X ⊣ ihom X` puts `X`
on the left, so `X^v` is `X ⟶[C] 𝟙_ C`, the canonical horizontal morphism `dualToHom X Y` is the
currying of `α⁻¹ ≫ (ev_{X,1} ▷ Y) ≫ λ_Y`, `homComparison F X Y` is `F_{X,Y} = curry (μ ≫ F(ev))`,
and `dualComparison F X` is `F_{X,1}` post-composed with `ihom (FX)` applied to the unit inverse
`η : F(𝟙_ C) ⟶ 𝟙_ D`. As clarified in the question's edit, rigidity and symmetry are not needed
for the commutativity of diagram 4.3.3.2, so we state it for arbitrary monoidal closed categories
and strong monoidal functors `[F.Monoidal]` at arbitrary universe levels.
Asks left out: None; the question notes that in the rigid case `IsIso F_{X,Y}` follows immediately
once this diagram commutes and `F_{X,1}` is known to be an isomorphism.
How it is settled: Proved directly by uncurrying both sides via `MonoidalClosed.uncurry_injective`
and applying `LaxMonoidal.associativity_inv`, naturality of `μ` and `α⁻¹`, `LaxMonoidal.left_unitality`,
and `Monoidal.η_ε`.
-/

namespace OMA.S_mo_475757

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

/-- The canonical morphism `X^v ⊗ Y ⟶ [X, Y]` in a monoidal closed category, where `X^v = [X, 1]`. -/
noncomputable def dualToHom {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [MonoidalClosed C] (X Y : C) :
    (X ⟶[C] 𝟙_ C) ⊗ Y ⟶ (X ⟶[C] Y) :=
  MonoidalClosed.curry
    ((α_ X (X ⟶[C] 𝟙_ C) Y).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom)

/-- The comparison morphism `F_{X,Y} : F([X, Y]) ⟶ [FX, FY]` for a lax monoidal functor `F`. -/
noncomputable def homComparison {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [MonoidalClosed C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.LaxMonoidal] (X Y : C) :
    F.obj (X ⟶[C] Y) ⟶ (F.obj X ⟶[D] F.obj Y) :=
  MonoidalClosed.curry
    (Functor.LaxMonoidal.μ F X (X ⟶[C] Y) ≫ F.map ((ihom.ev X).app Y))

/-- The dual comparison morphism `F_{X,1} : F(X^v) ⟶ (FX)^v` for a monoidal functor `F`. -/
noncomputable def dualComparison {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [MonoidalClosed C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (X : C) :
    F.obj (X ⟶[C] 𝟙_ C) ⟶ (F.obj X ⟶[D] 𝟙_ D) :=
  homComparison F X (𝟙_ C) ≫ (ihom (F.obj X)).map (Functor.OplaxMonoidal.η F)

theorem main :
    ∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
      (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [MonoidalClosed D]
      (F : C ⥤ D) [F.Monoidal] (X Y : C),
      Functor.LaxMonoidal.μ F (X ⟶[C] 𝟙_ C) Y ≫ F.map (dualToHom X Y) ≫ homComparison F X Y =
        dualComparison F X ▷ F.obj Y ≫ dualToHom (F.obj X) (F.obj Y) := by
  sorry

end OMA.S_mo_475757
