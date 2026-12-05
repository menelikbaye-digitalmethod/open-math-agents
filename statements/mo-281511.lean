import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Is composition in a simplicially enriched category always determined by a compatible simplicial tensoring?

Source: https://mathoverflow.net/questions/281511 (Alexander Körschgen, 19 September 2017).
Credit: @Andyi955

Let `C` be a simplicially enriched category (`CategoryTheory.SimplicialCategory C`, whose
underlying ordinary category has morphisms `X ⟶ Y` identifying with 0-simplices of the hom
simplicial set `sHom X Y`). Suppose `C` admits a compatible simplicial tensoring, namely a
bifunctor `tensor : C ⥤ SSet ⥤ C` together with a simplicial natural isomorphism

  `sHom (X ⊗ K) Y ≅ sHom K (sHom X Y)`

(natural in `X` and `K`, and simplicially enriched natural in `Y`, without assuming
cotensors). Every `n`-simplex `f : sHom X Y _⦋n⦌` then corresponds to a morphism
`X ⊗ Δ[n] ⟶ Y` in the underlying ordinary category `C`, and the tensoring induces a canonical
associativity isomorphism `X ⊗ (K × L) ≅ (X ⊗ K) ⊗ L` in `C`. Given `n`-simplices
`f : sHom X Y _⦋n⦌` and `g : sHom Y Z _⦋n⦌`, one forms `diamondComp T n f g : sHom X Z _⦋n⦌`
using only the tensoring and composition in the underlying ordinary category `C`:

  `X ⊗ Δ[n] ⟶ X ⊗ (Δ[n] × Δ[n]) ≅ (X ⊗ Δ[n]) ⊗ Δ[n] ⟶ Y ⊗ Δ[n] ⟶ Z`.

The question asks whether `diamondComp T n f g` always agrees with the enriched simplicial
composition `(sHomComp X Y Z).app (op ⦋n⦌) (f, g)`.
-/

namespace OMA.S_mo_281511

open CategoryTheory Category Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SimplicialCategory

universe u v

/-- The enriched post-composition map
`sHom K (sHom X Y) ⊗ sHom Y Z ⟶ sHom K (sHom X Z)` induced by simplicial composition
`sHomComp X Y Z : sHom X Y ⊗ sHom Y Z ⟶ sHom X Z` and evaluation in `SSet`. -/
noncomputable def postComp {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : SSet.{v}) (X Y Z : C) :
    sHom K (sHom X Y) ⊗ sHom Y Z ⟶ sHom K (sHom X Z) :=
  MonoidalClosed.curry
    ((α_ K (sHom K (sHom X Y)) (sHom Y Z)).inv ≫
      ((ihom.ev K).app (sHom X Y) ▷ sHom Y Z) ≫
      sHomComp X Y Z)

/-- A compatible simplicial tensoring on a simplicially enriched category `C`:
a bifunctor `⊗ : C ⥤ SSet ⥤ C` together with a natural isomorphism of simplicial sets
`sHom (X ⊗ K) Y ≅ sHom K (sHom X Y)` that is contravariantly natural in `X` and `K`
and simplicially (enriched) natural in `Y`. -/
structure SimplicialTensoring (C : Type u) [Category.{v} C] [SimplicialCategory C] where
  /-- The tensoring bifunctor `X, K ↦ X ⊗ K`. -/
  tensor : C ⥤ SSet.{v} ⥤ C
  /-- The simplicial isomorphism `sHom (X ⊗ K) Y ≅ sHom K (sHom X Y)`. -/
  homIso (X : C) (K : SSet.{v}) (Y : C) :
    sHom ((tensor.obj X).obj K) Y ≅ sHom K (sHom X Y)
  /-- Naturality of `homIso` in `X : C` (contravariantly). -/
  homIso_natural_left {X X' : C} (f : X ⟶ X') (K : SSet.{v}) (Y : C) :
    eHomWhiskerRight SSet ((tensor.map f).app K) Y ≫ (homIso X K Y).hom =
      (homIso X' K Y).hom ≫ eHomWhiskerLeft SSet K (eHomWhiskerRight SSet f Y)
  /-- Naturality of `homIso` in `K : SSet` (contravariantly). -/
  homIso_natural_middle (X : C) {K K' : SSet.{v}} (φ : K ⟶ K') (Y : C) :
    eHomWhiskerRight SSet ((tensor.obj X).map φ) Y ≫ (homIso X K Y).hom =
      (homIso X K' Y).hom ≫ eHomWhiskerRight SSet φ (sHom X Y)
  /-- Simplicial (enriched) naturality of `homIso` in `Y : C` (covariantly). -/
  homIso_natural_right (X : C) (K : SSet.{v}) (Y Z : C) :
    sHomComp ((tensor.obj X).obj K) Y Z ≫ (homIso X K Z).hom =
      ((homIso X K Y).hom ▷ sHom Y Z) ≫ postComp K X Y Z

namespace SimplicialTensoring

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (T : SimplicialTensoring C)

/-- The bijection `(X ⊗ K ⟶ Y) ≃ (K ⟶ sHom X Y)` induced on 0-simplices by `homIso`. -/
noncomputable def tensorAdjEquiv (X : C) (K : SSet.{v}) (Y : C) :
    ((T.tensor.obj X).obj K ⟶ Y) ≃ (K ⟶ sHom X Y) :=
  (eHomEquiv SSet).trans <|
    (Iso.homCongr (Iso.refl _) (T.homIso X K Y)).trans (eHomEquiv SSet).symm

/-- The bijection `(X ⊗ Δ[n] ⟶ Y) ≃ sHom X Y _⦋n⦌` identifying `n`-simplices of `sHom X Y`
with morphisms `X ⊗ Δ[n] ⟶ Y` in the underlying ordinary category `C`. -/
noncomputable def simplexEquiv (X Y : C) (n : ℕ) :
    ((T.tensor.obj X).obj Δ[n] ⟶ Y) ≃ sHom X Y _⦋n⦌ :=
  (T.tensorAdjEquiv X Δ[n] Y).trans SSet.yonedaEquiv

/-- The bijection `((X ⊗ K) ⊗ L ⟶ W) ≃ (X ⊗ (K ⊗ L) ⟶ W)` induced by `homIso` and currying
in `SSet`. -/
noncomputable def assocHomEquiv (X : C) (K L : SSet.{v}) (W : C) :
    ((T.tensor.obj ((T.tensor.obj X).obj K)).obj L ⟶ W) ≃
      ((T.tensor.obj X).obj (K ⊗ L) ⟶ W) :=
  (T.tensorAdjEquiv ((T.tensor.obj X).obj K) L W).trans <|
    (Iso.homCongr (Iso.refl L) (T.homIso X K W)).trans <|
      ((ihom.adjunction K).homEquiv L (sHom X W)).symm.trans
        (T.tensorAdjEquiv X (K ⊗ L) W).symm

/-- The canonical morphism `X ⊗ (K ⊗ L) ⟶ (X ⊗ K) ⊗ L` in `C` induced by `assocHomEquiv`
via Yoneda. -/
noncomputable def assocHom (X : C) (K L : SSet.{v}) :
    (T.tensor.obj X).obj (K ⊗ L) ⟶ (T.tensor.obj ((T.tensor.obj X).obj K)).obj L :=
  T.assocHomEquiv X K L ((T.tensor.obj ((T.tensor.obj X).obj K)).obj L) (𝟙 _)

/-- The composition operation `g ◇ f` on `n`-simplices defined using only the tensoring and
composition in the underlying ordinary category `C`:
`X ⊗ Δ[n] → X ⊗ (Δ[n] × Δ[n]) → (X ⊗ Δ[n]) ⊗ Δ[n] → Y ⊗ Δ[n] → Z`. -/
noncomputable def diamondComp {X Y Z : C} (n : ℕ)
    (f : sHom X Y _⦋n⦌) (g : sHom Y Z _⦋n⦌) : sHom X Z _⦋n⦌ :=
  let f' : (T.tensor.obj X).obj Δ[n] ⟶ Y := (T.simplexEquiv X Y n).symm f
  let g' : (T.tensor.obj Y).obj Δ[n] ⟶ Z := (T.simplexEquiv Y Z n).symm g
  let diag : Δ[n] ⟶ Δ[n] ⊗ Δ[n] := lift (𝟙 Δ[n]) (𝟙 Δ[n])
  T.simplexEquiv X Z n
    ((T.tensor.obj X).map diag ≫ T.assocHom X Δ[n] Δ[n] ≫ (T.tensor.map f').app Δ[n] ≫ g')

end SimplicialTensoring

/-- In any simplicially enriched category equipped with a compatible simplicial tensoring,
the composition `diamondComp` defined from the tensoring and underlying 0-categorical
composition coincides with the simplicial composition `sHomComp`. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [SimplicialCategory C]
      (T : SimplicialTensoring C) (X Y Z : C) (n : ℕ)
      (f : sHom X Y _⦋n⦌) (g : sHom Y Z _⦋n⦌),
      T.diamondComp n f g = (sHomComp X Y Z).app (op ⦋n⦌) (f, g) := by
  sorry

end OMA.S_mo_281511
