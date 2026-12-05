import Mathlib

/-!
# Quantum dimension in the Drinfeld center

Source: https://mathoverflow.net/questions/354889 (Arthur, 14 March 2020)
Credit: @sobrien032

Question (MathOverflow 354889, Arthur, 14 March 2020):
"Let $\mathcal{C}$ be a spherical tensor category. It is known that the Drinfeld center of
$\mathcal{C}$ is modular (and therefore also spherical), see for example, Corollary 8.20.14 in [1].
Recall the notion of dimension in spherical tensor categories obtained by taking the quantum trace
of the identity.
Question: For a given object $Z = (X,\gamma)$ in the Drinfeld center is there a simple way to
express the dimension $d(Z)$ in terms of $X$ and $\gamma$?"

Here [1] is Etingof, Gelaki, Nikshych, and Ostrik, *Tensor Categories*, AMS (2015).

`main` states that for any spherical tensor category `C` over a field `k`, the Drinfeld center
`CategoryTheory.Center C` satisfies `End(𝟙) ≅ k`, admits a rigid, pivotal, and spherical
structure for which the forgetful monoidal functor `Center.forget C : Center C ⥤ C` is pivotal
(EGNO Exercises 7.13.5 and 7.13.6), and for every rigid, pivotal, and spherical structure on
`Center C` making `Center.forget C` pivotal, every object `Z = ⟨X, γ⟩` in `Center C` has quantum
dimension `d(Z) = d(X)`. This exact formula was pointed out by JeCl and confirmed by Arthur in the
comments on the question via Exercise 7.13.6 of EGNO.

Conventions and definitions:
* Mathlib's `CategoryTheory.Center C` uses half-braidings `X ⊗ U ≅ U ⊗ X` (inverse to EGNO's
  `U ⊗ X ≅ X ⊗ U`, giving an equivalent Drinfeld center), with strict monoidal forgetful functor
  `Center.forget C : Center C ⥤ C`.
* Mathlib's `RightRigidCategory` dual `Xᘁ` (`ExactPairing X Xᘁ`, with `η_ : 𝟙_ C ⟶ X ⊗ Xᘁ` and
  `ε_ : Xᘁ ⊗ X ⟶ 𝟙_ C`) matches EGNO's left dual `X*`. We wrap `RightRigidCategory.rightDual` in
  `rDual` so that `rDual (𝟙_ C)` and `rDual (ᘁX)` avoid typeclass diamonds with higher-priority
  instances.
* `PivotalCategory C` encodes a monoidal natural isomorphism `j : Id_C ≅ (-)**` (EGNO Definition
  4.7.7). `quantumTraceLeft`, `quantumTraceRight`, `quantumDimLeft`, `quantumDimRight`, and
  `SphericalCategory C` follow EGNO Definitions 4.7.1, 4.7.11, and 4.7.14.
* `TensorCategory k C` encodes EGNO Definition 4.1.1: a locally finite `k`-linear abelian rigid
  monoidal category with `k`-bilinear tensor product and `End(𝟙_ C) ≅ k` (finite-dimensional
  Hom-spaces and objects of finite length, i.e., both Artinian and Noetherian).
* `IsPivotalFunctor F` is the standard compatibility condition for a monoidal functor between
  pivotal categories, uniquely singling out the canonical induced spherical structure on `Center C`
  from EGNO Exercise 7.13.6 (which is the spherical structure underlying Corollary 8.20.14; an
  arbitrary spherical structure on `Center C`, such as a non-standard spherical structure on the
  toric code `Center (Vec_{ℤ/2})`, need not satisfy `d(Z) = d(X)`).
* The background remark that `Center C` is modular (Corollary 8.20.14, which in EGNO assumes a
  spherical fusion category) is not stated separately; only the spherical structure and quantum
  dimension asked about in the question are formalized.
-/

namespace OMA.S_mo_354889

universe u v w u₁ v₁ u₂ v₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The right dual of `X` chosen by `RightRigidCategory.rightDual X`
(corresponding to EGNO's left dual `X*`). -/
noncomputable abbrev rDual {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) : C :=
  @HasRightDual.rightDual C _ _ X (RightRigidCategory.rightDual X)

/-- The exact pairing between `X` and `rDual X`. -/
noncomputable abbrev rDualPairing {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) : ExactPairing X (rDual X) :=
  @HasRightDual.exact C _ _ X (RightRigidCategory.rightDual X)

/-- Coevaluation `𝟙_ C ⟶ X ⊗ rDual X`. -/
noncomputable abbrev rDualCoev {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) : 𝟙_ C ⟶ X ⊗ rDual X :=
  @ExactPairing.coevaluation C _ _ X (rDual X) (rDualPairing X)

/-- Evaluation `rDual X ⊗ X ⟶ 𝟙_ C`. -/
noncomputable abbrev rDualEv {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) : rDual X ⊗ X ⟶ 𝟙_ C :=
  @ExactPairing.evaluation C _ _ X (rDual X) (rDualPairing X)

/-- Right adjoint mate `rDual Y ⟶ rDual X` of a morphism `f : X ⟶ Y`. -/
noncomputable abbrev rDualMap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {X Y : C} (f : X ⟶ Y) : rDual Y ⟶ rDual X :=
  @rightAdjointMate C _ _ X Y (RightRigidCategory.rightDual X) (RightRigidCategory.rightDual Y) f

/-- Action of `rDual` on isomorphisms. -/
noncomputable def rDualMapIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {X Y : C} (e : X ≅ Y) : rDual Y ≅ rDual X where
  hom := rDualMap e.hom
  inv := rDualMap e.inv
  hom_inv_id := by
    rw [← @comp_rightAdjointMate C _ _ Y X Y (RightRigidCategory.rightDual Y)
      (RightRigidCategory.rightDual X) (RightRigidCategory.rightDual Y),
      Iso.inv_hom_id, @rightAdjointMate_id]
  inv_hom_id := by
    rw [← @comp_rightAdjointMate C _ _ X Y X (RightRigidCategory.rightDual X)
      (RightRigidCategory.rightDual Y) (RightRigidCategory.rightDual X),
      Iso.hom_inv_id, @rightAdjointMate_id]

/-- The double dual endofunctor `X ↦ (X*)*` on a right-rigid monoidal category. -/
noncomputable def doubleRightDual (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : C ⥤ C where
  obj X := rDual (rDual X)
  map f := rDualMap (rDualMap f)
  map_id X := by
    dsimp only [rDualMap]
    rw [@rightAdjointMate_id C _ _ X (RightRigidCategory.rightDual X),
      @rightAdjointMate_id C _ _ (rDual X) (RightRigidCategory.rightDual (rDual X))]
  map_comp {X Y Z} f g := by
    dsimp only [rDualMap]
    rw [@comp_rightAdjointMate C _ _ X Y Z (RightRigidCategory.rightDual X)
      (RightRigidCategory.rightDual Y) (RightRigidCategory.rightDual Z),
      @comp_rightAdjointMate C _ _ (rDual Z) (rDual Y) (rDual X)
      (RightRigidCategory.rightDual (rDual Z))
      (RightRigidCategory.rightDual (rDual Y))
      (RightRigidCategory.rightDual (rDual X))]

/-- Canonical isomorphism `rDual (X ⊗ Y) ≅ rDual Y ⊗ rDual X`. -/
noncomputable def rDualTensorIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X Y : C) : rDual (X ⊗ Y) ≅ rDual Y ⊗ rDual X :=
  rightDualIso (rDualPairing (X ⊗ Y))
    (@ExactPairing.tensor C _ _ X Y (rDual X) (rDual Y) (rDualPairing X) (rDualPairing Y))

/-- Canonical isomorphism `rDual (𝟙_ C) ≅ 𝟙_ C`. -/
noncomputable def rDualUnitIso (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : rDual (𝟙_ C) ≅ 𝟙_ C :=
  rightDualIso (rDualPairing (𝟙_ C)) exactPairingUnit

/-- Canonical monoidal isomorphism `X** ⊗ Y** ≅ (X ⊗ Y)**`. -/
noncomputable def doubleRightDualTensorIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X Y : C) :
    (doubleRightDual C).obj X ⊗ (doubleRightDual C).obj Y ≅
      (doubleRightDual C).obj (X ⊗ Y) :=
  (rDualTensorIso (rDual Y) (rDual X)).symm ≪≫ rDualMapIso (rDualTensorIso X Y)

/-- Canonical unit isomorphism `𝟙_ C ≅ (𝟙_ C)**`. -/
noncomputable def doubleRightDualUnitIso (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : 𝟙_ C ≅ (doubleRightDual C).obj (𝟙_ C) :=
  (rDualUnitIso C).symm ≪≫ rDualMapIso (rDualUnitIso C)

/-- A pivotal structure on a rigid monoidal category `C`: a monoidal natural isomorphism
`j : Id_C ≅ (-)**` (EGNO Definition 4.7.7). -/
class PivotalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] where
  /-- The pivotal isomorphism `X ≅ X**`. -/
  pivotalIso : ∀ X : C, X ≅ (doubleRightDual C).obj X
  /-- Naturality of `pivotalIso`. -/
  pivotalIso_natural : ∀ {X Y : C} (f : X ⟶ Y),
    f ≫ (pivotalIso Y).hom = (pivotalIso X).hom ≫ (doubleRightDual C).map f
  /-- Compatibility of `pivotalIso` with tensor products. -/
  pivotalIso_tensor : ∀ X Y : C,
    (pivotalIso (X ⊗ Y)).hom =
      ((pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom) ≫ (doubleRightDualTensorIso X Y).hom
  /-- Compatibility of `pivotalIso` with the monoidal unit. -/
  pivotalIso_unit : (pivotalIso (𝟙_ C)).hom = (doubleRightDualUnitIso C).hom

/-- Left quantum trace of an endomorphism `f : X ⟶ X` (EGNO Definition 4.7.1). -/
noncomputable def quantumTraceLeft {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  rDualCoev X ≫ (f ≫ (PivotalCategory.pivotalIso X).hom) ▷ rDual X ≫ rDualEv (rDual X)

/-- Right quantum trace of an endomorphism `f : X ⟶ X` (EGNO Definition 4.7.1). -/
noncomputable def quantumTraceRight {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  rDualCoev (rDual X) ≫ rDual X ◁ ((PivotalCategory.pivotalIso X).inv ≫ f) ≫ rDualEv X

/-- Left categorical dimension of `X`, the left quantum trace of `𝟙 X` (EGNO Definition 4.7.11). -/
noncomputable def quantumDimLeft {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  quantumTraceLeft (𝟙 X)

/-- Right categorical dimension of `X`, the right quantum trace of `𝟙 X` (EGNO Definition 4.7.11). -/
noncomputable def quantumDimRight {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  quantumTraceRight (𝟙 X)

/-- A pivotal category is spherical if left and right categorical dimensions agree on every object
(EGNO Definition 4.7.14). -/
class SphericalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] : Prop where
  /-- Equality of left and right quantum dimensions. -/
  dimLeft_eq_dimRight : ∀ X : C, quantumDimLeft X = quantumDimRight X

/-- A tensor category over a field `k` (EGNO Definition 4.1.1): a locally finite `k`-linear
abelian rigid monoidal category with `k`-bilinear tensor product and `End(𝟙_ C) ≅ k`. -/
class TensorCategory (k : Type u) [Field k] (C : Type v) [Category.{w} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] : Prop where
  /-- Every Hom-space is finite-dimensional over `k`. -/
  hom_finite : ∀ X Y : C, Module.Finite k (X ⟶ Y)
  /-- Every object is Artinian (descending chain condition on subobjects). -/
  artinian : ∀ X : C, IsArtinianObject X
  /-- Every object is Noetherian (ascending chain condition on subobjects). -/
  noetherian : ∀ X : C, IsNoetherianObject X
  /-- The canonical `k`-linear map `k → End(𝟙_ C)` is bijective. -/
  endUnit_bijective : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C))

/-- The scalar quantum dimension `d(X) ∈ k` of an object `X` in a `k`-linear pivotal category
with `End(𝟙_ D) ≅ k`. -/
noncomputable def quantumDim (k : Type u) [Field k] {D : Type v} [Category.{w} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
    (hEnd : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ D))) (X : D) : k :=
  (Equiv.ofBijective _ hEnd).symm (quantumDimLeft X)

/-- Transport an exact pairing along a strong monoidal functor `F`. -/
noncomputable abbrev mapExactPairing {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    (F : D ⥤ C) [F.Monoidal] {X Y : D} (p : ExactPairing X Y) :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (@ExactPairing.coevaluation D _ _ X Y p) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (@ExactPairing.evaluation D _ _ X Y p) ≫ η F
  coevaluation_evaluation' := by
    let : ExactPairing X Y := p
    have h1 : F.obj Y ◁ ε F = (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv ≫ δ F Y (𝟙_ D) := by
      rw [← cancel_mono (F.obj Y ◁ η F)]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Functor.Monoidal.ε_η, MonoidalCategory.whiskerLeft_id]
      rw [← cancel_mono (ρ_ (F.obj Y)).hom, Category.assoc, Category.assoc, Category.assoc,
        Functor.OplaxMonoidal.right_unitality_hom]
      simp [← Functor.map_comp]
    have h2 : δ F (𝟙_ D) Y ≫ η F ▷ F.obj Y = F.map (λ_ Y).hom ≫ (λ_ (F.obj Y)).inv := by
      rw [← cancel_mono (λ_ (F.obj Y)).hom, Category.assoc, Category.assoc,
        Functor.OplaxMonoidal.left_unitality_hom, Iso.inv_hom_id, Category.comp_id]
    calc
      F.obj Y ◁ (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫
          (α_ (F.obj Y) (F.obj X) (F.obj Y)).inv ≫
          (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) ▷ F.obj Y
        = F.obj Y ◁ ε F ≫ F.obj Y ◁ F.map (η_ X Y) ≫
          (F.obj Y ◁ δ F X Y ≫ (α_ (F.obj Y) (F.obj X) (F.obj Y)).inv) ≫
          μ F Y X ▷ F.obj Y ≫ F.map (ε_ X Y) ▷ F.obj Y ≫ η F ▷ F.obj Y := by
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv ≫
          (δ F Y (𝟙_ D) ≫ F.obj Y ◁ F.map (η_ X Y)) ≫
          (F.obj Y ◁ δ F X Y ≫ (α_ (F.obj Y) (F.obj X) (F.obj Y)).inv) ≫
          μ F Y X ▷ F.obj Y ≫ F.map (ε_ X Y) ▷ F.obj Y ≫ η F ▷ F.obj Y := by
          rw [h1]; simp only [Category.assoc]
      _ = (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv ≫ F.map (Y ◁ η_ X Y) ≫
          (δ F Y (X ⊗ Y) ≫ F.obj Y ◁ δ F X Y ≫ (α_ (F.obj Y) (F.obj X) (F.obj Y)).inv) ≫
          μ F Y X ▷ F.obj Y ≫ F.map (ε_ X Y) ▷ F.obj Y ≫ η F ▷ F.obj Y := by
          rw [Functor.OplaxMonoidal.δ_natural_right]; simp only [Category.assoc]
      _ = (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv ≫ F.map (Y ◁ η_ X Y) ≫
          F.map (α_ Y X Y).inv ≫ δ F (Y ⊗ X) Y ≫
          (δ F Y X ▷ F.obj Y ≫ μ F Y X ▷ F.obj Y) ≫
          F.map (ε_ X Y) ▷ F.obj Y ≫ η F ▷ F.obj Y := by
          rw [Functor.OplaxMonoidal.associativity_inv]; simp only [Category.assoc]
      _ = (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv ≫ F.map (Y ◁ η_ X Y) ≫
          F.map (α_ Y X Y).inv ≫
          (δ F (Y ⊗ X) Y ≫ F.map (ε_ X Y) ▷ F.obj Y) ≫ η F ▷ F.obj Y := by
          rw [← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
          simp only [Category.assoc]
      _ = (ρ_ (F.obj Y)).hom ≫ F.map (ρ_ Y).inv ≫ F.map (Y ◁ η_ X Y) ≫
          F.map (α_ Y X Y).inv ≫ F.map (ε_ X Y ▷ Y) ≫
          (δ F (𝟙_ D) Y ≫ η F ▷ F.obj Y) := by
          rw [Functor.OplaxMonoidal.δ_natural_left]; simp only [Category.assoc]
      _ = (ρ_ (F.obj Y)).hom ≫
          F.map ((ρ_ Y).inv ≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ≫ (λ_ Y).hom) ≫
          (λ_ (F.obj Y)).inv := by
          rw [h2]; simp only [Functor.map_comp, Category.assoc]
      _ = (ρ_ (F.obj Y)).hom ≫ (λ_ (F.obj Y)).inv := by
          rw [ExactPairing.coevaluation_evaluation]
          simp
  evaluation_coevaluation' := by
    let : ExactPairing X Y := p
    have h1 : ε F ▷ F.obj X = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫ δ F (𝟙_ D) X := by
      rw [← cancel_mono (η F ▷ F.obj X)]
      simp only [Category.assoc, ← comp_whiskerRight, Functor.Monoidal.ε_η, id_whiskerRight]
      rw [← cancel_mono (λ_ (F.obj X)).hom, Category.assoc, Category.assoc, Category.assoc,
        Functor.OplaxMonoidal.left_unitality_hom]
      simp [← Functor.map_comp]
    have h2 : δ F X (𝟙_ D) ≫ F.obj X ◁ η F = F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
      rw [← cancel_mono (ρ_ (F.obj X)).hom, Category.assoc, Category.assoc,
        Functor.OplaxMonoidal.right_unitality_hom, Iso.inv_hom_id, Category.comp_id]
    calc
      (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ F.obj X ≫
          (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
          F.obj X ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F)
        = ε F ▷ F.obj X ≫ F.map (η_ X Y) ▷ F.obj X ≫
          (δ F X Y ▷ F.obj X ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom) ≫
          F.obj X ◁ μ F Y X ≫ F.obj X ◁ F.map (ε_ X Y) ≫ F.obj X ◁ η F := by
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫
          (δ F (𝟙_ D) X ≫ F.map (η_ X Y) ▷ F.obj X) ≫
          (δ F X Y ▷ F.obj X ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom) ≫
          F.obj X ◁ μ F Y X ≫ F.obj X ◁ F.map (ε_ X Y) ≫ F.obj X ◁ η F := by
          rw [h1]; simp only [Category.assoc]
      _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫ F.map (η_ X Y ▷ X) ≫
          (δ F (X ⊗ Y) X ≫ δ F X Y ▷ F.obj X ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom) ≫
          F.obj X ◁ μ F Y X ≫ F.obj X ◁ F.map (ε_ X Y) ≫ F.obj X ◁ η F := by
          rw [Functor.OplaxMonoidal.δ_natural_left]; simp only [Category.assoc]
      _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫ F.map (η_ X Y ▷ X) ≫
          F.map (α_ X Y X).hom ≫ δ F X (Y ⊗ X) ≫
          (F.obj X ◁ δ F Y X ≫ F.obj X ◁ μ F Y X) ≫
          F.obj X ◁ F.map (ε_ X Y) ≫ F.obj X ◁ η F := by
          rw [Functor.OplaxMonoidal.associativity]; simp only [Category.assoc]
      _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫ F.map (η_ X Y ▷ X) ≫
          F.map (α_ X Y X).hom ≫
          (δ F X (Y ⊗ X) ≫ F.obj X ◁ F.map (ε_ X Y)) ≫ F.obj X ◁ η F := by
          rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
          simp only [Category.assoc]
      _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫ F.map (η_ X Y ▷ X) ≫
          F.map (α_ X Y X).hom ≫ F.map (X ◁ ε_ X Y) ≫
          (δ F X (𝟙_ D) ≫ F.obj X ◁ η F) := by
          rw [Functor.OplaxMonoidal.δ_natural_right]; simp only [Category.assoc]
      _ = (λ_ (F.obj X)).hom ≫
          F.map ((λ_ X).inv ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫ (ρ_ X).hom) ≫
          (ρ_ (F.obj X)).inv := by
          rw [h2]; simp only [Functor.map_comp, Category.assoc]
      _ = (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
          rw [ExactPairing.evaluation_coevaluation]
          simp

/-- Canonical dual-preservation isomorphism `F(X*) ≅ F(X)*` for a strong monoidal functor `F`. -/
noncomputable def mapRightDualIso {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [RightRigidCategory D] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    [RightRigidCategory C] (F : D ⥤ C) [F.Monoidal] (X : D) :
    F.obj (rDual X) ≅ rDual (F.obj X) :=
  rightDualIso (mapExactPairing F (rDualPairing X)) (rDualPairing (F.obj X))

/-- Canonical double-dual preservation isomorphism `F(X**) ≅ F(X)**` for a strong monoidal
functor `F`. -/
noncomputable def mapDoubleRightDualIso {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [RightRigidCategory D] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    [RightRigidCategory C] (F : D ⥤ C) [F.Monoidal] (X : D) :
    F.obj ((doubleRightDual D).obj X) ≅ (doubleRightDual C).obj (F.obj X) :=
  mapRightDualIso F (rDual X) ≪≫ rDualMapIso (mapRightDualIso F X).symm

/-- A strong monoidal functor between pivotal categories is pivotal if it intertwines the pivotal
isomorphisms via the canonical double-dual preservation isomorphism. -/
class IsPivotalFunctor {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [RigidCategory D] [PivotalCategory D]
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C]
    (F : D ⥤ C) [F.Monoidal] : Prop where
  /-- Compatibility with the pivotal isomorphisms. -/
  map_pivotalIso : ∀ X : D,
    F.map (PivotalCategory.pivotalIso X).hom ≫ (mapDoubleRightDualIso F X).hom =
      (PivotalCategory.pivotalIso (F.obj X)).hom

/-- Additive structure on morphisms in the Drinfeld center of a monoidal preadditive category. -/
instance centerPreadditive {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : Preadditive (Center C) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨⟨0, fun U => by
      rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
        MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]⟩⟩
    letI : Add (X ⟶ Y) := ⟨fun f g => ⟨f.f + g.f, fun U => by
      rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, f.comm U, g.comm U,
        ← Preadditive.comp_add, ← MonoidalPreadditive.whiskerLeft_add]⟩⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.f, fun U => by
      have hR : (-f.f) ▷ U = -(f.f ▷ U) := (tensorRight U).map_neg
      have hL : U ◁ (-f.f) = -(U ◁ f.f) := (tensorLeft U).map_neg
      rw [hR, hL, Preadditive.neg_comp, f.comm U, ← Preadditive.comp_neg]⟩⟩
    letI : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.f - g.f, fun U => by
      have hR : (f.f - g.f) ▷ U = f.f ▷ U - g.f ▷ U := (tensorRight U).map_sub
      have hL : U ◁ (f.f - g.f) = U ◁ f.f - U ◁ g.f := (tensorLeft U).map_sub
      rw [hR, hL, Preadditive.sub_comp, f.comm U, g.comm U, ← Preadditive.comp_sub]⟩⟩
    letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.f, fun U => by
      induction n with
      | zero =>
        rw [zero_nsmul, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
          MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
      | succ n ih =>
        rw [add_nsmul, one_nsmul, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          ih, f.comm U, ← Preadditive.comp_add, ← MonoidalPreadditive.whiskerLeft_add]⟩⟩
    letI : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨n • f.f, fun U => by
      induction n with
      | zero =>
        rw [zero_zsmul, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
          MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
      | succ n ih =>
        rw [add_zsmul, one_zsmul, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          ih, f.comm U, ← Preadditive.comp_add, ← MonoidalPreadditive.whiskerLeft_add]
      | pred n ih =>
        rw [sub_zsmul, one_zsmul]
        have hR : (-f.f) ▷ U = -(f.f ▷ U) := (tensorRight U).map_neg
        have hL : U ◁ (-f.f) = -(U ◁ f.f) := (tensorLeft U).map_neg
        rw [MonoidalPreadditive.add_whiskerRight, hR, Preadditive.add_comp,
          Preadditive.neg_comp, ih, f.comm U, ← Preadditive.comp_neg, ← Preadditive.comp_add,
          ← hL, ← MonoidalPreadditive.whiskerLeft_add]⟩⟩
    Function.Injective.addCommGroup Center.Hom.f
      (fun _ _ h => Center.ext _ _ h) rfl (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ f g h := Center.ext _ _ (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := Center.ext _ _ (Preadditive.comp_add _ _ _ f.f g.f h.f)

/-- `k`-linear structure on the Drinfeld center of a `k`-linear monoidal category. -/
instance centerLinear {k : Type u} [Semiring k] {C : Type v} [Category.{w} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    Linear k (Center C) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.f, fun U => by
      rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, f.comm U,
        ← Linear.comp_smul, ← MonoidalLinear.whiskerLeft_smul]⟩⟩
    Function.Injective.module k
      { toFun := Center.Hom.f
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      (fun _ _ h => Center.ext _ _ h)
      (fun _ _ => rfl)
  smul_comp _ _ _ r f g := Center.ext _ _ (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Center.ext _ _ (Linear.comp_smul _ _ _ f.f r g.f)

/-- In the Drinfeld center of a spherical tensor category `C` over a field `k`, `End(𝟙) ≅ k`,
there exists a rigid, pivotal, and spherical structure making `Center.forget C` pivotal, and for
every such spherical structure on `Center C`, every object `Z = ⟨X, γ⟩` satisfies `d(Z) = d(X)`. -/
theorem main :
    ∀ (k : Type u) [Field k] (C : Type v) [Category.{w} C]
      [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
      [MonoidalLinear k C] [RigidCategory C] [TensorCategory k C]
      [PivotalCategory C] [SphericalCategory C],
      ∃ (hEndZ : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ (Center C)))),
        (∃ (r : RigidCategory (Center C)) (p : @PivotalCategory (Center C) _ _ r),
          @SphericalCategory (Center C) _ _ r p ∧
          @IsPivotalFunctor (Center C) _ _ r p C _ _ _ _ (Center.forget C) _) ∧
        (∀ (r : RigidCategory (Center C)) (p : @PivotalCategory (Center C) _ _ r),
          @SphericalCategory (Center C) _ _ r p →
          @IsPivotalFunctor (Center C) _ _ r p C _ _ _ _ (Center.forget C) _ →
          ∀ Z : Center C,
            @quantumDim k _ (Center C) _ _ _ _ r p hEndZ Z =
            quantumDim k TensorCategory.endUnit_bijective Z.1) := by
  sorry

end OMA.S_mo_354889
