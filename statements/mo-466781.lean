import Mathlib

/-!
# Isomorphic objects have the same dimension (pivotal categories)

Source: https://mathoverflow.net/questions/466781 (NoetherNerd, 10 March 2024)
Credit: @sobrien032

Question (MathOverflow 466781): "I want to prove that if two objects `X, Y` in a pivotal
category `𝒞` are isomorphic, then `X` and `Y` have the same dimension, i.e.,
`dim(X) = Tr^L(id_X) = Tr^L(id_Y) = dim(Y)`, where `Tr^L` is the left quantum trace (see Tensor
Categories-EGNO Ch 4.7)."

`main` states the affirmative answer: in every pivotal category, isomorphic objects have equal
(left) dimension, as an equality of endomorphisms of the unit object `𝟙_ C`.

Conventions (EGNO, Tensor Categories, Sections 2.10 and 4.7):
* A pivotal category is a rigid monoidal category `C` (Mathlib's `RigidCategory`: every object
  has chosen left and right duals) together with a pivotal structure, an isomorphism of monoidal
  functors `a : Id ≅ (-)**` (EGNO, Definition 4.7.7). No linearity, finiteness, braiding or
  sphericality is assumed, as in the question.
* Duals. EGNO's (left) dual `X*` comes with `ev_X : X* ⊗ X ⟶ 𝟙` and `coev_X : 𝟙 ⟶ X ⊗ X*`.
  In Mathlib this is the right dual `Xᘁ` (`ExactPairing X Xᘁ`), with `coev_X = η_ X Xᘁ` and
  `ev_X = ε_ X Xᘁ`. The dual morphism `f* : Y* ⟶ X*` of `f : X ⟶ Y` (EGNO 2.10) is Mathlib's
  `rightAdjointMate f`, given by the same formula. The double dual is `X** = (Xᘁ)ᘁ`, written
  `dd X` below, and the double dual functor sends `f` to `f**`.
* The monoidal structure of `(-)**` is the canonical one: `(X ⊗ Y)** ≅ X** ⊗ Y**` is the dual of
  the canonical isomorphism `(X ⊗ Y)* ≅ Y* ⊗ X*` followed by `(Y* ⊗ X*)* ≅ X** ⊗ Y**`
  (Mathlib's `rightDualTensorIso`, which is `rightDualIso` applied to the exact pairing
  `ExactPairing.tensor`), and `𝟙** ≅ 𝟙` is the dual of the inverse of the canonical isomorphism
  `𝟙* ≅ 𝟙` followed by that isomorphism. `PivotalStructure` records the components
  `j X : X ≅ X**`, their naturality, and the two axioms of a monoidal natural transformation
  (EGNO, Definition 2.4.8) written with the inverses of these structure isomorphisms.
  The duals of `𝟙_ C` and of tensor products are always the ones chosen by the rigid structure
  (the abbreviations `d` and `dd` fix this instance choice).
* The left quantum trace of `f : X ⟶ X` is
  `Tr^L(f) = ev_{X*} ∘ (a_X ∘ f ⊗ id_{X*}) ∘ coev_X : 𝟙 ⟶ X ⊗ X* ⟶ X** ⊗ X* ⟶ 𝟙`
  (EGNO, Definition 4.7.1), and `dim(X) = Tr^L(id_X)`. Here `ev_{X*} = ε_ Xᘁ (Xᘁ)ᘁ`.
* "Isomorphic" is `Nonempty (X ≅ Y)`.

What was not stated: the question also describes a commutative diagram (an image, not available
offline) whose outer boundary is the equation `dim(X) = dim(Y)`; its inner square and two
triangles are the asker's proposed proof route, and the request for a hint is not a mathematical
claim. Only the claim itself, the equality of dimensions, is stated.
-/

namespace OMA.S_mo_466781

open CategoryTheory MonoidalCategory

universe v u

/-- The chosen (EGNO left, Mathlib right) dual `X*` of `X` in a right rigid category. -/
abbrev d {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C) : C :=
  Xᘁ

/-- The double dual `X** = (X*)*`, with the duals chosen by the rigid structure. -/
abbrev dd {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : C) :
    C :=
  d (d X)

/-- The double dual `f** : X** ⟶ Y**` of a morphism `f : X ⟶ Y`. -/
noncomputable def ddMap {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X Y : C} (f : X ⟶ Y) : dd X ⟶ dd Y :=
  rightAdjointMate (rightAdjointMate f)

/-- The canonical isomorphism `𝟙* ≅ 𝟙` between the chosen dual of the unit and the unit. -/
noncomputable def dualUnitIso (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : d (𝟙_ C) ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit

/-- The inverse `𝟙** ⟶ 𝟙` of the unit structure isomorphism of the double dual functor:
the dual of `(𝟙* ≅ 𝟙)⁻¹`, followed by `𝟙* ≅ 𝟙`. -/
noncomputable def ddUnitHom (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : dd (𝟙_ C) ⟶ 𝟙_ C :=
  @rightAdjointMate C _ _ (𝟙_ C) (d (𝟙_ C)) (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual _) (dualUnitIso C).inv ≫ (dualUnitIso C).hom

/-- The inverse `(X ⊗ Y)** ⟶ X** ⊗ Y**` of the tensor structure isomorphism of the double dual
functor: the dual of `((X ⊗ Y)* ≅ Y* ⊗ X*)⁻¹`, followed by `(Y* ⊗ X*)* ≅ X** ⊗ Y**`. -/
noncomputable def ddTensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X Y : C) : dd (X ⊗ Y) ⟶ dd X ⊗ dd Y :=
  rightAdjointMate (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (d Y) (d X)).hom

/-- A pivotal structure on a rigid monoidal category (EGNO, Definition 4.7.7): a monoidal natural
isomorphism `a : Id ≅ (-)**`, given by its components `j X : X ≅ X**`. -/
structure PivotalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] where
  /-- The components `a_X : X ≅ X**`. -/
  j : ∀ X : C, X ≅ dd X
  /-- Naturality: `a_Y ∘ f = f** ∘ a_X`. -/
  naturality : ∀ (X Y : C) (f : X ⟶ Y), f ≫ (j Y).hom = (j X).hom ≫ ddMap f
  /-- Compatibility with the tensor structure of `(-)**`. -/
  tensor : ∀ X Y : C, (j (X ⊗ Y)).hom ≫ ddTensorHom X Y = (j X).hom ⊗ₘ (j Y).hom
  /-- Compatibility with the unit structure of `(-)**`. -/
  unit : (j (𝟙_ C)).hom ≫ ddUnitHom C = 𝟙 (𝟙_ C)

/-- The left quantum trace `Tr^L(f) = ev_{X*} ∘ (a_X ∘ f ⊗ id_{X*}) ∘ coev_X` (EGNO 4.7.1). -/
noncomputable def leftTrace {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    (P : PivotalStructure C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (d X) ≫ (f ≫ (P.j X).hom) ▷ d X ≫ ε_ (d X) (dd X)

/-- The (left) dimension `dim(X) = Tr^L(id_X)` of an object of a pivotal category. -/
noncomputable def dim {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    (P : PivotalStructure C) (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  leftTrace P (𝟙 X)

/-- In a pivotal category, isomorphic objects have the same dimension. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    (P : PivotalStructure C) (X Y : C), Nonempty (X ≅ Y) → dim P X = dim P Y := by
  sorry

end OMA.S_mo_466781
