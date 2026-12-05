import Mathlib

namespace OMA.S_wp_section_conjecture

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

/-- Pullback of constants, followed by restriction to each open set of the curve. -/
noncomputable def constants {K : Type u} [Field K] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of K)) :
    (Functor.const C.Opensᵒᵖ).obj (CommRingCat.of K) ⟶ C.presheaf where
  app U :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) ≫
      C.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  naturality U V g := by
    let restrict (W : C.Opensᵒᵖ) : op (⊤ : C.Opens) ⟶ W :=
      (homOfLE (show W.unop ≤ ⊤ from le_top)).op
    let c : CommRingCat.of K ⟶ C.presheaf.obj (op (⊤ : C.Opens)) :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
    change 𝟙 (CommRingCat.of K) ≫ (c ≫ C.presheaf.map (restrict V)) =
      (c ≫ C.presheaf.map (restrict U)) ≫ C.presheaf.map g
    rw [Category.id_comp, Category.assoc c (C.presheaf.map (restrict U)) (C.presheaf.map g)]
    rw [← C.presheaf.map_comp (restrict U) g,
      show restrict U ≫ g = restrict V from Subsingleton.elim _ _]

/-- Global regular differentials are the compatible families of Kähler
differentials on the affine opens of the curve. -/
noncomputable def genus {K : Type u} [Field K] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of K)) : ℕ :=
  let base := constants f
  let differentials := PresheafOfModules.DifferentialsConstruction.relativeDifferentials' base
  let affineOpen := {U : C.Opens // IsAffineOpen U}
  letI : ∀ U : affineOpen, Module K (differentials.obj (op U.val)) :=
    fun U => Module.compHom (differentials.obj (op U.val)) (base.app (op U.val)).hom
  let compatible : Set ((U : affineOpen) → differentials.obj (op U.val)) :=
    {s | ∀ (U V : affineOpen) (h : V.val ≤ U.val),
      differentials.map (homOfLE h).op (s U) = s V}
  Module.finrank K (Submodule.span K compatible)

/-- Rational points of the curve are sections of its structure morphism. -/
abbrev RationalPoints {K : Type u} [Field K] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of K)) :=
  { x : Spec (CommRingCat.of K) ⟶ C // x ≫ f = 𝟙 _ }

abbrev FieldSpec (K : Type u) [Field K] : Scheme.{u} := Spec (CommRingCat.of K)

def specExtension (K L : Type u) [Field K] [Field L] [Algebra K L] :
    FieldSpec L ⟶ FieldSpec K :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

abbrev AbsoluteGalois (K : Type u) [Field K] :=
  AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

def specAutomorphism {K : Type u} [Field K] (σ : AbsoluteGalois K) :
    FieldSpec (AlgebraicClosure K) ⟶ FieldSpec (AlgebraicClosure K) :=
  Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

/-- Objects of the category of finite étale covers of X. -/
structure Cover (X : Scheme.{u}) where
  total : Scheme.{u}
  projection : total ⟶ X
  finite : IsFinite projection
  etale : Etale projection

/-- The geometric fibre as the set of lifts of the chosen geometric point. -/
abbrev Fibre {X A : Scheme.{u}} (x : A ⟶ X) (Y : Cover X) :=
  {p : A ⟶ Y.total // p ≫ Y.projection = x}

def mapFibre {X A : Scheme.{u}} {x : A ⟶ X} {Y Z : Cover X}
    (g : Y.total ⟶ Z.total) (hg : g ≫ Z.projection = Y.projection)
    (p : Fibre x Y) : Fibre x Z :=
  ⟨p.val ≫ g, by rw [Category.assoc, hg, p.property]⟩

/-- A continuous absolute Galois action on the geometric fibre functor
lifting its usual action on every finite field extension of the base. -/
structure Section {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ FieldSpec K)
    (x : FieldSpec (AlgebraicClosure K) ⟶ X) where
  act : AbsoluteGalois K → (Y : Cover X) → Equiv.Perm (Fibre x Y)
  one : ∀ Y p, act 1 Y p = p
  mul : ∀ σ τ Y p, act (σ * τ) Y p = act σ Y (act τ Y p)
  natural : ∀ (Y Z : Cover X) (g : Y.total ⟶ Z.total)
    (hg : g ≫ Z.projection = Y.projection) (σ : AbsoluteGalois K) (p : Fibre x Y),
    act σ Z (mapFibre g hg p) = mapFibre g hg (act σ Y p)
  continuous : ∀ (Y : Cover X) (p : Fibre x Y),
    ∃ S : Finset (AlgebraicClosure K), ∀ σ : AbsoluteGalois K,
      (∀ a ∈ S, σ a = a) → act σ Y p = p
  onBase : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Cover X) (v : Y.total ⟶ FieldSpec L),
    v ≫ specExtension K L = Y.projection ≫ f →
      ∀ (σ : AbsoluteGalois K) (p : Fibre x Y),
        (act σ Y p).val ≫ v = specAutomorphism σ ≫ p.val ≫ v

/-- A natural fibre equivalence preserving the embeddings of base extensions. -/
structure FibrePath {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ FieldSpec K)
    (x y : FieldSpec (AlgebraicClosure K) ⟶ X) where
  app : (Y : Cover X) → Fibre x Y ≃ Fibre y Y
  natural : ∀ (Y Z : Cover X) (g : Y.total ⟶ Z.total)
    (hg : g ≫ Z.projection = Y.projection) (p : Fibre x Y),
    app Z (mapFibre g hg p) = mapFibre g hg (app Y p)
  onBase : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Cover X) (v : Y.total ⟶ FieldSpec L),
    v ≫ specExtension K L = Y.projection ≫ f →
      ∀ p : Fibre x Y, (app Y p).val ≫ v = p.val ≫ v

def ComesFromPoint {K : Type u} [Field K] {X : Scheme.{u}} {f : X ⟶ FieldSpec K}
    {x : FieldSpec (AlgebraicClosure K) ⟶ X}
    (s : Section f x) (p : RationalPoints f) : Prop :=
  ∃ path : FibrePath f x (specExtension K (AlgebraicClosure K) ≫ p.val),
    ∀ (σ : AbsoluteGalois K) (Y : Cover X) (y : Fibre x Y),
      (path.app Y (s.act σ Y y)).val = specAutomorphism σ ≫ (path.app Y y).val

theorem main :
    ∀ (K : Type u) [Field K] [CharZero K],
      (∃ S : Finset K, IntermediateField.adjoin ℚ (S : Set K) = ⊤) →
      ∀ (X : Scheme.{u}) (f : X ⟶ FieldSpec K),
        Smooth f → IsProper f → GeometricallyIntegral f →
        topologicalKrullDim X = 1 → 2 ≤ genus f →
        ∀ x : FieldSpec (AlgebraicClosure K) ⟶ X,
          x ≫ f = specExtension K (AlgebraicClosure K) →
          ∀ s : Section f x, ∃! p : RationalPoints f, ComesFromPoint s p := by
  sorry

end

end OMA.S_wp_section_conjecture
