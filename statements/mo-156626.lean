import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Schreier

/-!
Qiaochu Yuan, MathOverflow 156626, asks for the localization of groups (or of
finitely generated groups) at the inclusions of finite-index subgroups, and asks
whether those inclusions can be the weak equivalences of a model structure.
https://mathoverflow.net/questions/156626

The localization is computed by homomorphisms defined on finite-index subgroups.
Equality means agreement on a common finite-index subgroup, and composition uses
exactly the preimage on which the two ordinary homomorphisms can be composed.
The class of inclusions, taken up to isomorphism of their domains, fails
2-out-of-3 in both categories.
-/

namespace OMA.S_mo_156626

open CategoryTheory

universe u

/-- The two scopes are all groups and the full subcategory of finitely generated groups. -/
def groupScope (finitelyGeneratedOnly : Bool) : ObjectProperty GrpCat.{u} :=
  fun G => finitelyGeneratedOnly = true → Group.FG G

abbrev ScopedGroup (finitelyGeneratedOnly : Bool) :=
  (groupScope.{u} finitelyGeneratedOnly).FullSubcategory

/-- This is the isomorphism-invariant class of inclusions of finite-index subgroups. -/
def finiteIndexInclusions (finitelyGeneratedOnly : Bool) :
    MorphismProperty (ScopedGroup.{u} finitelyGeneratedOnly) :=
  fun _ _ f => Function.Injective f.hom.hom ∧ f.hom.hom.range.FiniteIndex

structure VirtualHom (G H : GrpCat.{u}) where
  domain : Subgroup G
  finiteIndex : domain.FiniteIndex
  hom : domain →* H

/-- The common restriction relation on representatives of a localized morphism. -/
def VirtualHom.Agree {G H : GrpCat.{u}} (f g : VirtualHom G H) : Prop :=
  ∃ (K : Subgroup G) (_ : K.FiniteIndex) (hf : K ≤ f.domain) (hg : K ≤ g.domain),
    ∀ x : K, f.hom ⟨x, hf x.property⟩ = g.hom ⟨x, hg x.property⟩

/-- Composition has the usual partial-map domain and value. -/
def VirtualHom.Composes {G H K : GrpCat.{u}}
    (f : VirtualHom G H) (g : VirtualHom H K) (h : VirtualHom G K) : Prop :=
  (∀ x : G, x ∈ h.domain ↔ ∃ hx : x ∈ f.domain, f.hom ⟨x, hx⟩ ∈ g.domain) ∧
  ∀ (x : h.domain) (hx : (x : G) ∈ f.domain) (hy : f.hom ⟨x, hx⟩ ∈ g.domain),
    h.hom x = g.hom ⟨f.hom ⟨x, hx⟩, hy⟩

/-- In either scope, a finite-index subgroup again lies in that scope. -/
def scopedSubgroup {b : Bool} (G : ScopedGroup.{u} b) (H : Subgroup G.obj)
    (hH : H.FiniteIndex) : ScopedGroup.{u} b :=
  ⟨GrpCat.of H, fun hb => by
    let : Group.FG G.obj := G.property hb
    let : H.FiniteIndex := hH
    exact inferInstanceAs (Group.FG H)⟩

/-- A virtual homomorphism represents the fraction with its domain inclusion as denominator. -/
def VirtualHom.fraction {b : Bool} {G H : ScopedGroup.{u} b}
    (f : VirtualHom G.obj H.obj) : (finiteIndexInclusions.{u} b).RightFraction G H where
  X' := scopedSubgroup G f.domain f.finiteIndex
  s := ObjectProperty.homMk (GrpCat.ofHom f.domain.subtype)
  hs := ⟨f.domain.subtype_injective, by
    change f.domain.subtype.range.FiniteIndex
    rw [Subgroup.range_subtype]
    exact f.finiteIndex⟩
  f := ObjectProperty.homMk (GrpCat.ofHom f.hom)

noncomputable def VirtualHom.localize {b : Bool} {G H : ScopedGroup.{u} b}
    (f : VirtualHom G.obj H.obj) :
    (finiteIndexInclusions.{u} b).Q.obj G ⟶ (finiteIndexInclusions.{u} b).Q.obj H :=
  (f.fraction (G := G) (H := H)).map _ (Localization.inverts _ _)

theorem main : ∀ b : Bool,
    let W := finiteIndexInclusions.{u} b
    W.Q.IsLocalization W ∧
    (∀ (G H : ScopedGroup.{u} b) (m : W.Q.obj G ⟶ W.Q.obj H),
      ∃ f : VirtualHom G.obj H.obj, f.localize (G := G) (H := H) = m) ∧
    (∀ (G H : ScopedGroup.{u} b) (f g : VirtualHom G.obj H.obj),
      f.localize (G := G) (H := H) = g.localize (G := G) (H := H) ↔ f.Agree g) ∧
    (∀ (G H K : ScopedGroup.{u} b) (f : VirtualHom G.obj H.obj) (g : VirtualHom H.obj K.obj),
      ∃ h : VirtualHom G.obj K.obj, f.Composes g h ∧
        h.localize (G := G) (H := K) =
          f.localize (G := G) (H := H) ≫ g.localize (G := H) (H := K)) ∧
    ¬ W.HasTwoOutOfThreeProperty := by sorry

end OMA.S_mo_156626
