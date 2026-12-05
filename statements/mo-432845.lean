import Mathlib

/-!
# Is the Grothendieck topology equivalent to its Singleton Grothendieck topology?

Source: https://mathoverflow.net/questions/432845
Credit: @thomasfredrickson

Known result: answered in the comments of the question (https://mathoverflow.net/questions/432845) by
David Roberts, who gave the counterexample in `Set`: the covering `{ {0} → {0,1}, {1} → {0,1} }` of `{0,1}`
by jointly surjective maps has no refinement by a singleton covering; Zhen Lin added that the two topologies are
basically never equivalent.

Formalization notes (definitions as quoted in the question, from Vistoli's 2007 notes):
* A set of arrows `{U_i → U}_{i ∈ I}` is an indexed family `Fam U` with a small index type `I : Type u`.
* `VTopology C` is a Grothendieck topology in Vistoli's sense: for each object `U` a collection of coverings of `U`,
  such that (i) `{V → U}` is a covering for every isomorphism `V → U`; (ii) for a covering `{U_i → U}` and any
  arrow `V → U` the fibered products `U_i ×_U V` exist (some pullback squares exist) and the projections
  `{U_i ×_U V → V}` form a covering; (iii) if `{U_i → U}` is a covering and `{V_ij → U_i}` is a covering for each
  `i`, then the composites `{V_ij → U}` form a covering.
* `Refines 𝒱 𝒰`: every arrow of `𝒱` factors through some arrow of `𝒰`. `Subordinate T T'` (`T ≺ T'`): every
  covering in `T` has a refinement that is a covering in `T'`. `Equivalent T T'`: `T ≺ T'` and `T' ≺ T`.
* The category is locally small (`C : Type (u+1)`, hom types in `Type u`) and has all small coproducts.
  The singleton topology `T_S` consists of the single maps `∐ U_i → U` induced by the coverings `{U_i → U}` of `T`.
* `main` is the question's claim: for every such category and every Grothendieck topology `T`, `T ≡ T_S`.
-/

namespace OMA.S_mo_432845

open CategoryTheory CategoryTheory.Limits

universe u

/-- A set of arrows `{U_i ⟶ U}_{i ∈ I}` with common target `U`, indexed by a small type `I`. -/
structure Fam {C : Type (u+1)} [Category.{u} C] (U : C) where
  /-- the index set -/
  I : Type u
  /-- the sources `U_i` -/
  obj : I → C
  /-- the arrows `U_i ⟶ U` -/
  hom : (i : I) → obj i ⟶ U

/-- A Grothendieck topology in the sense of Vistoli. -/
structure VTopology (C : Type (u+1)) [Category.{u} C] where
  /-- the coverings of each object -/
  covers : (U : C) → Set (Fam U)
  iso_mem : ∀ {U V : C} (f : V ⟶ U), IsIso f →
    (⟨PUnit.{u+1}, fun _ => V, fun _ => f⟩ : Fam U) ∈ covers U
  pullback_mem : ∀ {U V : C} (𝒰 : Fam U), 𝒰 ∈ covers U → ∀ g : V ⟶ U,
    ∃ (P : 𝒰.I → C) (p : (i : 𝒰.I) → P i ⟶ 𝒰.obj i) (q : (i : 𝒰.I) → P i ⟶ V),
      (∀ i, IsPullback (p i) (q i) (𝒰.hom i) g) ∧ (⟨𝒰.I, P, q⟩ : Fam V) ∈ covers V
  comp_mem : ∀ {U : C} (𝒰 : Fam U), 𝒰 ∈ covers U → ∀ 𝒱 : (i : 𝒰.I) → Fam (𝒰.obj i),
    (∀ i, 𝒱 i ∈ covers (𝒰.obj i)) →
    (⟨(i : 𝒰.I) × (𝒱 i).I, fun p => (𝒱 p.1).obj p.2, fun p => (𝒱 p.1).hom p.2 ≫ 𝒰.hom p.1⟩ :
      Fam U) ∈ covers U

/-- `𝒱` is a refinement of `𝒰`: every arrow of `𝒱` factors through some arrow of `𝒰`. -/
def Refines {C : Type (u+1)} [Category.{u} C] {U : C} (𝒱 𝒰 : Fam U) : Prop :=
  ∀ a : 𝒱.I, ∃ (i : 𝒰.I) (h : 𝒱.obj a ⟶ 𝒰.obj i), h ≫ 𝒰.hom i = 𝒱.hom a

/-- `T ≺ T'`: every covering in `T` has a refinement that is a covering in `T'`. -/
def Subordinate {C : Type (u+1)} [Category.{u} C] (T T' : (U : C) → Set (Fam U)) : Prop :=
  ∀ (U : C), ∀ 𝒰 ∈ T U, ∃ 𝒱 ∈ T' U, Refines 𝒱 𝒰

/-- `T ≡ T'`: `T ≺ T'` and `T' ≺ T`. -/
def Equivalent {C : Type (u+1)} [Category.{u} C] (T T' : (U : C) → Set (Fam U)) : Prop :=
  Subordinate T T' ∧ Subordinate T' T

/-- The singleton topology `T_S`: the single maps `∐ U_i ⟶ U` for the coverings `{U_i ⟶ U}` of `T`. -/
def singletonCovers {C : Type (u+1)} [Category.{u} C] [HasCoproducts.{u} C] (T : VTopology C) :
    (U : C) → Set (Fam U) :=
  fun U => {𝒱 | ∃ 𝒰 ∈ T.covers U,
    𝒱 = (⟨PUnit.{u+1}, fun _ => ∐ 𝒰.obj, fun _ => Sigma.desc 𝒰.hom⟩ : Fam U)}

theorem main : ∀ (C : Type (u+1)) [Category.{u} C] [HasCoproducts.{u} C] (T : VTopology C),
    Equivalent T.covers (singletonCovers T) := by
  sorry

end OMA.S_mo_432845
