import Mathlib

/-!
# Incompressible tensor categories

Source: https://arxiv.org/abs/2306.09745
(K. Coulembier, P. Etingof, V. Ostrik, *Incompressible tensor categories*, 2023).
Credit: @myonlinecode1988

The abstract states: a symmetric tensor category `D` over an algebraically closed field `k`
whose objects have finite length (a *pretannakian* category) is *incompressible* if every
tensor functor out of `D` is an embedding of a tensor subcategory; `D` is *subterminal* if
tensor functors to `D` are unique (up to isomorphism) when they exist; and `D` is a
*Bezrukavnikov category* if the class of tensor categories admitting a tensor functor to `D`
is closed under images (quotient tensor categories) of tensor functors. The abstract then
says: Clearly, a subterminal Bezrukavnikov category is incompressible, and we conjecture that
the converse also holds.

`main` is this converse: every incompressible pretannakian category over an algebraically
closed field is subterminal and a Bezrukavnikov category.

Definitions follow Section 2 of the paper.
* Section 2.2.1 (after Deligne): a tensor category over `k` is an essentially small `k`-linear
  symmetric monoidal category which is abelian, with `k → End(𝟙)` an isomorphism, and rigid.
  It is pretannakian if moreover every object has finite length.
  Here `k`-linear symmetric monoidal means `k`-linear hom spaces and a `k`-bilinear tensor
  product (`MonoidalPreadditive`, `MonoidalLinear`); an object has finite length iff it is
  both artinian and noetherian (`IsArtinianObject`, `IsNoetherianObject`).
  Rigid is encoded as `RightRigidCategory` (every object has a dual); in a symmetric
  category right and left duals coincide. Categories have objects in `Type (u + 1)` and
  morphisms in `Type u`, with `k : Type u`, and essential smallness is `EssentiallySmall.{u}`
  (so for instance `FGModuleCat k` has the right shape).
* Section 2.2.2: a tensor functor is a `k`-linear symmetric monoidal exact functor; here a
  braided (strong) monoidal functor (`Functor.Braided`, which for symmetric categories is a
  symmetric monoidal functor), additive and `k`-linear, preserving finite limits and finite
  colimits.
* Section 3.1 (which opens: let `T`, `T'` be pretannakian tensor categories over `k`), first
  lemma: a tensor functor `F : T ⥤ T'` is injective if it is fully faithful and sends simple
  objects to simple objects (equivalently, `F` is an equivalence onto a tensor subcategory).
  Injectivity is thus defined for functors between pretannakian categories, so the targets in
  the definition of incompressible are pretannakian.
* Section 3.1 (EGNO, Definition 1.8.4): `F : T ⥤ T'` is surjective if every object of `T'` is a
  subquotient of an object `F X`.
* Definition 3.2.1:
  (1) `D` is incompressible if every tensor functor `D ⥤ T` (into a pretannakian `T`) is
      injective;
  (2) `D` is subterminal if for every tensor category `T` there is at most one tensor functor
      `T ⥤ D` up to isomorphism, i.e. `D` is subterminal in the category of pretannakian
      categories; here `T` ranges over pretannakian categories (a tensor category with a
      tensor functor to a pretannakian `D` is itself pretannakian, since a tensor functor is
      faithful and exact), and isomorphisms of tensor functors are monoidal natural
      isomorphisms (the 2-morphisms of Section 2.2.2);
  (3) `D` is a Bezrukavnikov category if for each surjective tensor functor `T₁ ⥤ T₂` between
      pretannakian categories and each tensor functor `T₁ ⥤ D`, there also exists a tensor
      functor `T₂ ⥤ D`.
-/

namespace OMA.S_arxiv_2306_09745

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

/-- The pretannakian axioms on a `k`-linear abelian rigid symmetric monoidal category with
bilinear tensor product: it is essentially small, `k → End(𝟙)`, `c ↦ c • 𝟙`, is bijective,
and every object has finite length (is artinian and noetherian). -/
class IsPretannakian (k : Type u) [Field k] (C : Type (u + 1)) [Category.{u} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] : Prop where
  essentiallySmall : EssentiallySmall.{u} C
  endUnit_bijective : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C))
  finiteLength : ∀ X : C, IsArtinianObject X ∧ IsNoetherianObject X

/-- A pretannakian category over `k`: an essentially small `k`-linear abelian rigid
symmetric monoidal category with bilinear tensor product, `End(𝟙) = k`, and all objects of
finite length. -/
structure PretannakianCat (k : Type u) [Field k] where
  /-- The underlying type of objects. -/
  carrier : Type (u + 1)
  [category : Category.{u} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [symmetric : SymmetricCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  [rigid : RightRigidCategory carrier]
  [isPretannakian : IsPretannakian k carrier]

section Defs

variable {k : Type u} [Field k]

instance (C : PretannakianCat k) : Category.{u} C.carrier := C.category
instance (C : PretannakianCat k) : Abelian C.carrier := C.abelian
instance (C : PretannakianCat k) : Linear k C.carrier := C.linear
instance (C : PretannakianCat k) : MonoidalCategory C.carrier := C.monoidal
instance (C : PretannakianCat k) : SymmetricCategory C.carrier := C.symmetric
instance (C : PretannakianCat k) : MonoidalPreadditive C.carrier := C.monoidalPreadditive
instance (C : PretannakianCat k) : MonoidalLinear k C.carrier := C.monoidalLinear
instance (C : PretannakianCat k) : RightRigidCategory C.carrier := C.rigid

/-- A tensor functor between pretannakian categories: a `k`-linear symmetric monoidal exact
functor (braided strong monoidal, additive, `k`-linear, preserving finite limits and finite
colimits). -/
structure TensorFunctor (C D : PretannakianCat k) where
  /-- The underlying functor. -/
  functor : C.carrier ⥤ D.carrier
  [braided : functor.Braided]
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [preservesFiniteLimits : PreservesFiniteLimits functor]
  [preservesFiniteColimits : PreservesFiniteColimits functor]

instance {C D : PretannakianCat k} (F : TensorFunctor C D) : F.functor.Braided := F.braided
instance {C D : PretannakianCat k} (F : TensorFunctor C D) : F.functor.Additive := F.additive
instance {C D : PretannakianCat k} (F : TensorFunctor C D) : F.functor.Linear k := F.linear
instance {C D : PretannakianCat k} (F : TensorFunctor C D) :
    PreservesFiniteLimits F.functor := F.preservesFiniteLimits
instance {C D : PretannakianCat k} (F : TensorFunctor C D) :
    PreservesFiniteColimits F.functor := F.preservesFiniteColimits

/-- A tensor functor is injective if it is fully faithful and sends simple objects to simple
objects (condition (1) of the first lemma of Section 3.1 of the paper). -/
def TensorFunctor.IsInjective {C D : PretannakianCat k} (F : TensorFunctor C D) : Prop :=
  F.functor.Full ∧ F.functor.Faithful ∧ ∀ X : C.carrier, Simple X → Simple (F.functor.obj X)

/-- A tensor functor `F : C ⥤ D` is surjective if every object of `D` is a subquotient of an
object `F X`: a quotient of a subobject of `F X`. -/
def TensorFunctor.IsSurjective {C D : PretannakianCat k} (F : TensorFunctor C D) : Prop :=
  ∀ Y : D.carrier, ∃ (X : C.carrier) (Z : D.carrier) (i : Z ⟶ F.functor.obj X) (p : Z ⟶ Y),
    Mono i ∧ Epi p

/-- `D` is incompressible: every tensor functor out of `D` is injective. -/
def Incompressible (D : PretannakianCat k) : Prop :=
  ∀ (T : PretannakianCat k) (F : TensorFunctor D T), F.IsInjective

/-- `D` is subterminal: for every pretannakian `T`, any two tensor functors `T ⥤ D` are
isomorphic as tensor functors (by a monoidal natural isomorphism). -/
def Subterminal (D : PretannakianCat k) : Prop :=
  ∀ (T : PretannakianCat k) (F G : TensorFunctor T D),
    ∃ e : F.functor ≅ G.functor, NatTrans.IsMonoidal e.hom

/-- `D` is a Bezrukavnikov category: for every surjective tensor functor `T₁ ⥤ T₂` between
pretannakian categories and every tensor functor `T₁ ⥤ D`, there is a tensor functor
`T₂ ⥤ D`. -/
def Bezrukavnikov (D : PretannakianCat k) : Prop :=
  ∀ (T₁ T₂ : PretannakianCat k) (P : TensorFunctor T₁ T₂), P.IsSurjective →
    TensorFunctor T₁ D → Nonempty (TensorFunctor T₂ D)

end Defs

/-- Conjecture of Coulembier, Etingof and Ostrik (arXiv:2306.09745, abstract): every
incompressible pretannakian category over an algebraically closed field is subterminal and a
Bezrukavnikov category (the converse of the easy implication). -/
theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k] (D : PretannakianCat k),
    Incompressible D → Subterminal D ∧ Bezrukavnikov D := by
  sorry

end OMA.S_arxiv_2306_09745
