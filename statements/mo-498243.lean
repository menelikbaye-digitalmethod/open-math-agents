import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Embedding a Tannakian category in a hereditary one

Source: https://mathoverflow.net/questions/498243 (David Corwin, 2025-07-24; CC BY-SA).
Credit: @Toolbloxindex

Let $\mathcal{T}$ be a Tannakian category. Is it true that we can always find a hereditary Tannakian category $\mathcal{T}'$ such that $\mathcal{T}$ is equivalent (as a Tannakian category) to a Tannakian subcategory of $\mathcal{T}'$?

Conventions: The base field is arbitrary and is shared by the two categories. A Tannakian category is a rigid abelian symmetric monoidal category with bilinear tensor product over the base field, with scalar endomorphisms of its unit, and with an exact faithful linear symmetric strong monoidal fibre functor to finite-dimensional vector spaces over a field extension. Mathlib's `FGModuleCat` models those vector spaces. Exactness for additive functors is preservation of finite limits and colimits. A hereditary abelian category has vanishing Ext in all natural-number degrees at least two, expressed by Mathlib's `HasProjectiveDimensionLE` at one for every object. Equivalence to a Tannakian subcategory is expressed by a fully faithful exact linear symmetric strong monoidal functor whose essential image is closed under subobjects and quotients. The categories and fields are universe-polymorphic. The ambient category takes the maximum of the base field, source object and source morphism universes for its object and morphism types. The extension field for a fibre functor and its vector space carriers take the maximum of the base field and the corresponding category's object and morphism universes.

Not stated here: The neutral-case construction with a free prounipotent group, the suggested free-group representation approach, the proposed preservation of Ext¹ between semisimple objects, the suggested criterion involving the unipotent radical, and the speculation involving H².
-/

namespace OMA.S_mo_498243

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe v u w v' u'

/-- A fibre functor to finite-dimensional vector spaces over an extension of the base field. -/
def HasFibreFunctor (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [SymmetricCategory C] : Prop :=
  ∃ (K : Type (max u v w)) (_ : Field K) (_ : Algebra k K)
    (F : C ⥤ FGModuleCat.{max u v w} K),
    F.Faithful ∧ Nonempty F.Braided ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      (∀ (X Y : C) (a : k) (f : X ⟶ Y),
        F.map (a • f) = algebraMap k K a • F.map f)

/-- The Tannakian conditions on a linear abelian symmetric monoidal category. -/
def IsTannakian (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [SymmetricCategory C] : Prop :=
  Nonempty (RigidCategory C) ∧
    (∃ (_ : MonoidalPreadditive C), MonoidalLinear k C) ∧
    Function.Bijective (fun a : k => a • 𝟙 (𝟙_ C)) ∧
    HasFibreFunctor k C

/-- An abelian category is hereditary when every object has projective dimension at most one,
in the sense of vanishing higher Ext. -/
def IsHereditary (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∀ X : C, HasProjectiveDimensionLE X 1

/-- A linear exact fully faithful symmetric tensor functor whose essential image is
closed under subobjects and quotients. -/
def IsTannakianEmbedding (k : Type w) [Field k] {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
    (F : C ⥤ D) : Prop :=
  Nonempty F.FullyFaithful ∧ F.Linear k ∧ Nonempty F.Braided ∧
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
    (∀ (X : C) (Y : D) (i : Y ⟶ F.obj X) [Mono i], F.essImage Y) ∧
    (∀ (X : C) (Y : D) (p : F.obj X ⟶ Y) [Epi p], F.essImage Y)

theorem main :
    ∀ (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
      [MonoidalCategory C] [SymmetricCategory C],
      (IsTannakian k C →
        ∃ (D : Type (max u v w)) (_ : Category.{max u v w} D) (_ : Abelian D)
          (_ : Linear k D) (_ : MonoidalCategory D) (_ : SymmetricCategory D) (F : C ⥤ D),
          IsTannakian k D ∧ IsHereditary D ∧ IsTannakianEmbedding k F) := by
  sorry

end OMA.S_mo_498243
