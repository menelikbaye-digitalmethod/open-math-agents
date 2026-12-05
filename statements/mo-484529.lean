import Mathlib

/-!
# Projective modules over locally finite categories

Source: https://mathoverflow.net/questions/484529
Credit: @stoyanov-x

We read a locally finite-dimensional category as a category linear over a field
whose morphism spaces are finite-dimensional.  Its left modules are additive
linear functors to vector spaces.  The statement below follows the source:
a projective module which is a coproduct of representables has the property
that every direct summand admits a decomposition into indecomposable modules.
-/

namespace OMA.S_mo_484529

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

variable (K : Type w) [Field K]
variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear K C]
variable [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)]

/-- The source's locally finite-dimensional condition: all morphism spaces are
finite-dimensional over the base field. -/
def LocallyFiniteDimensional : Prop :=
  ∀ X Y : C, Module.Finite K (X ⟶ Y)

/-- The projective left module represented by an object, namely `Hom(X,-)`. -/
noncomputable def representableLeft (X : C) : C ⥤ ModuleCat.{v} K :=
  (linearCoyoneda K C).obj (op X)

/-- A module is a small coproduct of representable left modules. -/
def IsCoproductOfRepresentables
    (M : C ⥤ ModuleCat.{v} K) : Prop :=
  ∃ (I : Type v) (x : I → C),
    Nonempty (M ≅ ∐ fun i => representableLeft K C (x i))

/-- A module is a direct summand of another module. -/
def IsDirectSummand (P M : C ⥤ ModuleCat.{v} K) : Prop :=
  ∃ Q : C ⥤ ModuleCat.{v} K, Nonempty (M ≅ P ⊞ Q)

/-- The module is a small coproduct of indecomposable modules. -/
def HasIndecomposableDecomposition
    (P : C ⥤ ModuleCat.{v} K) : Prop :=
  ∃ (J : Type v) (Q : J → C ⥤ ModuleCat.{v} K),
    Nonempty (P ≅ ∐ Q) ∧ ∀ j, Indecomposable (Q j)

theorem main :
    LocallyFiniteDimensional K C →
      ∀ (M P : C ⥤ ModuleCat.{v} K),
        Projective M →
        IsCoproductOfRepresentables K C M →
        IsDirectSummand K C P M →
        HasIndecomposableDecomposition K C P := by
  sorry

end OMA.S_mo_484529

