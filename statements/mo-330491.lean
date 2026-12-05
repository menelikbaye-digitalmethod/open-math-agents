import Mathlib

/-!
# Special monomorphism to encode the inclusion of topological submonoids

Source: https://mathoverflow.net/questions/330491
Credit: @harryxo

In the category of topological monoids, compare the inclusions into the additive real
monoid from the nonnegative reals with the subspace topology and with the discrete
topology. Is there a class of monomorphisms, defined internally and less restrictive
than strong or extremal monomorphisms, that contains the first and excludes the second?

Formalization notes:
* Additive notation applies to all monoids in the category. No commutativity is required.
* The two source objects use the same additive monoid of nonnegative reals and both maps
  are coercion to the reals. Only their domain topologies differ.
* An internal class is specified by a test object `D`. A member is a monomorphism that
  is extremal for factors inducing bijections on maps out of `D`. This factor test uses
  the hom-sets and composition of the category. The conjecture asks for a test object
  whose class contains the strong and extremal monomorphisms and distinguishes the two
  given inclusions. A disproof would rule this out for every such test object.
-/

namespace OMA.S_mo_330491

open CategoryTheory

/-- A topological monoid in additive notation. -/
structure TopAddMon where
  carrier : Type
  [addMonoid : AddMonoid carrier]
  [topology : TopologicalSpace carrier]
  [continuousAdd : ContinuousAdd carrier]

instance : CoeSort TopAddMon Type := ⟨TopAddMon.carrier⟩
instance (X : TopAddMon) : AddMonoid X := X.addMonoid
instance (X : TopAddMon) : TopologicalSpace X := X.topology
instance (X : TopAddMon) : ContinuousAdd X := X.continuousAdd

instance : Category TopAddMon where
  Hom X Y := ContinuousAddMonoidHom X Y
  id X := ⟨AddMonoidHom.id X, continuous_id⟩
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev realMonoid : TopAddMon := ⟨ℝ⟩
abbrev usualNonnegative : TopAddMon := ⟨NNReal⟩

def discreteNonnegative : TopAddMon := by
  letI : TopologicalSpace NNReal := ⊥
  letI : DiscreteTopology NNReal := ⟨rfl⟩
  letI : ContinuousAdd NNReal := ⟨continuous_of_discreteTopology⟩
  exact ⟨NNReal⟩

def usualInclusion : usualNonnegative ⟶ realMonoid :=
  ⟨NNReal.toRealHom.toAddMonoidHom, NNReal.continuous_coe⟩

def discreteInclusion : discreteNonnegative ⟶ realMonoid := by
  letI : DiscreteTopology discreteNonnegative := ⟨rfl⟩
  exact ⟨NNReal.toRealHom.toAddMonoidHom, continuous_of_discreteTopology⟩

/-- Extremality with respect to all epimorphisms. -/
def IsExtremalMono {X Y : TopAddMon} (m : X ⟶ Y) : Prop :=
  Mono m ∧ ∀ (Z : TopAddMon) (e : X ⟶ Z) (g : Z ⟶ Y),
    e ≫ g = m → Epi e → IsIso e

/-- Extremality with respect to maps inducing bijections on morphisms from `D`. -/
def IsExtremalFor {X Y : TopAddMon} (D : TopAddMon) (m : X ⟶ Y) : Prop :=
  Mono m ∧ ∀ (Z : TopAddMon) (e : X ⟶ Z) (g : Z ⟶ Y),
    e ≫ g = m → Function.Bijective (fun k : D ⟶ X => k ≫ e) → IsIso e

theorem main : ∃ D : TopAddMon,
    (∀ (X Y : TopAddMon) (m : X ⟶ Y),
      (StrongMono m ∨ IsExtremalMono m) → IsExtremalFor D m) ∧
    IsExtremalFor D usualInclusion ∧ ¬ IsExtremalFor D discreteInclusion := by
  sorry

end OMA.S_mo_330491
