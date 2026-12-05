import Mathlib

/-!
# Why equaliser of product and terminal object is coproduct?

Source: https://mathoverflow.net/questions/461162
Credit: @marcusbuffett

For a sheaf of sets on a discrete space, restriction identifies its sections over
an open set with the product of the sections over its singleton opens. The
coproduct formula printed immediately after the equalizer need not hold.
-/

namespace OMA.S_mo_461162

universe u v

open CategoryTheory Opposite TopologicalSpace TopCat

def pointOpen {X : TopCat} [DiscreteTopology X] (x : X) : Opens X :=
  ⟨{x}, isOpen_discrete _⟩

def pointRestrictions {X : TopCat} [DiscreteTopology X]
    (F : X.Presheaf (Type v)) (U : Opens X) (s : F.obj (op U))
    (x : U) : F.obj (op (pointOpen (x : X))) :=
  F.map (homOfLE (show pointOpen (x : X) ≤ U from Set.singleton_subset_iff.mpr x.2)).op s

theorem main :
    (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X, Function.Bijective (pointRestrictions F U)) ∧
    ¬ (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X,
      Nonempty (F.obj (op U) ≃ Σ x : U, F.obj (op (pointOpen (x : X))))) := by
  sorry

end OMA.S_mo_461162
