import Mathlib

/-!
# Fibers over a locally finite stratification by cofibrations

https://mathoverflow.net/questions/216170

We take a nice stratification to be a locally finite partition of a Hausdorff
space, as in the usual Hausdorff setting for stratified spaces. The inclusion
of each stratum has the Hurewicz cofibration property, expressed by the
cylinder retraction, and each restriction is a Hurewicz fibration.
-/

open Set
open scoped unitInterval Topology

namespace OMA.S_mo_216170

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cylinder retraction criterion for a Hurewicz cofibration. -/
def IsCofibration (S : Set X) : Prop :=
  ∃ r : C(I × X, I × X),
    (∀ p, p.1 = 0 ∨ p.2 ∈ S → r p = p) ∧
    (∀ p, (r p).1 = 0 ∨ (r p).2 ∈ S)

/-- A Hurewicz fibration lifts homotopies with any parameter space. -/
def IsFibration (f : C(X, Y)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (u : C(Z, X)) (H : C(I × Z, Y)),
    (∀ z, H (0, z) = f (u z)) →
      ∃ L : C(I × Z, X), (∀ z, L (0, z) = u z) ∧ ∀ p, f (L p) = H p

def restrictTo (f : C(X, Y)) (S : Set X) : C(S, Y) :=
  ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩

abbrev Fiber (f : C(X, Y)) (y : Y) := {x : X // f x = y}

abbrev HomotopyFiber (f : C(X, Y)) (y : Y) :=
  {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}

def comparison (f : C(X, Y)) (y : Y) : C(Fiber f y, HomotopyFiber f y) where
  toFun x := ⟨(x.1, ContinuousMap.const I y), x.2.symm, rfl⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

theorem main :
    ∀ (X Y J : Type) [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
      (f : C(X, Y)) (S : J → Set X),
      LocallyFinite S → (∀ x, ∃! j, x ∈ S j) →
      (∀ j, IsCofibration (S j)) → (∀ j, IsFibration (restrictTo f (S j))) →
      ∀ y, ∃ r : C(HomotopyFiber f y, Fiber f y),
        (r.comp (comparison f y)).Homotopic (ContinuousMap.id _) ∧
        ((comparison f y).comp r).Homotopic (ContinuousMap.id _) := by
  sorry

end OMA.S_mo_216170
