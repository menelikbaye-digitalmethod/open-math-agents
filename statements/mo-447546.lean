import Mathlib

/-! Source: https://mathoverflow.net/questions/447546 -/

namespace OMA.S_mo_447546

open Set Topology
open scoped Topology.Homotopy

def pathMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {_ _} p => ZerothHomotopy.sound (p.map f.continuous))

def loopMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (x : X) (p : Ω^ (Fin n) X x) : Ω^ (Fin n) Y (f x) :=
  ⟨f.comp p.val, fun y hy => congrArg f (GenLoop.boundary p y hy)⟩

def higherMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (x : X) : π_ n X x → π_ n Y (f x) :=
  Quotient.map (loopMap f n x)
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

def weakComparison (X Y : TopCat) : Prop :=
  ∃ f : C(X, Y), Function.Bijective (pathMap f) ∧
    ∀ n > 0, ∀ x, Function.Bijective (higherMap f n x)

/-- Weak homotopy equivalence of spaces allows a zigzag of weak equivalences. -/
def sameWeakType (X Y : TopCat) : Prop := Relation.EqvGen weakComparison X Y

def locallyWeaklyContractible (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ sameWeakType (TopCat.of U) (TopCat.of Unit)

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [ParacompactSpace X] [ParacompactSpace Y],
      locallyWeaklyContractible X → locallyWeaklyContractible Y →
      ∀ (f : X → Y), IsProperMap f → ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
        ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
          sameWeakType (TopCat.of (f ⁻¹' U : Set X)) (TopCat.of (f ⁻¹' {y} : Set X)) := by sorry

end OMA.S_mo_447546
