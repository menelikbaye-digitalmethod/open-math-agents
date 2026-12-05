import Mathlib

/-! Weaker form of irreducible surjections
https://mathoverflow.net/questions/31373 -/

namespace OMA.S_mo_31373

def QuasiIrreducible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
    ∀ C : Set X, IsClosed C → f '' C = Set.univ → C = Set.univ

/-- A dense-transversal characterization, with an application to split surjections
in Hausdorff spaces, and an example outside the closed-map case. -/
theorem main :
    (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      QuasiIrreducible f ↔ Continuous f ∧ Function.Surjective f ∧
        ∀ s : Y → X, Function.RightInverse s f → DenseRange s) ∧
    (∀ {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
      (f : X → Y) (s : Y → X), QuasiIrreducible f → Continuous s →
        Function.RightInverse s f → Function.LeftInverse s f) ∧
    (∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      QuasiIrreducible f ∧ ¬ IsClosedMap f) := by sorry

end OMA.S_mo_31373
