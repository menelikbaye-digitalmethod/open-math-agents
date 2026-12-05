import Mathlib

namespace OMA.S_mo_222499

abbrev Cantor := ℕ → Bool

inductive Probe where
  | generic
  | point (b : Cantor)

instance : TopologicalSpace Probe :=
  TopologicalSpace.generateFrom {s | Probe.generic ∈ s ∧ IsOpen (Probe.point ⁻¹' s)}

theorem main : ∀ (X : Type*) [TopologicalSpace X],
    (∀ F : Set X, IsClosed F → Finite (ConnectedComponents F)) ↔
      ∀ f : X → Probe, Continuous f → (Set.range f).Finite := by sorry

end OMA.S_mo_222499
