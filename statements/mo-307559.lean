import Mathlib

/-! # Generalize ℤ/p-space for irrational α
Source: https://mathoverflow.net/questions/307559 -/
namespace OMA.S_mo_307559
open scoped Topology

/-- A nonempty free α-space has no continuous equivariant map to a discrete
free cyclic p-space. An integer acts by the corresponding generator power. -/
theorem main :
    ∀ (α : ℝ), Irrational α →
    ∀ (p : ℕ), 2 ≤ p →
    ∀ (X : Type*) [TopologicalSpace X] [AddAction ℤ X], Nonempty X →
      (∀ (x : X) (a : ℕ → ℤ),
        Filter.Tendsto (fun n => a n +ᵥ x) Filter.atTop (𝓝 x) ↔
        Filter.Tendsto (fun n => a n • (α : AddCircle (1 : ℝ))) Filter.atTop (𝓝 0)) →
    ∀ (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] [AddAction (ZMod p) Y],
      (∀ y : Y, (1 : ZMod p) +ᵥ y ≠ y) →
      ¬ ∃ f : X → Y, Continuous f ∧
        ∀ (m : ℤ) (x : X), f (m +ᵥ x) = (m : ZMod p) +ᵥ f x := by
  sorry

end OMA.S_mo_307559
