import Mathlib

/-!
# Real-valued continuous functions on compact T₁ spaces
Source: https://mathoverflow.net/questions/359588
Credit: @Aryan-Poonacha
The source asks: Does $X$ admit a non-constant continuous function into the real numbers?
There was no accepted answer on 2026-11-29. The answer and proof are this submission's own.
The bracketed question about multiplier algebras is left out.
-/

namespace OMA.S_mo_359588

theorem main : ¬ (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [BaireSpace X] [Nontrivial X],
    ∃ f : X → ℝ, Continuous f ∧ ∃ a b : X, f a ≠ f b) := by
  sorry

end OMA.S_mo_359588
