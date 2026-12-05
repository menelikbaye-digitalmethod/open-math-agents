import Mathlib

/-!
The question asks how the homotopy method and the contraction mapping principle prove the inverse
function theorem on Banach spaces. This file states the contraction mapping principle those proofs
rest on: a contraction of a nonempty complete metric space has exactly one fixed point.

Source: https://mathoverflow.net/questions/391652
-/

namespace OMA.S_mo_391652

/-- Banach's fixed point theorem: a contraction of a nonempty complete metric space has a unique
fixed point. -/
theorem main : ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] (K : NNReal) (f : X → X),
    ContractingWith K f → ∃! x, f x = x := by
  sorry

end OMA.S_mo_391652
