import Mathlib

/-!
# The Banach contraction mapping principle

The question asks for a proof of local well-posedness of a quadratic Schrödinger equation on the torus,
noting that it does not follow directly from the Banach contraction mapping principle. Formalized here:
that principle: a contraction of a nonempty complete metric space has exactly one fixed point.

Source: https://mathoverflow.net/questions/317424
-/

namespace OMA.S_mo_317424

theorem main : ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] (K : NNReal) (f : X → X),
    ContractingWith K f → ∃! x, f x = x := by
  sorry

end OMA.S_mo_317424
