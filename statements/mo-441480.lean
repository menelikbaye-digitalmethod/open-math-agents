import Mathlib

/-!
The question asks about units of abelian number fields that are not cyclotomic units. This file
states the structure theorem those unit groups obey, Dirichlet's unit theorem in rank form: the unit
group of the ring of integers of a number field K has rank equal to the number of infinite places of
K minus one (r₁ + r₂ − 1).

Source: https://mathoverflow.net/questions/441480
-/

namespace OMA.S_mo_441480

/-- Dirichlet's unit theorem: the rank of the unit group is r₁ + r₂ − 1. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℤ (Additive (NumberField.RingOfIntegers K)ˣ) =
      Fintype.card (NumberField.InfinitePlace K) - 1 := by
  sorry

end OMA.S_mo_441480
