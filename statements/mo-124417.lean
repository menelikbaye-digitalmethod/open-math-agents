import Mathlib

namespace OMA.S_mo_124417

/-- The additive group of the field ℚ is not simple: its subgroup of
integer multiples of 1 contains 1 but not 1/2. This gives a concrete
contrast with prime fields, without proposing a classification of groups
analogous to arbitrary fields.

Source: https://mathoverflow.net/questions/124417
Formalization: An explicit nonzero proper additive subgroup of ℚ. -/
theorem main : ∃ H : AddSubgroup ℚ, (1:ℚ) ∈ H ∧ (1/2:ℚ) ∉ H := by
  sorry

end OMA.S_mo_124417