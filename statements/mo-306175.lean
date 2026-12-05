import Mathlib

namespace OMA.S_mo_306175

/-- MathOverflow 306175. Does the complex plane admit a proper dense
connected additive subgroup that is Borel in the usual topology? -/
theorem main :
    ∃ H : AddSubgroup ℂ,
      H ≠ ⊤ ∧ Dense (H : Set ℂ) ∧ IsConnected (H : Set ℂ) ∧ MeasurableSet (H : Set ℂ) := by
  sorry

end OMA.S_mo_306175
