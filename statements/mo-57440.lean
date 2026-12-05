import Mathlib

namespace OMA.S_mo_57440

/-- https://mathoverflow.net/questions/57440
For the two-coordinate Hamming graph H(2,q), the domination number is
exactly q. A set dominates iff every pair shares a coordinate with one
of its elements. A diagonal set dominates and has size q, while any set
of fewer than q vertices misses some row and some column simultaneously. -/
theorem main : ∀ (q : ℕ),
    (∀ S : Finset (Fin q × Fin q),
      (∀ x : Fin q × Fin q, ∃ y ∈ S, x.1 = y.1 ∨ x.2 = y.2) → q ≤ S.card) ∧
    (∃ S : Finset (Fin q × Fin q), S.card = q ∧
      ∀ x : Fin q × Fin q, ∃ y ∈ S, x.1 = y.1 ∨ x.2 = y.2) := by
  sorry

end OMA.S_mo_57440
