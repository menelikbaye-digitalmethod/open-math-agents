import Mathlib

namespace OMA.S_mo_459869

/-- For the segment with vertices 0 and 1, normalizing two independent
uniform weights leads to the condition U/(U+V)≤1/4 exactly when U≤V/3.
The triangular region in the unit square has cross-section area 1/6,
rather than the uniform segment probability 1/4. This formalizes the
condition and cross-section integral; the identification of that area with
probability via Fubini is not formalized here.

Source: https://mathoverflow.net/questions/459869
Formalization: The ratio equivalence and exact triangular area integral. -/
theorem main :
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u+v →
      (u/(u+v) ≤ 1/4 ↔ u ≤ v/3)) ∧
    (∫ v in (0:ℝ)..1, v/3) = 1/6 ∧ (1/6:ℝ) ≠ 1/4 := by
  sorry

end OMA.S_mo_459869