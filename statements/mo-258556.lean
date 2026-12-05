import Mathlib

open scoped Finset symmDiff

namespace OMA.S_mo_258556

/-- A constant-weight family with separation b and half-overlap with every
set of size at least ceil(a/2) + floor((b-1)/2), whenever that threshold is
at most a. In particular, a and b can both be sublinear in n. -/
theorem main : ∀ n a b c : ℕ, 0 < a → a ≤ n → 0 < b →
    (a + 1) / 2 + (b - 1) / 2 ≤ min a c →
    ∃ F : Finset (Finset (Fin n)),
      (∀ S ∈ F, #S = a) ∧
      (∀ S ∈ F, ∀ U ∈ F, S ≠ U → b ≤ #(S ∆ U)) ∧
      (∀ T : Finset (Fin n), c ≤ #T → ∃ S ∈ F, a ≤ 2 * #(S ∩ T)) := by
  sorry

end OMA.S_mo_258556
