import Mathlib

namespace OMA.S_oeis_a347306

/-- The admissible next terms of Olson's sequence A347113. Lean index 0
is OEIS index 1. -/
def candidate (s : ℕ → ℕ) (n k : ℕ) : Prop :=
  0 < k ∧ (∀ i ≤ n, s i ≠ k) ∧
  k ≠ s n + 1 ∧ 1 < k.gcd (s n + 1)

/-- The initial term and the least-candidate rule defining A347113. -/
def olson (s : ℕ → ℕ) : Prop :=
  s 0 = 1 ∧ ∀ n, IsLeast {k | candidate s n k} (s (n + 1))

/-- Every positive number has a first occurrence in A347113, so the
corresponding A347306 index never equals -1. -/
theorem main : ∀ s : ℕ → ℕ, olson s → ∀ m : ℕ, 0 < m → ∃ n, s n = m := by
  sorry

end OMA.S_oeis_a347306
