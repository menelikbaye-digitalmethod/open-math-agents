import Mathlib

/-!
# A230506: Sums of three terms of a sparse prime sequence

Source: https://oeis.org/A230506
Conjecture (i): https://oeis.org/A230507
-/

namespace OMA.S_oeis_a230506

/-- Membership in A230506. Primality excludes zero. -/
def IsTerm (m : ℕ) : Prop :=
  (2 * m + 1).Prime ∧ (2 * m ^ 3 + 1).Prime

/-- Every integer greater than two is a sum of three terms of A230506.
The terms may repeat. -/
theorem main :
    ∀ n : ℕ, 2 < n → ∃ a b c : ℕ,
      a ≤ b ∧ b ≤ c ∧ n = a + b + c ∧
        IsTerm a ∧ IsTerm b ∧ IsTerm c := by
  sorry

end OMA.S_oeis_a230506
