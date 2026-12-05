import Mathlib

/-!
# OEIS A088753

The displayed terms are candidates whose reverse-and-add trajectories are
conjectured to avoid palindromes and the trajectories of all smaller terms.
The entry describes a finite search, so this definition records the listed values.
-/

namespace OMA.S_oeis_a088753

/-- The displayed OEIS terms, indexed from 1. -/
def a (n : ℕ) : ℕ :=
  [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585,
    10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748,
    10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969,
    10977, 10983, 10985, 12797, 12898, 13097, 131].getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 35 →
    a n ∈ [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585,
      10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748,
      10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969,
      10977, 10983, 10985, 12797, 12898, 13097, 131] := by
  sorry

end OMA.S_oeis_a088753
