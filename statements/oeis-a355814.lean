import Mathlib

/-!
# OEIS A355814: least t with exactly n solutions of 1/s^2 + 1/t^2 = 1/p^2 + 1/q^2

Source: https://oeis.org/A355814
Credit: Sudharsan Rajendiran

A355814(n) (offset 1) is the smallest `t` such that `1/s^2 + 1/t^2 = 1/p^2 + 1/q^2` has exactly
`n` solutions `(p, q)` with `p, q < t`, or `-1` if no such `t` exists. The entry conjectures that
`a(n)` is divisible by 35 for odd `n`. We state: for every odd `n`, if `t` is the least positive
integer with exactly `n` such solutions, then `35 ∣ t` (the case `a(n) = -1`, where no such `t`
exists, is not covered).

Conventions: following the examples in the entry, a solution for `t` is an ordered pair `(p, q)` of
positive integers with `p, q < t` such that `1/p^2 + 1/q^2 - 1/t^2 = 1/s^2` for some positive
integer `s` (for given `p, q, t` there is at most one such `s`); the equation is taken in `ℚ`.
-/

namespace OMA.S_oeis_a355814

/-- `(p, q)` is a solution for `t`: some positive integer `s` has
`1/s^2 + 1/t^2 = 1/p^2 + 1/q^2`. -/
def IsSol (t p q : ℕ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ (1 : ℚ) / (s : ℚ) ^ 2 + 1 / (t : ℚ) ^ 2 = 1 / (p : ℚ) ^ 2 + 1 / (q : ℚ) ^ 2

/-- The number of solutions `(p, q)` with `1 ≤ p, q < t`. -/
noncomputable def numSols (t : ℕ) : ℕ :=
  open Classical in
  ((Finset.Ico 1 t ×ˢ Finset.Ico 1 t).filter (fun pq => IsSol t pq.1 pq.2)).card

theorem main :
    ∀ n t : ℕ, Odd n → IsLeast {u : ℕ | 1 ≤ u ∧ numSols u = n} t → 35 ∣ t := by
  sorry

end OMA.S_oeis_a355814
