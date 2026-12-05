import Mathlib

/-!
# Another generalized Lehmer-Euler conjecture
Lehmer's conjecture says there is no composite n with phi(n) dividing n - 1. The
question asks about the generalization where phi(n) divides a * (n - 1) for an integer a.
This formalizes only the finite computation for the first small multipliers a = 1, 2, 3 and
composite n in the range 2 <= n <= 300: the composite solutions are none for a = 1,
exactly 4 and 6 for a = 2, and exactly 9, 21, 65 for a = 3.

Source: https://mathoverflow.net/questions/245556
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_245556

theorem main :
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 1 * (n - 1)) = ∅) ∧
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 2 * (n - 1)) = {4, 6}) ∧
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 3 * (n - 1)) = {9, 21, 65}) := by sorry

end OMA.S_mo_245556
