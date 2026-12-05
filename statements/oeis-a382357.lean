import Mathlib

/-!
# A382357: greedy sequence whose adjacent 2-adic valuations differ by exactly one

Source: https://oeis.org/A382357
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: lexicographically earliest sequence of distinct positive integers such that the 2-adic
valuations of adjacent terms differ exactly by one.
Data (offset 1): `1, 2, 3, 6, 4, 8, 12, 10, 5, 14, 7, 18, 9, 22, 11, 26, 13, 30, 15, 34, ...`

Conjecture (R. Sigrist, comment in the entry): this sequence is a permutation of the positive
integers.

Formalization. Every admissible finite beginning can be continued (from a term of valuation `k`
there are infinitely many unused integers of valuation `k + 1`), so the lexicographically earliest
sequence is the greedy one: each term is the least positive integer that differs from all previous
terms and whose 2-adic valuation differs by exactly one from that of the previous term (no
valuation condition for the first term). This is the definition `a` below, indexed from 0, so the
OEIS term `a(n)` is `a (n - 1)` here. The terms are positive and distinct by construction; the
content of the conjecture is that every positive integer occurs.
-/

namespace OMA.S_oeis_a382357

/-- `a n` (OEIS `a(n+1)`): the least positive integer different from `a 0, ..., a (n - 1)` whose
2-adic valuation differs by exactly one from that of `a (n - 1)` (no such condition for `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, a i ≠ x) ∧
    ∀ _h : 0 < n, (padicValNat 2 x = padicValNat 2 (a (n - 1)) + 1 ∨
      padicValNat 2 x + 1 = padicValNat 2 (a (n - 1)))}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- The sequence is a permutation of the positive integers: every positive integer occurs, and no
integer occurs twice. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n, a n = m) ∧ Function.Injective a := by sorry

end OMA.S_oeis_a382357
