import Mathlib

/-!
# A338119: integers that are not `x^2 + y^2 + z^2 + w^2` with `x + y + 2z` a positive power of 4

Source: https://oeis.org/A338119
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A338119 lists the positive integers not congruent to 0 or 2 modulo 8 which cannot be written
as `x^2 + y^2 + z^2 + w^2` with `x + y + 2*z` a positive power of 4, where `x, y, z, w` are
nonnegative integers: 1, 15, 22, 23, 27, 31, 36, 37, 38, 183, 193, ...

Conjecture (OEIS comment): the sequence has exactly 124 terms as listed in the b-file with
10839 the last one.

Formalization notes:
* A positive power of 4 is `4^k` with `k >= 1`.
* The statement says that the set of terms has exactly 124 elements and that 10839 is its
  greatest element. (A direct computation up to 30000 finds exactly 124 terms, the last one
  being 10839, and the first 67 of them are the terms displayed in the entry.) The individual
  values in the b-file are not restated.
-/

namespace OMA.S_oeis_a338119

/-- `n = x^2 + y^2 + z^2 + w^2` with `x + y + 2z` a positive power of 4. -/
def Rep (n : ℕ) : Prop :=
  ∃ x y z w k : ℕ, 0 < k ∧ x + y + 2 * z = 4 ^ k ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

/-- The terms of A338119. -/
def S : Set ℕ :=
  {n : ℕ | 0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ Rep n}

/-- The sequence has exactly 124 terms and its last term is 10839. -/
theorem main : S.ncard = 124 ∧ IsGreatest S 10839 := by
  sorry

end OMA.S_oeis_a338119
