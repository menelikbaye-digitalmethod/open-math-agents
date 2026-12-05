import Mathlib

/-!
# OEIS A383398: smallest number whose sum with every previous term is abundant

Source: https://oeis.org/A383398
Credit: Sudharsan Rajendiran

A383398: `a(n)` is the smallest number whose sum with any previous term is abundant (offset 1,
`a(1) = 1`). The author of the entry conjectures that all the terms are odd integers ending in 1 or
9; we state: every term is congruent to 1 or 9 modulo 10 (which makes it odd).

Conventions: `m` is abundant if `sigma(m) > 2m`. `terms k = [a(k+1), ..., a(1)]` (newest first),
`terms 0 = [1]`; `next l` is the least positive `m` such that `m + x` is abundant for every `x` in
`l` (an `sInf`; such `m` exists in every computed case, and the `sInf` convention would give 0
otherwise). `a n` is read off the reversed list for `n >= 1`.
-/

namespace OMA.S_oeis_a383398

/-- `m` is abundant: the sum of its divisors exceeds `2m`. -/
def IsAbundant (m : ℕ) : Prop := 2 * m < ∑ d ∈ m.divisors, d

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ := sInf {m | 0 < m ∧ ∀ x ∈ l, IsAbundant (m + x)}

/-- `terms k = [a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A383398(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n % 10 = 1 ∨ a n % 10 = 9 := by
  sorry

end OMA.S_oeis_a383398
