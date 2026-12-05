import Mathlib

/-!
# OEIS A275168: positive integers not of the form x^3 + 3y^2 + z^2

Source: https://oeis.org/A275168
Credit: Sudharsan Rajendiran

A275168 lists the positive integers not of the form `x^3 + 3 y^2 + z^2` with `x, y, z`
nonnegative integers. Zhi-Wei Sun conjectured (Jul 2016) that the sequence has exactly 150 terms,
the largest of which is 182842; thus any integer `n > 182842` can be written as
`x^3 + 3 y^2 + z^2`. We state: the set of exceptions has exactly 150 elements (`Set.ncard` of an
infinite set is `0`, so this also asserts finiteness), `182842` is an exception, and every
`n > 182842` is representable.

Conventions: `x, y, z` range over `ℕ`.
-/

namespace OMA.S_oeis_a275168

/-- `n` can be written as `x^3 + 3 y^2 + z^2` with `x, y, z` nonnegative integers. -/
def Rep (n : ℕ) : Prop := ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2

theorem main :
    Set.ncard {n : ℕ | 0 < n ∧ ¬ Rep n} = 150 ∧ ¬ Rep 182842 ∧
      ∀ n : ℕ, 182842 < n → Rep n := by
  sorry

end OMA.S_oeis_a275168
