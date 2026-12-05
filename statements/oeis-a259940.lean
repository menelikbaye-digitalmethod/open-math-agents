import Mathlib

/-!
# OEIS A259940: Goldbach's conjecture on numbers n with n^2+1 prime

Source: https://oeis.org/A259940
Credit: Sudharsan Rajendiran

Let `A` be the set of numbers `a` for which `a^2 + 1` is prime (A005574: 1, 2, 4, 6, 10, ...).
A259940 (offset 1) lists, for each element `A005574(n)`, the number of decompositions
`A005574(n) = b + c` with `b ≤ c` in `A`; data 0, 1, 1, 1, 1, 1, 2, 3, 2, ...
The entry (Michel Lagneau, Jul 2015) quotes a conjecture of Goldbach: every `a` in `A` with
`a > 1` can be written as `a = b + c` with `b, c` in `A`, i.e. A259940(n) ≥ 1 for `n ≥ 2`.

Formalization conventions: `InA a` is `(a ^ 2 + 1).Prime` over `ℕ`; `0` is not in `A` since
`0 ^ 2 + 1 = 1` is not prime, so `b` and `c` are automatically positive; `b = c` is allowed
(as in `2 = 1 + 1`).
-/

namespace OMA.S_oeis_a259940

/-- `a` belongs to A005574: `a ^ 2 + 1` is prime. -/
abbrev InA (a : ℕ) : Prop := (a ^ 2 + 1).Prime

theorem main : ∀ a : ℕ, InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  sorry

end OMA.S_oeis_a259940
