import Mathlib

/-!
# OEIS A270026: Smallest base in which n has a digit 0

Source: https://oeis.org/A270026
Credit: Sudharsan Rajendiran

A270026(n) (offset 1) is the smallest `b` for which the base-`b` representation of `n` contains at
least one 0, or `0` if no such base exists (only `n = 1`). The OEIS entry conjectures that the only
terms that are neither 2 nor 3 are `a(7)` and `a(32767)`, which are 7 and 5 respectively.

The initial term `a(1) = 0` (no base works for `n = 1`) is also neither 2 nor 3; it is a
convention of the definition rather than part of the conjecture, so we state the conjecture for
`n >= 2`: if `a(n)` is neither 2 nor 3 then `n = 7` or `n = 32767`; together with the stated values
`a(7) = 7` and `a(32767) = 5`.

Conventions: bases are integers `b >= 2`, and the base-`b` digits of `n` are `Nat.digits b n`.
-/

namespace OMA.S_oeis_a270026

open Classical in
/-- A270026(n): the smallest base `b >= 2` in which `n` has a digit 0, or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b n then Nat.find h else 0

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n ≠ 2 → a n ≠ 3 → n = 7 ∨ n = 32767) ∧ a 7 = 7 ∧ a 32767 = 5 := by
  sorry

end OMA.S_oeis_a270026
