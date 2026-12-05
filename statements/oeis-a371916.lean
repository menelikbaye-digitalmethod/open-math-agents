import Mathlib

/-!
# A371916: zeroless analog of the tetranacci numbers

Source: https://oeis.org/A371916
Credit: @jarrettbranch

A371916 is the zeroless analog of the tetranacci numbers: `a(0) = a(1) = a(2) = a(3) = 1`, and
`a(n)` is `a(n-1) + a(n-2) + a(n-3) + a(n-4)` with all zero digits removed:
`1, 1, 1, 1, 4, 7, 13, 25, 49, 94, 181, 349, 673, 1297, 25, ...` (`2500 ↦ 25`). The entry records:
*It is not known whether this sequence cycles, but it is conjectured to cycle just like A243063
and A371911.*

Conventions:
* Removing the zero digits of `m` is `Nat.ofDigits 10 ((Nat.digits 10 m).filter (· ≠ 0))`.
* "Cycles" is eventual periodicity: there are `N` and `P > 0` with `a(m + P) = a(m)` for all
  `m ≥ N`.
-/

namespace OMA.S_oeis_a371916

/-- Remove the zero digits of `m` (in base 10). -/
def zeroless (m : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 m).filter (· ≠ 0))

/-- The zeroless tetranacci sequence A371916. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 => zeroless (a n + a (n + 1) + a (n + 2) + a (n + 3))

/-- OEIS A371916 conjecture: the sequence is eventually periodic. -/
theorem main : ∃ N P : ℕ, 0 < P ∧ ∀ m : ℕ, N ≤ m → a (m + P) = a m := by
  sorry

end OMA.S_oeis_a371916
