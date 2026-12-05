import Mathlib

/-!
# A379854: a walk on the integers by cube steps

Source: https://oeis.org/A379854
Credit: @jarrettbranch

A379854 is `a(0) = 0`, and for any `n > 0`, `a(n)` is the least integer (in absolute value) not yet
in the sequence such that the absolute difference of `a(n-1)` and `a(n)` is a cube; in case of a
tie, preference is given to the positive value: `0, 1, 2, 3, 4, -4, -3, -2, -1, 7, ...`. The entry
records: *Conjecture: Every integer (positive or negative) appears in this sequence.*

Conventions:
* The candidates are ordered by absolute value with the positive one first, i.e. by the code
  `0, 1, -1, 2, -2, ...`: `decode k = (k + 1) / 2` for odd `k` and `-(k / 2)` for even `k`. The next
  term is `decode` of the least code `k` whose integer is unused and differs from `a(n-1)` by a
  positive cube (the difference is nonzero, since the value is unused). A large cube step always
  works, so `sInf` is the actual minimum.
* `terms n` is the list `[a(0), ..., a(n)]`.
-/

namespace OMA.S_oeis_a379854

/-- The integers in the order `0, 1, -1, 2, -2, ...` (least absolute value, positive first). -/
def decode (k : ℕ) : ℤ := if k % 2 = 1 then ((k + 1) / 2 : ℕ) else -((k / 2 : ℕ) : ℤ)

/-- `terms n = [a(0), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
    let L := terms n
    let prev := L.getLast?.getD 0
    L ++ [decode (sInf {k | decode k ∉ L ∧ ∃ c : ℕ, 0 < c ∧ |prev - decode k| = (c : ℤ) ^ 3})]

/-- OEIS A379854 conjecture: every integer appears in the sequence. -/
theorem main : ∀ z : ℤ, ∃ n : ℕ, z ∈ terms n := by
  sorry

end OMA.S_oeis_a379854
