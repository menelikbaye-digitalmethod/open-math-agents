import Mathlib

/-!
# OEIS A240697: the smallest `p2 - p1` when `2n = p1 + p4 = p2 + p3`

Source: https://oeis.org/A240697
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest `p2 - p1` when `2n = p1 + p4 = p2 + p3`, where `p1 < p2 ≤ p3 < p4` are
primes; `a(n) = 0` when `2n` cannot be written as the sum of two primes in two or more distinct
ways (offset 1: `0, 0, 0, 0, 2, 0, 4, 2, 2, 4, 2, 2, 4, 6, 2, 10, …`; e.g. `10 = 3 + 7 = 5 + 5`
gives `a(5) = 5 - 3 = 2`). The entry lists, from testing up to `n = 300000`, the terms with a
value other than `2, 4` or `6`:
* `a(n) = 0` for `n = 1, 2, 3, 4, 6`;
* `a(n) = 10` for `n = 16, 76, 181`;
* `a(n) = 12` for `n = 19, 31, 44, 64, 79, 86, 124, 139, 259, 269, 274, 314, 391, 404, 484, 499,
  604, 619, 691, 709, 859, 1054, 1129, 1399, 1469, 1559, 1574, 2729, 4006, 5804`;
* `a(229) = 18` and `a(34) = 24`;
and states the conjecture: except for those listed above, no terms in this sequence take a value
other than `2, 4` or `6`.

Conventions:
* `a n` is the infimum of the achievable differences `p2 - p1`; Mathlib's `sInf` of the empty
  set of natural numbers is `0`, which is exactly the entry's value when no such primes exist.
-/

namespace OMA.S_oeis_a240697

/-- `d = p2 - p1` for primes `p1 < p2 ≤ p3 < p4` with `p1 + p4 = p2 + p3 = 2n`. -/
def IsGap (n d : ℕ) : Prop :=
  ∃ p1 p2 p3 p4 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
    p1 < p2 ∧ p2 ≤ p3 ∧ p3 < p4 ∧ p1 + p4 = 2 * n ∧ p2 + p3 = 2 * n ∧ d = p2 - p1

/-- A240697: the smallest such `p2 - p1`, and `0` when there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | IsGap n d}

/-- The indices listed in the entry, where the term is not `2`, `4` or `6`. -/
def listed : Finset ℕ :=
  {1, 2, 3, 4, 6, 16, 76, 181, 19, 31, 44, 64, 79, 86, 124, 139, 259, 269, 274, 314, 391, 404,
    484, 499, 604, 619, 691, 709, 859, 1054, 1129, 1399, 1469, 1559, 1574, 2729, 4006, 5804,
    229, 34}

/-- The conjecture stated in the entry: apart from the listed indices, every term is `2`, `4`
or `6`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6 := by
  sorry

end OMA.S_oeis_a240697
