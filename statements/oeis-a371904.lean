import Mathlib

/-!
# A371904: 2^a(n) contains a(n-1) as a substring

Source: https://oeis.org/A371904
Credit: @jarrettbranch

A371904 is `a(1) = 1`; for `n > 1`, `a(n)` is the smallest unused positive number such that
`2^a(n)` contains `a(n-1)` as a substring: `1, 4, 2, 5, 8, 3, 14, 18, 30, ...` (e.g. `2^4 = 16`
contains `1`). The entry records: *The sequence is conjectured to be a permutation of the positive
integers.*

Conventions:
* "Contains as a substring" refers to decimal representations: the digit list of `a(n-1)` is a
  contiguous sublist (`List.IsInfix`) of that of `2^a(n)`. Reversing both lists preserves this, so
  the least-significant-first lists `Nat.digits 10` can be used directly.
* `terms n` is the list `[a(1), ..., a(n+1)]`. The sequence is injective by construction, so being
  a permutation of the positive integers means every positive integer occurs. `main` states this.
-/

namespace OMA.S_oeis_a371904

/-- The decimal representation of `x` is a substring of that of `y`. -/
def IsSubstring (x y : ℕ) : Prop := List.IsInfix (Nat.digits 10 x) (Nat.digits 10 y)

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ m ∉ L ∧ IsSubstring (L.getLast?.getD 1) (2 ^ m)}]

/-- OEIS A371904 conjecture: the sequence is a permutation of the positive integers, i.e. every
positive integer occurs. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ∈ terms n := by
  sorry

end OMA.S_oeis_a371904
