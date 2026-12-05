import Mathlib

/-!
# A384336: the number of earlier terms dividing the previous term

Source: https://oeis.org/A384336
Credit: @jarrettbranch

A384336 is `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` = the number of `a(k)`, `k = 1..n-2`, such
that `a(k)` divides `a(n-1)`: `1, 2, 1, 1, 2, 4, 5, 3, 3, 4, ...`. The entry records:
*1 appears 3 times and 2 appears 2 times, all other numbers are conjectured to appear infinitely
many times.*

Conventions:
* `terms n` is the list `[a(1), ..., a(n+2)]` (so `terms 0 = [1, 2]`). The next term counts the
  entries of the list other than its last one that divide its last one.
* `main` states that every `m ≥ 3` occurs infinitely often, i.e. at infinitely many positions.
  The position `i` of the infinite sequence is entry `i` of `terms n` for every `n ≥ i`, so
  `(terms i).getD i 0` is `a(i+1)`.
-/

namespace OMA.S_oeis_a384336

/-- `terms n = [a(1), ..., a(n+2)]`. -/
def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 =>
    let L := terms n
    let last := L.getLast?.getD 0
    L ++ [(L.dropLast.filter (fun x => x ∣ last)).length]

/-- `a i = a(i+1)`, the term at position `i` (0-indexed). -/
def a (i : ℕ) : ℕ := (terms i).getD i 0

/-- OEIS A384336 conjecture: every number `m ≥ 3` appears infinitely many times. -/
theorem main : ∀ m : ℕ, 3 ≤ m → {i : ℕ | a i = m}.Infinite := by
  sorry

end OMA.S_oeis_a384336
