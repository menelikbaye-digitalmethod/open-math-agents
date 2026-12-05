import Mathlib

/-!
# A300392: the larger of the even- and odd-index sums, mod n

Source: https://oeis.org/A300392
Credit: @jarrettbranch

A300392 is `a(1) = 1`, `a(n) = max(sum0, sum1) mod n`, where `sum0` is the sum of the previous terms
with even indices and `sum1` the sum of the previous terms with odd indices:
`1, 1, 1, 2, 3, 5, 1, 0, 8, 4, ...`. The entry records:
*Conjecture: every integer appears infinitely many times.*

Conventions:
* `terms n` is the list `[a(1), ..., a(n+1)]`. The entry at list position `i` has index `i + 1`, so
  the odd indices are the even positions. The next term has index `N = n + 2`.
* The terms are residues mod `n`, so they are nonnegative. "Every integer" means every natural
  number `m`. "Infinitely many times" means at infinitely many indices, and position `i` of the
  sequence is entry `i` of `terms i`.
-/

namespace OMA.S_oeis_a300392

/-- `terms n = [a(1), ..., a(n+1)]`. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := terms n
    let sumOdd := ((List.range L.length).filter (fun i => i % 2 = 0)).map (fun i => L.getD i 0)
    let sumEven := ((List.range L.length).filter (fun i => i % 2 = 1)).map (fun i => L.getD i 0)
    L ++ [max sumEven.sum sumOdd.sum % (n + 2)]

/-- `a i = a(i+1)`, the term at position `i` (0-indexed). -/
def a (i : ℕ) : ℕ := (terms i).getD i 0

/-- OEIS A300392 conjecture: every natural number appears infinitely many times. -/
theorem main : ∀ m : ℕ, {i : ℕ | a i = m}.Infinite := by
  sorry

end OMA.S_oeis_a300392
