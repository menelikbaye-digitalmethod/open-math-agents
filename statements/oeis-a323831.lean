import Mathlib

/-!
# OEIS A323831: double and repeatedly delete runs of identical digits, starting at 5

Source: https://oeis.org/A323831
Credit: Sudharsan Rajendiran

A323831: `a(0) = 5`; thereafter `a(n)` is obtained by doubling `a(n-1)` and repeatedly deleting
any string of identical digits (runs of length at least 2): 5, 10, 20, 40, ..., 327680, 6360,
12720, 250, 5, ... The entry conjectures: if we start with any nonnegative number, and repeatedly
double it and apply the repeatedly-delete-any-run-of-identical-digits operation, we eventually
reach one of 0, 1, or 5. We state this conjecture.

Conventions (following the Mathematica program of the entry): on the decimal digit list, one
pass deletes simultaneously every digit that equals a neighbouring digit, i.e. all maximal runs of
length `≥ 2`; passes are repeated until no run remains (`L.length` passes suffice, since each pass
that changes the list removes at least two digits, and a run-free list is unchanged). If all digits
are deleted the result is 0. The digit list is little-endian (`Nat.digits 10`), which does not
affect runs. `T n` is the result of this operation applied to `2n`.
-/

namespace OMA.S_oeis_a323831

/-- One pass: delete every entry equal to one of its neighbours. -/
def pass (L : List ℕ) : List ℕ :=
  ((List.range L.length).filter fun i =>
      (i = 0 ∨ L.getD (i - 1) 0 ≠ L.getD i 0) ∧ (i + 1 = L.length ∨ L.getD (i + 1) 0 ≠ L.getD i 0)).map
    fun i => L.getD i 0

/-- Repeatedly delete runs of identical digits until none remain. -/
def strip (L : List ℕ) : List ℕ := pass^[L.length] L

/-- Double `n`, then repeatedly delete runs of identical decimal digits. -/
def T (n : ℕ) : ℕ := Nat.ofDigits 10 (strip (Nat.digits 10 (2 * n)))

theorem main : ∀ n : ℕ, ∃ k : ℕ, T^[k] n = 0 ∨ T^[k] n = 1 ∨ T^[k] n = 5 := by
  sorry

end OMA.S_oeis_a323831
