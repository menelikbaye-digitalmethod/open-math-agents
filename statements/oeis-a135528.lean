import Mathlib

/-!
# A135528: 1, then repeat 1,0.

Source: https://oeis.org/A135528
Credit: @prbuckley

A comment of N. J. A. Sloane (May 08 2023) says this sequence "appears to be the
Gilbreath transform of 1, 2, 3, 5, 7, 11, 13, ... (A008578)", and that this is
essentially the same as Gilbreath's conjecture (A036262).

Conventions, matching the already-merged formalization of A036262:
- A008578 is 1 together with the primes: 1, 2, 3, 5, 7, 11, ... (the noncomposite
  numbers). In Lean this is `1` at index 0 and `Nat.nth Nat.Prime (j - 1)` thereafter.
- The Gilbreath array `T` has row 0 equal to A008578, and each later row the absolute
  differences of consecutive terms of the previous row: `T (k+1) j = |T k (j+1) - T k j|`
  (written with `Nat.dist`).
- The Gilbreath transform of a sequence is the sequence of leading terms `T k 0`.
- A135528, whose data is `1, then repeat 1, 0` (offset 1: 1, 1, 0, 1, 0, 1, ...), is
  identified with those leading terms: `T 0 0 = 1` and `T k 0 = k % 2` for `k ≥ 1`.
  The first two leading terms are unconditional (`T 0 0 = 1` and `T 1 0 = |2-1| = 1`);
  the open content is the rest of the pattern.

This is a different initial row from A036262 (which starts at the primes 2, 3, 5, ...
and conjectures that every later leading term is 1). The entry itself records that the
two claims are essentially the same.
-/

namespace OMA.S_oeis_a135528

/-- The Gilbreath array starting from A008578: row `0` is 1 together with the primes,
and each next row is the absolute differences of consecutive terms of the previous one. -/
noncomputable def T : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, j + 1 => Nat.nth Nat.Prime j
  | k + 1, j => Nat.dist (T k (j + 1)) (T k j)

/-- The leading terms of this array are the sequence 1, then 1, 0, 1, 0, 1, ...
(A135528 at offset 1). -/
theorem main : ∀ k : ℕ, T k 0 = if k = 0 then 1 else k % 2 := by
  sorry

end OMA.S_oeis_a135528
