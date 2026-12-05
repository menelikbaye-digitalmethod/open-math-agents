import Mathlib

/-!
# OEIS A319424: Records in A175046 (written in base 2)

Source: https://oeis.org/A319424
Credit: Sudharsan Rajendiran

A175046(n) (n ≥ 1) is obtained by writing `n` in binary and increasing each run of 0's by one 0
and each run of 1's by one 1. A319424 lists the records of A175046, written in base 2:
11, 1100, 11000, 110011, 1100011, ... The entry states the conjecture (marked there as true, see
A319423): every term is either an alternating string of 11's and 00's, or such a string with exactly
one of the 00's replaced by 000.

Conventions: `dup` adds one extra copy of the last digit of every run of a digit list (the run
structure, hence the result, does not depend on the digit order, so we apply it to the
little-endian `Nat.digits 2 n`). A record is an index `n ≥ 1` with `A175046 m < A175046 n` for all
`1 ≤ m < n`. The binary string (most significant digit first) is `(Nat.digits 2 v).reverse`. The
allowed strings are the concatenations of `m ≥ 1` blocks `11, 00, 11, 00, ...` (block `i` is `11`
for even `i` and `00` for odd `i`), where the single odd block with index `j` (if any) is replaced by
`000`; an even or out-of-range `j` gives the plain alternating string.
-/

namespace OMA.S_oeis_a319424

/-- Lengthen every run of equal digits of a list by one digit. -/
def dup : List ℕ → List ℕ
  | [] => []
  | [x] => [x, x]
  | x :: y :: t => if x = y then x :: dup (y :: t) else x :: x :: dup (y :: t)

/-- A175046(n): write `n` in binary and increase each run of 0's and each run of 1's by one digit. -/
def A175046 (n : ℕ) : ℕ :=
  Nat.ofDigits 2 (dup (Nat.digits 2 n))

/-- `n ≥ 1` is the position of a record of A175046. -/
def IsRecord (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → A175046 m < A175046 n

/-- The digit string made of blocks `0, ..., m-1`, block `i` being `11` for even `i`, `000` for
`i = j` odd, and `00` for the other odd `i`. -/
def blocks (m j : ℕ) : List ℕ :=
  (List.range m).flatMap (fun i => if i % 2 = 0 then [1, 1] else if i = j then [0, 0, 0] else [0, 0])

theorem main : ∀ n, IsRecord n →
    ∃ m j, 1 ≤ m ∧ (Nat.digits 2 (A175046 n)).reverse = blocks m j := by
  sorry

end OMA.S_oeis_a319424
