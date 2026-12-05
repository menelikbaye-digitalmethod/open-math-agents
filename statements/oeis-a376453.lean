import Mathlib

/-!
# A376453: Positions of numbers in A376450 that end in 1.

Source: https://oeis.org/A376453
Credit: @xor2k

Clark Kimberling (Sep 28 2024), in the formula section of A376453:
  {a(n+1)-a(n) : n>=1} = {2,3,4,5} (conjectured).

Status: the conjecture is FALSE. The greedy quarter-square representations of 104080799 and
104080805 end in 1 (104080799 = 104070602 + 10100 + 90 + 6 + 1, 104080805 = 104080804 + 1) and those
of 104080800, ..., 104080804 end in 0, so two consecutive terms differ by 6
(they are a(46493023) and a(46493024); the index is not needed for the disproof).
The result to prove here is the negation of `main`.

Conventions:
* A002620 (quarter-squares): `qs k = floor(k^2/4)`. The place values of A376450 are the positive
  quarter-squares 1, 2, 4, 6, 9, 12, ... (A002620(k) for k ≥ 2, as in the Mathematica program
  `Table[Floor[((n + 1)^2)/4], {n, 30}]`).
* A376450 (n in base whose greedy place values are quarter-squares): n is written greedily,
  i.e. one repeatedly subtracts the largest positive quarter-square not exceeding the remainder,
  until the remainder is 0. `topIndex r` is the largest k with `qs k ≤ r` (searched in
  k ≤ r + 2, which suffices since `qs (r + 3) > r`); for r ≥ 1 its value `qs (topIndex r)` is the
  largest positive quarter-square ≤ r. `parts f r` lists the subtracted values from the largest to
  the smallest (fuel f; each step subtracts at least 1, so fuel r suffices), and `rep m = parts m m`.
  Since consecutive place values satisfy q' ≤ 2q and the remainder before place q is below q', every digit of the greedy
  representation is 0 or 1 (as in the DATA of A376450), so the digits 1 are exactly the listed
  parts, and the representation ends in 1 iff the place value 1 is used, i.e. iff the last part
  is 1. `T m` says this. For m = 0 the representation is 0 and does not end in 1.
* A376453 lists the positions n ≥ 1 (= the number n itself, as A376450 has offset 0 and
  the program indexes by n) whose representation ends in 1, in increasing order, offset 1:
  a(n) is `Nat.nth T (n - 1)`. The set T is infinite (q + 1 has representation q, 1 for every
  quarter-square q ≥ 2), so a is strictly increasing and the difference in ℕ is the true one.
* The conjecture is stated as the set equality {a(n+1) - a(n) : n ≥ 1} = {2, 3, 4, 5}.

Numerical check: a Python copy of the definitions reproduces the DATA of A376450 (first 32 terms,
0, 1, 10, 11, 100, ...) and of A376453: 1, 3, 5, 7, 10, 13, 15, 17, 19, 21, 23, 26, 28, 31, 33,
35, 37, 39, 41, 43, ...; compared with DATA: identical for all 61 terms of the entry.
Up to 1.1*10^8 the gaps 2, 3, 4, 5, 6 occur 37722229, 11185969, 248175, 982, 4 times.
-/

namespace OMA.S_oeis_a376453

/-- A002620: quarter-squares, floor(k^2/4). -/
def qs (k : ℕ) : ℕ := k ^ 2 / 4

/-- The largest index k (searched up to r + 2) with `qs k ≤ r`. -/
def topIndex (r : ℕ) : ℕ := Nat.findGreatest (fun k => qs k ≤ r) (r + 2)

/-- Greedy parts of r (with fuel f): repeatedly subtract the largest quarter-square ≤ the
remainder, until the remainder is 0. -/
def parts : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, r => if r = 0 then [] else qs (topIndex r) :: parts f (r - qs (topIndex r))

/-- The greedy quarter-square representation of m, as the list of its parts (largest first). -/
def rep (m : ℕ) : List ℕ := parts m m

/-- The representation of m (A376450) ends in 1. -/
def T (m : ℕ) : Prop := (rep m).getLast? = some 1

/-- A376453 (offset 1): the n-th number whose representation ends in 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth T (n - 1)

/-- Kimberling's conjecture: the set of first differences is {2, 3, 4, 5}. -/
theorem main : {d : ℕ | ∃ n ≥ 1, a (n + 1) - a n = d} = ({2, 3, 4, 5} : Set ℕ) := by
  sorry

end OMA.S_oeis_a376453
