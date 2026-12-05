import Mathlib

/-!
# A285594: Positions of 1 in A285592; complement of A285593

Source: https://oeis.org/A285594
-- Credit: @julianibarz

Statement:
Conjecture: a(n)/n -> 1+sqrt(4/5).

Conventions:
- Offset 1: a(1) = 1, a(2) = 3, a(3) = 5, a(4) = 7, a(5) = 8, ...
- A285568 is built (as in the OEIS Mathematica program) by iterating the morphism
  0 -> 11, 1 -> 0110 on the word 0. The odd iterates sigma^(2k+1)(0) are prefixes
  of each other (sigma^(2k+1)(0) = sigma^(2k)(1) sigma^(2k)(1) and sigma^2(1) begins
  with 11), so they converge to the infinite word A285568.
- A285592 is obtained by scanning the word left to right and replacing each block 11
  by 1 and each block 00 by 0 (the OEIS StringReplace with rules 11 -> 1, 00 -> 0);
  this is the function reduce below. Reducing a prefix gives a prefix of the reduced
  word, except possibly its final letter.
- a(n) is the 1-indexed position of the n-th letter 1 in A285592. Here it is read off
  the reduction of the finite prefix sigma^(2n+1)(0), which is far longer than needed,
  so the value agrees with the infinite word. a(0) is a junk value and does not
  affect the limit.
- The conjecture is stated as convergence of a(n)/n in the reals to 1 + sqrt(4/5).
-/

namespace OMA.S_oeis_a285594

/-- The morphism 0 -> 11, 1 -> 0110 applied to a finite word. -/
def sigma (w : List ℕ) : List ℕ :=
  w.flatMap (fun x => if x = 0 then [1, 1] else [0, 1, 1, 0])

/-- Left-to-right replacement of 11 by 1 and 00 by 0. -/
def reduce : List ℕ → List ℕ
  | x :: y :: t => if x = y then x :: reduce t else x :: reduce (y :: t)
  | l => l

/-- 1-indexed positions of the letter 1 in a word, in increasing order. -/
def onePositions (w : List ℕ) : List ℕ :=
  ((List.range w.length).filter (fun i => w.getD i 0 = 1)).map (· + 1)

/-- A285594(n): position of the n-th 1 in A285592 (offset 1). -/
def a (n : ℕ) : ℕ :=
  (onePositions (reduce (sigma^[2 * n + 1] [0]))).getD (n - 1) 0

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
      (nhds (1 + Real.sqrt (4 / 5))) := by
  sorry

end OMA.S_oeis_a285594
