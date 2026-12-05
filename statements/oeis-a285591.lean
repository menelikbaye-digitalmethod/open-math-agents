import Mathlib

/-!
# A285591: Positions of 1 in A285589

Source: https://oeis.org/A285591
-- Credit: @julianibarz

Statement:
A285591 (Clark Kimberling, Apr 30 2017), offset 1: Positions of 1 in A285589; complement of
A285590. Comment: Conjecture: a(n)/n -> 1+sqrt(4/5).

Conventions:
- A285565 is the fixed point of the morphism 0 -> 11, 1 -> 0110 as generated in the entry by
  iterating from the word 0 an even number of times (Nest 8 times in the Mathematica program).
  Since the square of the morphism maps 0 to a word starting with 0, the even iterates
  `iter (2k)` of the word 0 each extend the previous one.
- A285589 is obtained from A285565 by the entry's StringReplace of 00 by 0 and 11 by 1, i.e. a
  left-to-right greedy scan replacing each non-overlapping pair of equal letters by one letter
  (`reduce`). Applied to a prefix of the infinite word this gives a prefix of the result.
- `A285589 i` (i >= 1, 1-indexed as Mathematica positions) is read off
  `reduce (iter (2 * Nat.size i))`, which has more than i letters (each letter maps to at least
  two letters and `reduce` at most halves the length).
- `a n` (n >= 1) is the n-th position i >= 1 with A285589(i) = 1, via `Nat.nth` at index n - 1.
- The limit is stated in the reals as `Filter.Tendsto` of a(n)/n along n -> infinity.
- Sanity checks (scratch file): a(1..8) = 2, 4, 6, 8, 10, 12, 13, 15, a(19) = 36, a(29) = 55.
-/

namespace OMA.S_oeis_a285591

/-- The morphism 0 -> 11, 1 -> 0110 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 1, 1, 0]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- Left-to-right replacement of 00 by 0 and 11 by 1 (non-overlapping). -/
def reduce : List ℕ → List ℕ
  | x :: y :: t => if x = y then x :: reduce t else x :: reduce (y :: t)
  | l => l

/-- A285589(i) for i >= 1. -/
def A285589 (i : ℕ) : ℕ := (reduce (iter (2 * Nat.size i))).getD (i - 1) 2

/-- A285591(n) for n >= 1: the position of the n-th 1 in A285589. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285589 i = 1) (n - 1)

/-- Kimberling's conjecture: a(n)/n -> 1 + sqrt(4/5). -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
      (nhds (1 + Real.sqrt (4 / 5))) := by
  sorry

end OMA.S_oeis_a285591
