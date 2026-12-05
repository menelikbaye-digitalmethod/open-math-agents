import Mathlib

/-!
# OEIS A285413: a(n)/n -> r for the n-th 1 of the 0-limiting word of 0 -> 11, 1 -> 010

Source: https://oeis.org/A285413 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, Apr 27 2017), offset 1: Positions of 1 in A285411; complement of A285412.
Comment: Conjecture: a(n)/n -> (61-sqrt(3))/26 = 2.279...
A285411 is the 0-limiting word of the morphism 0 -> 11, 1 -> 010.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* The iterates of the morphism on the word 0 are 0 -> 11 -> 010010 -> 11010111101011 -> ...
  Those with an even number of steps start with 0 and each extends the previous even one; those
  with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comments of A285411, the 0-limiting word is the limit of the iterates with an
  even number of steps.
* `iter k` applies the morphism 2k times to the word 0:
  0 -> 010010 -> 01001011010110100100100101101011010010 -> ...
  These are the iterates with an even number of steps.
  The limit starts 0, 1, 0, 0, 1, 0, 1, 1, as the data of A285411.
* `A285411 i` is the i-th letter (i >= 1) of that word, read off `iter i`, which has more than i
  letters; any later iterate gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A285411(i) = 1, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 2, 5, 7, 8, 10, 12, 13, 15, the entry's data.
* `main` states that a(n)/n converges to (61-sqrt(3))/26 in the reals (`Filter.Tendsto` along
  `Filter.atTop`). The term at n = 0 (a division by zero, which is 0 in Lean) plays no role in the
  limit.
-/

namespace OMA.S_oeis_a285413

/-- The morphism 0 -> 11, 1 -> 010 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 1, 0]

/-- The morphism applied 2k times to the word 0. -/
def iter (k : ℕ) : List ℕ :=
  (fun w : List ℕ => (w.flatMap sigma).flatMap sigma)^[k] [0]

/-- A285411(i) for i >= 1: the i-th letter of the word, read off `iter i`. -/
def A285411 (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- A285413(n) for n >= 1: the position of the n-th 1 in A285411. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285411 i = 1) (n - 1)

/-- Kimberling's conjecture: a(n)/n tends to r. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds ((61 - Real.sqrt 3) / 26)) := by
  sorry

end OMA.S_oeis_a285413
