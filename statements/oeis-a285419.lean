import Mathlib

/-!
# OEIS A285419: the n-th 0 of the 0-limiting word of 0 -> 11, 1 -> 011 stays near n * r

Source: https://oeis.org/A285419 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, Apr 28 2017), offset 1: Positions of 0 in A285418; complement of A285420.
Comment: Conjecture: -1 < n*r - a(n) < 5 for n>=1, where r = 2 + sqrt(3).
A285418 is the 0-limiting word of the morphism 0 -> 11, 1 -> 011.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 0:
  0 -> 11 -> 011011 -> 1101101111011011 -> ...
  The iterates with an even number of steps start with 0 and each extends the previous even one;
  those with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comment of A285418, the 0-limiting word is the limit of the iterates with an even number of
  steps (it starts 0, 1, 1, 0, 1, 1, 1, 1, as the data of A285418).
* `A285418 i` is the i-th letter (i >= 1) of that word, read off `iter (2 * i)`, which has more
  than i letters; any later iterate of the same parity gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A285418(i) = 0, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 1, 4, 9, 12, 17, 20, 23, 26, the entry's data.
* `main` states both strict inequalities in the reals, with `Real.sqrt`, for every n >= 1, with
  r = 2 + sqrt(3) as in the entry.
-/

namespace OMA.S_oeis_a285419

/-- The morphism 0 -> 11, 1 -> 011 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 1, 1]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A285418(i) for i >= 1: the i-th letter of the 0-limiting word, read off `iter (2 * i)`. -/
def A285418 (i : ℕ) : ℕ := (iter (2 * i)).getD (i - 1) 0

/-- A285419(n) for n >= 1: the position of the n-th 0 in A285418. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285418 i = 0) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    -1 < (n : ℝ) * (2 + Real.sqrt 3) - a n ∧
      (n : ℝ) * (2 + Real.sqrt 3) - a n < 5 := by
  sorry

end OMA.S_oeis_a285419
