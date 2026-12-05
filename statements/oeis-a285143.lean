import Mathlib

/-!
# OEIS A285143: the n-th 0 of the 1-limiting word of 0 -> 10, 1 -> 0010: the conjectured bounds on n * r - a(n)

Source: https://oeis.org/A285143 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, Apr 20 2017), offset 1: Positions of 0 in A285142; complement of A285144.
Comment: Conjecture: -1 < n*r - a(n) < 1 for n>=1, where r = (3 + sqrt(3))/3.
A285142 is the 1-limiting word of the morphism 0 -> 10, 1 -> 0010.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 0:
  0 -> 10 -> 001010 -> 1010001010001010 -> ...
  The iterates with an even number of steps start with 0 and each extends the previous even one;
  those with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comment of A285142, the 1-limiting word is the limit of the iterates with an odd number of
  steps (it starts 1, 0, 1, 0, 0, 0, 1, 0, as the data of A285142).
* `A285142 i` is the i-th letter (i >= 1) of that word, read off `iter (2 * i + 1)`, which has more
  than i letters; any later iterate of the same parity gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A285142(i) = 0, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 2, 4, 5, 6, 8, 10, 11, 12, the entry's data.
* `main` states both strict inequalities in the reals, with `Real.sqrt`, for every n >= 1, with
  r = (3 + sqrt(3))/3 as in the entry.
* As written, the inequality already fails at n = 12: a(12) = 20 and
  12*r - a(12) = -1.0718, below the lower bound -1. `main` is the entry's literal text, so it
  is expected to be refuted, not proved.
-/

namespace OMA.S_oeis_a285143

/-- The morphism 0 -> 10, 1 -> 0010 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 0]
  | _ => [0, 0, 1, 0]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A285142(i) for i >= 1: the i-th letter of the 1-limiting word, read off `iter (2 * i + 1)`. -/
def A285142 (i : ℕ) : ℕ := (iter (2 * i + 1)).getD (i - 1) 0

/-- A285143(n) for n >= 1: the position of the n-th 0 in A285142. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285142 i = 0) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    -1 < (n : ℝ) * ((3 + Real.sqrt 3) / 3) - a n ∧
      (n : ℝ) * ((3 + Real.sqrt 3) / 3) - a n < 1 := by
  sorry

end OMA.S_oeis_a285143
