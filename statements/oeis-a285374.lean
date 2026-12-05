import Mathlib

/-!
# OEIS A285374: the n-th 0 of the fixed point of 0 -> 10, 1 -> 1110: the conjectured bounds on n * r - a(n)

Source: https://oeis.org/A285374 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, Apr 26 2017), offset 1: Positions of 0 in A285373; complement of A285375.
Comment: Conjecture: -4 < n*sqrt(2) - a(n) < 1 for n>=1.
A285373 is the fixed point of the morphism 0 -> 10, 1 -> 1110.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 1. The image of 1 starts
  with 1, so each iterate extends the one before, and their limit is the fixed point (it starts
  1, 1, 1, 0, 1, 1, 1, 0, as the data of A285373).
* `A285373 i` is the i-th letter (i >= 1) of the fixed point, read off `iter i`, which has more than
  i letters; any later iterate gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A285373(i) = 0, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 4, 8, 12, 14, 18, 22, 26, 28, the entry's data.
* `main` states both strict inequalities in the reals, with `Real.sqrt`, for every n >= 1, with
  r = ? as in the entry.
* As written, the inequality already fails at n = 2: a(2) = 8 and
  2*r - a(2) = -5.1716, below the lower bound -4. `main` is the entry's literal text, so it
  is expected to be refuted, not proved.
-/

namespace OMA.S_oeis_a285374

/-- The morphism 0 -> 10, 1 -> 1110 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 0]
  | _ => [1, 1, 1, 0]

/-- The k-th iterate of the morphism applied to the word 1. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [1]

/-- A285373(i) for i >= 1: the i-th letter of the fixed point, read off `iter i`. -/
def A285373 (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- A285374(n) for n >= 1: the position of the n-th 0 in A285373. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285373 i = 0) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    -4 < (n : ℝ) * (Real.sqrt 2) - a n ∧
      (n : ℝ) * (Real.sqrt 2) - a n < 1 := by
  sorry

end OMA.S_oeis_a285374
