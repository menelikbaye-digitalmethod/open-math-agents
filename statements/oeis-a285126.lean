import Mathlib

/-!
# OEIS A285126: the n-th 0 of the 0-limiting word of 0 -> 10, 1 -> 0000: the conjectured bounds on n * r - a(n)

Source: https://oeis.org/A285126 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, Apr 19 2017), offset 1: Positions of 0 in A285125; complement of A285127.
Comment: Conjecture: 0 < n*r - a(n) < 1 for n>=1, where r = 1.3903...
A285125 is the 0-limiting word of the morphism 0 -> 10, 1 -> 0000.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 0:
  0 -> 10 -> 000010 -> 10101010000010 -> ...
  The iterates with an even number of steps start with 0 and each extends the previous even one;
  those with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comment of A285125, the 0-limiting word is the limit of the iterates with an even number of
  steps (it starts 0, 0, 0, 0, 1, 0, 0, 0, as the data of A285125).
* `A285125 i` is the i-th letter (i >= 1) of that word, read off `iter (2 * i)`, which has more
  than i letters; any later iterate of the same parity gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A285125(i) = 0, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 1, 2, 3, 4, 6, 7, 8, 9, the entry's data.
* The entry gives r only by its leading digits, "r = 1.3903...". This is read as: r is a real
  number whose decimal expansion begins 1.3903, that is 1.3903 <= r < 1.3904. `main` states that
  some such r satisfies both strict inequalities for every n >= 1; no closed form for r is assumed.
* For every r in that range the inequality already fails at n = 3: a(3) = 3 and
  3*r - a(3) is at least 1.1709, above the upper bound 1. `main` is the entry's literal text, so it is
  expected to be refuted, not proved.
-/

namespace OMA.S_oeis_a285126

/-- The morphism 0 -> 10, 1 -> 0000 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 0]
  | _ => [0, 0, 0, 0]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A285125(i) for i >= 1: the i-th letter of the 0-limiting word, read off `iter (2 * i)`. -/
def A285125 (i : ℕ) : ℕ := (iter (2 * i)).getD (i - 1) 0

/-- A285126(n) for n >= 1: the position of the n-th 0 in A285125. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285125 i = 0) (n - 1)

/-- Kimberling's conjecture, for some real r whose decimal expansion begins 1.3903. -/
theorem main : ∃ r : ℝ, 13903 / 10000 ≤ r ∧ r < 13904 / 10000 ∧ ∀ n : ℕ, 1 ≤ n →
    0 < (n : ℝ) * r - a n ∧ (n : ℝ) * r - a n < 1 := by
  sorry

end OMA.S_oeis_a285126
