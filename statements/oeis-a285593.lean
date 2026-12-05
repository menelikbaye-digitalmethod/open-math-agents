import Mathlib

/-!
# OEIS A285593: positions of 0 in the {00->0, 11->1}-transform of A285568

Source: https://oeis.org/A285593 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling, Apr 30 2017), offset 1: Positions of 0 in A285592; complement of
A285594. Comment: Conjecture: a(n)/n -> 1+sqrt(5/4).
Data: 2, 4, 6, 9, 11, 13, 15, 17, 19, 21, ...
A285592 (Clark Kimberling): {00->0, 11->1}-transform of A285568. Its program builds it with
StringReplace[w, {11 -> 1, 00 -> 0}] from the word w of A285568.
A285568 (Clark Kimberling): 1-limiting word of the morphism 0 -> 11, 1 -> 0110. If the number
of iterations (starting from the word 0) is odd, the 1-word evolves from
0 -> 11 -> 01100110 -> 110110011011110110011011, as in A285568.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` applies the morphism 2k+1 times to the word 0. Each of these iterates is a prefix of
  the next, and the 1-limiting word A285568 is their limit.
* `A285568 i` is the i-th letter (i >= 1) of the word, read off `iter i`, which has more than i
  letters; any later iterate gives the same letter.
* The transform: StringReplace scans the infinite word from the left; if the two letters at the
  current position are equal (11 or 00), they are replaced by one copy of that letter and
  skipped, otherwise the letter is copied. `pos k` is the position (counted from 1) in A285568 at
  which the scan produces its output letter k (counted from 0); in both cases that output letter
  is A285568 (pos k).
* `A285592 i` (i >= 1) is the i-th letter of the transformed word, and `a n` is the n-th
  (n >= 1) position i >= 1 with A285592(i) = 0, counted from 1 as in the entry: `Nat.nth` of that
  set of positions at index n - 1.
* `main` states the limit of a(n)/n in the reals, with `Real.sqrt`.
* Data check: A285592 starts 1, 0, 1, 0, 1, 0, 1, 1, 0, 1 and a(1..8) = 2, 4, 6, 9, 11, 13,
  15, 17, as in the entries.
-/

namespace OMA.S_oeis_a285593

/-- The morphism 0 -> 11, 1 -> 0110 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 1, 1, 0]

/-- The morphism applied 2k+1 times to the word 0. -/
def iter (k : ℕ) : List ℕ :=
  (fun w : List ℕ => w.flatMap sigma)^[2 * k + 1] [0]

/-- A285568(i) for i >= 1: the i-th letter of the 1-limiting word, read off `iter i`. -/
def A285568 (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- The scan of StringReplace with the rules 11 -> 1, 00 -> 0 on A285568, from the left:
`pos k` is the position (from 1) of A285568 at which the output letter k (from 0) is produced;
if the letters at `pos k` and `pos k + 1` are equal, both are replaced by one letter and
skipped, otherwise the letter is copied. -/
def pos : ℕ → ℕ
  | 0 => 1
  | k + 1 => if A285568 (pos k) = A285568 (pos k + 1) then pos k + 2 else pos k + 1

/-- A285592(i) for i >= 1: the i-th letter of the {00->0, 11->1}-transform of A285568. -/
def A285592 (i : ℕ) : ℕ := A285568 (pos (i - 1))

/-- A285593(n) for n >= 1: the position of the n-th 0 in A285592. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285592 i = 0) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
    (nhds (1 + Real.sqrt (5 / 4))) := by
  sorry

end OMA.S_oeis_a285593
