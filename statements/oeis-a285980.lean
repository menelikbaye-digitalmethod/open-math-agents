import Mathlib

/-!
# OEIS A285980: positions of 1 in the {00->1}-transform of the Thue-Morse word

Source: https://oeis.org/A285980 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling), offset 1: Positions of 1 in A285978; complement of A285979.
Comment: Conjecture: a(n)/n -> 5/4.
A285978: {00->1}-transform of the Thue-Morse word A010060.

Formalization notes:
* The Thue-Morse word A010060 has letters t(0), t(1), t(2), ... with t(i) the binary digit sum of
  i taken mod 2 (A010060(n) = A000120(n) mod 2), here `tm i` with Mathlib's `Nat.digits 2`.
  `tmWord L` is the list of its first L letters t(0), ..., t(L-1).
* The {00->1}-transform replaces each occurrence of 00 by 1, scanning from left to right as the
  StringReplace of the entry programs does (`rep00`). Two occurrences of 00 could overlap only
  inside 000, which the Thue-Morse word does not contain, so the scan replaces every occurrence.
* Each output letter uses at most 2 input letters, so the transform of the first 2i+4 letters has
  at least i+2 letters, and on a window only the last output letter can differ from the transform
  of the whole word (it may be the start of an occurrence that the window cuts off). `A285978 i`
  (i >= 1) reads letter i, counting from 1, of the transform of the first 2i+4 letters; any longer
  window gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A285978(i) = 1, counted from 1 as in the entry:
  `Nat.nth` of that set of positions at index n - 1.
* `main` states the conjectured limit of a(n)/n in the reals, as printed in the entry.
* Data check: a(1..12) = 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, the entry's data.
-/

namespace OMA.S_oeis_a285980

/-- The Thue-Morse word A010060: t(i) = binary digit sum of i, mod 2. -/
def tm (i : ℕ) : ℕ := (Nat.digits 2 i).sum % 2

/-- The first L letters t(0), ..., t(L-1) of the Thue-Morse word. -/
def tmWord (L : ℕ) : List ℕ := (List.range L).map tm

/-- Replace each 00 by 1, scanning from left to right. -/
def rep00 : List ℕ → List ℕ
  | 0 :: 0 :: w => 1 :: rep00 w
  | c :: w => c :: rep00 w
  | [] => []

/-- A285978(i) for i >= 1: letter i, counting from 1, of the {00->1}-transform of the
Thue-Morse word, read from the transform of its first 2i+4 letters. -/
def A285978 (i : ℕ) : ℕ := (rep00 (tmWord (2 * i + 4))).getD (i - 1) 0

/-- A285980(n) for n >= 1: the position of the n-th 1 in A285978. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285978 i = 1) (n - 1)

/-- Kimberling's conjecture: a(n)/n -> 5/4. -/
theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
    (nhds (5 / 4)) := by
  sorry

end OMA.S_oeis_a285980
