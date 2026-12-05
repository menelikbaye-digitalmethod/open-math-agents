import Mathlib

/-!
# OEIS A286045: positions of 0 in the {011->0}-transform of the Thue-Morse word

Source: https://oeis.org/A286045 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling), offset 1: Positions of 0 in A286044; complement of A003157.
Comment: Conjecture: a(n)/n -> 4/3.
A286044: {011->0}-transform of the Thue-Morse word A010060.

Formalization notes:
* The Thue-Morse word A010060 has letters t(0), t(1), t(2), ... with t(i) the binary digit sum of
  i taken mod 2 (A010060(n) = A000120(n) mod 2), here `tm i` with Mathlib's `Nat.digits 2`.
  `tmWord L` is the list of its first L letters t(0), ..., t(L-1).
* The {011->0}-transform replaces each occurrence of 011 by 0, scanning from left to right as the
  StringReplace of the entry programs does (`rep011`). Two occurrences of 011 never overlap, so
  the scan replaces every occurrence.
* Each output letter uses at most 3 input letters, so the transform of the first 3i+6 letters has
  at least i+2 letters, and on a window only the last two output letters can differ from the
  transform of the whole word (they may come from an occurrence that the window cuts off).
  `A286044 i` (i >= 1) reads letter i, counting from 1, of the transform of the first 3i+6
  letters; any longer window gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A286044(i) = 0, counted from 1 as in the entry:
  `Nat.nth` of that set of positions at index n - 1.
* `main` states the conjectured limit of a(n)/n in the reals, as printed in the entry.
* Data check: a(1..12) = 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, the entry's data.
-/

namespace OMA.S_oeis_a286045

/-- The Thue-Morse word A010060: t(i) = binary digit sum of i, mod 2. -/
def tm (i : ℕ) : ℕ := (Nat.digits 2 i).sum % 2

/-- The first L letters t(0), ..., t(L-1) of the Thue-Morse word. -/
def tmWord (L : ℕ) : List ℕ := (List.range L).map tm

/-- Replace each 011 by 0, scanning from left to right. -/
def rep011 : List ℕ → List ℕ
  | 0 :: 1 :: 1 :: w => 0 :: rep011 w
  | c :: w => c :: rep011 w
  | [] => []

/-- A286044(i) for i >= 1: letter i, counting from 1, of the {011->0}-transform of the
Thue-Morse word, read from the transform of its first 3i+6 letters. -/
def A286044 (i : ℕ) : ℕ := (rep011 (tmWord (3 * i + 6))).getD (i - 1) 0

/-- A286045(n) for n >= 1: the position of the n-th 0 in A286044. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A286044 i = 0) (n - 1)

/-- Kimberling's conjecture: a(n)/n -> 4/3. -/
theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
    (nhds (4 / 3)) := by
  sorry

end OMA.S_oeis_a286045
