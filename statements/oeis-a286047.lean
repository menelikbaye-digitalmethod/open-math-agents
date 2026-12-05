import Mathlib

/-!
# OEIS A286047: 2n - a(n) is in {0, 1} for the positions of 0 in A286046

Source: https://oeis.org/A286047

Entry (Clark Kimberling, May 07 2017), offset 1: Positions of 0 in A286046; complement of
A286048. Comment: Conjecture: 2n - a(n) is in {0,1} for n >= 1. Data: 2, 4, 6, 7, 10, 12, 13, ...
(The comment continues with Michel Dekking's remarks of Apr 12 2022: the conjecture is equivalent
to A286046 being a concatenation of the 2-blocks 01 and 10, and a description of the first
differences of a(n) as a morphic sequence. Those remarks are explanation, not further claims, and
only Kimberling's conjecture is stated here.)
A286046 (Clark Kimberling, May 07 2017), offset 1: {011->1}-transform of the Thue-Morse word
A010060. Its program: w1 = StringReplace[w, {011 -> 1}] with w the Thue-Morse word (the rule is
written with string quotes in the entry). Data: 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, ...
A010060 (offset 0): the Thue-Morse sequence 0, 1, 1, 0, 1, 0, 0, 1, ..., a(n) = A000120(n) mod 2.

Formalization notes:
* t(n) is the parity of the number of 1s in the binary expansion of n (A010060, offset 0).
* The transform is StringReplace with the single rule 011 -> 1 applied to the infinite word t:
  read from the left, at each position a 011 starting there is replaced by 1 and skipped, any
  other letter is copied. `pos k` is the position of t read for the output letter k; the output
  letter is 1 if 011 starts at `pos k` and t(pos k) otherwise.
* `w` is A286046 indexed from 0, and `a n` adds 1 to the 0-based index of the n-th 0 of `w`,
  so positions count from 1 as in the entries; `Nat.nth` counts its argument from 0.
* `main` states the conjecture with integer subtraction: 2n - a(n) = 0 or 1 for all n >= 1.
-/

namespace OMA.S_oeis_a286047

/-- The Thue-Morse word A010060 (offset 0): t(n) is the parity of the number of 1s in the binary
expansion of n. -/
def tm (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2

/-- The scan of StringReplace with the rule 011 -> 1 on the infinite word t, read from the left:
`pos k` is the position of t at which the output letter k (from 0) is produced; if 011 starts
there it is replaced by 1 and skipped, otherwise the letter is copied. -/
def pos : ℕ → ℕ
  | 0 => 0
  | k + 1 => if tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 1 then pos k + 3
      else pos k + 1

/-- A286046 (0-indexed): the k-th letter of the {011 -> 1}-transform of the Thue-Morse word,
the 1 that replaces 011 or the copied letter t(pos k). -/
def w (k : ℕ) : ℕ :=
  if tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 1 then 1 else tm (pos k)

/-- A286047(n): the position, counted from 1 as in the entry, of the n-th 0 of A286046. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => w k = 0) (n - 1) + 1

/-- Kimberling's conjecture: 2n - a(n) is in {0, 1} for n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℤ) - a n = 0 ∨ 2 * (n : ℤ) - a n = 1) := by
  sorry

end OMA.S_oeis_a286047
