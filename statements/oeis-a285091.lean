import Mathlib

/-!
# A285091: positions of 0 in the {1100->1}-transform of the Thue-Morse word: gaps in {1,2,3,4}, a(n)/n -> 9/4

Source: https://oeis.org/A285091
Credit: @kristianstoyl

A285091 (Clark Kimberling, May 10 2017), offset 1: "Positions of 0 in A284848; complement of A285092."
Comment in the entry: "a(n) - a(n-1) is in {1,2,3,4} for n>=2. Conjecture: a(n)/n -> 9/4."
The statement is the conjunction of both sentences of this comment.

A284848 (https://oeis.org/A284848), offset 1: "{1100->1}-transform of the Thue-Morse word A010060", with the
example "A010060 = 0110100110010110100101100..., and replacing each 1100 by 1 gives
011010011011010010111010011011...". The entry's program builds it with `StringReplace[w, {1100 -> 1}]` from
the Thue-Morse word `w`. A010060 (offset 0) is the Thue-Morse sequence 0, 1, 1, 0, 1, 0, 0, 1, ...,
`a(n) = A000120(n) mod 2`.

Conventions (the same set-up as the merged statement `oeis-a284847`, which treats the {1100->0}-transform):
- `tm n` is the parity of the number of 1s in the binary expansion of `n` (A010060, offset 0).
- The transform is StringReplace with the single rule 1100 -> 1 applied to the infinite word `tm`, read from
  the left: at each position a 1100 starting there is replaced by 1 and skipped, any other letter is copied.
  `pos k` is the position of `tm` read for the output letter `k` (from 0).
- `w` is the transform indexed from 0 (so `w k` is A284848(k+1)), and `a n` adds 1 to the 0-based index of the
  `n`-th 0 of `w`, so positions count from 1 as in the entry; `Nat.nth` counts its argument from 0.
- The first part is stated for every `n ≥ 2` with natural-number subtraction; `a` is strictly increasing, so
  the subtraction is the true difference. The second part is the limit of the real numbers `a(n)/n`.
  The term `n = 0` of the sequence `a(n)/n` (a division by zero, equal to 0 in Lean) does not affect the limit.

Data check: `w 0 .. w 19` (the literal definition) reproduce the first 20 DATA terms of A284848. An
equivalent scan that carries the position along instead of recomputing `pos` reproduces all 86 DATA terms of
A284848, and the positions `k + 1` of the letters 0 among its first 136 output letters are exactly the 61 DATA
terms of A285091 (1, 4, 6, 7, 10, 13, 15, 16, ..., 134, 136).
-/

namespace OMA.S_oeis_a285091

open Filter Topology

/-- The Thue-Morse word A010060 (offset 0): t(n) is the parity of the number of 1s in the binary
expansion of n. -/
def tm (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2

/-- The scan of StringReplace with the rule 1100 -> 1 on the infinite word t, read from the left:
`pos k` is the position of t at which the output letter k (from 0) is produced; if 1100 starts
there it is replaced by 1 and skipped, otherwise the letter is copied. -/
def pos : ℕ → ℕ
  | 0 => 0
  | k + 1 => if tm (pos k) = 1 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 0
      then pos k + 4 else pos k + 1

/-- The k-th letter (from 0) of the {1100 -> 1}-transform of the Thue-Morse word (A284848(k+1)). -/
def w (k : ℕ) : ℕ :=
  if tm (pos k) = 1 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 0 then 1
  else tm (pos k)

/-- A285091(n): the position, counted from 1 as in the entry, of the n-th 0 of the transform. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => w k = 0) (n - 1) + 1

/-- Kimberling: a(n) - a(n-1) is in {1,2,3,4} for n >= 2, and a(n)/n -> 9/4. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n →
      a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 ∨ a n - a (n - 1) = 4) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 4)) := by
  sorry

end OMA.S_oeis_a285091
