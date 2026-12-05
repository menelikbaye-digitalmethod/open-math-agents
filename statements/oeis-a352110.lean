import Mathlib

/-!
# OEIS A352110

A352110: Starts of runs of 4 consecutive lazy-tribonacci-Niven numbers (A352107).

Conjecture (OEIS A352110): There are no runs of 5 consecutive lazy-tribonacci-Niven numbers
(checked up to 6*10^9). See https://oeis.org/A352110, https://oeis.org/A352107,
https://oeis.org/A352103 and https://oeis.org/A352104.

A lazy-tribonacci-Niven number is a positive integer divisible by the number of ones in its
maximal (lazy) tribonacci representation A352103: the binary word with a leading one and no
three consecutive zeroes whose ones mark the tribonacci weights 1, 2, 4, 7, 13, 24, ...
(from 7 on, each weight is the sum of the previous three) adding up to the integer.

Complementing the digits of a word of width `m` maps the words without `000` onto the words
without `111`, which are the greedy representations of 0, 1, 2, ... with leading zeroes,
and reverses the order of their values. So the words of width `m` without `000` represent
consecutive integers, and the leading prefixes `001`, `01`, `1` split them, in increasing
order of value, into three consecutive intervals; each prefix carries a single one.
`lazyWeights m` lists their numbers of ones in increasing numerical order.

The lazy representations with exactly `L` digits are a leading one followed by any word of
width `L - 1` without `000`. Their values form an interval ending at the all-ones word, whose
length, the number of such words, equals the weight of the leading digit; so it starts right
after the all-ones word with `L - 1` digits. Hence the
lazy digit sums of 1, 2, 3, ... are the blocks `lazyWeights 0`, `lazyWeights 1`, ... with
one added to every entry, and `digitSum n` is A352104(n): 0, 1, 1, 2, 1, 2, 2, 3, 2, 2, ...
-/

namespace OMA.S_oeis_a352110

/-- Numbers of ones of the words of width `m` without `000`, in increasing order of value. -/
def lazyWeights : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 1, 2]
  | m + 3 => (lazyWeights m ++ lazyWeights (m + 1) ++ lazyWeights (m + 2)).map (1 + ·)

/-- The number of ones in the lazy tribonacci representation of `n` (A352104). Every block
is nonempty, so the blocks `0, ..., n` reach the integer `n`. -/
def digitSum (n : ℕ) : ℕ :=
  ((0 :: ((List.range (n + 1)).flatMap lazyWeights).map (1 + ·))[n]?).getD 0

def NoFive : Prop := ∀ n : ℕ, 0 < n → ¬ ∀ i : ℕ, i < 5 → digitSum (n + i) ∣ n + i

theorem main : NoFive := by
  sorry

end OMA.S_oeis_a352110
