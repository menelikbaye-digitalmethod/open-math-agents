import Mathlib

/-!
# OEIS A352345

A352345: Starts of runs of 4 consecutive lazy-Pell-Niven numbers (A352342).

Conjecture (OEIS A352345): There are no runs of 5 consecutive lazy-Pell-Niven numbers
(checked up to 10^9). See https://oeis.org/A352345, https://oeis.org/A352342,
https://oeis.org/A352339 and https://oeis.org/A352340.

A lazy-Pell-Niven number (A352342) is a positive integer divisible by A352340(n), the sum of
the digits of its maximal (lazy) Pell representation A352339: digits 0, 1, 2 at the Pell
weights 1, 2, 5, 12, 29, ... (each weight is twice the previous one plus the one before).

Call a word over the digits 0, 1, 2 admissible when every 0 other than the last digit is
followed by a 2. The lazy representations A352339 are exactly the admissible words with a
nonzero leading digit whose final run of 2s has even length (for example 4, 9 and 16 are
written 20, 120 and 1020, not 12, 112 and 222); this agrees with the program in A352339
(checked for n below 20000). Each integer has exactly one such representation, and for words
of equal length the lexicographic order is the numerical order.

`evenW m` lists the digit sums of the admissible words of width `m` (leading zeroes allowed)
whose final run of 2s has even length, and `oddW m` those of the admissible words `w` of
width `m` for which `2w` has a final run of 2s of even length, both in increasing order of
value. An admissible word of width `m + 2` starts with `02`, `1` or `2`. Prefixing `0`, `1`
or `22`, or prefixing `2` to a word containing a 0 or a 1, does not change the parity of the
final run of 2s, which gives the recursion. The
lazy representations with `L + 1` digits are `1w` with `w` counted by `evenW L`, followed by
`2w` with `w` counted by `oddW L`; that is `block L`. So `digitSum n` is A352340(n):
0, 1, 1, 2, 2, 3, 4, 2, 3, 3, 4, 5, 3, 4, 4, 5, 3, ...
-/

namespace OMA.S_oeis_a352345

mutual
/-- Digit sums of the admissible words of width `m` with a final run of 2s of even length. -/
def evenW : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | m + 2 => (oddW m).map (2 + ·) ++ (evenW (m + 1)).map (1 + ·) ++ (oddW (m + 1)).map (2 + ·)

/-- Digit sums of the admissible words `w` of width `m` such that `2w` has a final run of 2s
of even length. -/
def oddW : ℕ → List ℕ
  | 0 => []
  | 1 => [0, 1, 2]
  | m + 2 => (oddW m).map (2 + ·) ++ (evenW (m + 1)).map (1 + ·) ++ (evenW (m + 1)).map (2 + ·)
end

/-- Digit sums of the lazy representations with `L + 1` digits, in increasing order. -/
def block (L : ℕ) : List ℕ := (evenW L).map (1 + ·) ++ (oddW L).map (2 + ·)

/-- A352340(n), the digit sum of the lazy Pell representation of `n`. Every block is nonempty,
so the blocks `0, ..., n` reach the integer `n`. -/
def digitSum (n : ℕ) : ℕ := ((0 :: (List.range (n + 1)).flatMap block)[n]?).getD 0

def NoFive : Prop := ∀ n : ℕ, 0 < n → ¬ ∀ i : ℕ, i < 5 → digitSum (n + i) ∣ n + i

theorem main : NoFive := by
  sorry

end OMA.S_oeis_a352345
