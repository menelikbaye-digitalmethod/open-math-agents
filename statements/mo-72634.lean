import Mathlib

/-!
# How small can intervals be and still contain a prime times a power of 2?
Source: https://mathoverflow.net/questions/72634
Credit: @matthewalbert-tech

The source defines, for a bound `B`: a positive integer `n` is `B`-smooth if every prime `p`
dividing `n` satisfies `p ≤ B`; and `M` is `B`-factorable if `M = P * n` where `n` is `B`-smooth
and `P` is either `1` or a prime larger than `B`. It then fixes `B = 2` and
`d = ⌈log_2 N⌉`, and asks the precise yes/no question

  '2) True or false: for N > 1, there is at least one B-factorable number in the
   interval [N - d, N].'

That question is what is stated here, with `d = Nat.clog 2 N` (the least `k` with `N ≤ 2 ^ k`,
which is `⌈log_2 N⌉` for `N ≥ 1`). For `N > 1` we have `Nat.clog 2 N ≤ N`, so the natural-number
subtraction `N - Nat.clog 2 N` is the true difference. With `B = 2` the 2-factorable numbers are
exactly the numbers `2 ^ k` and `2 ^ k * p` with `p` an odd prime.

Left out: item 1) of the source (a count of `B`-factorable numbers in `(N/2, N]`), the open-ended
item 3) (how small `d` can be taken), and the variants with `B > 2`.

Sanity check: for `N = 2325` we get `d = 12`, and none of `2312, ..., 2325` is of the form
`2 ^ k` or `2 ^ k * p` (for example `2320 = 2 ^ 4 * 5 * 29`, `2323 = 23 * 101`), so the expected
answer is 'false'. The author of the source reports the same interval `[2312, 2325]` in a later
edit of the question.
-/

namespace OMA.S_mo_72634

/-- `n` is `B`-smooth: a positive integer all of whose prime divisors are at most `B`. -/
def IsSmooth (B n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B

/-- `m` is `B`-factorable: `m = P * n` with `n` `B`-smooth and `P` either `1` or a prime
larger than `B`. -/
def IsFactorable (B m : ℕ) : Prop :=
  ∃ P n : ℕ, m = P * n ∧ IsSmooth B n ∧ (P = 1 ∨ (P.Prime ∧ B < P))

theorem main :
    ∀ N : ℕ, 1 < N → ∃ m : ℕ, N - Nat.clog 2 N ≤ m ∧ m ≤ N ∧ IsFactorable 2 m := by
  sorry

end OMA.S_mo_72634
