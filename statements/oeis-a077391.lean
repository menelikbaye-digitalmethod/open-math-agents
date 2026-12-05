import Mathlib

/-!
# OEIS A077391: smallest n-digit prime that stays prime when the outer digits are repeatedly deleted

Source: https://oeis.org/A077391
Credit: @max-otc

Claim: a(n) is the smallest n-digit prime p such that deleting the most and least significant digits
repeatedly leaves a prime at every step, until a one- or two-digit prime is reached. a(n) = 0 if no such prime exists.
The conjecture is that no term is zero, i.e. a n ≠ 0 for every n ≥ 1.
Conventions: offset 1. The process is tracked by digit-string length n, so leading zeros of the
middle part are kept in the length count, and the value of the string is read as a number (for example 1021 gives 02 = 2).
Chains stop when the length is at most 2. The sequence is computed by a search from 10^(n-1) upward, returning 0 if nothing is found.
-/

namespace OMA.S_oeis_a077391

/-- `goodF fuel n p`: `p` is read as a string of length `n`. It must be prime, and after removing the first and last digit
(giving a string of length `n-2`) the result must again be good, stopping once the length is at most 2. -/
def goodF : ℕ → ℕ → ℕ → Bool
  | 0, _, p => decide p.Prime
  | k + 1, n, p =>
    if n ≤ 2 then decide p.Prime
    else decide p.Prime && goodF k (n - 2) ((p / 10) % 10 ^ (n - 2))

/-- A077391: the smallest n-digit good prime, or 0 if there is none. -/
def a (n : ℕ) : ℕ :=
  ((List.range (9 * 10 ^ (n - 1))).find? (fun k => goodF n n (10 ^ (n - 1) + k))).elim 0
    (fun k => 10 ^ (n - 1) + k)

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a077391
