import Mathlib

/-!
# Gaps between the numbers whose quarter-square representation ends in 1 (OEIS A376452)

Source: https://oeis.org/A376452
Credit: @kristianstoyl

A376452 (Clark Kimberling, Sep 25 2024): "Positions of numbers in A376450 that end in 0", where
A376450(n) is "n in base whose greedy place values are quarter-squares (A002620)", i.e. the
place values are `1, 2, 4, 6, 9, 12, 16, ...` and the digits are found greedily from the largest
place value down (quotient, then continue with the remainder), e.g. `15 = 12 + 2 + 1` is written
`100011`.

The conjecture (comment in A376452):
"Conjecture: if (b(n)) denotes the complement of this sequence, then
{b(n+1)-b(n) : n>=1} = {2,3,4,5}."
(The same statement is the conjectured formula of A376453, which is that complement.)

Conventions.
* `q k = ⌊(k+2)^2/4⌋`, `k ≥ 0`, are the place values `1, 2, 4, 6, 9, ...` (A002620 without its
  leading `0, 0`).
* `digits k r` is the greedy digit list of `r` over the place values `q (k-1), ..., q 0`, most
  significant first, exactly as in the Mathematica program of A376450 (`Quotient`, then `Mod`).
  `lastDigit n` is the last digit of `digits (n+1) n`. Since `q n > n`, the place values
  `q n, ..., q 0` include every quarter-square `≤ n`; larger place values only add leading zeros.
  (The Mathematica program of the entry uses only the first 30 place values, which is the same
  thing for `n < 240`; here all place values are used, as in the definition.) All digits are
  0 or 1, so "ends in 0" means `lastDigit n = 0`.
* A376450 has offset 0 and A376452 starts with the term 0 (as `0 = A376450(0)` ends in 0). Its
  complement is the set of `m` with `lastDigit m ≠ 0`, the same in `ℕ` and in the positive
  integers; `b n` (offset 1, as for A376453) is its `n`-th element in increasing order:
  `b n = Nat.nth (fun m => lastDigit m ≠ 0) (n - 1)`.
* The differences are taken in `ℤ` and the claim is the literal equality of sets.

Checked: the first 55 numbers `m < 100` with `lastDigit m = 0` are the DATA of A376452
(0, 2, 4, 6, 8, 9, 11, 12, 14, ..., 99), the first 46 numbers with `lastDigit m ≠ 0` are the DATA
of A376453 (1, 3, 5, 7, 10, 13, ..., 97, 101), and `digits` reproduces A376450 for `n ≤ 21`.

Remark. A computation up to `2 * 10^8` suggests that the statement is false as written: the
differences 2, 3, 4, 5 first occur at `b = 1, 7, 97, 10197`, and the difference 6 occurs between
the consecutive terms `104080799` and `104080805`.
-/

namespace OMA.S_oeis_a376452

/-- The place values: the positive quarter-squares `1, 2, 4, 6, 9, 12, 16, ...`,
`q k = ⌊(k+2)^2/4⌋ = A002620(k+2)`. -/
def q (k : ℕ) : ℕ := (k + 2) ^ 2 / 4

/-- Greedy digits of `r` for the place values `q (k-1), ..., q 1, q 0` (most significant first):
at each place take the quotient and pass on the remainder. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, r => (r / q k) :: digits k (r % q k)

/-- The last digit of `A376450(n)`, the greedy quarter-square representation of `n`. -/
def lastDigit (n : ℕ) : ℕ := (digits (n + 1) n).getLastD 0

/-- `b n`, for `n ≥ 1`, is the `n`-th number not in A376452, i.e. the `n`-th number whose
quarter-square representation does not end in 0 (this is A376453). -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth (fun m => lastDigit m ≠ 0) (n - 1)

/-- The conjecture: `{b(n+1) - b(n) : n ≥ 1} = {2, 3, 4, 5}`. -/
theorem main : {d : ℤ | ∃ n : ℕ, 1 ≤ n ∧ d = (b (n + 1) : ℤ) - (b n : ℤ)}
    = ({2, 3, 4, 5} : Set ℤ) := by sorry

end OMA.S_oeis_a376452
