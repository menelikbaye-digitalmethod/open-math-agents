import Mathlib

/-!
# A269027: Parity of the number of 1's in A039724(n).

Source: https://oeis.org/A269027
Credit: @kristianstoyl

A039724(n) is the negabinary expansion of n (the expansion of n in base -2), so a(n) is the parity
of the number of 1's in the base -2 expansion of n: an analog of the Thue-Morse sequence in base -2.

The conjecture listed in the entry (comment by Vladimir Shevelev, 2016):
* Conjecture. Let A_k denote the first 2^k terms; then A_0={0} and for even k>=0, A_(k+1)= A_kB_k,
  where B_k is obtained from A_k by complementing its 0's and 1's; for odd k>=1, A_(k+1)= A_kC_k,
  where C_k is obtained from A_k by complementing its last (2/3)*(2^(k-1)-1) 0's and 1's.
(The entry adds that the conjecture is true, with a proof in a linked paper by the same author.)

Conventions:
- Offset 0. `negDigits n` is the list of base -2 digits of the integer `n`, least significant
  first: for `n ≠ 0` the lowest digit is `n mod 2` (0 or 1) and the other digits are those of
  `(n - n mod 2) / (-2)`, which equals `-(n / 2)` with floor division. So
  `n = Sum_i d_i * (-2)^i` with all `d_i` in {0,1}, and the number of 1's is the sum of the digits.
- A_k is the block a(0), ..., a(2^k - 1). `A_(k+1) = A_k X` says that a(2^k + m) = X(m) for
  0 <= m < 2^k. In B_k every term is complemented: B_k(m) = 1 - a(m). In C_k only the last
  L = (2/3)*(2^(k-1)-1) terms are complemented: C_k(m) = a(m) for m < 2^k - L and
  C_k(m) = 1 - a(m) for 2^k - L <= m < 2^k. For odd k the number L = 2*(2^(k-1)-1)/3 is an
  integer, so the natural-number division below is exact there; the natural subtractions
  `2^(k-1) - 1`, `2^k - L` and `1 - a m` never truncate (k >= 1, L < 2^k, a(m) <= 1).
- The three parts of the conjecture are stated as one conjunction.

Data check: the definition below reproduces all 87 terms listed in the OEIS entry (evaluated in
Lean), the digits returned by `negDigits n` satisfy `n = Sum_i d_i * (-2)^i` and agree with
A039724(n) for n = 0..36 (all listed terms of A039724), and the three parts of the statement were
evaluated to be true for all k <= 13.
-/

namespace OMA.S_oeis_a269027

/-- The base -2 (negabinary) digits of the integer `n`, least significant digit first. -/
def negDigits (n : ℤ) : List ℕ :=
  if n = 0 then [] else (n % 2).toNat :: negDigits (-(n / 2))
termination_by (if 0 < n then 2 * n.toNat else 2 * n.natAbs + 1)
decreasing_by
  split_ifs <;> omega

/-- A269027(n): the parity of the number of 1's in the base -2 expansion of `n`. -/
def a (n : ℕ) : ℕ :=
  (negDigits (n : ℤ)).sum % 2

theorem main :
    a 0 = 0 ∧
    (∀ k : ℕ, Even k → ∀ m : ℕ, m < 2 ^ k → a (2 ^ k + m) = 1 - a m) ∧
    (∀ k : ℕ, Odd k → ∀ m : ℕ, m < 2 ^ k →
      a (2 ^ k + m) = if m < 2 ^ k - 2 * (2 ^ (k - 1) - 1) / 3 then a m else 1 - a m) := by
  sorry

end OMA.S_oeis_a269027
