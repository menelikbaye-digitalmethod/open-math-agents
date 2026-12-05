import Mathlib

/-!
# A190213: a Mersenne-exponent test

Source: https://oeis.org/A190213
Credit: @jarrettbranch

A190213 lists the integers `m` such that `m` divides `(2^m-2)^2` and
`(m-2)^((k-1)*(1+k*(m-1))) == 1 (mod k)`, where `k = 2^m - 1`:
`1, 3, 4, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, ...`. The entry records:
*Conjecture: All odd entries are also Mersenne exponents (A000043): primes n such that 2^n-1 is
prime.*

Conventions:
* The term `1` is odd but not a Mersenne exponent (`2^1 - 1 = 1` is not prime). It is a degenerate
  case of the definition, so `main` states the conjecture for the odd entries `m > 1`.
* `m` is a Mersenne exponent when `2^m - 1` is prime (this forces `m` to be prime).
* `≡ 1 (mod k)` is `x % k = 1`, which is the right reading since `k = 2^m - 1 ≥ 7` for odd
  `m > 1`. For `m ≥ 3`, `m - 2` is ordinary subtraction.
-/

namespace OMA.S_oeis_a190213

/-- `m` belongs to A190213. -/
def InSeq (m : ℕ) : Prop :=
  m ∣ (2 ^ m - 2) ^ 2 ∧
    (m - 2) ^ ((2 ^ m - 1 - 1) * (1 + (2 ^ m - 1) * (m - 1))) % (2 ^ m - 1) = 1

/-- OEIS A190213 conjecture: every odd term `m > 1` is a Mersenne exponent, i.e. `2^m - 1` is
prime. -/
theorem main : ∀ m : ℕ, 1 < m → Odd m → InSeq m → (2 ^ m - 1).Prime := by
  sorry

end OMA.S_oeis_a190213
