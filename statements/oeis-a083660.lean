import Mathlib

/-!
# OEIS A083660: Firoozbakht's conjecture on primes n m (n-1) m ... 2 m 1

Source: https://oeis.org/A083660
Credit: Sudharsan Rajendiran

A083660(n) (offset 2) is the smallest nonnegative integer `m` such that the concatenation of the
integers from `n` down to `1` interspersed with `m`, in base 10, i.e. the decimal string
`n m (n-1) m ... 2 m 1`, is prime (for example `a(4) = 14`, as `4143142141` is prime).
Firoozbakht's conjecture (stated in the entry): `a(n)` exists for every `n > 1` and is less than
`n^2`. Equivalently, for every `n ≥ 2` there is an `m < n^2` for which the concatenation is prime;
we state it in this form.

Conventions: `dig y` is the list of decimal digits of `y`, least significant first, with
`dig 0 = [0]` so that `m = 0` contributes the digit `0`; `cat x y` is the decimal concatenation of
`x` followed by `y`. `C n m` is the number `n m (n-1) m ... 2 m 1`, defined by `C 1 m = 1` and
`C (k+1) m = cat (cat (k+1) m) (C k m)`.
-/

namespace OMA.S_oeis_a083660

/-- Decimal digits of `y`, least significant first, with `dig 0 = [0]`. -/
def dig (y : ℕ) : List ℕ := if y = 0 then [0] else Nat.digits 10 y

/-- Decimal concatenation of `x` followed by `y`. -/
def cat (x y : ℕ) : ℕ := Nat.ofDigits 10 (dig y ++ dig x)

/-- `C n m` is the decimal concatenation `n m (n-1) m ... 2 m 1` (`C 0 m = 0` is a placeholder). -/
def C : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, m => cat (cat (k + 2) m) (C (k + 1) m)

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, m < n ^ 2 ∧ Nat.Prime (C n m) := by
  sorry

end OMA.S_oeis_a083660
