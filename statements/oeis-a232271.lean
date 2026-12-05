import Mathlib

/-!
# OEIS A232271: subtract a(n) from the term at position n + a(n)

Source: https://oeis.org/A232271
Credit: Sudharsan Rajendiran

A232271: start with the positive integers (position `m` holds `m`), and at each step `n ≥ 1`
subtract the current value `a(n)` at position `n` from the term at position `n + a(n)` (when that
position is positive). Alex Ratushnyak (2013) notes that the first 71 listed terms are correct if
the following conjecture holds: for every `n ≥ 2^30`, `n + a(n) ≤ 0` or `n + a(n) > 71`, i.e. no
step from `2^30` on changes any of the first 71 positions.

Conventions: `st k : ℕ → ℤ` is the array after steps `1, ..., k` (position `0` is never used,
as in the OEIS Python program). The value `a(n)` used at step `n` is `st (n - 1) n`. Steps whose
target `n + a(n)` is not positive do nothing (the program's condition `n + a(n) > 0`). The
program's cut-off `TOP` only drops updates beyond `TOP`, which never affect earlier positions, so
it agrees with this infinite process.
-/

namespace OMA.S_oeis_a232271

/-- The array after steps `1, ..., k`: step `n` reads `v = s n` and, if `n + v > 0`, subtracts `v`
from position `n + v`. -/
def st : ℕ → ℕ → ℤ
  | 0 => fun m => (m : ℤ)
  | k + 1 =>
    let s := st k
    let v := s (k + 1)
    if 0 < ((k + 1 : ℕ) : ℤ) + v then
      Function.update s (((k + 1 : ℕ) : ℤ) + v).toNat (s (((k + 1 : ℕ) : ℤ) + v).toNat - v)
    else s

/-- The value `a(n)` used at step `n`. -/
def stepVal (n : ℕ) : ℤ := st (n - 1) n

/-- Conjecture: for all `n ≥ 2^30`, `n + a(n) ≤ 0` or `n + a(n) > 71`. -/
theorem main : ∀ n : ℕ, 2 ^ 30 ≤ n → (n : ℤ) + stepVal n ≤ 0 ∨ 71 < (n : ℤ) + stepVal n := by
  sorry

end OMA.S_oeis_a232271
