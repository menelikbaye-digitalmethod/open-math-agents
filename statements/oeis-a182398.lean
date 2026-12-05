import Mathlib

/-!
# OEIS A182398: a(n) = (Sum_{k=1..2n} k^(2n)) mod 2n, at the indices A007018(n)/2

Source: https://oeis.org/A182398

Conjecture (comment by the author of the entry, Michel Lagneau, Apr 27 2012):
"It appears that a(A007018(n)/2) = 1 and conjecturally a(m*A007018(n)/2) = m for a majority of
value m."

Conventions.
* `a n = (∑_{k=1}^{2n} k^(2n)) mod (2n)` is the NAME of A182398 (offset 1). The definition
  reproduces the 28 DATA terms 1, 2, 1, 4, 5, 2, 7, 8, 3, 6, 11, 4, 13, 14, 5, 16, 17, 6, 19, 12, 1,
  22, 23, 8, 25, 26, 9, 28 (checked with `#eval`), and `a 1 = a 3 = a 21 = a 903 = 1` as listed in
  the entry ("a(n) = 1 for n = 1, 3, 21, 903, ...").
* `s` is A007018: `s 0 = 1`, `s (n+1) = s n ^ 2 + s n` (offset 0; values 1, 2, 6, 42, 1806,
  3263442, ... checked against the DATA of A007018 with `#eval`). `s n` is even exactly for
  `n ≥ 1`, so the claim is stated for `n ≥ 1`, where `s n / 2` is an exact division
  (1, 3, 21, 903, 1631721, ...). The set of indices `s n / 2` does not depend on the offset chosen
  for A007018.
* Only the first clause "a(A007018(n)/2) = 1" is formalised. The second clause ("a(m*A007018(n)/2)
  = m for a majority of value m") is not a precise mathematical statement and is omitted; if the
  first clause fails, the conjunction fails under any reading of the second clause.
* Status in the entry: a later comment by Jonathan Sondow (Oct 18 2013) says "No, a(A007018(n)/2)
  <> 1 for n > 4. (For example, a(A007018(5)/2) = a(1631721) = 1807.)". The value
  a(1631721) = 1807 was confirmed independently by modular exponentiation in Python. So the
  statement below is expected to be false (first failure at n = 5).

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a182398

/-- A182398: `a(n) = (∑_{k=1}^{2n} k^(2n)) mod (2n)`. -/
def a (n : ℕ) : ℕ := (∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n)

/-- A007018: `s(0) = 1`, `s(n+1) = s(n)^2 + s(n)`. -/
def s : ℕ → ℕ
  | 0 => 1
  | n + 1 => s n ^ 2 + s n

/-- "It appears that a(A007018(n)/2) = 1." -/
theorem main : ∀ n : ℕ, 1 ≤ n → a (s n / 2) = 1 := by sorry

end OMA.S_oeis_a182398
