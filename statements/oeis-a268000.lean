import Mathlib

/-!
# A268000: p*B_(p-1)+1 modulo p^2, where p = prime(n) and B_i denotes the i-th Bernoulli number.

Source: https://oeis.org/A268000
Credit: @Jakeybakeypants

Conjecture recalled in the entry (Agoh-Giuga conjecture; open problem 10 of Borwein, Borwein,
Borwein and Girgensohn, 1996): a positive integer `k` is prime if and only if
`k * B_(k-1) == -1 (mod k)`, where `B_i` is the `i`-th Bernoulli number.

Formalization notes:
* `k * B_(k-1)` is a rational number; the congruence is read in the usual way, as: the
  numerator of `k * B_(k-1) + 1` (in lowest terms) is divisible by `k`.
* The statement is made for `k >= 2`. For `k = 1` the congruence modulo `1` holds trivially
  while `1` is not a prime, so that case is excluded, as is standard.
* Only `B_1` depends on the sign convention for Bernoulli numbers, and it only matters for
  `k = 2`, where both conventions give a numerator divisible by `2` (`0` or `2`). Mathlib's
  `bernoulli` has `B_1 = -1/2`.
-/

namespace OMA.S_oeis_a268000

theorem main : ∀ k : ℕ, 2 ≤ k →
    (k.Prime ↔ (k : ℤ) ∣ ((k : ℚ) * bernoulli (k - 1) + 1).num) := by
  sorry

end OMA.S_oeis_a268000
