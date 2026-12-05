import Mathlib

/-!
# OEIS A186254: primes from the zeros of u(n) = |u(n-1) - gcd(u(n-1), 2n-1)|

Source: https://oeis.org/A186254
Credit: Sudharsan Rajendiran

A186254 (offset 1): `a(n) = 2 b(n) + 1`, where `b(n)` lists the zeros of the sequence
`u(n) = |u(n-1) - gcd(u(n-1), 2n-1)|`, `u(1) = 1` (5, 17, 53, 149, 449, ...).
Benoit Cloitre (Feb 2011): for any fixed integer `m ≥ 1` define `u(1) = 1` and
`u(n) = |u(n-1) - gcd(u(n-1), mn-1)|`, and let `b_m(k)` be the integers with `u(b_m(k)) = 0`; it is
conjectured that for all `k` large enough, `m b_m(k) + m - 1` is a prime number. For `m = 2` it
appears that `a(n)` is prime for `n ≥ 1`. We state both claims, as a conjunction.

Conventions: `u m n` is the sequence for parameter `m` (`u m 0 = 1` is an unused placeholder);
the absolute value is computed in `ℤ` (`Int.natAbs`), since `u(n-1) = 0` gives `u(n) = mn-1`; the
natural subtraction `m n - 1` is exact for `m, n ≥ 1`. For all `k` large enough is expressed over
the zeros themselves: there is `K` such that every zero `n > K` of `u m` gives a prime
`m n + m - 1` (equivalent, since the zeros are listed in increasing order). For `m = 2` the claim
says that `2 n + 1` is prime for every zero `n ≥ 1` of `u 2`.
-/

namespace OMA.S_oeis_a186254

/-- `u m 1 = 1`, `u m n = |u m (n-1) - gcd(u m (n-1), m n - 1)|` for `n ≥ 2`. -/
def u (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Int.natAbs ((u m (n + 1) : ℤ) - (Nat.gcd (u m (n + 1)) (m * (n + 2) - 1) : ℤ))

theorem main :
    (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ n : ℕ, K < n → u m n = 0 → (m * n + m - 1).Prime) ∧
    (∀ n : ℕ, 1 ≤ n → u 2 n = 0 → (2 * n + 1).Prime) := by
  sorry

end OMA.S_oeis_a186254
