import Mathlib

/-!
# A179289: smallest index `k` such that `prime(k) * 2^n - 1` is prime.

Source: https://oeis.org/A179289
Credit: @trnorga

OEIS definition: `a(n)` is the smallest index `k >= 1` such that `prime(k) * 2^n - 1` is
prime, or `0` if no such `k` exists (`prime(k)` being the `k`-th prime).

Conjecture (from the entry, T. D. Noe, Mar 23 2011): `a(42228)` is the first `0` term;
it corresponds to the first Riesel number `509203` (itself prime, the `42228`-th prime),
for which `509203 * 2^m - 1` is composite for every `m >= 1` (A101036).

Formalization notes:
* `Nat.nth Nat.Prime (k - 1)` is the `k`-th prime in one-based indexing, matching the
  OEIS convention `prime(k)`; for `k = 0` the set condition `0 < k` fails, so the
  degenerate index plays no role.
* `a n` is `sInf` of the set of admissible `k`, which is `0` exactly when that set
  is empty: this is the OEIS convention that `a n = 0` when no such prime exists.
* Control (computed): `a(1..12) = 1, 1, 2, 1, 4, 1, 2, 3, 4, 3, 2, 1`, as in the entry,
  with witnesses `prime(1) * 2^n - 1 = 2^(n+1) - 1` for the `n` in question; and
  `42228` is the index of the prime `509203`.
-/

namespace OMA.S_oeis_a179289

/-- `a n` is the least `k >= 1` such that the `k`-th prime times `2^n` minus one is prime,
and `0` if there is no such `k`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ((Nat.nth Nat.Prime (k - 1)) * 2 ^ n - 1).Prime}

/-- Conjecture: `a 42228` is the first zero term of the sequence. -/
theorem main : a 42228 = 0 ∧ ∀ n : ℕ, 1 ≤ n → n < 42228 → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a179289
