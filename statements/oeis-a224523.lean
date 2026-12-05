import Mathlib

/-!
# OEIS A224523: periods of Fibonacci-like sequences with large prime factors removed

Source: https://oeis.org/A224523
Credit: Sudharsan Rajendiran

Let `f_n(0) = 0`, `f_n(1) = 1` and, for `k ≥ 2`, `f_n(k) = f_n(k-1) + f_n(k-2)` divided by the
maximal possible powers of primes `≥ prime(n)`. A224523(n) is the length of the smallest period of
`(f_n(k))`, or 0 if the sequence is not eventually periodic. The OEIS entry conjectures that
`a(n) > 0` for all `n ≥ 1`, i.e. that every `(f_n(k))` is eventually periodic. We state this.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)` (`Nat.nth` is 0-indexed). Dividing `m ≥ 1` by
the maximal powers of all primes `≥ q` leaves `prod_{p | m, p < q} p^(v_p(m))`. Eventually periodic
means: there are `N` and `P > 0` with `f_n(k + P) = f_n(k)` for all `k ≥ N`.
-/

namespace OMA.S_oeis_a224523

/-- The part of `m` composed of primes `< q`. -/
def smoothPart (q m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· < q), p ^ m.factorization p

/-- `f n k = f_n(k)`. -/
noncomputable def f (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => smoothPart (Nat.nth Nat.Prime (n - 1)) (f n (k + 1) + f n k)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N P : ℕ, 0 < P ∧ ∀ k, N ≤ k → f n (k + P) = f n k := by
  sorry

end OMA.S_oeis_a224523
