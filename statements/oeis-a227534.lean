import Mathlib

/-!
# OEIS A227534: even n such that the least e with n^e a totient is a new record

Source: https://oeis.org/A227534
Credit: Sudharsan Rajendiran

A227534 lists the even numbers `n` such that the least exponent `e` with `n^e` a totient is a new
record; it is essentially the record positions of A227533 (smallest `e > 1` such that `(2n)^e` is a
totient, or `0` if no such `e` exists). The data start `2, 22, 34, 62, 86, 202, 398, 2042, ...`.
Charles R Greathouse IV conjectured (Jul 2013) that all terms beyond the first are even semiprimes,
i.e. that the sequence is a subsequence of A001747 (2 together with the primes multiplied by 2).

Formalization conventions.
* A totient is a value `Nat.totient m` for some `m`.
* Following A227533 (whose records the entry says these are) and the data, the exponent of `n` is
  `e n = sInf {k | 1 < k ∧ n^k is a totient}`, the least `e > 1` (with `e n = 0` if there is none,
  the convention of A227533). With exponent `1` allowed, `14` would be a record, contrary to the
  data. We checked that this definition reproduces the terms `2, 22, 34, 62, 86, 202, 398` (all
  terms below `400`).
* An even `n >= 2` is a term when `e m < e n` for every even `m` with `2 <= m < n`.
* The conjecture is stated as: every term other than `2` equals `2 * p` for a prime `p` (an even
  semiprime). This form does not presuppose that there are infinitely many terms.
-/

namespace OMA.S_oeis_a227534

/-- `x` is a totient: `x = φ(m)` for some `m`. -/
def IsTotient (x : ℕ) : Prop := ∃ m : ℕ, Nat.totient m = x

/-- The least `k > 1` such that `n^k` is a totient, or `0` if there is none. -/
noncomputable def e (n : ℕ) : ℕ := sInf {k : ℕ | 1 < k ∧ IsTotient (n ^ k)}

/-- `n` is a term of A227534: an even `n >= 2` whose exponent `e n` exceeds that of every smaller
even number `m >= 2`. -/
def IsTerm (n : ℕ) : Prop :=
  Even n ∧ 2 ≤ n ∧ ∀ m : ℕ, Even m → 2 ≤ m → m < n → e m < e n

theorem main :
    ∀ n : ℕ, IsTerm n → n ≠ 2 → ∃ p : ℕ, p.Prime ∧ n = 2 * p := by
  sorry

end OMA.S_oeis_a227534
