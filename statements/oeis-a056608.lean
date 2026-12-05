import Mathlib

/-!
# A056608: Least prime factor of the n-th composite number

Source: https://oeis.org/A056608

Conjecture (from the entry): "Record values are seen when n = A120389(m). Conjecture: at
each new record the count of the prior record follows A247509. Records seen are 2, 3, 5, 7,
11, ... and when 3, 5, 7, 11 are first seen, there have been 3, 3, 2, and 4 occurrences of
2, 3, 5, and 7. These are A247509(1) through A247509(4). Thus, the count for prime(60) would
be A247509(60)." [Bill McEachen, Jun 17 2024]

Formalization notes.
* Offset 1 throughout. `composite n` is A002808(n), the n-th number m with 1 < m and m not
  prime (4, 6, 8, 9, ...), written with `Nat.nth` (which is 0-indexed, hence `n - 1`).
  `a n` is A056608(n) = least prime factor of `composite n`. `prime n` is A000040(n) = the
  n-th prime (2, 3, 5, ...).
* A247509(n) is the "Number of preprimes (A156759, n>1) such that the smallest prime divisor
  equals prime(n)". A156759 says that (apart from its first term 2) its terms are the
  preprimes: composite numbers N for which, testing N by dividing by consecutive primes
  <= sqrt(N), a divisor is found only at the last step, i.e. the least prime factor of N is
  the largest prime p with p^2 <= N. `preprime N` states exactly this, and `A247509 n` is the
  number of preprimes with least prime factor `prime n`.
* The conjecture: for each n >= 1, the value prime(n+1) occurs in the sequence, and if N is
  the index where it is first seen, the number of indices i < N with a(i) = prime(n) is
  A247509(n).
-/

namespace OMA.S_oeis_a056608

/-- A002808(n): the n-th composite number (offset 1). -/
noncomputable def composite (n : ℕ) : ℕ := Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) (n - 1)

/-- A056608(n): least prime factor of the n-th composite number. -/
noncomputable def a (n : ℕ) : ℕ := (composite n).minFac

/-- A000040(n): the n-th prime (offset 1). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A preprime (A156759, terms after the first): a composite number whose least prime factor
is the largest prime whose square is at most the number. -/
def preprime (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ IsGreatest {r : ℕ | r.Prime ∧ r ^ 2 ≤ N} N.minFac

/-- A247509(n): number of preprimes whose smallest prime divisor equals prime(n). -/
noncomputable def A247509 (n : ℕ) : ℕ := Set.ncard {N : ℕ | preprime N ∧ N.minFac = prime n}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, 1 ≤ N ∧ a N = prime (n + 1) ∧
    (∀ i, 1 ≤ i → i < N → a i ≠ prime (n + 1)) ∧
    ((Finset.Ico 1 N).filter (fun i => a i = prime n)).card = A247509 n := by
  sorry

end OMA.S_oeis_a056608
