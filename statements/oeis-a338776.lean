import Mathlib

/-!
# A338776: a(n) = card(GB(2*n)), where GB(n) is the set of primes which are Goldbach-associated with n.

Source: https://oeis.org/A338776 (OEIS Foundation, CC BY-SA 4.0)

Definition (OEIS A338776, Peter Luschny): for an integer `m ≥ 0`, a prime `p` is gb-associated
with `m` if `sqrt(m) < p ≤ m/2` and no prime `q ≤ sqrt(m)` divides `p*(p - m)`. `GB(m)` is the
set of primes gb-associated with `m`, and `a(n) = card(GB(2*n))`.

Claim (OEIS A338776): If a(n) > 0 for n >= 3 then Goldbach's conjecture is true.

Formalization notes:
* The sequence has offset `0` (`n : ℕ`).
* For natural numbers `p, q` and `m`, the real-number conditions `sqrt(m) < p` and `q ≤ sqrt(m)`
  are equivalent to `Nat.sqrt m < p` and `q ≤ Nat.sqrt m`, so `Nat.sqrt` is used. Likewise
  `p ≤ m/2` is equivalent to `p ≤ m / 2` with natural-number division. `p - m` may be negative,
  so the divisibility `q ∣ p*(p - m)` is stated in `ℤ`. This is the same `GB` as in the
  companion statement for A338777.
* The statement has two parts:
  1. the per-index form of the claim: for every `n ≥ 3` with `a n > 0`, the number `2 * n` is a
     sum of two primes;
  2. the claim as written: if `a n > 0` for all `n ≥ 3`, then every even number `≥ 4` is a sum of
     two primes (Goldbach's conjecture; `4 = 2 + 2` is not covered by the hypothesis, since
     `2 * n ≥ 6`).
* The definition is computable. Initial values for `n = 0, 1, ..., 12`:
  `a(n) = 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 3`.
-/

namespace OMA.S_oeis_a338776

/-- `GB m` is the set of primes `p` with `sqrt(m) < p ≤ m/2` such that no prime `q ≤ sqrt(m)`
divides `p * (p - m)`. -/
def GB (m : ℕ) : Finset ℕ :=
  (Finset.Icc (Nat.sqrt m + 1) (m / 2)).filter fun p =>
    p.Prime ∧ ∀ q ∈ Finset.range (Nat.sqrt m + 1), q.Prime →
      ¬ ((q : ℤ) ∣ (p : ℤ) * ((p : ℤ) - (m : ℤ)))

/-- `a n` is the number of elements of `GB (2 * n)`. -/
def a (n : ℕ) : ℕ := (GB (2 * n)).card

/-- OEIS A338776 claim: if `a n > 0` (for `n ≥ 3`) then `2 * n` is a sum of two primes; hence,
if `a n > 0` for all `n ≥ 3`, Goldbach's conjecture holds. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → 0 < a n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) ∧
    ((∀ n : ℕ, 3 ≤ n → 0 < a n) →
      ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) := by
  sorry

end OMA.S_oeis_a338776
