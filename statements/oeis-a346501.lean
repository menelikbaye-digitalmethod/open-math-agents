import Mathlib

/-!
# A346501: least composite k with sopfr(k) = prime(n) and k + prime(n) prime

Source: https://oeis.org/A346501
-- Credit: @julianibarz

Statement:
With p = prime(n), a(n) is the least composite k such that A001414(k) = p and
k+p is prime, or 0 if there is no such k.
Conjecture: a(n) > 0 for n >= 3.

Conventions:
- Offset 1: prime(1) = 2, so prime(n) is `Nat.nth Nat.Prime (n - 1)`.
- A001414(k) is the sum of the prime factors of k counted with multiplicity
  (sopfr), here the sum of `Nat.primeFactorsList k`.
- Composite means 1 < k and k not prime.
- a(n) is the infimum of the set of admissible k; `sInf` of the empty set is 0,
  matching the 0 convention, and 0 is never admissible, so a(n) > 0 holds exactly
  when an admissible composite k exists.
- The conjecture is stated for all n >= 3 (a(1) = a(2) = 0 per the data).
-/

namespace OMA.S_oeis_a346501

/-- A001414: sum of prime factors of `k` with multiplicity. -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- A346501(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ sopfr k = Nat.nth Nat.Prime (n - 1) ∧
    (k + Nat.nth Nat.Prime (n - 1)).Prime}

theorem main : ∀ n : ℕ, 3 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a346501
