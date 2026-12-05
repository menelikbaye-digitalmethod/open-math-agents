import Mathlib

/-!
# A370209: smallest 2^k * p * (2^(k+1) * p + 1) with p the n-th prime

Source: https://oeis.org/A370209
-- Credit: @julianibarz

Statement:
a(n) is the smallest number of the form 2^k * p * (2^(k+1) * p + 1) where
2 < p < 2^(k+1) is the n-th prime and 2^(k+1) * p + 1 is prime, or -1 if no
such number exists (offset n = 2).
Conjecture: The sequence is infinite.

Conventions:
- Offset 2; the n-th prime is `Nat.nth Nat.Prime (n - 1)` (prime(1) = 2, prime(2) = 3).
- `a n` is an integer: the least natural number m of the stated form (via `Nat.find`),
  or -1 when no k works. Values at n < 2 are irrelevant (there p = 2 fails 2 < p, so -1).
- Since every n has a value (possibly -1), we read the conjecture as: infinitely many n
  have a genuine term, i.e. a(n) is not -1 for infinitely many n. The stronger reading
  (a(n) is not -1 for every n) is known false: the prime 271129 is a Sierpinski number,
  so 2^(k+1) * 271129 + 1 is never prime.
-/

namespace OMA.S_oeis_a370209

open Classical

/-- The exponent `k` is admissible for `p`: `2 < p < 2^(k+1)` and `2^(k+1) * p + 1` is prime. -/
def Admissible (p k : ℕ) : Prop :=
  2 < p ∧ p < 2 ^ (k + 1) ∧ Nat.Prime (2 ^ (k + 1) * p + 1)

/-- The number `2^k * p * (2^(k+1) * p + 1)`. -/
def formValue (p k : ℕ) : ℕ := 2 ^ k * p * (2 ^ (k + 1) * p + 1)

/-- A370209(n): the smallest number of the form above for p = prime(n), or -1 if none. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ m : ℕ, ∃ k : ℕ, Admissible (Nat.nth Nat.Prime (n - 1)) k ∧
      m = formValue (Nat.nth Nat.Prime (n - 1)) k then
    (Nat.find h : ℤ)
  else -1

theorem main : Set.Infinite {n : ℕ | 2 ≤ n ∧ a n ≠ -1} := by
  sorry

end OMA.S_oeis_a370209
