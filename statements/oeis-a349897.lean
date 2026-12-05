import Mathlib

/-!
# A349897: Start with b(0)=4. a(n) is the smallest integer such that b(n)=a(n)*b(n-1) has twice as
many divisors as b(n-1) has.

Source: https://oeis.org/A349897
Credit: @Squee451

Data (offset 1): 3, 5, 6, 7, 11, 12, 13, 17, 19, 20, 23, 29, 31, 35, 37, 41, 43, 47, 53, 59, 61, 63, ...

Conjecture (in the entry's comments; the entry is by J. Lowell, Dec 04 2021): a composite number
is in this sequence if and only if it is the product of 2 consecutive terms of A050376.
(A050376: numbers of the form p^(2^k), p prime, k >= 0: 2, 3, 4, 5, 7, 9, 11, 13, 16, 17, ...
The composite terms above are 6 = 2*3, 12 = 3*4, 20 = 4*5, 35 = 5*7, 63 = 7*9.)

Conventions.
* `tau n` is the number of divisors of `n`. `multiplier B` is the least positive `m` with
  `tau (B * m) = 2 * tau B` (for `B > 0` such `m` exist, e.g. a prime not dividing `B`).
* `b 0 = 4`, `b (n+1) = b n * multiplier (b n)`; the term a(n+1) of the sequence is
  `multiplier (b n)`.
* `IsFD u`: `u = p^(2^j)` for a prime `p`, i.e. `u` is a term of A050376. Two terms `u < v` of
  A050376 are consecutive when no term lies strictly between them.
* The statement: for every composite `c`, `c` occurs in the sequence if and only if `c = u * v`
  for two consecutive terms `u < v` of A050376.
-/

namespace OMA.S_oeis_a349897

/-- The number of divisors. -/
def tau (n : ℕ) : ℕ := n.divisors.card

/-- The least positive `m` such that `B * m` has twice as many divisors as `B`. -/
noncomputable def multiplier (B : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ tau (B * m) = 2 * tau B}

/-- `b 0 = 4`, `b (n+1) = a(n+1) * b n`. -/
noncomputable def b : ℕ → ℕ
  | 0 => 4
  | n + 1 => b n * multiplier (b n)

/-- `u` is a term of A050376: a prime raised to a power of two. -/
def IsFD (u : ℕ) : Prop := ∃ p j : ℕ, p.Prime ∧ u = p ^ 2 ^ j

theorem main : ∀ c : ℕ, 1 < c → ¬ c.Prime →
    ((∃ n : ℕ, multiplier (b n) = c) ↔
      ∃ u v : ℕ, IsFD u ∧ IsFD v ∧ u < v ∧ (∀ w : ℕ, IsFD w → u < w → v ≤ w) ∧ c = u * v) := by
  sorry

end OMA.S_oeis_a349897
