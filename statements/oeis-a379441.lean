import Mathlib

/-!
# OEIS A379441: smallest unused number sharing a factor, with prime exponents differing by one

Source: https://oeis.org/A379441
Credit: Sudharsan Rajendiran

A379441: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest unused positive number that shares a
factor with a(n-1) such that the exponents of each distinct prime factor of a(n-1) differ by one
from those of the same prime factors of a(n). The entry (Scott R. Shannon, Dec 2024) observes,
for the terms studied, that prime terms p are preceded by p^2 and followed by 2 p^2, and
conjectures that the sequence is a permutation of the positive integers. We state both:
1. if `a(n) = p` is a prime with `p > 2` (the prime 2 = a(2) is preceded by a(1) = 1), then
   `a(n-1) = p^2` and `a(n+1) = 2 p^2`;
2. `a` is a bijection from the positive integers onto the positive integers.

Conventions: offset 1, `a 0 = 0` is junk. `terms k` is the list `a(k+2), ..., a(1)` (newest
first). The exponent condition reads: for every prime `p` dividing a(n-1),
`|v_p(a(n)) - v_p(a(n-1))| = 1` (a missing prime has exponent 0), as confirmed against the data.
The admissible set is nonempty for a previous term `h > 1` (e.g. `h * rad(h) * q` for a large prime
`q` qualifies), so `sInf` is the least admissible number.
-/

namespace OMA.S_oeis_a379441

/-- The admissible numbers after the previous term `h`. -/
def Adm (h m : ℕ) : Prop :=
  0 < m ∧ Nat.gcd m h ≠ 1 ∧
    ∀ p ∈ h.primeFactors, ((m.factorization p : ℤ) - h.factorization p).natAbs = 1

/-- The next term after the list `L` (newest first). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ L ∧ Adm (L.headD 0) m}

/-- `terms k = [a(k+2), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A379441(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n ≤ 2 then n else (terms (n - 2)).headD 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n).Prime → 2 < a n →
      a (n - 1) = a n ^ 2 ∧ a (n + 1) = 2 * a n ^ 2) ∧
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a379441
