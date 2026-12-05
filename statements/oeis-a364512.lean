import Mathlib

/-!
# A364512: a(n) = (6*n)!^2/((5*n)! * (3*n)!^2 * n!).

Source: https://oeis.org/A364512
Credit: @xor2k

Peter Bala (Jul 29 2023), in the formula section of A364512:
  Conjecture: the supercongruences a(n*p^r) == a(n*p^(r-1)) (mod p^(3^r)) hold for all primes
  p >= 5 and all positive integers n and r [added Oct 11 2024: follows from Meštrović, Section 6,
  equation 39, since a(n) = binomial(6*n, 3*n)*binomial(6*n, n)].

REVIEW FLAG (typo of the entry): the modulus is stated here as p^(3*r), not as the literal
p^(3^r) of the entry. The literal reading is FALSE: for p = 5, r = 2, n = 2 one has
v_5(a(50) - a(10)) = 6 < 9 = 3^2. The same author states the same supercongruence with modulus
p^(3*r) in the sibling entries A006480 (p^(3*k)), A364507 and A364508 (the family listed in the
comments of this entry), so p^(3^r) is read as a typo for p^(3*r).

Conventions:
* `a n` is the entry's name read literally in ℕ: (6n)!^2 divided by (5n)! (3n)!^2 n!
  (the division is exact), offset 0.
* The congruence is `Nat.ModEq` modulo p^(3*r), for every prime p ≥ 5, n ≥ 1 and r ≥ 1.

Numerical check: a Python copy of the definition gives 1, 120, 60984, 39673920, 28734361656, ...;
compared with DATA: identical for the first 13 terms (all of DATA). The congruence with modulus
p^(3*r) was checked for p in {5, 7, 11, 13}, r ≤ 3, n * p^r ≤ 700.
-/

namespace OMA.S_oeis_a364512

/-- `a n = (6n)!^2 / ((5n)! * (3n)!^2 * n!)`. -/
def a (n : ℕ) : ℕ :=
  (6 * n).factorial ^ 2 / ((5 * n).factorial * (3 * n).factorial ^ 2 * n.factorial)

/-- Bala's supercongruences for A364512 (modulus p^(3*r), see the review flag above). -/
theorem main : ∀ (p n r : ℕ), p.Prime → 5 ≤ p → 0 < n → 0 < r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364512
