import Mathlib

/-!
# A356253: largest coefficient of Product (x + p_k) over the prime factors of n

Source: https://oeis.org/A356253
Credit: @xor2k

Comment in the OEIS entry A356253 (entry by Thomas Scheuerle, Jul 31 2022; the comment is unsigned):
  Conjectured: a(A002110(n)) = A024451(n), for n > 2.

The entry itself adds (Antti Karttunen, Feb 08 2024): Conjecture equality breaks down after
n = 175, as a(A002110(176)) > A024451(176). That remark is not part of the statement; the
statement is the conjecture as written, which is FALSE (see the disproof at n = 176).

Conventions (definitions taken from the names of the entries):
* A356253 (offset 1): a(n) is the largest coefficient of P(x) = Product_k (x + p_k), where (p_k)
  are the primes dividing n listed with multiplicity. Here P is the polynomial over ℕ given by
  the product over `Nat.primeFactorsList n` (the prime factors with multiplicity), and the
  largest coefficient is the supremum of the coefficients over the support of P
  (for n = 1, P = 1 and a(1) = 1).
* A002110 (offset 0): the product of the first n primes, `Nat.nth Nat.Prime i` for i < n
  (`Nat.nth Nat.Prime 0 = 2`).
* A024451 (offset 0): the numerator of Sum_{i = 1..n} 1/prime(i), as the numerator (an integer)
  of the rational number Sum_{i < n} 1 / `Nat.nth Nat.Prime i`.
* The equality is stated in ℤ for every natural number n > 2.

Numerical check (Python copy of these definitions, exact integers): A356253 gives
1, 2, 3, 4, 5, 6, 7, 12, 9, 10, 11, 16, 13, 14, 15, 32, 17, 21, 19, 24, ...; compared with DATA:
identical for all 68 terms of DATA. A002110 and A024451 reproduce the first 20 terms of their DATA.
The conjectured equality holds for 3 ≤ n ≤ 175 and fails for n = 176: there the largest
coefficient is the x^2 coefficient e_174 of the first 176 primes, which exceeds the x^1
coefficient e_175 = A024451(176).
-/

namespace OMA.S_oeis_a356253

open Polynomial

/-- The polynomial Product_k (x + p_k) over the prime factors p_k of n with multiplicity. -/
noncomputable def P (n : ℕ) : ℕ[X] :=
  (n.primeFactorsList.map fun p => X + C p).prod

/-- A356253: the largest coefficient of `P n`. -/
noncomputable def a (n : ℕ) : ℕ := (P n).support.sup (P n).coeff

/-- A002110: the product of the first n primes. -/
noncomputable def A002110 (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A024451: the numerator of Sum_{i = 1..n} 1/prime(i). -/
noncomputable def A024451 (n : ℕ) : ℤ :=
  (∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.nth Nat.Prime i : ℚ)).num

/-- The conjecture: a(A002110(n)) = A024451(n) for n > 2. -/
theorem main : ∀ n : ℕ, 2 < n → (a (A002110 n) : ℤ) = A024451 n := by
  sorry

end OMA.S_oeis_a356253
