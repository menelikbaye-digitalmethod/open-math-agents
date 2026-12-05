import Mathlib

/-!
# OEIS A048896

Source: https://oeis.org/A048896

Name: a(n) = 2^(A000120(n+1) - 1), n >= 0.

The entry records three formulas as observations (prefixed by It appears that):

* Christopher Lenard, Aug 20 2001:
  It appears that a(n) = Sum_{k=0..n} binomial(2*(n+1), k) mod 2.
* Paul Barry, Dec 24 2004:
  It appears that a(n) = Sum_{k=0..2n} floor(binomial(2n+2, k+1)/2)(-1)^k
  = 2^n - Sum_{k=0..n+1} floor(binomial(n+1, k)/2).
* Stefano Spezia, Aug 20 2026:
  It appears that a(n) = numerator( Sum_{k=1..n+1} k^2/((n + 2 - k)!*(n + 2 + k)!) ).

Formalization notes.
* Offset 0. `A000120 m` (binary weight) is the sum of the base-2 digits of `m`; since
  `n + 1 ≥ 1` its weight is at least 1, so the natural subtraction in the exponent is exact.
  This reproduces the data 1,1,2,1,2,2,4,1,2,2,4,2,...
* In Lenard's formula, `mod 2` is applied to each binomial (the number of odd entries);
  applying it to the whole sum would give only 0 or 1, while a(n) takes the value 2 at n = 2.
* Barry's formula is a chain of two equalities; both are stated, over the integers, since
  the right-hand side subtracts and carries the sign (-1)^k. floor(b/2) of a natural number b
  is natural division.
* Spezia's sum is taken in the rationals and `numerator` is `Rat.num` (lowest terms, so the
  numerator of a positive rational is its reduced numerator).
* The entry's comment that a(n), n >= 1, are the numerators of the Maclaurin series of
  1 - ((sin x)/x)^2 is stated as a fact, not as a conjecture, and is not part of this statement.
* The three observations of the entry are stated as one conjunction, each for all n >= 0.
-/

namespace OMA.S_oeis_a048896

/-- Binary weight of `m` (A000120). -/
def wt (m : ℕ) : ℕ := (Nat.digits 2 m).sum

/-- A048896: `a n = 2 ^ (A000120 (n + 1) - 1)`. -/
def a (n : ℕ) : ℕ := 2 ^ (wt (n + 1) - 1)

theorem main :
    (∀ n : ℕ, (a n : ℤ) = ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * (n + 1)) k % 2 : ℕ) : ℤ)) ∧
    (∀ n : ℕ,
      (a n : ℤ) = ∑ k ∈ Finset.range (2 * n + 1),
          ((Nat.choose (2 * n + 2) (k + 1) / 2 : ℕ) : ℤ) * (-1) ^ k ∧
      (a n : ℤ) = 2 ^ n - ∑ k ∈ Finset.range (n + 2), ((Nat.choose (n + 1) k / 2 : ℕ) : ℤ)) ∧
    (∀ n : ℕ, (a n : ℤ) = (∑ k ∈ Finset.Icc (1 : ℕ) (n + 1),
          ((k : ℚ) ^ 2 / ((Nat.factorial (n + 2 - k) : ℚ) * (Nat.factorial (n + 2 + k) : ℚ)))).num) := by
  sorry

end OMA.S_oeis_a048896
