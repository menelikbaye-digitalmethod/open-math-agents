import Mathlib

/-!
# A391958: First column of A391957 (powers of 2 in the factorization of A391956)

Source: https://oeis.org/A391958
Author of the entry: A.H.M. Smeets, Dec 23 2025.

Conjecture (from the entry, formula section): "Conjectured: this sequence can be obtained by
the following two rules:
(Eq.1) a(2^n) = 2*a(2^(n-1)) + 2^(n+1) - 1, a(1) = 0 (see also A392083) and
(Eq.2) a(n*2^m + 2^(m-1)) = a(n*2^m) + a(2^(m-1)) - 2^m*Sum_{i = 1..n} A001511(i)."

Formalization notes.
* Offset 0. a(n) is the exponent of 2 in the factorization of A391956(n). For A391956 we use
  the product formula given in that entry (V. Kotesovec, Jan 16 2026):
  A391956(n) = Product_{k=1..n} k^(4*k - 2*n - 1), taken in the rationals with integer
  exponents, and a(n) is its 2-adic valuation `padicValRat 2`.
* A001511(i) is the 2-adic valuation of 2*i (the ruler function).
* In Eq.2 the indices are n >= 1 and m >= 1 (for m = 0 the term 2^(m-1) is not an integer;
  the entry's program uses Eq.2 exactly for the indices N = n*2^m + 2^(m-1) with n >= 1,
  m >= 1, i.e. N not a power of 2). Eq.1 is stated for n >= 1.
* Arithmetic in the conjectured rules is done in the integers.
-/

namespace OMA.S_oeis_a391958

/-- A391956(n) = Product_{k=1..n} k^(4k - 2n - 1). -/
def A391956 (n : ℕ) : ℚ := ∏ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (4 * (k : ℤ) - 2 * n - 1)

/-- A391958(n): the exponent of 2 in A391956(n). -/
def a (n : ℕ) : ℤ := padicValRat 2 (A391956 n)

/-- A001511(i): the 2-adic valuation of 2i. -/
def A001511 (i : ℕ) : ℕ := padicValNat 2 (2 * i)

theorem main :
    a 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → a (2 ^ n) = 2 * a (2 ^ (n - 1)) + 2 ^ (n + 1) - 1) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      a (n * 2 ^ m + 2 ^ (m - 1)) =
        a (n * 2 ^ m) + a (2 ^ (m - 1)) - 2 ^ m * ∑ i ∈ Finset.Icc 1 n, (A001511 i : ℤ)) := by
  sorry

end OMA.S_oeis_a391958
