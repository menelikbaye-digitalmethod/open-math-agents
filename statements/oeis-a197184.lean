import Mathlib

/-!
# A197184: Triangle of polynomial coefficients of the polynomial factors defined in A074051.

Source: https://oeis.org/A197184
Credit: @xor2k

R. J. Mathar (Oct 11 2011, author of the entry), in the formula section of A197184:
  (x+2)*p_n(x)-p_n(x-1) = x^n-A074051(n).
  Conjectures on p_n(x) = Sum_{k=0..n-1} T(n,k)*x^k:
    T(n,n-1) = 1.
    T(n,n-2) = -1.
    T(n,n-3) = -(n-2).
    T(n,n-4) = A055998(n-2).
    T(n,n-5) = -(n-2)*(n^2-4*n+21)/6.
    T(n,n-6) = (n-5)*(n-2)*(n^2-19*n-24)/24.
All six conjectured formulas are stated (one conjunction).

Conventions:
* A074051: for each n there are uniquely determined numbers a(n), b(n) and a polynomial p_n(x) with
  Sum_{i=1..m} i^n (i+1)! = a(n) * Sum_{i=1..m} (i+1)! + p_n(m) * (m+2)! + b(n) for all integers m.
  Taking the difference of the cases m and m-1 and dividing by (m+1)! gives
  m^n = a(n) + (m+2) p_n(m) - p_n(m-1), i.e. the polynomial identity
  (x+2) p_n(x) - p_n(x-1) = x^n - a(n) quoted above from A197184 (the case m = 0 only fixes b(n)).
  This identity is used as the definition: the pair (p_n, a(n)) is not constructed, instead the
  theorem says (i) a polynomial p over ℚ and a constant a with (X+2) p - p(X-1) = X^n - a exist,
  and (ii) EVERY such pair (p, a) has degree of p below n and the six stated coefficients. The
  constant a is quantified and not tied to another formula for A074051; by (ii) and the
  identity the pair is unique in any case (the coefficients are determined from the top down).
* T(n,k) is the coefficient of x^k of p_n, offset n ≥ 1, 0 ≤ k < n. The formula for T(n,n-j) is
  stated for all n ≥ j, which is exactly where the entry T(n,n-j) exists.
* A055998(n) = n(n+5)/2 (offset 0), defined below by that formula with the (exact) division in ℕ;
  so A055998(n-2) = (n-2)(n+3)/2. Identities are stated in ℚ.

Numerical check: a Python copy of the top-down coefficient comparison of the identity gives the
rows 1; -1, 1; -1, -1, 1; 7, -2, -1, 1; -13, 12, -3, -1, 1; -17, -22, 18, -4, -1, 1;
199, -45, -35, 25, -5, -1, 1; -605, 465, -84, -53, 33, -6, -1, 1; ...
compared with DATA: identical for all 91 terms of the entry (rows 1 to 13); the constants a(n)
agree with the DATA of A074051 for n = 1..26; the six formulas were checked for n up to 59.
-/

namespace OMA.S_oeis_a197184

/-- A055998(n) = n(n+5)/2. -/
def A055998 (n : ℕ) : ℕ := n * (n + 5) / 2

/-- Mathar's six conjectured formulas for the top coefficients of p_n. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ (p : Polynomial ℚ) (a : ℚ),
      (Polynomial.X + 2) * p - p.comp (Polynomial.X - 1) = Polynomial.X ^ n - Polynomial.C a) ∧
    ∀ (p : Polynomial ℚ) (a : ℚ),
      (Polynomial.X + 2) * p - p.comp (Polynomial.X - 1) = Polynomial.X ^ n - Polynomial.C a →
      p.natDegree < n ∧
      p.coeff (n - 1) = 1 ∧
      (2 ≤ n → p.coeff (n - 2) = -1) ∧
      (3 ≤ n → p.coeff (n - 3) = -((n : ℚ) - 2)) ∧
      (4 ≤ n → p.coeff (n - 4) = (A055998 (n - 2) : ℚ)) ∧
      (5 ≤ n → p.coeff (n - 5) = -((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 4 * n + 21) / 6) ∧
      (6 ≤ n → p.coeff (n - 6) = ((n : ℚ) - 5) * ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 19 * n - 24) / 24) := by
  sorry

end OMA.S_oeis_a197184
