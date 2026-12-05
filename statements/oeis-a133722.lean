import Mathlib

/-!
# A133722: Barker's generating function and recurrence for column 3 of A133721

Source: https://oeis.org/A133722
Credit: @ivillar

Status: open conjecture (Colin Barker, Apr 03 2020).

A133722 (offset 1): column 3 of the triangle in A133721; data 0, 0, 1, 1, 1, 1, 7, 3, 1, 25, 6, 1, 65, 10,
1, 140, 15, 1, 266, 21, 1, 462, 28, 1, ...

Conjectures (Colin Barker, Apr 03 2020):
G.f.: x^3*(1 + x + x^2 - 4*x^3 + 2*x^4 - 2*x^5 + 6*x^6 + x^8 - 4*x^9 + x^12) / ((1 - x)^5*(1 + x + x^2)^5).
a(n) = 5*a(n-3) - 10*a(n-6) + 10*a(n-9) - 5*a(n-12) + a(n-15) for n > 14.

Formalization: A133721 is the triangle T(m,n) (m >= 1, 1 <= n <= m) of the numbers of n-balanced and minimal
labeled covers of a set of m unlabeled elements. The entries A133713, A133721 and A133722 compute it by the
formula of their programs (Maple by R. J. Mathar, Mathematica by Jean-François Alcover), which is used as the
definition here: T(m,n) = A133713(l, c) with l = ceiling(m/n) and c = n*l - m, where A133713(l, c) is the
coefficient of t^c in Product_{k=1..c+1} Sum_{i=0..ceiling(c/k)} binomial(binomial(l,k+1)+i-1, i)*t^(i*k).
(The term i = 0 is 1; when binomial(l,k+1) = 0 the truncated subtraction of ℕ gives binomial(0,0) = 1, the
value binomial(-1,0) = 1 of the programs.) a(m) = T(m,3) for m >= 1, as in the programs of A133722, which
list a(1..55); a(1) = a(2) = 0 there.
`main` has two parts. The recurrence is stated for n >= 16, where all of n-3, ..., n-15 are indices of terms
(offset 1): at n = 15 the range n > 14 of the entry would use a(0), which is not a term of the sequence.
The generating function is stated as the identity
(Sum_{n>=1} a(n) x^n) * (1 - x)^5*(1 + x + x^2)^5 = x^3*(1 + x + x^2 - 4x^3 + ... + x^12)
of formal power series over ℤ; the constant coefficient of the series on the left is 0.
-/

namespace OMA.S_oeis_a133722

open Polynomial in
/-- A133713(l, c): the coefficient of t^c in
Product_{k=1..c+1} Sum_{i=0..ceiling(c/k)} binomial(binomial(l, k+1) + i - 1, i) * t^(i*k). -/
noncomputable def A133713 (l c : ℕ) : ℕ :=
  (∏ k ∈ Finset.Icc 1 (c + 1), ∑ i ∈ Finset.range ((c + k - 1) / k + 1),
    (C ((l.choose (k + 1) + i - 1).choose i) * X ^ (i * k) : ℕ[X])).coeff c

/-- A133721: T(m, n) = A133713(ceiling(m/n), n*ceiling(m/n) - m). -/
noncomputable def T (m n : ℕ) : ℕ := A133713 ((m + n - 1) / n) (n * ((m + n - 1) / n) - m)

/-- A133722 (offset 1): a(m) = T(m, 3). -/
noncomputable def a (m : ℕ) : ℕ := T m 3

open PowerSeries in
/-- Barker's recurrence (for n >= 16, where all indices are terms) and generating function. -/
theorem main :
    (∀ n : ℕ, 16 ≤ n →
      (a n : ℤ) = 5 * a (n - 3) - 10 * a (n - 6) + 10 * a (n - 9) - 5 * a (n - 12) + a (n - 15)) ∧
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 5 * (1 + X + X ^ 2) ^ 5) =
      (X ^ 3 * (1 + X + X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 6 * X ^ 6 + X ^ 8 - 4 * X ^ 9 +
        X ^ 12) : ℤ⟦X⟧)) := by
  sorry

end OMA.S_oeis_a133722
