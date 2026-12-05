import Mathlib

/-!
# OEIS A391810: Hanna's row sum and first two moments of the Laurent triangle

Source: https://oeis.org/A391810
Credit: @sobrien032

Entry by Paul D. Hanna, Dec 21 2025 (read at revision #39 of Feb 03 2026), offset 1,8.
Name: Irregular triangle, read by rows, where row n lists the coefficients of nonpositive powers of
x in the doubly infinite series Sum_{k=-oo..oo} x^k * (1 - x^k)^(n+k) for n >= 1.
In row n the index k of T(n,k) runs from k = 0 to k = floor((n+1)/2)^2, and T(n,k) is the
coefficient of x^(-k): by formula (1) of the entry, Sum_{k=0..floor((n+1)/2)^2} T(n,k) * x^(-k) is
the part of the series with nonpositive powers of x. Row 1 is [-1, 1] because
S(1) = 1/x - 1 + x - 2*x^2 + ..., and row 3 is [-1, 1, -1, 2, -1].

The conjectures, as printed in the entry's formula section (Paul D. Hanna, Dec 21 2025):
(2) Sum_{k=0..floor((n+1)/2)^2} T(n,k) = 0 for n >= 1 (conjecture).
(3) Sum_{k=0..floor((n+1)/2)^2} k * T(n,k) = 1 for n >= 1 (conjecture).
(4) Sum_{k=0..floor((n+1)/2)^2} k^2 * T(n,k) = -(2*n-5) for n >= 2 (conjecture).

Formalization notes:
* Laurent series. `x` is the variable of the field `LaurentSeries ℚ` (written ℚ⸨X⸩ in
  Mathlib) of formal Laurent series over ℚ: the series with coefficient 1 at exponent 1 and 0
  elsewhere. Both powers in x^j * (1 - x^j)^(n+j) are integer powers in this field, so a negative
  power of 1 - x^j is the inverse in ℚ⸨X⸩, which is its expansion in increasing powers of x.
  This is the entry's convention: its PARI program computes (1 - x^k + x*O(x^N))^(n+k), and its
  example expansions of S(1), ..., S(7) are of this kind. For instance, for n = 1 the summand
  with j = -2 is x^(-2) * (1 - x^(-2))^(-1) = -1/(1 - x^2) = -1 - x^2 - x^4 - ...
* The doubly infinite sum. An infinite sum of Laurent series is taken coefficientwise: the
  coefficient of x^e in S(n) = Sum_{j in ℤ} x^j * (1 - x^j)^(n+j) is the sum over all j in ℤ of
  the coefficients of x^e in the summands. This is the usual meaning of such a formal sum, and it
  is also how Mathlib defines the sum of a summable family of Hahn series (lemma
  HahnSeries.SummableFamily.coeff_hsum). `coeffS n e` writes this sum with `finsum`. A `finsum`
  with infinitely many nonzero terms is 0 by convention, but that case never occurs here: for
  every n >= 1 and every exponent e only finitely many summands have a nonzero coefficient at
  x^e, so `coeffS n e` is the true coefficient. Indeed:
  - for j >= 1 the summand is x^j times a polynomial in x, so it has no term below x^j;
  - for j = 0 the summand is 1 * 0^n = 0;
  - for j = -m with 1 <= m <= n the summand is a polynomial in 1/x;
  - for j = -m with m > n the summand equals (-1)^(m-n) * x^(m*(m-n-1)) / (1 - x^m)^(m-n), whose
    lowest term is x^(m*(m-n-1)), and m*(m-n-1) >= m when m >= n+2.
  So the coefficient of x^e involves only j with |j| <= max(n+1, |e|), and for e <= 0 only
  j = -1, ..., -(n+1). The proof file proves this support bound for e <= 0.
* `T n k` is T(n,k), the coefficient of x^(-k), for natural numbers n and k.
* Values. The terms are integers. They are computed in ℚ because ℤ⸨X⸩ is not a field, and an
  equation between integers holds in ℚ exactly when it holds in ℤ.
* Sums. Sum_{k=0..floor((n+1)/2)^2} is the sum over `Finset.Icc 0 (((n + 1) / 2) ^ 2)`; natural
  number division is the floor. The weights k and k^2 are cast to ℚ, and -(2*n-5) is computed
  in ℚ, so no natural number subtraction occurs.
* Ranges. `main` is the conjunction of the three formulas, each for exactly the n printed: (2) and
  (3) for every n >= 1, and (4) for every n >= 2. (At n = 1 the sum in (4) is 1, not 3.)
* Only formulas (2) to (4), the board's statement of this problem, are stated here. Formulas (5)
  and (6) and the comments (C.1) to (C.11) are separate conjectures in the entry.
-/

namespace OMA.S_oeis_a391810

/-- The variable x of the field ℚ⸨X⸩ of formal Laurent series over ℚ. -/
noncomputable def x : LaurentSeries ℚ := HahnSeries.single 1 1

/-- The summand x^j * (1 - x^j)^(n+j), both powers being integer powers in the field ℚ⸨X⸩. -/
noncomputable def term (n : ℕ) (j : ℤ) : LaurentSeries ℚ :=
  x ^ j * (1 - x ^ j) ^ ((n : ℤ) + j)

/-- The coefficient of x^e in the doubly infinite series Sum_{j in ℤ} x^j * (1 - x^j)^(n+j): the
sum over all integers j of the coefficients of x^e in the summands (only finitely many of them are
nonzero, see the notes above). -/
noncomputable def coeffS (n : ℕ) (e : ℤ) : ℚ :=
  ∑ᶠ j : ℤ, (term n j).coeff e

/-- T(n,k): the coefficient of x^(-k) in Sum_{j in ℤ} x^j * (1 - x^j)^(n+j). -/
noncomputable def T (n k : ℕ) : ℚ :=
  coeffS n (-(k : ℤ))

/-- Paul D. Hanna's formulas (2), (3) and (4) for A391810. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 0 (((n + 1) / 2) ^ 2), T n k = 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 0 (((n + 1) / 2) ^ 2), ((k : ℕ) : ℚ) * T n k = 1) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Finset.Icc 0 (((n + 1) / 2) ^ 2), ((k : ℕ) : ℚ) ^ 2 * T n k =
        -(2 * (n : ℚ) - 5)) := by
  sorry

end OMA.S_oeis_a391810
