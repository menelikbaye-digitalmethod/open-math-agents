import Mathlib

/-!
# A238549: a(n) is one fourth of the total number of free ends of 4 line segments expansion at n iterations (see Comments lines for definition).

Source: https://oeis.org/A238549
Credit: @xor2k

N. J. A. Sloane (Feb 24 2019), in the comments of A238549:
  We take the official definition to be that provided by the PARI program. From this the assertions
  in the Formula section follow (they were formerly stated as conjectures).

The two assertions of the Formula section stated here:
  G.f.: x*(2*x^2+x+1) / ((x-1)*(2*x^2-1)). - Colin Barker, May 02 2015
  a(n) = a(n - 1) + 2 * a(n - 2) - 2 * a(n - 3). - Georg Fischer, Feb 20 2019

Scope: the Formula section has two more lines, which are left out because, as written, they carry
an index shift and do not describe the sequence of the entry (offset 1):
* Fischer's closed form (With p = floor((n + 2) / 2) for n >= 4: if n even then
  a(n) = 2^p + 4 * (2^(p - 4) - 1); if n odd then a(n) = 2^p + 4 * (2^(p - 3) - 1)) gives a(n-1)
  instead of a(n). First failing index n = 4: the formula gives 2^3 + 4*(2^(-1) - 1) = 6 = a(3),
  while a(4) = 8; n = 5: formula 8 = a(4), while a(5) = 16.
* a(n) = 1 + Sum_{i=1..n-1} A143095(i), with A143095 at its own offset 0, has the summation range
  shifted by one (the PARI program sums i = 0..n-2). First failing index n = 2: the formula gives
  1 + 4 = 5, while a(2) = 2; n = 3: formula 7, while a(3) = 6.
These two lines are neither stated nor refuted here.

Conventions:
* Definition: the PARI program of the entry,
    {print1(1,', '); for (n=1,100,s=1; for (i=0,n-1,s=s+(5-3*(-1)^i)*2^(1/4*(2*i-1+(-1)^i))/2); print1(s,', '))}
  (quote characters of the program replaced by apostrophes). It prints a(1) = 1 and then, for
  n = 1, 2, ..., the term a(n+1) = 1 + Sum_{i=0..n-1} t(i), where
  t(i) = (5-3*(-1)^i) * 2^((2*i-1+(-1)^i)/4) / 2. So a(n) = 1 + Sum_{i=0..n-2} t(i) for n ≥ 2.
* `t i` is that summand in ℤ. The exponent (2*i-1+(-1)^i)/4 is a nonnegative integer (i/2 for even
  i, (i-1)/2 for odd i), so the integer division by 4 and `Int.toNat` are exact; the final division
  by 2 is exact as well (5-3*(-1)^i is 2 or 8). t = 1, 4, 2, 8, 4, 16, ... is A143095 (offset 0).
* Offset 1. `a 0` is not a term of the sequence (it is 1 by the definition below, a junk value);
  no claim below depends on it.
* The recurrence is stated in ℤ for every n ≥ 4, the full range where n - 3 ≥ 1 is an index of the
  sequence (the entry gives no range).
* The g.f. is stated for the series with constant term 0 and coefficient a(n) at X^n for n ≥ 1,
  as an identity of formal power series over ℚ,
  (∑ a(n) X^n) * ((X - 1) * (2 X^2 - 1)) = X * (2 X^2 + X + 1).

Numerical check: a Python copy of the definition (exact rationals, the PARI expression verbatim)
gives 1, 2, 6, 8, 16, 20, 36, 44, 76, 92, 156, 188, 316, 380, 636, 764, 1276, 1532, 2556, 3068,
5116, 6140, 10236, 12284, ...; compared with DATA: identical for all 43 terms. The recurrence was
checked for 4 ≤ n < 100 and the g.f. coefficients for n < 100.
-/

namespace OMA.S_oeis_a238549

/-- The summand of the PARI program: (5-3*(-1)^i) * 2^((2*i-1+(-1)^i)/4) / 2. -/
def t (i : ℕ) : ℤ :=
  (5 - 3 * (-1) ^ i) * 2 ^ ((2 * (i : ℤ) - 1 + (-1) ^ i) / 4).toNat / 2

/-- A238549 (offset 1) by the PARI program: a(1) = 1, a(n) = 1 + Sum_{i=0..n-2} t(i) for n ≥ 2. -/
def a (n : ℕ) : ℤ := if n ≤ 1 then 1 else 1 + ∑ i ∈ Finset.range (n - 1), t i

/-- The recurrence (Fischer) and the g.f. (Barker) of the Formula section. -/
theorem main : (∀ n : ℕ, 4 ≤ n → a n = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((PowerSeries.X - 1) * (2 * PowerSeries.X ^ 2 - 1)) =
      PowerSeries.X * (2 * PowerSeries.X ^ 2 + PowerSeries.X + 1) := by
  sorry

end OMA.S_oeis_a238549
