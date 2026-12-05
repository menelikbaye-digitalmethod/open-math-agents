import Mathlib

/-!
# A347855: a(n) = (4*n)!/((2*n)!*(n)!) * (n/3)!/(4*n/3)!.

Source: https://oeis.org/A347855
Credit: @xor2k

Comment section of A347855 (the entry is by Peter Bala):
  Fractional factorials are defined using the Gamma function; for example, (n/3)! := Gamma(1 +
  n/3). The sequence defined by u(n) = (12*n)!*n! / ((6*n)!*(4*n)!*(3*n)!) is one of the 52
  sporadic integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see Bober, Table
  2, Entry 1). See A295431. Here we are essentially considering the sequence (u(n/3))n>=0. The
  sequence is conjectured to be integral.

Formalized here: the integrality claim of the last quoted sentence (the sequence is conjectured to
be integral), that is, a(n) is an integer for every n ≥ 0 (offset 0).

Left out: further conjectural sentences of the formula section, each a separate sentence: that the
o.g.f. A(x) = hypergeom([11/12, 7/12, 5/12, 1/12], [2/3, 1/2, 1/3], 27648*x^3) +
9*x*hypergeom([11/12, 5/4, 5/12, 3/4], [5/6, 4/3, 2/3], 27648*x^3) + 189*x^2*hypergeom([19/12,
13/12, 5/4, 3/4], [7/6, 5/3, 4/3], 27648*x^3) is algebraic over Q(x); the conjectural congruences
a(n*p^k) == a(n*p^(k-1)) (mod p^(3*k)) for prime p >= 5 and positive integers n and k; and the
later remarks (Peter Bala, Jun 28 2026) that b(n) = a(3*n+1)/3^(3*n+1) and c(n) =
a(3*n+2)/3^(3*n+2), written there as explicit quotients, appear to be integral. None of them is
logically linked to the integrality sentence (the first two presuppose integrality without
restating it, the last two are stronger claims in separate sentences), so they are not stated here.

Conventions:
* Every factorial x! of the name is read as Gamma(x + 1) with the real gamma function
  `Real.Gamma`, as the entry prescribes for the fractional ones; for the integer arguments this
  is the usual factorial. So `a n` is a real number, defined by the formula of the name with real
  division (no denominator vanishes, Gamma being positive on positive reals).
* Offset 0: the statement is for every natural number n, including n = 0 (a(0) = 1).
* Being an integer sequence is stated as: for every n there is an integer z with a(n) = z
  (equality in ℝ).

Numerical check: the definition evaluated in Python (exact rationals, using
Gamma(4n/3 + 1) / Gamma(n/3 + 1) = (n/3 + 1)(n/3 + 2)...(n/3 + n) from the functional equation
Gamma(x + 1) = x Gamma(x); cross-checked in floating point with
lgamma for n ≤ 7) gives 1, 9, 189, 4620, 120285, 3241134, 89237148, 2493521172, 70429218525,
2005604901300, 57481750139814, 1656023714623980, 47913489552349980, 1391243084942932620,
40519970408738302020, ...;
compared with DATA: identical for the first 16 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a347855

/-- A347855 (offset 0): (4n)!/((2n)! n!) * (n/3)!/(4n/3)! with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (4 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 3 + 1) /
    (Real.Gamma (2 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma (4 * (n : ℝ) / 3 + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a347855
