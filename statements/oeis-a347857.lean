import Mathlib

/-!
# A347857: a(n) = (6*n)!/((3*n)!*(2*n)!) * (3*n/2)!/(5*n/2)!.

Source: https://oeis.org/A347857
Credit: @xor2k

Comment section of A347857 (the entry is by Peter Bala):
  Fractional factorials are defined using the Gamma function; for example, (3*n/2)! := Gamma(1 +
  3*n/2). The sequence defined by u(n) = (12*n)!*(3*n)!/((6*n)!*(4*n)!*(5*n)!) is one of the 52
  sporadic integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see Bober, Table
  2, Entry 5). See A295435. Here we are essentially considering the sequence (u(n/2))n>=0. The
  sequence is conjectured to be integral.

Formalized here: the integrality claim of the last quoted sentence (the sequence is conjectured to
be integral), that is, a(n) is an integer for every n ≥ 0 (offset 0).

Left out: two further conjectures of the entry, each a separate sentence in the formula section:
that the o.g.f. A(x) = hypergeom([1/12, 1/3, 5/12, 7/12, 2/3, 11/12], [1/5, 2/5, 1/2, 3/5, 4/5],
(2^10*3^9/5^5)*x^2) + 24*x*hypergeom([7/12, 5/6, 11/12, 13/12, 7/6, 17/12], [7/10, 9/10, 11/10,
13/10, 3/2], (2^10*3^9/5^5)*x^2) is algebraic over Q(x), and the conjectural congruences a(n*p^k)
== a(n*p^(k-1)) (mod p^(3*k)) for prime p >= 5 and positive integers n and k. Neither is logically
linked to the integrality sentence (they presuppose integrality, they do not restate it) and both
are open problems, so they are not stated here.

Conventions:
* Every factorial x! of the name is read as Gamma(x + 1) with the real gamma function
  `Real.Gamma`, as the entry prescribes for the fractional ones; for the integer arguments this
  is the usual factorial. So `a n` is a real number, defined by the formula of the name with real
  division (no denominator vanishes, Gamma being positive on positive reals).
* Offset 0: the statement is for every natural number n, including n = 0 (a(0) = 1).
* Being an integer sequence is stated as: for every n there is an integer z with a(n) = z
  (equality in ℝ).

Numerical check: the definition evaluated in Python (exact rationals; for odd n via
Gamma(m + 1/2) = (2m)! sqrt(pi) / (4^m m!), and cross-checked in floating point with lgamma for
n ≤ 5) gives 1, 24, 1386, 91392, 6374082, 458625024, 33660501840, 2504739913728, 188276393811330,
14262358156247040, 1087036407409838886, 83262603737872465920, 6403774152656100209808,
494217792537649867653120, 38253942248288803868931624, ...;
compared with DATA: identical for the first 14 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a347857

/-- A347857 (offset 0): (6n)!/((3n)! (2n)!) * (3n/2)!/(5n/2)! with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma (3 * (n : ℝ) / 2 + 1) /
    (Real.Gamma (3 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
      Real.Gamma (5 * (n : ℝ) / 2 + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a347857
