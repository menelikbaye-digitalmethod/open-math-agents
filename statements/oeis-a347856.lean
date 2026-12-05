import Mathlib

/-!
# A347856: a(n) = (6*n)!/((4*n)!*n!) * (n/2)!/(3*n/2)!.

Source: https://oeis.org/A347856
Credit: @xor2k

Comment section of A347856 (the entry is by Peter Bala):
  Fractional factorials are defined using the Gamma function; for example, (n/2)! := Gamma(1 +
  n/2).
  The sequence defined by u(n) = (12*n)!/((8*n)!*(2*n)!) * n!/(3*n)! is one of the 52 sporadic
  integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see Bober, Table 2, Entry
  3). See A295433. Here we are essentially considering the sequence (u(n/2))n>=0. The sequence is
  conjectured to be integral.

Formalized here: the integrality claim of the last quoted sentence (the sequence is conjectured to
be integral), that is, a(n) is an integer for every n ≥ 0 (offset 0).

Left out: two further conjectures of the entry, each a separate sentence in the formula section:
that the o.g.f. A(x) = hypergeom([1/12, 1/6, 5/12, 7/12, 5/6, 11/12], [1/8, 3/8, 1/2, 5/8, 7/8],
(19683/4)*x^2) + 20*x*hypergeom([17/12, 13/12, 11/12, 7/12, 4/3, 2/3], [11/8, 9/8, 7/8, 5/8, 3/2],
(19683/4)*x^2) is algebraic over Q(x), and the conjectural congruences a(n*p^k) == a(n*p^(k-1))
(mod p^(3*k)) for prime p >= 5 and positive integers n and k. Neither is logically linked to the
integrality sentence (they presuppose integrality, they do not restate it) and both are open
problems, so they are not stated here.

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
n ≤ 5) gives 1, 20, 990, 56576, 3432198, 215147520, 13768454700, 893768826880, 58626071754822,
3876225891958784, 257898242928604740, 17245961314149335040, 1158088115444301759900,
78040346182201091555328, 5274648294443835666191640, ...;
compared with DATA: identical for the first 14 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a347856

/-- A347856 (offset 0): (6n)!/((4n)! n!) * (n/2)!/(3n/2)! with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
    (Real.Gamma (4 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma (3 * (n : ℝ) / 2 + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a347856
