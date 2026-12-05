import Mathlib

/-!
# A347858: a(n) = (9*n)!/((3*n)!*(2*n)!) * (n/2)!/(9*n/2)!.

Source: https://oeis.org/A347858
Credit: @xor2k

Comment section of A347858 (the entry is by Peter Bala):
  Fractional factorials are defined using the Gamma function; for example,
  (9*n/2)! := Gamma(1 + 9*n/2).
  The sequence defined by u(n) = (18*n)!*(n)!/((4*n)!*(6*n)!*(9*n)!) is one of the 52 sporadic
  integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see Bober, Table 2,
  Entry 7). See A295437. Here we are essentially considering the sequence (u(n/2))n>=0. The
  sequence is conjectured to be integral.

Formalized here: the integrality claim of the last quoted sentence (the sequence is conjectured to
be integral), that is, a(n) is an integer for every n ≥ 0 (offset 0).

Left out: two further conjectures of the entry, each a separate sentence in the formula section:
that the o.g.f. A(x) = hypergeom([1/18, 5/18, 7/18, 11/18, 13/18, 17/18], [1/4, 1/3, 1/2, 2/3,
3/4], (2^4)*(3^12)*x^2) + 512*x*hypergeom([5/9, 7/9, 8/9, 10/9, 11/9, 13/9], [3/4, 5/6, 7/6, 5/4,
3/2], (2^4)*(3^12)*x^2) is algebraic over Q(x), and the conjectural congruences
a(n*p^k) == a(n*p^(k-1)) (mod p^(3*k)) for prime p >= 5 and positive integers n and k. Neither is
logically linked to the integrality sentence (they presuppose integrality, they do not restate
it) and both are open problems, so they are not stated here.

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
n ≤ 5) gives 1, 512, 1021020, 2399141888, 6016814703900, 15626259253952512, 41477110789150966020,
111745115394167694950400, 304331361887290342345862940, 835666006020766806513664655360,
2309513382640863232775760738593520, 6416034331756986890806503962421755904,
17900786683992090777583802478540374204100, 50122745622145239277457749731040674497691648,
140773522690118901080808611014971776285838687000, ...;
compared with DATA: identical for the first 12 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a347858

/-- A347858 (offset 0): (9n)!/((3n)! (2n)!) * (n/2)!/(9n/2)! with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (9 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
    (Real.Gamma (3 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
      Real.Gamma (9 * (n : ℝ) / 2 + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a347858
