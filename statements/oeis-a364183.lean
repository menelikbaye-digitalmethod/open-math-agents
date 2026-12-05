import Mathlib

/-!
# A364183: a(n) = (12*n)!*(2*n)!*(n/2)!/((6*n)!*(4*n)!*(7*n/2)!*n!).

Source: https://oeis.org/A364183
Credit: @xor2k

Comment section of A364183 (the entry is by Peter Bala):
  A295479, defined by A295479(n) = (24*n)!*(4*n)!*n! / ((12*n)!*(8*n)!*(7*n)!*(2*n)!), is one of
  the 52 sporadic integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see
  Bober, Table 2, Entry 49). Here we are essentially considering the sequence {A295479(n/2) : n >=
  0}. Fractional factorials are defined in terms of the gamma function; for example, (7*n/2)! :=
  Gamma(1 + 7*n/2).
  This sequence is only conjecturally an integer sequence.

Formalized here: the integrality claim of the last quoted sentence (this sequence is only
conjecturally an integer sequence), that is, a(n) is an integer for every n ≥ 0 (offset 0).

Left out: the next comment of the entry, a separate conjecture in a separate sentence (the
supercongruences a(n*p^r) == a(n*p^(r-1)) (mod p^(3*r)) for all primes p >= 5 and all positive
integers n and r). It is not logically linked to the integrality sentence (it presupposes
integrality, it does not restate it) and it is an open problem, so it is not stated here.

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
n ≤ 5) gives 1, 4224, 76488984, 1626105446400, 36856530424884600, 864687003650148532224,
20728451893251973782071160, 504292670666772382512278667264, 12401082728528113445556802226795640,
307453669544695584297743425538327838720, 7671567513095586883562392061857092727662984,
192412966195688164318615196631556317737920757760,
4846567811298033077517533116990723918586593960411800,
122513579489720277713131018027386429571590806440614297600,
3106360084464723603791702457062194851072644408605122994989000, ...;
compared with DATA: identical for the first 11 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a364183

/-- A364183 (offset 0): (12n)! (2n)! (n/2)! / ((6n)! (4n)! (7n/2)! n!) with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (12 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
    (Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma (4 * (n : ℝ) + 1) *
      Real.Gamma (7 * (n : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a364183
