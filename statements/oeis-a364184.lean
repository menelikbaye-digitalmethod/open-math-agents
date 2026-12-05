import Mathlib

/-!
# A364184: a(n) = (12*n)!*(2*n)!*(3*n/2)!/((6*n)!*(9*n/2)!*(4*n)!*n!).

Source: https://oeis.org/A364184
Credit: @xor2k

Comment section of A364184 (the entry is by Peter Bala):
  Fractional factorials are defined in terms of the gamma function; for example,
  (9*n/2)! := Gamma(1 + 9*n/2).
  This sequence is only conjecturally an integer sequence.

Formalized here: the integrality claim of the second quoted sentence, that is, a(n) is an integer
for every n ≥ 0 (offset 0).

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
n ≤ 5) gives 1, 1408, 6374082, 32993443840, 180669266788650, 1020694137466257408,
5882199787281395215344, 34369110490167819009785856, 202857467914154836183288657770,
1206640354461153104738279049134080, 7221430962039777689508936047385667332,
43433291327232269840067511295646734745600, 262302851034768406033478290202841394160147760,
1589571767494817267258865280039706213348278272000,
9661245477414039526585354113472313766826824134193600, ...;
compared with DATA: identical for the first 11 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a364184

/-- A364184 (offset 0): (12n)! (2n)! (3n/2)! / ((6n)! (9n/2)! (4n)! n!) with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (12 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
    Real.Gamma (3 * (n : ℝ) / 2 + 1) /
    (Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma (9 * (n : ℝ) / 2 + 1) *
      Real.Gamma (4 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a364184
