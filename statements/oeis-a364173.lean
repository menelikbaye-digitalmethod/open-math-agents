import Mathlib

/-!
# A364173: a(n) = (9*n)!*(2*n)!*(3*n/2)!/((9*n/2)!*(4*n)!*(3*n)!*n!).

Source: https://oeis.org/A364173
Credit: @xor2k

Comment section of A364173 (the entry is by Peter Bala):
  Fractional factorials are defined in terms of the gamma function; for example,
  (3*n/2)! := Gamma(1 + 3*n/2).
  This sequence is only conjecturally an integer sequence.

Formalized here: the integrality claim of the second quoted sentence, that is, a(n) is an
integer for every n ≥ 0 (offset 0).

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
n ≤ 5) gives 1, 128, 43758, 17039360, 7012604550, 2976412336128, 1288415796384780,
565399665327996928, 250622090889055155270, 111950839825145979207680,
50312973039218473430585508, 22723567527558510746926055424, 10304958075870392958137083227804,
4689288428833114047166547597721600, 2140123855549810059379592073872919000, ...;
compared with DATA: identical for the first 13 terms (all of DATA).
-/

namespace OMA.S_oeis_a364173

/-- A364173 (offset 0): (9n)! (2n)! (3n/2)! / ((9n/2)! (4n)! (3n)! n!) with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (9 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) * Real.Gamma (3 * (n : ℝ) / 2 + 1) /
    (Real.Gamma (9 * (n : ℝ) / 2 + 1) * Real.Gamma (4 * (n : ℝ) + 1) *
      Real.Gamma (3 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a364173
