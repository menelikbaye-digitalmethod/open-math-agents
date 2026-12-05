import Mathlib

/-!
# A364180: a(n) = (10*n)!*(n/2)!/((5*n)!*(7*n/2)!*(2*n)!).

Source: https://oeis.org/A364180
Credit: @xor2k

Comment section of A364180 (the entry is by Peter Bala):
  Fractional factorials are defined in terms of the gamma function; for example,
  (7*n/2)! := Gamma(1 + 7*n/2).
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
n ≤ 5) gives 1, 1152, 5542680, 31473008640, 190818980609400, 1198265754978353152,
7691041400616850556280, 50107639155283424528302080, 330014847932376708502470210680,
2191489080600524699617120065945600, 14647137653300940580784413641872332680,
98407671420074204881490944054153061597184, 663999280578266939183818080578580843597787800,
4496411355071970840721564114014961306905681592320,
30541460340748361003270983719744457382865889296237000, ...;
compared with DATA: identical for the first 11 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a364180

/-- A364180 (offset 0): (10n)! (n/2)! / ((5n)! (7n/2)! (2n)!) with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (10 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
    (Real.Gamma (5 * (n : ℝ) + 1) * Real.Gamma (7 * (n : ℝ) / 2 + 1) *
      Real.Gamma (2 * (n : ℝ) + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a364180
