import Mathlib

/-!
# A364182: a(n) = (12*n)!*(n/2)!/((6*n)!*(4*n)!*(5*n/2)!).

Source: https://oeis.org/A364182
Credit: @xor2k

Comment section of A364182 (the entry is by Peter Bala):
  A295477, defined by A295477(n) = (24*n)!*n! / ((12*n)!*(8*n)!*(5*n)!), is one of the 52 sporadic
  integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see Bober, Table 2, Entry
  47). Here we are essentially considering the sequence {A295477(n/2) : n >= 0}. Fractional
  factorials are defined in terms of the gamma function; for example, (5*n/2)! := Gamma(1 + 5*n/2).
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
n ≤ 5) gives 1, 7392, 267711444, 11489451294720, 527048385075849780, 25051434899696246587392,
1217325447549161369383451760, 60050961586064738516089033457664,
2994861478939539397101967737771147060, 150602318360773064327512837557840362078208,
7622711741038504461830231565042108084502603944,
387847688249956297857810738528423232596465627955200,
19819090822775008829253654773280241192988848189242236400,
1016418229429821736563258170202836991055536221158467447029760,
52286737777519489251960880501419064028764839670925596855165438440, ...;
compared with DATA: identical for the first 10 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a364182

/-- A364182 (offset 0): (12n)! (n/2)! / ((6n)! (4n)! (5n/2)!) with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (12 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
    (Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma (4 * (n : ℝ) + 1) *
      Real.Gamma (5 * (n : ℝ) / 2 + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a364182
