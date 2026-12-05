import Mathlib

/-!
# A364172: a(n) = (6*n)!*(n/3)!/((3*n)!*(2*n)!*(4*n/3)!).

Source: https://oeis.org/A364172
Credit: @xor2k

Comment section of A364172 (the entry is by Peter Bala):
  Fractional factorials are defined in terms of the gamma function; for example, (n/3)! :=
  Gamma(n/3 + 1).
  [...]
  A295437, defined by A295437(n) = (18*n)!*n! / ((9*n)!*(6*n)!*(4*n)!) is one of the 52 sporadic
  integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see Bober, Table 2, Entry
  7). Here we are essentially considering the sequence {A295437(n/3) : n >= 0}. This sequence is
  only conjecturally an integer sequence.

Formalized here: the integrality claim of the last quoted sentence (this sequence is only
conjecturally an integer sequence), that is, a(n) is an integer for every n ≥ 0 (offset 0).

Left out: the next comment of the entry, a separate conjecture in a separate sentence (the
supercongruences a(n*p^r) == a(n*p^(r-1)) (mod p^(3*r)) for all primes p >= 5 and all positive
integers n and r). It is not logically linked to the integrality sentence (it presupposes
integrality, it does not restate it) and it is an open problem, so it is not stated here. The two
comments between the quoted ones (marked [...]) are background on factorial ratio sequences and
contain no claim about this sequence.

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
lgamma for n ≤ 7) gives 1, 45, 6237, 1021020, 178719453, 32427545670, 6016814703900,
1133540594837892, 215925912619400925, 41477110789150966020, 8019784929635201045862,
1558875476359831844951100, 304331361887290342345862940, 59629409730107012112361325820,
11719645910349942762659432537028, ...;
compared with DATA: identical for the first 14 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a364172

/-- A364172 (offset 0): (6n)! (n/3)! / ((3n)! (2n)! (4n/3)!) with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 3 + 1) /
    (Real.Gamma (3 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) * Real.Gamma (4 * (n : ℝ) / 3 + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a364172
