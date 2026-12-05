import Mathlib

/-!
# A364176: a(n) = (15*n)!*(5*n/2)!*(2*n)!/((15*n/2)!*(6*n)!*(5*n)!*n!).

Source: https://oeis.org/A364176
Credit: @xor2k

Comment section of A364176 (the entry is by Peter Bala):
  A295456, defined by A295456(n) = (30*n)!*(5*n)!*(4*n)! / ((15*n)!*(12*n)!*(10*n)!*(2*n)!), is one
  of the 52 sporadic integral factorial ratio sequences of height 1 found by V. I. Vasyunin (see
  Bober, Table 2, Entry 26). Here we are essentially considering the sequence {A295456(n/2) : n >=
  0}. Fractional factorials are defined in terms of the gamma function; for example, (5*n/2)! :=
  Gamma(1 + 5*n/2).
  This sequence is only conjecturally an integer sequence.

Formalized here: the integrality claim of the last quoted sentence (this sequence is only
conjecturally an integer sequence), that is, a(n) is an integer for every n ≥ 0 (offset 0).

Left out: the next comment of the entry, a separate conjecture in a separate sentence (the
supercongruences a(n*p^r) == a(n*p^(r-1)) (mod p^(3*r)) for all primes p >= 5 and all positive
integers n and r). It is not logically linked to the integrality sentence (it presupposes
integrality, it does not restate it) and it is an open problem, so it is not stated here.

Status note: a later comment of the entry (Michael De Vlieger, Aug 17 2026) says that Adamczewski
includes a proof abstract in the linked paper (T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, arXiv:2608.11941, p. 10 and Appendix A). The comment does not
say which of the two conjectures the abstract concerns, and the entry keeps the sentence quoted
above; it is formalized here as written.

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
n ≤ 5) gives 1, 7168, 168043980, 4488240824320, 126694219977836700, 3688258943632086663168,
109504706026534324525391988, 3295939064766794222800490987520, 100204869963549181630558779565943580,
3070025447039504554088467623457608171520, 94632263448378916462441320194245442445186480,
2931433257774314942448965147392137969843440713728,
91178760822805067678742350221792424866578707819103300,
2845759143096619009648012375708792756504794248448741212160,
89078657321704573467701346299333700225381618490806719145843000, ...;
compared with DATA: identical for the first 11 terms (all of DATA); the exact values are
integers for all n < 60.
-/

namespace OMA.S_oeis_a364176

/-- A364176 (offset 0): (15n)! (5n/2)! (2n)! / ((15n/2)! (6n)! (5n)! n!) with x! = Gamma(x + 1). -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (15 * (n : ℝ) + 1) * Real.Gamma (5 * (n : ℝ) / 2 + 1) *
    Real.Gamma (2 * (n : ℝ) + 1) /
    (Real.Gamma (15 * (n : ℝ) / 2 + 1) * Real.Gamma (6 * (n : ℝ) + 1) *
      Real.Gamma (5 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1))

/-- The sequence is an integer sequence: every a(n) is an integer. -/
theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℝ) := by
  sorry

end OMA.S_oeis_a364176
