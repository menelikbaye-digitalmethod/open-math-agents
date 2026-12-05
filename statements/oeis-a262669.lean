import Mathlib

/-!
# OEIS A262669: Farey gaps compared with the average gap

Source: https://oeis.org/A262669
Credit: Sudharsan Rajendiran

Let `F_n` be the Farey sequence of order `n` (the fractions in `[0, 1]` with denominator at most `n`)
and let `T(n) = φ(1) + ... + φ(n)` (A002088), so that the average gap between adjacent terms of
`F_n` is `1/T(n)`. The entry (Robert G. Wilson v, 2015) conjectures:
1. the sequence is monotonic (nondecreasing);
2. for `n > 245`, twice A262669(n) plus the number of gaps equal to the average (A262670(n)) does
   not exceed the number of the remaining gaps.

Reading chosen: the name says gaps less than the average, but the entry's Mathematica program
(`Select[diff, ave < # &]`) and the data (e.g. `a(5) = 2`: the two gaps `1/5`) count the gaps
GREATER than the average. We follow the program and data. Accordingly, in conjecture 2 the
remaining gaps are those smaller than the average; with this reading the inequality was checked to
fail at `n = 245` and hold for `246 ≤ n < 600`, matching the stated threshold.

Conventions: offset 0; `F_0` is empty, so `a(0) = 0`. An adjacent pair is `(x, y)` with
`x < y` in `F_n` and no element of `F_n` strictly between them. In `ℚ`, `1 / 0 = 0`.
-/

namespace OMA.S_oeis_a262669

/-- The Farey sequence of order `n`, as a finite set of rationals `p/q`, `0 ≤ p ≤ q`, `1 ≤ q ≤ n`. -/
def farey (n : ℕ) : Finset ℚ :=
  (((Finset.range (n + 1)) ×ˢ (Finset.Icc 1 n)).filter (fun pq => pq.1 ≤ pq.2)).image
    (fun pq => (pq.1 : ℚ) / pq.2)

/-- The pairs of adjacent terms `(x, y)`, `x < y`, of the Farey sequence of order `n`. -/
def adjPairs (n : ℕ) : Finset (ℚ × ℚ) :=
  (farey n ×ˢ farey n).filter
    (fun p => p.1 < p.2 ∧ ∀ z ∈ farey n, ¬ (p.1 < z ∧ z < p.2))

/-- The average gap `1 / T(n)` with `T(n) = ∑_{m=1}^{n} φ(m)` (A002088). -/
def avg (n : ℕ) : ℚ := 1 / ((∑ m ∈ Finset.Icc 1 n, Nat.totient m : ℕ) : ℚ)

/-- A262669(n): the number of adjacent pairs whose gap exceeds the average (program/data reading). -/
def a (n : ℕ) : ℕ := ((adjPairs n).filter (fun p => avg n < p.2 - p.1)).card

/-- A262670(n): the number of adjacent pairs whose gap equals the average. -/
def e (n : ℕ) : ℕ := ((adjPairs n).filter (fun p => p.2 - p.1 = avg n)).card

/-- The number of adjacent pairs whose gap is smaller than the average. -/
def c (n : ℕ) : ℕ := ((adjPairs n).filter (fun p => p.2 - p.1 < avg n)).card

theorem main : Monotone a ∧ ∀ n : ℕ, 245 < n → 2 * a n + e n ≤ c n := by
  sorry

end OMA.S_oeis_a262669
