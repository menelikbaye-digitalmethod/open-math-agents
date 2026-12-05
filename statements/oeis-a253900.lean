import Mathlib

/-!
# A253900: a(n) is the number of squares of the form x^2 + x + n^2 for 0 <= x <= n^2

Source: https://oeis.org/A253900 (offset 1).

Comment in the entry: Of the first 1000 terms, 70.5% are powers of 2. Conjecture: the
probability that a(n) is a power of 2 is such that 0.703 < p(a(n)=2^p) < 0.705.

Formalization. The probability is read as the natural density of the set of n >= 1 for which
a(n) is a power of 2 (2^0 = 1 included, as in the table of the entry, where a(1) = 1 is counted
among the 70.5%). The statement asserts that this density exists and lies strictly between
0.703 and 0.705.
-/

namespace OMA.S_oeis_a253900

/-- A253900(n): the number of x with 0 <= x <= n^2 such that x^2 + x + n^2 is a square. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n ^ 2 + 1)).filter (fun x => IsSquare (x ^ 2 + x + n ^ 2))).card

/-- Number of n with 1 <= n <= N such that a(n) is a power of 2. -/
def powCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => ∃ j < a n + 1, a n = 2 ^ j)).card

theorem main :
    ∃ p : ℝ, Filter.Tendsto (fun N : ℕ => (powCount N : ℝ) / (N : ℝ)) Filter.atTop (nhds p) ∧
      (703 / 1000 : ℝ) < p ∧ p < 705 / 1000 := by
  sorry

end OMA.S_oeis_a253900
