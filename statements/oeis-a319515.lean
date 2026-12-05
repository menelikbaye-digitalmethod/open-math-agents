import Mathlib

/-!
# A319515: second term of the simple continued fraction of `(Sum_{k=1..n} k^k)/(n^n)`

Source: https://oeis.org/A319515
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A319515(n) (offset 1) is the second term of the simple continued fraction of
`(1^1 + 2^2 + ... + n^n)/n^n`: 1, 4, 5, 8, 10, 13, 16, 19, 21, 24, 27, 30, 32, 35, 38, 41, ...
For instance `a(3) = 5` because `(1 + 4 + 27)/27 = 1 + 5/27 = 1 + 1/(5 + 1/(2 + 1/2))`.

OEIS comment: the successive terms differ by 3 except for semi-regular glitches (the pattern
of differences is 3, 1, 3, 2, 3, 3, 3, 2, ...), and "a natural conjecture is that the mean of
these differences is asymptotic to e".

Formalization notes:
* For `n >= 2` the fraction `P/Q` with `P = 1^1 + ... + n^n` and `Q = n^n` lies strictly
  between 1 and 2, so its continued fraction starts with 1 and its second term is the integer
  part of `Q/(P - Q)`, that is `Q / (P % Q)` (first step of the Euclidean algorithm). The
  entry sets `a(1) = 1` by convention (the continued fraction of 1 written as `0 + 1/1`).
  This reproduces the listed terms.
* The mean of the first `n - 1` differences is `(a(n) - a(1))/(n - 1)`, so the conjecture is
  stated as `a(n)/n -> e`.
-/

namespace OMA.S_oeis_a319515

/-- A319515(n): the second term of the continued fraction of `(∑_{k=1..n} k^k)/n^n`. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else n ^ n / ((∑ k ∈ Finset.Icc 1 n, k ^ k) % n ^ n)

/-- `a(n)/n` tends to `e`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a319515
