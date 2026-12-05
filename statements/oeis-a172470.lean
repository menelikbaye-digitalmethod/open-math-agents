import Mathlib

/-!
# A172470: the three gaps in A172468

Source: https://oeis.org/A172470
Underlying sequence: https://oeis.org/A172468
Floor formula for the complex-branch term: https://oeis.org/A167389
Credit: @hulkholden

This is a statement of Stephen Crowley's three-gap conjecture, not a proof.
The sequences use offset 1. The integer floors below preserve the source's
round-up convention at half-integers and its shift by n + 2.
-/

namespace OMA.S_oeis_a172470

/-- For n >= 1, the imaginary part of the standard upper branch
W_n(-log(2)/2). The indicated set is a singleton: writing v for the imaginary
part forces u = -v cot(v), and v exp(-v cot(v)) / sin(v) increases strictly
from 0 to 2 pi n + pi/2 on the indicated interval. This specifies the branch
without assuming an arbitrary inverse of the complex exponential product.
The unused value at n = 0 is immaterial. -/
noncomputable def branchImag (n : ℕ) : ℝ :=
  sInf {v : ℝ | 2 * Real.pi * (n : ℝ) < v ∧
    v < 2 * Real.pi * (n : ℝ) + Real.pi / 2 ∧
    ∃ u : ℝ,
      ((u : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
        (-(Real.log 2) / 2 : ℂ)}

/-- The positive indices selected in A172468. A166986(n)/2 is the first
floor minus 2; A167389(n) is the second floor. -/
def qualifyingIndex (n : ℕ) : Prop :=
  1 ≤ n ∧
    (⌊((n : ℝ) + 2) / Real.log 2⌋ : ℤ) - 2 -
      ⌊branchImag n / (2 * Real.pi * Real.log 2) + 1 / 2⌋ = 1

/-- A172468, indexed from 1. Nat.nth enumerates the qualifying positive
indices in increasing order; its enumeration parameter starts at 0. -/
noncomputable def a172468 (n : ℕ) : ℕ :=
  Nat.nth qualifyingIndex (n - 1)

/-- Every first difference in A172468 is 9, 52, or 61. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a172468 (n + 1) - a172468 n = 9 ∨
    a172468 (n + 1) - a172468 n = 52 ∨
    a172468 (n + 1) - a172468 n = 61 := by
  sorry

end OMA.S_oeis_a172470
