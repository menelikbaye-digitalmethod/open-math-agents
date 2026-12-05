import Mathlib

/-!
# OEIS A242857: positions of zeros in A242647

Source: https://oeis.org/A242857
Credit: @max-otc

Claim (conjecture on the site): the sequence A242857 is infinite.
A242647(n) is the sign of (n-th convergent of the continued fraction of 2*Pi divided by the
n-th convergent of the continued fraction of Pi, minus 2), with offset 1.
Conventions: the first convergent (n = 1) is the integer part, i.e. `convs 0`, so the
n-th convergent is `convs (n-1)`. A242857 lists the n ≥ 1 where A242647(n) = 0.
-/

namespace OMA.S_oeis_a242857

open Real

/-- The n-th continued fraction convergent of x (n ≥ 1, first convergent is the integer part). -/
noncomputable def conv (x : ℝ) (n : ℕ) : ℝ := (GenContFract.of x).convs (n - 1)

/-- A242647(n): sign of conv(2π, n) / conv(π, n) - 2. -/
noncomputable def a242647 (n : ℕ) : SignType :=
  SignType.sign (conv (2 * π) n / conv π n - 2)

/-- The set of positions n ≥ 1 where A242647 is zero (the terms of A242857). -/
def zeroPositions : Set ℕ := {n : ℕ | 1 ≤ n ∧ a242647 n = 0}

theorem main : zeroPositions.Infinite := by
  sorry

end OMA.S_oeis_a242857
