import Mathlib

/-!
# OEIS A398604: steps of the least-end arithmetic progressions of sums of two squares

Source: https://oeis.org/A398604
Credit: Sudharsan Rajendiran

A398604(n) (offset 1) is the gap (common difference) of the `n`-term arithmetic progression of sums
of two squares (A001481) with least end, whose end is A398603(n); A093366(n) is the gap for the
analogous progressions of sums of two nonzero squares (A000404), whose ends are A093365(n). Both
gaps are `0` for `n = 1`. Hugo Pfoertner conjectured (Aug 2026) that `A398604(n) = A093366(n)` for
`n ≥ 12`; this is the statement formalized here.

Conventions: `IsAP S n L d` says that `L, L - d, ..., L - (n - 1) d` are all natural numbers
(`i * d ≤ L`) satisfying `S`. `endA n` (A398603) and `endB n` (A093365) are the least `L` admitting a
positive step `d`, and the gaps `a n` (A398604) and `b n` (A093366) are `0` for `n ≤ 1` and otherwise
the least positive `d` with `IsAP S n (end n) d`. (In all computed cases this step is unique.) The
definitions reproduce the first 21 listed terms of all four sequences (checked numerically).
-/

namespace OMA.S_oeis_a398604

/-- `m` is a sum of two squares (A001481). -/
def SumTwoSq (m : ℕ) : Prop := ∃ x y : ℕ, m = x ^ 2 + y ^ 2

/-- `m` is a sum of two nonzero squares (A000404). -/
def SumTwoPosSq (m : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ m = x ^ 2 + y ^ 2

/-- `L, L - d, ..., L - (n - 1) d` are natural numbers satisfying `S`. -/
def IsAP (S : ℕ → Prop) (n L d : ℕ) : Prop := ∀ i < n, i * d ≤ L ∧ S (L - i * d)

/-- The least end of an `n`-term arithmetic progression of numbers satisfying `S`. -/
noncomputable def leastEnd (S : ℕ → Prop) (n : ℕ) : ℕ := sInf {L : ℕ | ∃ d : ℕ, 0 < d ∧ IsAP S n L d}

/-- The gap of the least-end `n`-term progression of numbers satisfying `S` (`0` for `n ≤ 1`). -/
noncomputable def gap (S : ℕ → Prop) (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else sInf {d : ℕ | 0 < d ∧ IsAP S n (leastEnd S n) d}

/-- A398604(n). -/
noncomputable def a (n : ℕ) : ℕ := gap SumTwoSq n

/-- A093366(n). -/
noncomputable def b (n : ℕ) : ℕ := gap SumTwoPosSq n

theorem main : ∀ n : ℕ, 12 ≤ n → a n = b n := by
  sorry

end OMA.S_oeis_a398604
