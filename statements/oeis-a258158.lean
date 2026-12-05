import Mathlib

/-!
# A258158: starts of 9 successive distinct digits in the decimal expansion of Pi

Source: https://oeis.org/A258158
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A258158 (offset 1) lists the indices of the start of 9 successive distinct digits in the
decimal expansion of Pi: 61, 62, 63, 2007, 2008, 2187, 2188, 2402, 2814, ... For instance 63
is in the sequence because the 9 digits starting at the 63rd digit of Pi are
9, 2, 3, 0, 7, 8, 1, 6, 4.

Conjecture (Charles R Greathouse IV, May 22 2015): it is natural to conjecture that
`a(n) ~ 156250n/567`. (The constant is `10^9/(10!/1!)`.)

Formalization notes:
* Digits are counted from the leading 3, which is the first digit: the `i`-th digit is
  `floor(Pi * 10^(i-1)) mod 10`. With this convention the starts found among the first 3000
  digits are exactly the first nine terms of the entry.
* `a n` for `n >= 1` is `Nat.nth` of the predicate at index `n - 1` (`Nat.nth` counts from 0).
-/

namespace OMA.S_oeis_a258158

/-- The `i`-th digit of `π`, the leading 3 being the first digit. -/
noncomputable def digit (i : ℕ) : ℕ :=
  ⌊Real.pi * (10 : ℝ) ^ (i - 1)⌋₊ % 10

/-- The 9 digits of `π` starting at the `i`-th one are pairwise distinct. -/
def IsStart (i : ℕ) : Prop :=
  1 ≤ i ∧ ∀ j k : ℕ, j < k → k < 9 → digit (i + j) ≠ digit (i + k)

/-- A258158(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsStart (n - 1)

/-- `a(n) ~ 156250 n / 567`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (156250 / 567 : ℝ) * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a258158
