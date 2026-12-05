import Mathlib

/-!
# A258157: starts of 10 successive distinct digits in the decimal expansion of Pi

Source: https://oeis.org/A258157
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A258157 (offset 1) lists the indices of the start of 10 successive distinct digits in the
decimal expansion of Pi: 61, 62, 5471, 5472, 7116, 8669, 12769, ... For instance 61 is in the
sequence because the 10 digits starting at the 61st digit of Pi are 4, 5, 9, 2, 3, 0, 7, 8, 1, 6.

Conjecture (Charles R Greathouse IV, May 22 2015): it is natural to conjecture that
`a(n) ~ 1562500n/567`. (The constant is `10^10/10!`.)

Formalization notes:
* Digits are counted from the leading 3, which is the first digit: the `i`-th digit is
  `floor(Pi * 10^(i-1)) mod 10`. With this convention the starts found among the first 9000
  digits are exactly the first six terms of the entry.
* `a n` for `n >= 1` is `Nat.nth` of the predicate at index `n - 1` (`Nat.nth` counts from 0).
-/

namespace OMA.S_oeis_a258157

/-- The `i`-th digit of `π`, the leading 3 being the first digit. -/
noncomputable def digit (i : ℕ) : ℕ :=
  ⌊Real.pi * (10 : ℝ) ^ (i - 1)⌋₊ % 10

/-- The 10 digits of `π` starting at the `i`-th one are pairwise distinct. -/
def IsStart (i : ℕ) : Prop :=
  1 ≤ i ∧ ∀ j k : ℕ, j < k → k < 10 → digit (i + j) ≠ digit (i + k)

/-- A258157(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsStart (n - 1)

/-- `a(n) ~ 1562500 n / 567`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (1562500 / 567 : ℝ) * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a258157
