import Mathlib

/-!
# OEIS A101312: the Friday the 13ths pattern and other day-weekday pairs

Source: https://oeis.org/A101312
Credit: @yhay81

A101312(n) is the number of Friday the 13ths in year `1900 + n` (offset 1, so `a(1)` counts 1901).
The entry conjectures that the same basic repeating pattern results if one counts instead the
Sunday the 22nds, the Wednesday the 8ths, or anything else similar, the only difference being that
the sequence starts at a different point in the repeating pattern.

We state this for every day of the month `d` with `1 ≤ d ≤ 28` (the days that occur in every
month) and every weekday `w`: the sequence `n ↦ (number of months of year 1900 + n whose d-th day
is weekday w)` agrees with A101312 up to a shift of the starting point, in one direction or the
other.

Conventions: the proleptic Gregorian calendar; weekdays are numbered `0 = Monday`, ..., `4 = Friday`,
`6 = Sunday`, so that 1 January of year 1 is a Monday. `weekday y m d` is computed from the number
of days elapsed since 1 January of year 1. Not stated here: whether the conjecture holds over a
restricted range of years only (for example 1901 to 2099, where the calendar repeats every 28 years).
-/

namespace OMA.S_oeis_a101312

/-- Gregorian leap years. -/
def isLeap (y : ℕ) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- The number of days in month `m` (`1 ≤ m ≤ 12`) of year `y`. -/
def monthLength (y m : ℕ) : ℕ :=
  if m = 2 then (if isLeap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- Days from 1 January of year 1 to 1 January of year `y` (for `y ≥ 1`). -/
def daysBeforeYear (y : ℕ) : ℕ :=
  365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400

/-- Days from 1 January of year `y` to the first day of month `m`. -/
def daysBeforeMonth (y m : ℕ) : ℕ :=
  ((List.range (m - 1)).map (fun i => monthLength y (i + 1))).sum

/-- The weekday of day `d` of month `m` of year `y`, with `0 = Monday`. -/
def weekday (y m d : ℕ) : ℕ :=
  (daysBeforeYear y + daysBeforeMonth y m + (d - 1)) % 7

/-- The number of months of year `y` whose `d`-th day falls on weekday `w`. -/
def count (y d w : ℕ) : ℕ :=
  ((List.range 12).filter (fun i => weekday y (i + 1) d == w)).length

/-- A101312 (offset 1): the number of Friday the 13ths in year `1900 + n`. -/
def a (n : ℕ) : ℕ := count (1900 + n) 13 4

theorem main : ∀ d w : ℕ, 1 ≤ d → d ≤ 28 → w < 7 →
    ∃ k : ℕ, (∀ n : ℕ, 1 ≤ n → count (1900 + n + k) d w = a n) ∨
      (∀ n : ℕ, 1 ≤ n → a (n + k) = count (1900 + n) d w) := by
  sorry

end OMA.S_oeis_a101312
