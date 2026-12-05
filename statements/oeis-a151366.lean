import Mathlib

/-!
# OEIS A151366: quadrant walks returning to the origin with steps (-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0)

Source: https://oeis.org/A151366
Credit: Sudharsan Rajendiran

A151366(n) (offset 0) is the number of walks within `N^2` (the first quadrant of `Z^2`) starting and
ending at `(0,0)` and consisting of `n` steps taken from
`{(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)}`. The entry conjectures the recurrence
`(n+4)(n+3) a(n) - n(n-1) a(n-1) - 12(2n+1)(n-1) a(n-2) - 36(n-1)(n-2) a(n-3) = 0`; we state it for
all `n ≥ 3` (where all terms are defined), over `ℤ`.

Conventions: a walk of length `n` is a word `w : Fin n → Fin 6` of step labels; `pos w m` is the sum of
the first `m` steps. The walk stays in the quadrant if both coordinates of `pos w m` are nonnegative
for every `m ≤ n`, and it ends at the origin if `pos w n = (0, 0)`.
-/

namespace OMA.S_oeis_a151366

/-- The six allowed steps. -/
def step : Fin 6 → ℤ × ℤ := ![(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]

/-- Position after the first `m` steps of the word `w`. -/
def pos {n : ℕ} (w : Fin n → Fin 6) (m : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), step (w i)

/-- `w` stays in the first quadrant and returns to the origin. -/
abbrev IsExcursion {n : ℕ} (w : Fin n → Fin 6) : Prop :=
  (∀ m ≤ n, 0 ≤ (pos w m).1 ∧ 0 ≤ (pos w m).2) ∧ pos w n = (0, 0)

/-- A151366(n): the number of such walks with `n` steps. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin 6 => IsExcursion w).card

theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℤ) + 4) * ((n : ℤ) + 3) * a n - (n : ℤ) * ((n : ℤ) - 1) * a (n - 1) -
      12 * (2 * (n : ℤ) + 1) * ((n : ℤ) - 1) * a (n - 2) -
      36 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a151366
