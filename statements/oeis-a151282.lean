import Mathlib

/-!
# OEIS A151282: quadrant walks with steps (-1,-1), (-1,0), (0,1), (1,1)

Source: https://oeis.org/A151282
Credit: Sudharsan Rajendiran

A151282(n) is the number of walks within `N^2` (the first quadrant of `Z^2`) starting at `(0,0)`
and consisting of `n` steps taken from `{(-1,-1), (-1,0), (0,1), (1,1)}`. R. J. Mathar conjectured
(Dec 2011) the recurrence
`(n+1) a(n) - 3(2n+1) a(n-1) + (n+10) a(n-2) + 28(n-2) a(n-3) = 0`,
which we state for all `n ≥ 3` (the smallest `n` for which all terms are defined).

Conventions: a walk is a word `w : Fin n → Fin 4` of step labels, the steps being given by
`step`; it stays in the quadrant if for every `m ≤ n` the sum of the first `m` steps has both
coordinates nonnegative. The recurrence is stated over `ℤ`.
-/

namespace OMA.S_oeis_a151282

/-- The four allowed steps `(-1,-1), (-1,0), (0,1), (1,1)`. -/
def step : Fin 4 → ℤ × ℤ := ![(-1, -1), (-1, 0), (0, 1), (1, 1)]

/-- The position after the first `m` steps of the word `w`. -/
def pos {n : ℕ} (w : Fin n → Fin 4) (m : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n, if i.val < m then step (w i) else 0

/-- A151282(n): the number of `n`-step walks from `(0,0)` staying in the first quadrant. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin 4 =>
    ∀ m ≤ n, 0 ≤ (pos w m).1 ∧ 0 ≤ (pos w m).2).card

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℤ) + 1) * a n - 3 * (2 * n + 1) * a (n - 1) + ((n : ℤ) + 10) * a (n - 2) +
        28 * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a151282
