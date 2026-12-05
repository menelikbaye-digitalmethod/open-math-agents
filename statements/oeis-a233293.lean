import Mathlib

/-!
# A233293: smallest number that is the largest value in exactly `n` Collatz trajectories

Source: https://oeis.org/A233293
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A233293(n) (offset 0) is the smallest number that is the largest value in the Collatz
(`3x + 1`) trajectories of exactly `n` initial values, and 0 if no such number exists:
3, 1, 0, 40, 0, 0, 16, 0, 88, 592, 0, 628, 52, 160, ... For instance `a(3) = 40`: exactly three
trajectories (those starting at 13, 26 and 40) have 40 as their largest value.

Conjecture (Jon E. Schoenfield, Dec 14 2013): `a(n) > 0` for all `n > 10`, that is, for every
`n > 10` some number is the largest value in the trajectories of exactly `n` initial values.
(No such number exists for `n` = 2, 4, 5, 7, 10, and `a(n) > 0` for all other `n` up to 3000.)

Formalization notes:
* The trajectory of `x` is `x, f(x), f(f(x)), ...` stopped when it first reaches 1, where
  `f(x) = x/2` for even `x` and `3x + 1` for odd `x`; so the trajectory of 1 is just `1`
  (the entry says that 1 is the largest value of exactly one trajectory).
* `IsMaxOfTrajectory x m` says that `m` occurs in the trajectory of `x` and bounds all of
  it. No assumption on the Collatz conjecture is needed: a starting value whose trajectory
  were unbounded would simply have no largest value.
* The initial values are the positive integers. If `m` is the largest value of the trajectory
  of `x` then `x <= m`, so the set counted by `Set.ncard` is finite.
-/

namespace OMA.S_oeis_a233293

/-- One step of the `3x + 1` map. -/
def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

/-- `y` occurs in the trajectory of `x`, which is stopped when it first reaches 1. -/
def InTrajectory (x y : ℕ) : Prop :=
  ∃ k : ℕ, step^[k] x = y ∧ ∀ j : ℕ, j < k → step^[j] x ≠ 1

/-- `m` is the largest value in the trajectory of `x`. -/
def IsMaxOfTrajectory (x m : ℕ) : Prop :=
  InTrajectory x m ∧ ∀ y : ℕ, InTrajectory x y → y ≤ m

/-- For every `n > 10`, some `m` is the largest value in the trajectories of exactly `n`
positive initial values. -/
theorem main :
    ∀ n : ℕ, 10 < n → ∃ m : ℕ, {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = n := by
  sorry

end OMA.S_oeis_a233293
