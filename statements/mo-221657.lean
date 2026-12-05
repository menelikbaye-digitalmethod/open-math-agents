import Mathlib

/-!
# Noninvariance for a specific nonlinear oscillator

Source: https://mathoverflow.net/questions/221657 (user45183, 23 October 2015; CC BY-SA 3.0)
Credit: @dzako

The question (MathOverflow 221657) reads:
  Consider the nonlinear system
    `d/dt (x₁, x₂) = (x₂, -4 x₁ + x₁²)`,
  which admits periodic orbits near the origin. Consider two initial states `x(0) = x₀` and
  `z(0) = z₀` where `x₀` and `z₀` are nonzero and satisfy `x₂(0) = -z₂(0)`. [...] I am trying to
  show that for any combination of initial states satisfying the above requirements, at some point
  in time it must happen that `x₂(t) + z₂(t) ≠ 0`.
In the comments the asker restates the goal for solutions "starting near the origin" and adds:
"The separatrix I am actually not interested in, only the periodic orbits close to the origin."

What is stated. Read literally, the claim has exactly one exception. The system has two
equilibria, the origin and the saddle `(4, 0)`. If both particles start at rest at the saddle,
then `x₂ = z₂ = 0` for all time. The saddle lies on the separatrix, which the asker excludes, so
this configuration is outside the question. We state the claim for every pair of nonzero initial
states with `x₂(0) = -z₂(0)` except the single configuration `x₀ = z₀ = (4, 0)`. This covers every
pair of states on the periodic orbits around the origin (the region inside the separatrix), the
case the asker is interested in, and every other pair the literal question allows.

Conventions.
* A solution on the time interval `[0, b)` (with `b > 0`) is a pair of real functions `(p, q)` with
  `p' = q` and `q' = -4 p + p²` at every time of `[0, b)`, derivatives taken within `[0, b)` (so
  one-sided at `0`). Solutions are not assumed to exist for all time: some solutions of this system
  blow up in finite time, and the claim concerns the times at which both solutions exist. The
  claim is asked for every `b > 0`, so also for arbitrarily short time intervals.
* "At some point in time" is read as a time `t` in `(0, b)`, strictly after the start (at `t = 0`
  the sum vanishes by assumption).
* "Nonzero" initial states are nonzero vectors of `ℝ²`: `(x₁(0), x₂(0)) ≠ (0, 0)`.
-/

namespace OMA.S_mo_221657

open Set

/-- `(p, q)` solves `p' = q`, `q' = -4 p + p ^ 2` on the time interval `[0, b)`. -/
def IsSolution (b : ℝ) (p q : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico 0 b, HasDerivWithinAt p (q t) (Ico 0 b) t ∧
    HasDerivWithinAt q (-4 * p t + p t ^ 2) (Ico 0 b) t

/-- **MathOverflow 221657.** Two particles of the oscillator `x₁' = x₂`, `x₂' = -4 x₁ + x₁²`
started from nonzero states with opposite velocities cannot keep opposite velocities: unless both
start at rest at the saddle `(4, 0)`, the sum of their velocities is nonzero at some later time. -/
theorem main :
    ∀ (b : ℝ) (x₁ x₂ z₁ z₂ : ℝ → ℝ), 0 < b →
      IsSolution b x₁ x₂ → IsSolution b z₁ z₂ →
      (x₁ 0, x₂ 0) ≠ (0, 0) → (z₁ 0, z₂ 0) ≠ (0, 0) → x₂ 0 = -z₂ 0 →
      ¬ ((x₁ 0, x₂ 0) = (4, 0) ∧ (z₁ 0, z₂ 0) = (4, 0)) →
      ∃ t ∈ Ioo 0 b, x₂ t + z₂ t ≠ 0 := by
  sorry

end OMA.S_mo_221657
