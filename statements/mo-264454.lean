import Mathlib

/-!
# Is the closed orbit of the Van der Pol equation a stable periodic orbit?

Source: https://mathoverflow.net/questions/264454 (Ali Taghavi, CC BY-SA 3.0).
Credit: @jeremyfo

The source: the Van der Pol vector field (1) `x' = y - (x³ - x)`, `y' = -x` on `ℝ²` has a
unique limit cycle `γ`, an attracting closed orbit. Replacing the real variables by complex
variables `(z, w)` gives the complex vector field (2) `z' = w - (z³ - z)`, `w' = -z`, a real
system (3) in the 4-dimensional space of `(x₁, x₂, y₁, y₂)` with `z = x₁ + i x₂`,
`w = y₁ + i y₂`. Now `γ` is a periodic orbit of (3) (put `x₂ = y₂ = 0`), and it is not an
isolated closed orbit, so the derivative of the Poincaré return map has eigenvalues
`{1, 1, λ}` and an eigenvalue estimate cannot decide stability. "Is `γ` a stable periodic
orbit of (3), in the sense that there is a bounded open set containing `γ` which is invariant
under the positive flow of (3)?"

`main` states the positive answer.

Reading choices, where the source leaves something implicit:
* `γ` is described without using its existence or uniqueness: it is the orbit of any
  non-constant periodic solution `(x, y)` of (1). (The only constant solution is the origin,
  and by the classical theorem cited in the source the non-constant periodic solutions all
  trace the limit cycle.)
* System (3) is written in the complex form (2), on `ℂ × ℂ`; the two are the same system.
* "Invariant under the positive flow": every solution of (2) on a time interval `[0, T]`
  which starts in the set stays in the set on `[0, T]`. (The set being bounded, such
  solutions then exist for all positive times.)

Status (not part of the statement): no answer or comment was posted.

Not stated here: the variant with a parameter `ε` multiplying the cubic term.
-/

namespace OMA.S_mo_264454

/-- `(x, y)` is a solution, defined for all times, of the Van der Pol system
`x' = y - (x³ - x)`, `y' = -x`. -/
def IsRealSolution (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (y t - (x t ^ 3 - x t)) t ∧ HasDerivAt y (-x t) t

/-- `(z, w)` solves the complexified system `z' = w - (z³ - z)`, `w' = -z` on `[0, T]`. -/
def IsComplexSolutionOn (z w : ℝ → ℂ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z (w t - (z t ^ 3 - z t)) t ∧ HasDerivAt w (-z t) t

theorem main :
    ∀ (x y : ℝ → ℝ) (p : ℝ), IsRealSolution x y → 0 < p →
      (∀ t : ℝ, x (t + p) = x t ∧ y (t + p) = y t) →
      (¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) →
      ∃ U : Set (ℂ × ℂ), IsOpen U ∧ Bornology.IsBounded U ∧
        (∀ t : ℝ, ((x t : ℂ), (y t : ℂ)) ∈ U) ∧
        ∀ (z w : ℝ → ℂ) (T : ℝ), IsComplexSolutionOn z w T → (z 0, w 0) ∈ U →
          ∀ t ∈ Set.Icc (0 : ℝ) T, (z t, w t) ∈ U := by
  sorry

end OMA.S_mo_264454
