import Mathlib

/-!
# MathOverflow 300574: Sum-sets of sets of positive measure in the Hilbert cube

Source: https://mathoverflow.net/questions/300574
Credit: @YevhenDiachenko0

Let `λ` be the standard product measure on the Hilbert cube `[-1/2, 1/2]^ω` and let `A`, `B` be
Borel subsets of the cube with `λ A > 0` and `λ B > 0`. The Problem asks: does the sum-set
`A + B ⊆ [-1, 1]^ω` always contain a homothetic copy `s + ε • [-1, 1]^ω` of the Hilbert cube,
for some `s ∈ [-1, 1]^ω` and `ε > 0`?

Conventions: the cube lives inside `ℕ → ℝ` with the product sigma-algebra (which is the Borel
sigma-algebra of the product topology); `λ` is `Measure.infinitePi` of the Lebesgue measure
restricted to `[-1/2, 1/2]` in every coordinate; `A + B` contains the copy when every point
`s + ε • u` with `u ∈ [-1, 1]^ω` is a sum `a + b` with `a ∈ A`, `b ∈ B`.
-/

namespace OMA.S_mo_300574

open MeasureTheory

/-- Lebesgue measure on the interval `[-1/2, 1/2]` (a probability measure on `ℝ`). -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc (-1/2 : ℝ) (1/2))

instance : IsProbabilityMeasure unif := ⟨by simp [unif]; norm_num⟩

/-- The standard product measure `λ` of the Hilbert cube `[-1/2, 1/2]^ω`, viewed as a measure on
`ℕ → ℝ` (it is concentrated on the cube). -/
noncomputable def cubeMeasure : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => unif)

/-- The cube `[-c, c]^ω` inside `ℕ → ℝ`. -/
def cube (c : ℝ) : Set (ℕ → ℝ) := {x | ∀ n, |x n| ≤ c}

theorem main : ∀ A B : Set (ℕ → ℝ), MeasurableSet A → MeasurableSet B →
    A ⊆ cube (1/2) → B ⊆ cube (1/2) → 0 < cubeMeasure A → 0 < cubeMeasure B →
    ∃ s ∈ cube 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ cube 1, ∃ a ∈ A, ∃ b ∈ B, s + ε • u = a + b := by
  sorry

end OMA.S_mo_300574
