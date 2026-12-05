import Mathlib

/-!
# Regarding Ricci curvature of Markov chains

Source: https://mathoverflow.net/questions/142323
Credit: @pankajarm

What is stated: Refutation of the proposed large-scale contraction property: for every distance
threshold `M > 0` and every curvature bound `κ ∈ (0, 1)`, there exists a Markov transition kernel
`m : ℝ → Measure ℝ` on the unbounded metric space `ℝ` (each `m x` a probability measure) whose
Ollivier coarse Ricci curvature `1 - W₁(m x, m y) / dist x y` is at least `κ` for all `x, y ∈ ℝ`
with `dist x y ≥ M`, yet `m` admits two distinct invariant probability measures `μ₁ ≠ μ₂` with
positive Wasserstein-1 distance `0 < W₁(μ₁, μ₂)` (so the chain cannot contract in `W₁` to a unique
invariant distribution).

Reading choices: The Wasserstein-1 distance `W₁(μ, ν)` between probability measures on `ℝ` is
defined via Kantorovich-Rubinstein duality as the supremum of `|∫ g dμ - ∫ g dν|` over
1-Lipschitz functions `g : ℝ → ℝ`. Invariance of a measure `μ` under the Markov kernel `m` is the
standard condition `∫⁻ x, m x A ∂μ = μ A` for every Borel set `A`.

Asks left out: The follow-up open-ended question of what extra local conditions (such as concave
metric deformation or taking powers of the chain) restore contraction is not stated.

How it is settled: Concrete counterexample on `ℝ` with `ε = (1 - κ) * M / 2 > 0`, taking
`m x = Measure.dirac ε` if `x = ε` and `m x = Measure.dirac 0` otherwise. Then `W₁(m x, m y) ≤ ε`
for all `x, y`, giving curvature `≥ 1 - (1 - κ) / 2 > κ` whenever `dist x y ≥ M`, while
`Measure.dirac 0` and `Measure.dirac ε` are distinct invariant probability measures at `W₁` distance
`ε > 0`.
-/

namespace OMA.S_mo_142323

open MeasureTheory

noncomputable def W1 (μ ν : Measure ℝ) : ℝ :=
  sSup {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ r = |(∫ z, g z ∂μ) - (∫ z, g z ∂ν)|}

def IsInvariant (m : ℝ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → ∫⁻ x, m x A ∂μ = μ A

theorem main :
    ∀ M κ : ℝ, 0 < M → 0 < κ → κ < 1 →
      ∃ m : ℝ → Measure ℝ,
        (∀ x : ℝ, IsProbabilityMeasure (m x)) ∧
        (∀ x y : ℝ, M ≤ dist x y → κ ≤ 1 - W1 (m x) (m y) / dist x y) ∧
        ∃ μ₁ μ₂ : Measure ℝ,
          IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
          IsInvariant m μ₁ ∧ IsInvariant m μ₂ ∧
          μ₁ ≠ μ₂ ∧ 0 < W1 μ₁ μ₂ := by
  sorry

end OMA.S_mo_142323
