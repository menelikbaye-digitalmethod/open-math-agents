import Mathlib

/-!
# MathOverflow 479292: Decay of fourier coefficients

Source: https://mathoverflow.net/questions/479292
Credit: @YevhenDiachenko0

A closed set `E` of the circle is directionally `α`-porous (`0 < α ≤ 1`) if there is `ε₀ > 0` such
that for every `θ ∈ E` and `0 < ε < ε₀` there is an arc `I` with `|I| ≥ ε ^ α`, `I ∩ E = ∅` and
`dist (θ, I) ≤ ε`. The post asks (its one precise question; the others are open-ended or depend on
it): can we find `φ : ℕ → ℝ⁺`, depending only on `α`, with `φ n → 0` and `|μ̂(n)| = O(φ n)` for all
positive finite Borel measures `μ` supported on a directionally `α`-porous set, where
`μ̂(n) = ∫ e^{-2π i n θ} dμ(θ)`?

Conventions: the circle is `ℝ/ℤ` (`UnitAddCircle`, matching the exponentials `e^{-2π i n θ}`) with
its quotient metric; an arc is the image of an interval `[a, b]` with `b - a ≤ 1`, of length `b - a`;
`dist (θ, I)` is `Metric.infDist`; `μ` supported on `E` means `μ Eᶜ = 0`; the `O` bound is
`∃ C, |μ̂(n)| ≤ C * φ n` for all large `n` (`fourier (-n)` is `θ ↦ e^{-2π i n θ}`).
To settle the question for every `α` at once, `main` asserts that such a `φ` exists for at least
one `α ∈ (0, 1]`.
-/

namespace OMA.S_mo_479292

open MeasureTheory Filter Topology

/-- The closed arc of the circle `ℝ/ℤ` that is the image of the interval `[a, b]`. -/
def arc (a b : ℝ) : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Set.Icc a b

/-- Directional `α`-porosity of a subset `E` of the circle `ℝ/ℤ`, as in the post: there is `ε₀ > 0`
such that for every `θ ∈ E` and every `0 < ε < ε₀` there is an arc `I` of length at least `ε ^ α`
with `I ∩ E = ∅` and `dist (θ, I) ≤ ε`. -/
def DirPorous (α : ℝ) (E : Set UnitAddCircle) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ θ ∈ E, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 1 ∧ ε ^ α ≤ b - a ∧ Disjoint (arc a b) E ∧
      Metric.infDist θ (arc a b) ≤ ε

theorem main :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ φ : ℕ → ℝ, (∀ n, 0 < φ n) ∧ Tendsto φ atTop (𝓝 0) ∧
      ∀ (μ : Measure UnitAddCircle), IsFiniteMeasure μ → ∀ E : Set UnitAddCircle,
        IsClosed E → DirPorous α E → μ Eᶜ = 0 →
          ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖∫ θ, fourier (-(n : ℤ)) θ ∂μ‖ ≤ C * φ n := by
  sorry

end OMA.S_mo_479292
