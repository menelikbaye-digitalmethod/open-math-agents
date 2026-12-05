import Mathlib

/-! Differentiability of a stochastic process depending on a spatial parameter.
Source: https://mathoverflow.net/questions/307184 -/
open MeasureTheory

namespace OMA.S_mo_307184

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T : ℝ) (_ : 0 < T) (d : ℕ) (i : Fin d) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ M : Ω → Set.Icc (0 : ℝ) T → (Fin d → ℝ) → ℝ,
      (∀ x, Measurable (fun z : Ω × Set.Icc (0 : ℝ) T => M z.1 z.2 x)) →
      let e : Fin d → ℝ := fun j => if j = i then 1 else 0
      let N := fun ω t (x : Fin d → ℝ) (θ : ℝ) => (M ω t (x + θ • e) - M ω t x) / θ
      (∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ (x y : Fin d → ℝ) (θ ϑ : ℝ), θ ≠ 0 → ϑ ≠ 0 →
          (∫⁻ ω, ⨆ t, ENNReal.ofReal (|N ω t x θ - N ω t y ϑ| ^ p) ∂P) ≤
            ENNReal.ofReal (C * (‖x - y‖ ^ (δ * p) + |θ - ϑ| ^ (δ * p)))) →
      ∀ᵐ ω ∂P, ∀ t x, DifferentiableAt ℝ (fun h : ℝ => M ω t (x + h • e)) 0 := by
  sorry

end OMA.S_mo_307184
