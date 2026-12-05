import Mathlib

/-!
# Convergence of Mollifiers of a Lipschitz Function on a Codimension 1 Subspace

Source: https://mathoverflow.net/questions/492309
Problem on MathOverflow (CC BY-SA 4.0).

Let `η : ℝ → ℝ` be a standard smooth radial cutoff function (`0 ≤ η ≤ 1`,
`η = 1` on `(-1, 1)`, `η = 0` outside `(-2, 2)`, `|η'| ≤ 2`), with 2D
normalization `C = ∫ z : ℝ × ℝ, η (‖z‖₂)` and rescaled kernel
`η_ε(z) = η (‖z‖₂ / ε) / (C * ε ^ 2)`.
For a Lipschitz function `f : ℝ × ℝ → ℝ`, let `f_ε = f * η_ε` be its
`ε`-mollification.

We show that the answer to MathOverflow 492309 is negative: there exists a
`1`-Lipschitz function `f : ℝ × ℝ → ℝ` (with respect to the Euclidean norm)
vanishing identically on `ℝ × {0}` such that for every standard radial cutoff
`η` and every sequence `ε_j → 0` with `ε_j > 0`, it is false that
`∂_x f_{ε_j}(x, 0) → ∂_x f(x, 0)` for Lebesgue-almost every `x ∈ ℝ`.
-/

open MeasureTheory

namespace OMA.S_mo_492309

/-- Euclidean norm on `ℝ × ℝ`. -/
noncomputable def eucNorm (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- A standard smooth radial cutoff function `η : ℝ → ℝ` as in MathOverflow 492309. -/
def IsStandardRadialCutoff (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ η ∧
  (∀ r : ℝ, 0 ≤ η r ∧ η r ≤ 1) ∧
  (∀ r : ℝ, |r| < 1 → η r = 1) ∧
  (∀ r : ℝ, 2 ≤ |r| → η r = 0) ∧
  (∀ r : ℝ, |deriv η r| ≤ 2)

/-- The `ε`-mollification `f_ε = f * η_ε` of `f : ℝ × ℝ → ℝ` by the normalized radial
kernel `η_ε(z) = η(‖z‖₂ / ε) / (C * ε^2)` where `C = ∫ z, η(‖z‖₂)`. -/
noncomputable def mollify (η : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  let C : ℝ := ∫ z : ℝ × ℝ, η (eucNorm z)
  ∫ z : ℝ × ℝ, f (p - z) * (η (eucNorm z / ε) / (C * ε ^ 2))

theorem main :
    ∃ f : ℝ × ℝ → ℝ,
      (∀ p q : ℝ × ℝ, |f p - f q| ≤ eucNorm (p - q)) ∧
      (∀ x : ℝ, f (x, 0) = 0) ∧
      ∀ η : ℝ → ℝ, IsStandardRadialCutoff η →
        ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Filter.Tendsto ε Filter.atTop (nhds 0) →
          ¬ (∀ᵐ x : ℝ,
              Filter.Tendsto (fun j => deriv (fun t => mollify η f (ε j) (t, 0)) x)
                Filter.atTop (nhds (deriv (fun t => f (t, 0)) x))) := by
  sorry

end OMA.S_mo_492309
