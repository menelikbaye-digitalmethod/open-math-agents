import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Bounded

/-!
Problem: mo-362972 — Sobolev extension from a discrete set of points
Source: https://mathoverflow.net/questions/362972
LeftToSolve: https://lefttosolve.com/p/mo-362972

Let `0 < α < 1`, `C > 0`, and `Ω ⊂ ℝⁿ` be a bounded domain. For a finite set `Y ⊂ Ω` and
`f : Y → ℝ`, define the discrete Hölder norm
  `‖f‖_{C^α(Y)} := sup_{y ∈ Y} |f(y)| + sup_{y ≠ z ∈ Y} |f(y) - f(z)| / ‖y - z‖^α`.
Is there a uniform constant `C₁ = C₁(C, Ω) > 0` (independent of `Y`) such that every `f` with
`‖f‖_{C^α(Y)} ≤ C` admits a continuous Sobolev extension `u ∈ H^{n/2 + α}(Ω)` (realized via
restriction from `H^{n/2 + α}(ℝⁿ)`) with `u|_Y = f` and `‖u‖_{H^{n/2 + α}} ≤ C₁`?
-/

namespace OMA.S_mo_362972

open MeasureTheory

/-- `HolderNormLe α Y f C` asserts that the discrete Hölder norm
`sup_{y ∈ Y} |f(y)| + sup_{y ≠ z ∈ Y} |f(y) - f(z)| / ‖y - z‖^α` is at most `C`. -/
def HolderNormLe {n : ℕ} (α : ℝ) (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) : Prop :=
  ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ M + H ≤ C ∧
    (∀ y ∈ Y, |f y| ≤ M) ∧
    (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → |f y - f z| / ‖y - z‖ ^ α ≤ H)

/-- `HasSobolevNormLe s C₁ u` asserts that `u : ℝⁿ → ℝ` belongs to the Sobolev space
`H^s(ℝⁿ)` (for `s > n/2`, where every `H^s` function has a continuous Fourier-inversion
representative) with `‖u‖_{H^s(ℝⁿ)} ≤ C₁`. -/
def HasSobolevNormLe {n : ℕ} (s C₁ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ uhat : EuclideanSpace ℝ (Fin n) → ℂ,
    AEStronglyMeasurable uhat volume ∧
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖uhat ξ‖ ^ 2) ∧
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖uhat ξ‖ ^ 2) ≤ C₁ ^ 2 ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      (u x : ℂ) = ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) * uhat ξ

/--
For every `n ≥ 1`, `0 < α < 1`, bounded domain `Ω ⊂ ℝⁿ`, and `C > 0`, does there exist a
constant `C₁ > 0` independent of the finite subset `Y ⊂ Ω` such that every `f` with
`‖f‖_{C^α(Y)} ≤ C` extends to a function `u ∈ H^{n/2 + α}(ℝⁿ)` with `u|_Y = f` and
`‖u‖_{H^{n/2 + α}(ℝⁿ)} ≤ C₁`?
-/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (α : ℝ), 0 < α → α < 1 →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (C : ℝ), 0 < C →
      ∃ (C₁ : ℝ), 0 < C₁ ∧
        ∀ (Y : Finset (EuclideanSpace ℝ (Fin n))), (↑Y : Set _) ⊆ Ω →
          ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
            HolderNormLe α Y f C →
            ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
              (∀ y ∈ Y, u y = f y) ∧
              HasSobolevNormLe ((n : ℝ) / 2 + α) C₁ u := by
  sorry

end OMA.S_mo_362972
