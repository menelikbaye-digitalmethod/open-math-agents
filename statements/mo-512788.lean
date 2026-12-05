import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Taylor expansion for bounded solutions of a fractional Laplace equation

Source: https://mathoverflow.net/questions/512788

The author's clarification specifies a polynomial of degree at most the floor
of γ + 2s and a remainder bounded by a constant times |x|^(γ + 2s).
The equation is interpreted in distributions on the unit ball, as is customary
for a bounded solution. The remainder inequality is imposed almost everywhere
on a ball, so it describes a pointwise estimate for a representative of the
essentially bounded function.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_512788

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The symmetric singular integral on a smooth compactly supported test function.
The usual positive scalar normalization can be absorbed in the source term and its
arbitrary growth constant. -/
noncomputable def fractionalLaplacianTest {n : ℕ} (s : ℝ)
    (φ : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ z : Space n, (2 * φ x - φ (x + z) - φ (x - z)) / ‖z‖ ^ ((n : ℝ) + 2 * s)

/-- The distributional equation on the unit ball. -/
def Solves {n : ℕ} (s : ℝ) (u f : Space n → ℝ) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : Space n) 1 →
    (∫ x, u x * fractionalLaplacianTest s φ x) = ∫ x, f x * φ x

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ s γ : ℝ,
      0 < s → s < 1 → 0 < γ → (∀ k : ℤ, γ ≠ (k : ℝ)) →
      ∀ u f : Space n → ℝ, Measurable u → Measurable f →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : Space n ∂volume, |u x| ≤ M) →
        (∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.ball (0 : Space n) 1, |f x| ≤ C * ‖x‖ ^ γ) →
        Solves s u f →
        ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ ⌊γ + 2 * s⌋₊ ∧
          ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ρ ≤ 1 ∧
            ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Space n) ρ),
              |u x - MvPolynomial.eval (fun i => x i) P| ≤ A * ‖x‖ ^ (γ + 2 * s) := by
  sorry

end OMA.S_mo_512788
