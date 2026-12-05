import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Is Brascamp–Lieb inequality on the sphere applicable for these functions for some (1 ≤ p < 2)?

Source: https://mathoverflow.net/questions/442056

This states the revision of 29 October 2024 supplied in the question, with
distinct shifts off the unit sphere and sum of exponents strictly below
(N-1). The exponent and finite positive constant may depend on the given
data, as in the pointwise form of (*). The marginal integrals must be finite
for the right-hand side to give a finite bound.

The sphere carries normalized Euclidean surface measure, given by the
radial projection of normalized volume on the punctured Euclidean unit
ball. Nonnegative
integrals use extended nonnegative reals to retain the value infinity for
divergent integrals and at the poles of the negative powers.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

namespace OMA.S_mo_442056

/-- The unit sphere in (N)-dimensional real Euclidean space. -/
abbrev UnitSphere (N : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1

/-- Send Lebesgue measure on the punctured unit ball to the sphere by radial projection. -/
noncomputable def coneMeasure (N : ℕ) : Measure (UnitSphere N) :=
  let E := EuclideanSpace ℝ (Fin N)
  Measure.map (fun y : ({0}ᶜ : Set E) => (homeomorphUnitSphereProd E y).1)
    (((volume : Measure E).comap Subtype.val).restrict
      (Subtype.val ⁻¹' Metric.ball (0 : E) 1))

/-- Uniform Borel probability measure on the sphere, obtained by normalizing its cone measure. -/
noncomputable def sphereProbability (N : ℕ) : Measure (UnitSphere N) :=
  ((coneMeasure N) univ)⁻¹ • coneMeasure N

/-- The shifted negative power appearing in the proposed estimate. -/
noncomputable def factor {N : ℕ} (e : EuclideanSpace ℝ (Fin N))
    (x a : ℝ) (θ : UnitSphere N) : ℝ≥0∞ :=
  (ENNReal.ofReal |⟪(θ : EuclideanSpace ℝ (Fin N)), e⟫ - x|) ^ (-a)

theorem main :
    ∀ (N : ℕ), 3 ≤ N →
    ∀ (e : Fin N → EuclideanSpace ℝ (Fin N))
      (x : EuclideanSpace ℝ (Fin N)) (α : Fin N → ℝ),
    (∀ i j, i ≠ j → ⟪e i, e j⟫ = 0) →
    x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 →
    Function.Injective (WithLp.ofLp x) →
    (∀ j, 0 < α j ∧ α j < 1) →
    (∑ j, α j) < (N : ℝ) - 1 →
    ∃ p : ℝ, 1 ≤ p ∧ p < 2 ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ j, (∫⁻ θ, factor (e j) (x.ofLp j) (p * α j) θ
          ∂sphereProbability N) < ⊤) ∧
        (∫⁻ θ, ∏ j, factor (e j) (x.ofLp j) (α j) θ ∂sphereProbability N) ≤
          ENNReal.ofReal C * ∏ j,
            (∫⁻ θ, factor (e j) (x.ofLp j) (p * α j) θ
              ∂sphereProbability N) ^ (1 / p) := by sorry

end OMA.S_mo_442056
