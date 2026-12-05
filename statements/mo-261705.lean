import Mathlib

namespace OMA.S_mo_261705

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

abbrev L2 {X : Type} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

abbrev SemigroupFamily {X : Type} [MeasurableSpace X] (μ : Measure X) :=
  ℝ≥0 → L2 μ →L[ℝ] L2 μ

/-- The bilinear form associated with a symmetric contraction semigroup. -/
def HasEnergy {X : Type} [MeasurableSpace X] {μ : Measure X} (P : SemigroupFamily μ)
    (f g : L2 μ) (a : ℝ) : Prop :=
  Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * ⟪f - P t f, g⟫_ℝ) (𝓝[>] 0) (𝓝 a)

def InFormDomain {X : Type} [MeasurableSpace X] {μ : Measure X}
    (P : SemigroupFamily μ) (f : L2 μ) : Prop :=
  ∃ a, HasEnergy P f f a

/-- The associated closed Dirichlet form is regular and strongly local.
Compactness lets us use continuous functions in place of compactly supported ones. -/
structure IsRegularStronglyLocal {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (P : SemigroupFamily μ) : Prop where
  at_zero : P 0 = ContinuousLinearMap.id ℝ (L2 μ)
  at_add : ∀ s t, P (s + t) = (P s).comp (P t)
  continuous_orbit : ∀ f, Continuous (fun t => P t f)
  contraction : ∀ t f, ‖P t f‖ ≤ ‖f‖
  symmetric : ∀ t f g, ⟪P t f, g⟫_ℝ = ⟪f, P t g⟫_ℝ
  submarkov : ∀ t f, (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) →
    ∀ᵐ x ∂μ, 0 ≤ (P t f) x ∧ (P t f) x ≤ 1
  uniform_core : Dense {g : C(X, ℝ) | InFormDomain P (ContinuousMap.toLp 2 μ ℝ g)}
  energy_core : ∀ f, InFormDomain P f → ∀ ε : ℝ, 0 < ε →
    ∃ (g : C(X, ℝ)) (a : ℝ),
      InFormDomain P (ContinuousMap.toLp 2 μ ℝ g) ∧
      HasEnergy P (f - ContinuousMap.toLp 2 μ ℝ g) (f - ContinuousMap.toLp 2 μ ℝ g) a ∧
      ‖f - ContinuousMap.toLp 2 μ ℝ g‖ ^ 2 + a < ε
  strongly_local : ∀ f g, InFormDomain P f → InFormDomain P g →
    ∀ (K U : Set X) (c : ℝ), IsCompact K → IsOpen U → K ⊆ U →
    (∀ᵐ x ∂μ, x ∈ U → f x = c) →
    (∀ᵐ x ∂μ, x ∉ K → g x = 0) →
    HasEnergy P f g 0

/-- A finite nonnegative density for the transition measures, tested on Borel sets. -/
def IsHeatKernel {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (P : SemigroupFamily μ) (p : ℝ≥0 → X → X → ℝ) : Prop :=
  ∀ t, 0 < t →
    Measurable (Function.uncurry (p t)) ∧
    (∀ x y, 0 ≤ p t x y) ∧
    (∀ᵐ x ∂μ, Integrable (p t x) μ) ∧
    ∀ (s : Set X) (hs : MeasurableSet s), ∀ᵐ x ∂μ,
      (P t (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ))) x =
        ∫ y in s, p t x y ∂μ

/-- Does the existence of a heat kernel imply that there is a jointly continuous version? -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] [μ.InnerRegular]
      [μ.IsOpenPosMeasure] (P : SemigroupFamily μ),
      IsRegularStronglyLocal P →
      (∃ p, IsHeatKernel μ P p) →
      ∃ q, IsHeatKernel μ P q ∧ ∀ t, 0 < t → Continuous (Function.uncurry (q t)) := by sorry

end OMA.S_mo_261705
