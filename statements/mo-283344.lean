import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt

/-!
# Class separation and least-squares regression

Question by le4m, MathOverflow 283344, October 2017.
https://mathoverflow.net/questions/283344/

Part (a) asks whether the Euclidean norm of the training residual decreases
when within-class distances stay fixed and every between-class distance
increases. The full-rank normal equations specify least squares through
the origin in any finite dimension, as in the source.

For (b), the response is the same binary label for each feature vector. We
interpret vector variance as the covariance matrix. The training sample
is iid and the test observation is an independent draw from the same law.
Variance includes the randomness in both training and testing. For (c),
the comparison is between the limits of those variances when both limits
exist. The source leaves the train/test coupling and the meaning of its
large-sample comparison implicit.
-/
namespace OMA.S_mo_283344

namespace Finite
open scoped BigOperators

noncomputable def fit {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (i : Fin n) : ℝ := ∑ j, X i j * β j

def FullColumnRank {n d : ℕ} (X : Fin n → Fin d → ℝ) : Prop :=
  Function.Injective (fit X)

def NormalEquation {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (y : Fin n → ℝ) (β : Fin d → ℝ) : Prop :=
  ∀ j, ∑ i, X i j * (fit X β i - y i) = 0

noncomputable def pointDistance {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (i k : Fin n) : ℝ := Real.sqrt (∑ j, (X i j - X k j)^2)

noncomputable def residualNorm {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (y : Fin n → ℝ) (β : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, (fit X β i - y i)^2)

/-- The original universal finite comparison, including its strict conclusion.
The normal equations and full column rank determine the unique through-origin
least-squares estimator. No intercept coordinate is added. -/
def finiteConjecture : Prop :=
  ∀ (n d : ℕ) (a b : ℝ) (X X' : Fin n → Fin d → ℝ)
    (y : Fin n → ℝ) (β β' : Fin d → ℝ),
    (∀ i, y i = a ∨ y i = b) →
    FullColumnRank X → FullColumnRank X' →
    NormalEquation X y β → NormalEquation X' y β' →
    (∀ i j k, y i = y j → y j ≠ y k →
      pointDistance X i j = pointDistance X' i j ∧
      pointDistance X i k < pointDistance X' i k) →
    residualNorm X' y β' < residualNorm X y β

end Finite


namespace Statistical
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

abbrev Feature (d : ℕ) := Fin d → ℝ
abbrev Observation (d : ℕ) := (Feature d × Feature d) × ℝ

noncomputable def oldFeature {d : ℕ} (z : Observation d) : Feature d := z.1.1
noncomputable def newFeature {d : ℕ} (z : Observation d) : Feature d := z.1.2
noncomputable def response {d : ℕ} (z : Observation d) : ℝ := z.2

noncomputable def sampleLaw {d : ℕ} (μ : Measure (Observation d)) (N : ℕ) :
    Measure (Fin N → Observation d) := Measure.pi (fun _ => μ)

noncomputable def classProbability {d : ℕ} (μ : Measure (Observation d)) (c : ℝ) : ℝ :=
  μ.real {z | response z = c}

noncomputable def classMean {d : ℕ} (μ : Measure (Observation d))
    (X : Observation d → Feature d) (c : ℝ) : Feature d :=
  fun j => (classProbability μ c)⁻¹ * ∫ z in {z | response z = c}, X z j ∂μ

noncomputable def classCovariance {d : ℕ} (μ : Measure (Observation d))
    (X : Observation d → Feature d) (c : ℝ) : Fin d → Fin d → ℝ :=
  fun j k => (classProbability μ c)⁻¹ *
    ∫ z in {z | response z = c},
      (X z j - classMean μ X c j) * (X z k - classMean μ X c k) ∂μ

noncomputable def meanSeparation {d : ℕ} (μ : Measure (Observation d))
    (X : Observation d → Feature d) : ℝ :=
  Real.sqrt (∑ j, (classMean μ X 0 j - classMean μ X 1 j)^2)

/-- The response is a shared deterministic binary label of either feature.
Only its almost-everywhere values are relevant to the statistical law. -/
def SharedLabels {d : ℕ} (μ : Measure (Observation d)) : Prop :=
  ∃ label : Feature d → ℝ,
    ∀ᵐ z ∂μ, response z = label (oldFeature z) ∧ response z = label (newFeature z)

/-- Explicit finite-second-moment domain and nonempty binary classes. -/
def LawConditions {d : ℕ} (μ : Measure (Observation d)) : Prop :=
  (∀ᵐ z ∂μ, response z = 0 ∨ response z = 1) ∧
  SharedLabels μ ∧ 0 < classProbability μ 0 ∧ 0 < classProbability μ 1 ∧
  (∀ j, MemLp (fun z => oldFeature z j) 2 μ) ∧
  (∀ j, MemLp (fun z => newFeature z j) 2 μ)

def ClassComparison {d : ℕ} (μ : Measure (Observation d)) : Prop :=
  meanSeparation μ oldFeature < meanSeparation μ newFeature ∧
    ∀ c : Fin 2, classCovariance μ oldFeature (c : ℝ) =
      classCovariance μ newFeature (c : ℝ)

noncomputable def design {d N : ℕ} (X : Observation d → Feature d)
    (sample : Fin N → Observation d) : Fin N → Fin d → ℝ :=
  fun i j => X (sample i) j

noncomputable def responses {d N : ℕ} (sample : Fin N → Observation d) : Fin N → ℝ :=
  fun i => response (sample i)

noncomputable def trainingPart {d N : ℕ}
    (sample : Fin (N + 1) → Observation d) : Fin N → Observation d :=
  fun i => sample i.castSucc

/-- The last product coordinate is an independent test observation. The
coefficient function receives only the first N training observations. -/
noncomputable def testResidual {d N : ℕ} (X : Observation d → Feature d)
    (β : (Fin N → Observation d) → Feature d)
    (sample : Fin (N + 1) → Observation d) : ℝ :=
  (∑ j, X (sample (Fin.last N)) j * β (trainingPart sample) j) -
    response (sample (Fin.last N))

noncomputable def centralVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ z, (f z - ∫ w, f w ∂μ)^2 ∂μ

noncomputable def testVariance {d N : ℕ} (μ : Measure (Observation d))
    (X : Observation d → Feature d)
    (β : (Fin N → Observation d) → Feature d) : ℝ :=
  centralVariance (sampleLaw μ (N + 1)) (testResidual X β)

/-- On full-column-rank designs, the normal equations specify exactly the
source's unique through-origin OLS estimator. The L2 premise makes the
ordinary real variance meaningful, with no undefined-integral convention. -/
def AdmissibleEstimator {d N : ℕ} (μ : Measure (Observation d))
    (X : Observation d → Feature d)
    (β : (Fin N → Observation d) → Feature d) : Prop :=
  Measurable β ∧
    (∀ᵐ sample ∂sampleLaw μ N,
      Finite.FullColumnRank (design X sample) ∧
      Finite.NormalEquation (design X sample) (responses sample) (β sample)) ∧
    MemLp (testResidual X β) 2 (sampleLaw μ (N + 1))

/-- Part (b): arbitrary common joint law, feature dimension and positive
training size, with iid training and an independent same-law test point. -/
def statisticalConjecture : Prop :=
  ∀ (d N : ℕ) (μ : Measure (Observation d)) [IsProbabilityMeasure μ]
    (β β' : (Fin N → Observation d) → Feature d),
    0 < N → LawConditions μ → ClassComparison μ →
    AdmissibleEstimator μ oldFeature β → AdmissibleEstimator μ newFeature β' →
    testVariance μ newFeature β' < testVariance μ oldFeature β

/-- Part (c), literal finite-real risk-limit reading. Admissibility is only
required eventually: requiring it for N=1 would rule out general d>1.
The source does not state a limit mode, so this must receive human review. -/
def asymptoticConjecture : Prop :=
  ∀ (d : ℕ) (μ : Measure (Observation d)) [IsProbabilityMeasure μ]
    (β β' : (n : ℕ) → (Fin (n + 1) → Observation d) → Feature d),
    LawConditions μ → ClassComparison μ →
    (∀ᶠ n in atTop,
      AdmissibleEstimator μ oldFeature (β n) ∧
      AdmissibleEstimator μ newFeature (β' n)) →
    ∀ (v v' : ℝ),
      Tendsto (fun n => testVariance μ oldFeature (β n)) atTop (𝓝 v) →
      Tendsto (fun n => testVariance μ newFeature (β' n)) atTop (𝓝 v') → v' < v

end Statistical

theorem main : Finite.finiteConjecture ∧ Statistical.statisticalConjecture ∧
    Statistical.asymptoticConjecture := by
  sorry

end OMA.S_mo_283344
