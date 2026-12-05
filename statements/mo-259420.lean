import Mathlib

/-!
# Completeness of the Lᵖ Space of Tensors on a Riemannian Manifold

Source: https://mathoverflow.net/questions/259420 (Ryan Unger, 2017-01-12).

Question: On a Riemannian manifold `(M, g)` (not assumed compact), let `ℒ^p(M, k)` denote the space
of measurable `k`-tensors `T` (whose coordinate components in every chart are Lebesgue measurable)
for which the `L^p` seminorm `(∫_M |T|^p dμ_g)^{1/p}` is finite, where
`|T| = √(T_{i_1 ⋯ i_k} T^{i_1 ⋯ i_k})` is the pointwise Hilbert-Schmidt norm induced by `g`.
Is this space complete?

Conventions:
* `(M, g)` is a smooth `d`-dimensional second-countable Hausdorff manifold without boundary modeled
  on `EuclideanSpace ℝ (Fin d)`, equipped with a continuous Riemannian metric on its tangent bundle
  (`RiemannianBundle` and `IsContinuousRiemannianBundle`, satisfied in particular by every smooth
  Riemannian manifold via `IsContMDiffRiemannianBundle`). No compactness assumption is made on `M`.
* A covariant `k`-tensor field `T` assigns to each `x : M` a `k`-multilinear form on `T_x M`.
* In any chart `φ` of the atlas, the coordinate basis vector fields `∂_i` are given by the
  associated local trivialization of `tangentBundleCore`, the coordinate components of `T` are
  `T_{i_1 ⋯ i_k}(y) = T(φ⁻¹(y))(∂_{i_1}, ..., ∂_{i_k})`, and Lebesgue measurability in charts is
  expressed by `NullMeasurable` with respect to `volume.restrict φ.1.target`.
* The pointwise norm `|T(x)|` is defined using an orthonormal basis of `T_x M`, which agrees in
  every chart with `√(∑_{i, j} T_{i_1 ⋯ i_k} T_{j_1 ⋯ j_k} ∏_r g^{i_r j_r})`.
* `μ : Measure M` is the Riemannian volume measure `μ_g` on the Borel σ-algebra of `M`,
  characterized on every chart `φ` and Borel subset `A ⊆ φ.1.source` by
  `μ A = ∫⁻ y in φ.1 '' A, ENNReal.ofReal (√(det (g_{ij}(φ⁻¹(y))))) ∂volume`.
* `main` states the affirmative answer for all `1 ≤ p < ∞`: every Cauchy sequence in `ℒ^p(M, k)`
  converges in `L^p` seminorm to a measurable `k`-tensor field in `ℒ^p(M, k)`.
-/

namespace OMA.S_mo_259420

open MeasureTheory Filter Manifold Bundle
open scoped ENNReal ContDiff Topology Bundle

/-- A covariant `k`-tensor field on a `d`-dimensional manifold `M`. -/
abbrev TensorField (d k : ℕ) (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :=
  ∀ x : M, MultilinearMap ℝ
    (fun _ : Fin k => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x) ℝ

/-- The `i`-th coordinate basis vector field associated to a chart `φ`. -/
noncomputable def coordBasis {d : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M]
    (φ : atlas (EuclideanSpace ℝ (Fin d)) M) (x : M) (i : Fin d) :
    TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x :=
  ((tangentBundleCore (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) M).localTriv φ).symm x
    (EuclideanSpace.single i (1 : ℝ))

/-- The Riemannian metric matrix `g_{ij}(x) = ⟪∂_i, ∂_j⟫` in chart `φ`. -/
noncomputable def metricMatrix {d : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)]
    (φ : atlas (EuclideanSpace ℝ (Fin d)) M) (x : M) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => inner ℝ (coordBasis φ x i) (coordBasis φ x j)

/-- A Borel measure `μ` on `M` is the Riemannian volume measure `μ_g` if in every chart `φ` it has
density `√(det g_{ij})` with respect to Lebesgue measure. -/
def IsRiemannianVolumeMeasure (d : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M]
    [MeasurableSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)]
    (μ : Measure M) : Prop :=
  ∀ (φ : atlas (EuclideanSpace ℝ (Fin d)) M) (A : Set M),
    MeasurableSet A → A ⊆ φ.1.source →
      μ A = ∫⁻ y in φ.1 '' A,
        ENNReal.ofReal (Real.sqrt (metricMatrix φ (φ.1.symm y)).det) ∂volume

/-- The coordinate component `T_{i_1 ⋯ i_k}(y)` of a `k`-tensor field `T` in chart `φ`. -/
noncomputable def tensorCoordComponent {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M]
    (φ : atlas (EuclideanSpace ℝ (Fin d)) M) (T : TensorField d k M)
    (idx : Fin k → Fin d) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  T (φ.1.symm y) (fun r => coordBasis φ (φ.1.symm y) (idx r))

/-- A `k`-tensor field is measurable if all its coordinate components in every chart are Lebesgue
measurable. -/
def IsMeasurableTensor {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M]
    (T : TensorField d k M) : Prop :=
  ∀ (φ : atlas (EuclideanSpace ℝ (Fin d)) M) (idx : Fin k → Fin d),
    NullMeasurable (tensorCoordComponent φ T idx) (volume.restrict φ.1.target)

/-- The pointwise Riemannian Hilbert-Schmidt norm `|T(x)| = √(T_{i_1 ⋯ i_k} T^{i_1 ⋯ i_k})`
computed in an orthonormal basis of `T_x M`. -/
noncomputable def tensorNorm {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)]
    (T : TensorField d k M) (x : M) : ℝ :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)
  Real.sqrt (∑ idx : Fin k → Fin (Module.finrank ℝ
    (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)), (T x (fun r => e (idx r))) ^ 2)

/-- The extended `L^p` seminorm `(∫_M |T|^p dμ)^{1/p}` of a `k`-tensor field `T`. -/
noncomputable def tensorLpENorm {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [MeasurableSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)]
    (μ : Measure M) (p : ℝ) (T : TensorField d k M) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (tensorNorm T x) ^ p ∂μ) ^ (1 / p)

/-- Membership of a `k`-tensor field in `ℒ^p(M, k)`: measurable in every chart with finite `L^p`
seminorm. -/
def MemTensorLp {d k : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M]
    [MeasurableSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)]
    (μ : Measure M) (p : ℝ) (T : TensorField d k M) : Prop :=
  IsMeasurableTensor T ∧ tensorLpENorm μ p T ≠ (∞ : ℝ≥0∞)

/-- On any (not necessarily compact) Riemannian manifold `(M, g)` with Riemannian volume measure
`μ_g`, the space `ℒ^p(M, k)` of measurable `k`-tensor fields with finite `L^p` seminorm is complete
for every `1 ≤ p < ∞`. -/
theorem main :
    ∀ (d k : ℕ) (p : ℝ) (_hp : 1 ≤ p)
      (M : Type) [TopologicalSpace M] [SecondCountableTopology M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)]
      [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
        (fun x : M => TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) x)]
      (μ : Measure M) (_hμ : IsRiemannianVolumeMeasure d μ)
      (T : ℕ → TensorField d k M),
      (∀ n, MemTensorLp μ p (T n)) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
        tensorLpENorm μ p (T m - T n) < ε) →
      ∃ T_lim : TensorField d k M,
        MemTensorLp μ p T_lim ∧
        Tendsto (fun n => tensorLpENorm μ p (T n - T_lim)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_259420
