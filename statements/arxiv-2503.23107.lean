import Mathlib

/-!
# Gromov-Hausdorff Limits of Aspherical Manifolds

Source: https://arxiv.org/abs/2503.23107
Credit: @myonlinecode1988

Conjecture 0.7 of X. Rong, GH-limit of aspherical manifolds (the abstract's
we conjecture that if `M_i` is an aspherical manifold of fundamental group satisfying a certain
condition (e.g., a nilpotent group), then `X` is a differentiable, or topological aspherical
manifold, respectively; the certain condition is type `A_s` of Definition 0.4). Verbatim:

  Let a sequence of compact `n`-manifolds, `M_i → X` (GH), `0 < diam(X) = d < ∞`,
  `vol(M_i) → 0`, and [`Ric_{M_i} ≥ -(n-1)` and every `x_i ∈ M_i` is a `(δ,ρ)`-LRRP]
  or `sec_{M_i} ≥ -1`, respectively. If `M_i` is an aspherical manifold and `π_1(M_i)` is
  type `A_s`, then `X` is an aspherical manifold, differentiable and whose points are
  `(δ,ρ')`-RP, `0 < ρ' ≤ ρ`, or topological, respectively.

The conjecture consists of two separate claims (respectively). This file states exactly one of
them, the second: the case `sec_{M_i} ≥ -1`, whose conclusion is that `X` is a topological
aspherical manifold. (The first claim, under `Ric ≥ -(n-1)` and local rewinding Reifenberg
points, needs the Riemannian universal covering of metric balls, which Mathlib lacks.)

Definition 0.4: a finitely generated group `Γ` is of type `A_s` if, whenever `Λ < Γ` is a normal
virtually nilpotent subgroup, every finite subgroup of `Γ/Λ` is virtually normal, i.e. its
normalizer has finite index in `Γ/Λ`.

Conventions.
* A compact `n`-manifold `M_i` is a compact smooth (`C^∞`) manifold without boundary modelled on
  `ℝⁿ = EuclideanSpace ℝ (Fin n)`, with a smooth Riemannian metric whose Riemannian distance is
  the metric of `M_i` (`IsRiemannianManifold`); GH convergence is for these distances, so the
  `M_i` are nonempty compact metric spaces and `X` is a nonempty compact metric space with
  `Metric.diam X > 0` (`diam X < ∞` is automatic for compact `X`).
* Curvatures are those of the Levi-Civita connection, the torsion-free metric-compatible
  covariant derivative on `TM`. With `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, the sectional
  curvature of the plane spanned by `u, v` is `⟨R(u,v)v, u⟩ / (|u|²|v|² - ⟨u,v⟩²)`, so
  `sec ≥ -1` means `⟨R(u,v)v, u⟩ ≥ -(|u|²|v|² - ⟨u,v⟩²)` for all tangent vectors `u, v`
  (both sides vanish when `u, v` are dependent). It is evaluated through smooth vector fields
  extending `u, v`; the value does not depend on the extensions.
* `vol(M_i)` is the total mass of the Riemannian volume measure: in a chart `φ` with coordinate
  vectors `∂ⱼ` and `gⱼₖ = ⟨∂ⱼ, ∂ₖ⟩`, `vol(A) = ∫_{φ(A)} √det(gⱼₖ) dy` for every measurable `A` in
  the chart domain. Finitely many chart domains cover `M_i`, so this determines `vol` on Borel
  sets.
* As in the paper (Theorem 0.3), a space is aspherical if its universal covering space is
  contractible. We say: the space is connected and has a contractible covering space (a
  contractible covering space of a connected manifold is its universal covering).
* A topological manifold (without boundary, as the paper's example `K² → [0,1]` shows) is a
  space locally homeomorphic to some `ℝᵐ`: a `ChartedSpace` structure modelled on
  `EuclideanSpace ℝ (Fin m)` for the given topology of `X`. The dimension `m` is not specified
  in the paper. `X` is Hausdorff and second countable, being a compact metric space.
* `π_1(M_i)` is the fundamental group at any base point (all are isomorphic, `M_i` connected).
-/

namespace OMA.S_arxiv_2503_23107

open Bundle Set VectorField MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

universe u

/-- The model space `ℝⁿ`. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Curvature

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M]

/-- Vector fields on `M`. -/
abbrev VField (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  (x : M) → TangentSpace 𝓘(ℝ, Model n) x

/-- Covariant derivatives on the tangent bundle (affine connections). -/
abbrev Connection (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] :=
  CovariantDerivative 𝓘(ℝ, Model n) (Model n) (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)

/-- A vector field is smooth as a section of the tangent bundle. -/
def IsSmoothField (X : VField n M) : Prop :=
  ContMDiff 𝓘(ℝ, Model n) (𝓘(ℝ, Model n)).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Model n) M))

/-- The curvature `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z` at `x`.
Recall that `cov Z y (Y y)` is `(∇_Y Z)(y)`. -/
noncomputable def curvature (cov : Connection n M) (X Y Z : VField n M) (x : M) :
    TangentSpace 𝓘(ℝ, Model n) x :=
  cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x)
    - cov Z x (mlieBracket 𝓘(ℝ, Model n) X Y x)

/-- `cov` is the Levi-Civita connection: it is compatible with the metric and torsion-free. -/
def IsLeviCivita [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
      (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    (cov : Connection n M) : Prop :=
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) 1 (Model n)
      (fun x : M => TangentSpace 𝓘(ℝ, Model n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_cast)
  cov.IsMetricCompatible ∧ cov.torsion = 0

/-- `sec ≥ K`: for every point `x` and all smooth vector fields `U`, `V`,
`⟨R(U,V)V, U⟩(x) ≥ K (|U(x)|²|V(x)|² - ⟨U(x), V(x)⟩²)`. When `U(x)` and `V(x)` span a plane `σ`
this says `sec(σ) ≥ K`; otherwise both sides vanish. -/
def SecGE [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    (cov : Connection n M) (K : ℝ) : Prop :=
  ∀ (x : M) (U V : VField n M), IsSmoothField U → IsSmoothField V →
    K * (inner ℝ (U x) (U x) * inner ℝ (V x) (V x) - inner ℝ (U x) (V x) ^ 2) ≤
      inner ℝ (curvature cov U V V x) (U x)

end Curvature

section Volume

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]

/-- The coordinate vector `∂ⱼ` of the chart at `x₀`, at the point of `M` with coordinates `y`:
the image of the `j`-th standard basis vector of `ℝⁿ` under the derivative of the inverse chart. -/
noncomputable def coordVec (x₀ : M) (y : Model n) (j : Fin n) :
    TangentSpace 𝓘(ℝ, Model n) ((extChartAt 𝓘(ℝ, Model n) x₀).symm y) :=
  mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) x₀).symm y
    (EuclideanSpace.single j 1)

/-- `det(gⱼₖ)` at the point with coordinates `y` in the chart at `x₀`, where
`gⱼₖ = ⟨∂ⱼ, ∂ₖ⟩` are the coefficients of the Riemannian metric in this chart. -/
noncomputable def metricDet (x₀ : M) (y : Model n) : ℝ :=
  (Matrix.of fun j k : Fin n => inner ℝ (coordVec x₀ y j) (coordVec x₀ y k)).det

/-- `μ` is the Riemannian volume measure: for every chart `φ` and every measurable `A` in its
domain, `μ(A) = ∫_{φ(A)} √det(gⱼₖ) dy`. -/
def IsRiemannianVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ (x₀ : M) (A : Set M), MeasurableSet A → A ⊆ (extChartAt 𝓘(ℝ, Model n) x₀).source →
    μ A = ∫⁻ y in extChartAt 𝓘(ℝ, Model n) x₀ '' A, ENNReal.ofReal √(metricDet x₀ y)

end Volume

/-- A space is aspherical: it is connected and its universal covering space is contractible,
i.e. it is connected and has a contractible covering space. -/
def IsAspherical (Y : Type u) [TopologicalSpace Y] : Prop :=
  ConnectedSpace Y ∧
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (p : Z → Y), IsCoveringMap p ∧ ContractibleSpace Z

/-- Definition 0.4: a finitely generated group `Γ` is of type `A_s` if, for every normal
virtually nilpotent subgroup `Λ < Γ`, every finite subgroup of `Γ/Λ` is virtually normal, i.e.
its normalizer has finite index in `Γ/Λ`. -/
def IsTypeAs (Γ : Type*) [Group Γ] : Prop :=
  Group.FG Γ ∧
    ∀ (Λ : Subgroup Γ) [Λ.Normal], Group.IsVirtuallyNilpotent Λ →
      ∀ F : Subgroup (Γ ⧸ Λ), Finite F →
        (Subgroup.normalizer (F : Set (Γ ⧸ Λ))).FiniteIndex

/-- `X` is a topological manifold (without boundary): it is locally homeomorphic to `ℝᵐ` for
some `m`, i.e. it carries a `ChartedSpace` structure modelled on `EuclideanSpace ℝ (Fin m)`
for its given topology. -/
def IsTopologicalManifold (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ m : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin m)) X)

/-- Conjecture 0.7 of Rong, the case `sec_{M_i} ≥ -1`: let `M_i` be compact Riemannian
`n`-manifolds with `sec ≥ -1` converging in the Gromov-Hausdorff sense to a compact metric space
`X` with `diam X > 0`, with `vol(M_i) → 0`. If every `M_i` is aspherical with fundamental group of
type `A_s`, then `X` is a topological aspherical manifold. -/
theorem main : ∀ (n : ℕ) (M : ℕ → Type u) [∀ i, MetricSpace (M i)] [∀ i, CompactSpace (M i)]
    [∀ i, Nonempty (M i)] [∀ i, ChartedSpace (Model n) (M i)]
    [∀ i, IsManifold 𝓘(ℝ, Model n) ∞ (M i)]
    [∀ i, RiemannianBundle (fun x : M i => TangentSpace 𝓘(ℝ, Model n) x)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
      (fun x : M i => TangentSpace 𝓘(ℝ, Model n) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, Model n) (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
    -- `sec_{M_i} ≥ -1`
    (∀ i, ∃ cov : Connection n (M i), IsLeviCivita cov ∧ SecGE cov (-1)) →
    -- `M_i → X` in the Gromov-Hausdorff distance
    Tendsto (fun i => GromovHausdorff.ghDist (M i) X) atTop (𝓝 0) →
    -- `0 < diam(X) < ∞`
    0 < Metric.diam (univ : Set X) →
    -- `vol(M_i) → 0`
    (∃ μ : (i : ℕ) → Measure (M i), (∀ i, IsRiemannianVolume (n := n) (μ i)) ∧
      Tendsto (fun i => μ i univ) atTop (𝓝 0)) →
    -- `M_i` is aspherical and `π_1(M_i)` is of type `A_s`
    (∀ i, IsAspherical (M i)) →
    (∀ i (x : M i), IsTypeAs (FundamentalGroup (M i) x)) →
    IsTopologicalManifold X ∧ IsAspherical X := by
  sorry

end OMA.S_arxiv_2503_23107
