import Mathlib

/-!
# Convergence of AIG for a stochastic logistic model with affine observations

Messaoud Souilah and Imene Sabira Soualah, https://arxiv.org/abs/2410.04443,
equations (3)–(9) and §7. The convergence question concerns identification
from observations alone. Reference [13] explains the convergence target
for the global estimator as almost-sure convergence to the true parameter
vector, https://doi.org/10.1016/j.sigpro.2007.08.006.

The initial population is fixed and known. Each block consists of
observations at times 1 through N. The likelihood uses the Gaussian
densities (6) and (7), with σ and τ their standard deviations.
The reestimation objective integrates over the continuous latent states.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace OMA.S_arxiv_2410_04443

structure Parameters where
  growth : ℝ
  capacity : ℝ
  slope : ℝ
  intercept : ℝ
  stateSD : ℝ≥0
  observationSD : ℝ≥0

def Parameters.Admissible (p : Parameters) : Prop :=
  0 < p.capacity ∧ 0 < p.stateSD ∧ 0 < p.observationSD

abbrev ParameterCoordinates := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def Parameters.coordinates (p : Parameters) : ParameterCoordinates :=
  (p.growth, p.capacity, p.slope, p.intercept, p.stateSD, p.observationSD)

noncomputable def drift (h : ℝ) (p : Parameters) (x : ℝ) : ℝ :=
  x + h * p.growth * x * (1 - x / p.capacity)

abbrev Paths := ℝ × (ℕ → ℝ) × (ℕ → ℝ)

noncomputable def pathMeasure (h u₀ : ℝ) (p : Parameters) : Measure Paths :=
  (gaussianReal (drift h p u₀) (p.stateSD ^ 2)).prod
    ((Measure.infinitePi (fun _ : ℕ => gaussianReal 0 (p.stateSD ^ 2))).prod
      (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 (p.observationSD ^ 2))))

noncomputable def state (h : ℝ) (p : Parameters) (x : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => drift h p (state h p x v n) + v n

noncomputable def observations (h : ℝ) (p : Parameters) (z : Paths) (n : ℕ) : ℝ :=
  p.slope * state h p z.1 z.2.1 n + p.intercept + z.2.2 n

noncomputable def observationLaw (h u₀ : ℝ) (p : Parameters) : Measure (ℕ → ℝ) :=
  (pathMeasure h u₀ p).map (observations h p)


/-- The complete-data likelihood in equations (5)–(8), conditional on the initial state.
The index (i) denotes time (i+1). -/
noncomputable def likelihood {N : ℕ} (h u₀ : ℝ) (p : Parameters)
    (y x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N,
    let prev := if hi : 0 < i.val then x ⟨i.val - 1, by omega⟩ else u₀
    gaussianPDFReal (drift h p prev) (p.stateSD ^ 2) (x i) *
      gaussianPDFReal (p.slope * x i + p.intercept) (p.observationSD ^ 2) (y i)

noncomputable def reestimationObjective {N : ℕ} (h u₀ : ℝ) (y : Fin N → ℝ)
    (p q : Parameters) : ℝ :=
  ∫ x : Fin N → ℝ, likelihood h u₀ p y x * Real.log (likelihood h u₀ q y x)

/-- Convert the six real variables of the reestimation objective to parameters.
The standard deviations are positive at each admissible evaluation point. -/
noncomputable def parametersOf (q : ParameterCoordinates) : Parameters :=
  ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1.toNNReal, q.2.2.2.2.2.toNNReal⟩

/-- One AIG reestimation step is a critical point in the new parameter of
the objective in equation (4), as used to derive equation (9). -/
def AIGStep {N : ℕ} (h u₀ : ℝ) (y : Fin N → ℝ) (p q : Parameters) : Prop :=
  p.Admissible ∧ q.Admissible ∧
    HasFDerivAt (fun x => reestimationObjective h u₀ y p (parametersOf x))
      (0 : ParameterCoordinates →L[ℝ] ℝ) q.coordinates

def AIGRuns {N : ℕ} (h u₀ : ℝ) (y : Fin N → ℝ) (initial : Parameters)
    (iterates : ℕ → Parameters) : Prop :=
  iterates 0 = initial ∧ ∀ k, AIGStep h u₀ y (iterates k) (iterates (k + 1))

/-- Almost-sure identification by the offline AIG algorithm of Souilah
and Soualah, §7. Each run takes a block of data, with a fixed initialization
and choices of reestimates determined by the observed data. The outputs
are required to tend to the true parameter as the block length tends to infinity. -/
def AIGConsistent (h u₀ : ℝ) (initial : Parameters)
    (estimate : (N : ℕ) → (Fin N → ℝ) → Parameters) : Prop :=
  ∀ p, p.Admissible → ∀ᵐ y ∂observationLaw h u₀ p,
    (∀ N, 0 < N → ∃ iterates, AIGRuns h u₀ (fun i : Fin N => y i) initial iterates ∧
      Tendsto (fun k => (iterates k).coordinates) atTop (𝓝 (estimate N (fun i => y i)).coordinates)) ∧
    Tendsto (fun N => (estimate N (fun i => y i)).coordinates) atTop (𝓝 p.coordinates)

/-- The offline AIG estimates converge almost surely to the true parameters. -/
theorem main :
    ∀ (h u₀ : ℝ), 0 < h → 0 < u₀ →
      ∀ (initial : Parameters), initial.Admissible →
        ∃ estimate, AIGConsistent h u₀ initial estimate := by sorry

end OMA.S_arxiv_2410_04443
