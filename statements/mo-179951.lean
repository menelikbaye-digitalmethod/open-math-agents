import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Arbitrarily slow pair decorrelation for a stationary point process

MathOverflow question https://mathoverflow.net/questions/179951/stationary-point-processes-with-arbitrarily-slow-decorrelation

For every function g(r) tending to zero as r tends to positive infinity, there
is a stationary simple Cox process of intensity one whose connected pair
correlation C(r) tends to zero and satisfies C(r) ≥ g(r) at all sufficiently large
lags. Use independent stationary signs X_n(t) which flip at the points of a
two-sided Poisson process with rate rate_n / 2. An independent fair sign at time
zero makes the process stationary, since the sign at the earliest of any finite
list of times is fair and independent of the Poisson increments between those
times. A sign product at two times is the parity of their intervening Poisson
count. Its expectation is exp(-rate_n * |s-t|), by the signed Poisson series.
For distinct n the products have expectation zero by independence.

With a_n = 2^(-n-2), take the directing intensity
Lambda(t) = 1 + sum_n a_n X_n(t). The sum converges uniformly and gives values
between 1/2 and 3/2 with expectation one. Its lagged product expectation is
1 + sum_n a_n^2 exp(-rate_n * |r|). Conditional Poisson factorial moments give
this as the pair correlation density of the Cox process, with a continuous
version in the lag. The bounded diffuse directing intensity ensures local
finiteness and simplicity, and its stationarity gives stationarity of the
point process. The independent telegraphs and independent Poisson marking
also give mixing under translations by approximation with finite-coordinate
cylinder observables. For the factorial moment identity see Last and Penrose,
chapter 13 (https://stoch.math.kit.edu/english/297.php).

To choose the rates, take R_n increasing with increments at least one, with
g(r) ≤ a_n^2 exp(-1) for every r ≥ R_n. Set rate_n = 1 / R_(n+1). On
[R_n,R_(n+1)] a single n-th summand dominates g(r). Each summand converges to
zero and is bounded by a_n^2, so summable domination gives the required limit.
This handles a prescribed vanishing envelope, including envelopes slower than
every inverse power or inverse logarithmic power. The code checks the envelope
construction, continuity and limit, signed Poisson series, and the first two
moments of the directing intensity given the independent-sign moments.

There is also a stationary unit-intensity example with a pair correlation
deficit of exact order r^(-2). Use the one-sided Fourier symbol
phi(u) = exp(-u) for u > 0 and zero elsewhere. It lies in [0,1] and integrates
to one. It defines a locally trace-class positive contraction kernel, so the
determinantal process exists by the usual existence theorem
(https://arxiv.org/abs/math/0002099). With Fourier phase exp(2 pi i r u), its
kernel is K(r) = 1/(1 - 2 pi i r) and its pair correlation deficit is
|K(r)|^2 = 1/(1 + 4 pi^2 r^2). The code checks the symbol bounds and mass,
its Fourier integral, and two-sided bounds for every r ≥ 1. The Cox and
determinantal process constructions are the standard probabilistic inputs.
-/

namespace OMA.S_mo_179951

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

def amplitude (n : ℕ) : ℝ := (1 / 4) * (1 / 2) ^ n

def correlation (rate : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, amplitude n ^ 2 * Real.exp (-rate n * |r|)

def threshold (cut : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 1 (cut 0)
  | n + 1 => max (threshold cut n + 1) (cut (n + 1))

def fluctuation {Ω : Type*} (X : ℕ → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' n : ℕ, amplitude n * X n t ω

def mixedIntensity {Ω : Type*} (X : ℕ → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  1 + fluctuation X t ω

def poissonWeight (m : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-m) * (m ^ n / (n.factorial : ℝ))

def oneSidedSymbol (x : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) x

def complexRate (r : ℝ) : ℂ := -1 + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I

def lagKernel (r : ℝ) : ℂ := -(complexRate r)⁻¹

def repulsion (r : ℝ) : ℝ := ‖lagKernel r‖ ^ 2

theorem main :
    (∀ (g : ℝ → ℝ), Tendsto g atTop (𝓝 0) →
      ∃ (rate : ℕ → ℝ) (r₀ : ℝ), (∀ n, 0 < rate n) ∧ 0 < r₀ ∧
        Continuous (correlation rate) ∧ Tendsto (correlation rate) atTop (𝓝 0) ∧
        ∀ r ≥ r₀, g r ≤ correlation rate r) ∧
    (∀ (rate : ℕ → ℝ), correlation rate 0 = 1 / 12 ∧ ∀ r, 0 ≤ correlation rate r) ∧
    (∀ (Ω : Type*) (X : ℕ → ℝ → Ω → ℝ), (∀ n t ω, |X n t ω| ≤ 1) →
      ∀ t ω, 1 / 2 ≤ mixedIntensity X t ω ∧ mixedIntensity X t ω ≤ 3 / 2) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → ℝ → Ω → ℝ) (rate : ℕ → ℝ), (∀ n t, Measurable (X n t)) →
      (∀ n t ω, |X n t ω| ≤ 1) → (∀ n t, (∫ ω, X n t ω ∂μ) = 0) →
      (∀ i j s t, (∫ ω, X i s ω * X j t ω ∂μ) =
        if j = i then Real.exp (-rate i * |s - t|) else 0) →
      ∀ s t : ℝ,
        (∫ ω, mixedIntensity X s ω ∂μ) = 1 ∧
        (∫ ω, mixedIntensity X s ω * mixedIntensity X t ω ∂μ) = 1 + correlation rate (s - t)) ∧
    (∀ m : ℝ, HasSum (fun n => (-1 : ℝ) ^ n * poissonWeight m n) (Real.exp (-2 * m))) ∧
    ((∀ u : ℝ, 0 ≤ oneSidedSymbol u ∧ oneSidedSymbol u ≤ 1) ∧ (∫ u, oneSidedSymbol u) = 1) ∧
    (∀ r : ℝ, (∫ u : ℝ, (oneSidedSymbol u : ℂ) *
      Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ))) = lagKernel r) ∧
    (∀ r : ℝ, repulsion r = 1 / (1 + (2 * Real.pi) ^ 2 * r ^ 2)) ∧
    (∀ r : ℝ, 1 ≤ r →
      (1 / (1 + (2 * Real.pi) ^ 2)) / r ^ 2 ≤ repulsion r ∧
        repulsion r ≤ (1 / (2 * Real.pi) ^ 2) / r ^ 2) := by
  sorry

end

end OMA.S_mo_179951
