import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.CDF

/-!
# Covariance plug-in inference for a maximum and a sum of squares

MathOverflow 501693, posted by Quertiopler, 2025-10-16.
https://mathoverflow.net/questions/501693/maximum-vs-sum-of-squares-role-of-covariance
https://lefttosolve.com/p/mo-501693

The source asks about necessity for the squared Euclidean norm, sufficiency
for the absolute maximum, and what can be guaranteed outside the Gaussian
model. The fixed-dimensional and growing-dimensional readings have different
answers. The counterexamples use deterministic covariance estimates, so their
entrywise bounds hold with probability one.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace OMA.S_mo_501693

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Cov (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def absoluteMaximum {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |x i|

noncomputable def maximumCDF {d : ℕ} [NeZero d] (S : Cov d) (t : ℝ) : ℝ :=
  cdf ((multivariateGaussian (0 : Vec d) S).map
    (fun x : Vec d => absoluteMaximum (fun i => x i))) t

/-- A fixed, nonvanishing spectral discrepancy coexists with identical laws of the sum of squares. -/
def SpectralCounterexample : Prop :=
  ∃ (μ : Measure (Vec 2)) (L : Vec 2 →L[ℝ] Vec 2),
    IsProbabilityMeasure μ ∧ IsGaussian μ ∧ IsGaussian (μ.map L) ∧
    (∫ x, x ∂μ) = 0 ∧ (∫ x, L x ∂μ) = 0 ∧
    ∃ A B : Cov 2, (∀ i, A i i = 1 ∧ B i i = 1) ∧
      (∀ i j, cov[fun x : Vec 2 => x i, fun x => x j; μ] = A i j ∧
        cov[fun x : Vec 2 => L x i, fun x => L x j; μ] = B i j) ∧
      ‖A - B‖ = 1 ∧
      μ.map (fun x => ∑ i, (L x i)^2) = μ.map (fun x => ∑ i, (x i)^2)

/-- Uniform convergence of the distribution functions is convergence in Kolmogorov distance. -/
def FixedDimension : Prop :=
  ∀ (d : ℕ) [NeZero d] (S : Cov d) (T : ℕ → Cov d), S.PosSemidef →
    (∀ i, S i i = 1) → (∀ n, (T n).PosSemidef) →
    (∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (S i j))) →
    ∀ e > 0, ∀ᶠ n in atTop, ∀ t, |maximumCDF (T n) t - maximumCDF S t| < e

/-- Two increasing-dimensional Gaussian models have unit variances and uniformly
vanishing entrywise covariance discrepancy. Their CDFs stay separated at one threshold. -/
def GrowingDimension : Prop :=
  ∃ (μ : Measure (ℕ → ℝ))
    (X Y : (m : ℕ) → (ℕ → ℝ) → ((Fin m → Bool) → ℝ))
    (δ : ℕ → ℝ) (t p : ℝ),
    IsProbabilityMeasure μ ∧ 0 < p ∧ Tendsto δ atTop (𝓝 0) ∧
    (∀ m, 0 < m → HasGaussianLaw (X m) μ ∧ HasGaussianLaw (Y m) μ ∧
      (∀ i, (∫ ω, X m ω i ∂μ) = 0 ∧ (∫ ω, Y m ω i ∂μ) = 0 ∧
        cov[fun ω => X m ω i, fun ω => X m ω i; μ] = 1 ∧
        cov[fun ω => Y m ω i, fun ω => Y m ω i; μ] = 1) ∧
      (∀ i j, |cov[fun ω => Y m ω i, fun ω => Y m ω j; μ] -
        cov[fun ω => X m ω i, fun ω => X m ω j; μ]| ≤ δ m)) ∧
    (∀ m, μ.real {ω | absoluteMaximum (X m ω) ≤ t} = p) ∧
    Tendsto (fun m => μ.real {ω | absoluteMaximum (Y m ω) ≤ t}) atTop (𝓝 0)

/-- Two centered unit-variance real laws on eight equiprobable atoms are distinguished
by both statistics at threshold zero. Second moments are written as unnormalized sums. -/
def WithoutGaussianAssumption : Prop :=
  ∃ U V : Fin 8 → ℤ, (∑ i, U i) = 0 ∧ (∑ i, V i) = 0 ∧
    (∑ i, U i ^ 2) = 8 ∧ (∑ i, V i ^ 2) = 8 ∧
    (Finset.univ.filter (fun i => |U i| = 0)).card ≠
      (Finset.univ.filter (fun i => |V i| = 0)).card ∧
    (Finset.univ.filter (fun i => U i ^ 2 = 0)).card ≠
      (Finset.univ.filter (fun i => V i ^ 2 = 0)).card

theorem main : SpectralCounterexample ∧ FixedDimension ∧ GrowingDimension ∧
    WithoutGaussianAssumption := by
  sorry

end OMA.S_mo_501693
