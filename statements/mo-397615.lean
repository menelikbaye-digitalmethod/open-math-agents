import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exact `Θ(1 / √n)` Rate of Convergence of Gaussian Empirical Measures in Wasserstein-1 Distance

Source: https://mathoverflow.net/questions/397615
Credit: Josh Ibrahim

Let `X₁, ..., X_n` be i.i.d. standard Gaussian random variables with common distribution
`γ = N(0, 1)` on `ℝ`, and let `μ_n = (1 / n) ∑_{i=1}^n δ_{X_i}` (`n ≥ 1`) be the empirical
measure. MathOverflow 397615 asks for the rate of convergence of `𝔼[W_p(μ_n, γ)]` as `n → ∞`,
and the same question for standard Gaussian samples in `ℝ^d`.

## What is stated

For `p = 1`, we formalize the complete sharp `Θ(n^(-1/2))` rate theorem in `ℝ`, together with
the Kantorovich–Rubinstein validation of the 1D `L¹`-CDF formula and the `ℝ^d` (`d ≥ 1`)
coordinate-projection lower bound:

1. **Kantorovich–Rubinstein Duality (1D)**: For every `n ≥ 1` and sample `x : Fin n → ℝ`,
   `t ↦ |empCDF x t - gaussCDF t|` is Lebesgue integrable, every `1`-Lipschitz `f : ℝ → ℝ`
   satisfies `|(1 / n) ∑ f(x_i) - ∫ f dγ| ≤ W1emp x`, and equality is attained by a `1`-Lipschitz
   function `f`.
2. **Bobkov–Ledoux `O(1 / √n)` Upper Bound**: The constant
   `C_γ = ∫ t, √(Φ(t)(1 - Φ(t))) dt` is finite, strictly positive, satisfies `C_γ ≤ 2 + 2 √π`,
   and for every `n ≥ 1`, `𝔼[W₁(μ_n, γ)] ≤ C_γ / √n`.
3. **Matching `Ω(1 / √n)` Lower Bound**: For every `n ≥ 1`, `(1 / 8) / √n ≤ 𝔼[W₁(μ_n, γ)]`.
4. **Higher-Dimensional `ℝ^d` (`d ≥ 1`) Lower Bound**: For `γ_d = N(0, I_d)` on
   `EuclideanSpace ℝ (Fin d)` and the Kantorovich–Rubinstein distance `W1empD`, projecting onto
   the first coordinate yields `W1emp (fun i => x (i, ⟨0, hd⟩)) ≤ W1empD x` pointwise and
   `(1 / 8) / √n ≤ 𝔼[W1emp (first coordinate)]` and `(1 / 8) / √n ≤ 𝔼[W1empD]` for all `n, d ≥ 1`.
-/

namespace OMA.S_mo_397615

open MeasureTheory ProbabilityTheory

/-- Standard Gaussian product probability measure for `n` i.i.d. samples in `ℝ`. -/
noncomputable def gaussPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- Standard Gaussian cumulative distribution function `Φ(t) = γ((-∞, t])`. -/
noncomputable def gaussCDF (t : ℝ) : ℝ :=
  (gaussianReal 0 1 (Set.Iic t)).toReal

/-- Empirical cumulative distribution function of a sample `x : Fin n → ℝ`. -/
noncomputable def empCDF {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0

/-- 1D Wasserstein-1 distance `∫ |F_n(t) - Φ(t)| dt` between the empirical measure `μ_n(x)`
and the standard Gaussian `γ = N(0, 1)`. -/
noncomputable def W1emp {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∫ t : ℝ, |empCDF x t - gaussCDF t|

/-- Standard Gaussian probability measure `γ_d = N(0, I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussD (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (WithLp.toLp 2)

/-- Product probability measure for `n` i.i.d. standard Gaussian samples in `ℝ^d`. -/
noncomputable def gaussPiD (n d : ℕ) : Measure (Fin n × Fin d → ℝ) :=
  Measure.pi (fun _ : Fin n × Fin d => gaussianReal 0 1)

/-- `d`-dimensional Kantorovich–Rubinstein Wasserstein-1 distance between the empirical measure
of `n` points in `ℝ^d` and the standard Gaussian `γ_d = N(0, I_d)`. -/
noncomputable def W1empD {n d : ℕ} (x : Fin n × Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith 1 f ∧
    r = |(1 / (n : ℝ)) * (∑ i : Fin n, f (WithLp.toLp 2 (fun j => x (i, j)))) -
          ∫ v, f v ∂gaussD d|}

/-- **MathOverflow #397615**: Sharp `Θ(1 / √n)` convergence rate of Gaussian empirical measures
in Wasserstein-1 distance, with 1D Kantorovich–Rubinstein duality, Bobkov–Ledoux upper bound,
matching lower bound, and `ℝ^d` (`d ≥ 1`) coordinate-projection lower bound. -/
theorem main :
    (∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin n → ℝ),
      Integrable (fun t => |empCDF x t - gaussCDF t|) volume ∧
      (∀ f : ℝ → ℝ, LipschitzWith 1 f →
        |(1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - ∫ y, f y ∂gaussianReal 0 1| ≤ W1emp x) ∧
      (∃ f : ℝ → ℝ, LipschitzWith 1 f ∧
        (1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - ∫ y, f y ∂gaussianReal 0 1 = W1emp x)) ∧
    Integrable (fun t => Real.sqrt (gaussCDF t * (1 - gaussCDF t))) volume ∧
    0 < ∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t)) ∧
    (∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))) ≤ 2 + 2 * Real.sqrt Real.pi ∧
    (∀ (n : ℕ) (_ : 1 ≤ n),
      ∫ x, W1emp x ∂gaussPi n ≤
        (∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))) / Real.sqrt (n : ℝ)) ∧
    (∀ (n : ℕ) (_ : 1 ≤ n),
      (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1emp x ∂gaussPi n) ∧
    (∀ (n d : ℕ) (_ : 1 ≤ n) (hd : 1 ≤ d),
      (∀ x : Fin n × Fin d → ℝ, W1emp (fun i => x (i, ⟨0, hd⟩)) ≤ W1empD x) ∧
      (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1emp (fun i => x (i, ⟨0, hd⟩)) ∂gaussPiD n d ∧
      (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1empD x ∂gaussPiD n d) := by
  sorry

end OMA.S_mo_397615
