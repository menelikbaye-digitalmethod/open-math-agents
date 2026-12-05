import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_43652

/-!
MathOverflow 43652: in a random point cloud in `ℝⁿ` we only observe the distances
`d₁ ≤ d₂ ≤ ⋯ ≤ d_k` of the `k` points nearest to the origin. What is a good estimate of the
point density near `0`? Is it worth using `d₁, …, d_{k-1}` (e.g. a weighted average of the
naive estimates `i / vol(B(0, dᵢ))`) instead of only `k / vol(B(0, d_k))`?

Model: a homogeneous Poisson point cloud of (unknown) intensity `lam` in `ℝⁿ`. By the mapping
theorem the ball volumes `ω_n dᵢⁿ` (with `ω_n` the volume of the unit ball) are the arrival
times of a rate-`lam` Poisson process on `[0, ∞)`, i.e. partial sums of independent
exponential gaps of rate `lam`; `distLaw n k lam` is the resulting joint law of `(d₁, …, d_k)`.

Answer: the intermediate distances carry no information about the density. The joint law of
`(d₁, …, d_k)` factorizes as a fixed base measure `ν` (independent of `lam`) times
`lam ^ k * exp (-lam * vol(B(0, d_k)))`, so `d_k` alone is a sufficient statistic
(Fisher-Neyman); by Rao-Blackwell no weighting of `d₁, …, d_{k-1}` can improve an estimator
built from `d_k`. The maximum likelihood estimate is exactly `k / vol(B(0, d_k))`.
-/

/-- `ω_n`, the volume of the unit ball of Euclidean `ℝⁿ`. -/
noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The volume `ω_n rⁿ` of a ball of radius `r` in `ℝⁿ`. -/
noncomputable def ballVol (n : ℕ) (r : ℝ) : ℝ :=
  unitBallVol n * r ^ n

/-- The radius `(v / ω_n)^(1/n)` of a ball of volume `v` in `ℝⁿ`. -/
noncomputable def radiusOfVolume (n : ℕ) (v : ℝ) : ℝ :=
  (v / unitBallVol n) ^ ((n : ℝ)⁻¹)

/-- Partial sums `(e₀, e₀ + e₁, …, e₀ + ⋯ + e_{k-1})`. -/
def partialSums {k : ℕ} (e : Fin k → ℝ) : Fin k → ℝ :=
  fun i => ∑ j ∈ Finset.Iic i, e j

/-- Joint law of the distances `(d₁, …, d_k)` from the origin to its `k` nearest points of a
homogeneous Poisson point cloud of intensity `lam` in `ℝⁿ`: the ball volumes `ω_n dᵢⁿ` are the
partial sums of `k` independent rate-`lam` exponential gaps. -/
noncomputable def distLaw (n k : ℕ) (lam : ℝ) : Measure (Fin k → ℝ) :=
  (Measure.pi fun _ : Fin k => expMeasure lam).map
    fun e i => radiusOfVolume n (partialSums e i)

/-- (1) Factorization: for every intensity `lam > 0` the law of `(d₁, …, d_k)` has density
`lam ^ k * exp (-lam * vol(B(0, d_k)))` with respect to one base measure `ν` not depending on
`lam`; hence the largest distance `d_k` is sufficient and `d₁, …, d_{k-1}` are useless.
(2) For every observation with `d_k > 0` this likelihood is uniquely maximized at
`lam = k / vol(B(0, d_k))`, the classical estimate. -/
theorem main :
    ∀ (n k : ℕ) (hn : 0 < n) (hk : 0 < k),
     
    (∃ ν : Measure (Fin k → ℝ), ∀ lam : ℝ, 0 < lam →
      distLaw n k lam = ν.withDensity fun d =>
        ENNReal.ofReal (lam ^ k * Real.exp (-(lam * ballVol n (d ⟨k - 1, by omega⟩))))) ∧
    (∀ d : Fin k → ℝ, 0 < d ⟨k - 1, by omega⟩ → ∀ lam : ℝ, 0 < lam →
      lam ≠ k / ballVol n (d ⟨k - 1, by omega⟩) →
      lam ^ k * Real.exp (-(lam * ballVol n (d ⟨k - 1, by omega⟩))) <
        (k / ballVol n (d ⟨k - 1, by omega⟩)) ^ k *
          Real.exp (-(k / ballVol n (d ⟨k - 1, by omega⟩) * ballVol n (d ⟨k - 1, by omega⟩)))) := by
  sorry

end OMA.S_mo_43652
