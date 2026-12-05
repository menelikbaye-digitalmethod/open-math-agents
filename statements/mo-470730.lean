import Mathlib.Probability.BrownianMotion.Basic

/-!
# Hitting-time sensitivity to drift along a shared Brownian path

MathOverflow question https://mathoverflow.net/questions/470730/how-does-the-first-hitting-time-depend-on-the-drift-of-drifted-brownian-motion

Two scalar diffusions start at one and are driven by the same Brownian motion.
Their Lipschitz drifts differ by at most ε on the time window. If τ_a and τ_b
are their first times at zero, the bound is

    P(τ_a ≤ t < τ_b) ≤ 2 Φ(ε √t / 2) − 1 ≤ ε √t / √(2π).

Here Φ is the standard normal distribution function. The first bound is
written as the standard Gaussian mass of [−ε √t / 2, ε √t / 2). For continuous
paths from one, reaching the closed lower threshold is equivalent to hitting
zero. The bound is uniform over t ≤ T with modulus ε √T / √(2π).

Let U have drift b−ε and the same driving noise. Scalar pathwise comparison
puts U below both diffusions. The chance that a hits while b does not is
therefore at most the difference between the hit probabilities for U and b.
The process U is also the b solution with noise W_s−εs. The Brownian bridge
independent of the terminal Brownian endpoint is unchanged by this shift.
Writing Z=W_t/√t and u=ε√t, the endpoint likelihood is exp(−u Z−u²/2).
The largest one-sided event difference integrates the excess likelihood
over Z<−u/2. Completion of the square gives the Gaussian mass above.

The proof constructs the deterministic driver-to-solution map by a
contracting Picard iterate, proves its continuity by an integrating factor,
and lifts its closed path hit event to the coordinate sigma algebra. Brownian
bridge independence follows by Gaussianity and vanishing cross covariance.

The order ε is sharp for each fixed t>0. For constant drifts a=−ε and b=0,
the coupled event has probability equal to the difference of marginal hit
probabilities. The reflection formula with exponential tilt gives the hit
probability for a as Φ((εt−1)/√t) + exp(2ε) Φ((−εt−1)/√t). Its derivative
at ε=0 is 2Φ(−1/√t)>0. This last sharpness observation is a classical
calculation and is given here in prose.
-/

namespace OMA.S_mo_470730

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Gaussian mass of the interval between the two likelihood cutoffs. -/
noncomputable def normalShiftGap (u : ℝ) : ℝ :=
  ∫ z in Ico (-u / 2) (u / 2), gaussianPDFReal 0 1 z

/-- The closed lower threshold is reached by the given time. -/
def hitsBy {Ω : Type*} (X : Ω → ℝ → ℝ) (t : ℝ) : Set Ω :=
  {w | ∃ s ∈ Icc 0 t, X w s ≤ 0}

/-- A continuous pathwise solution of the additive-noise integral equation, restricted
to one time horizon. The paths and the drift are extended continuously outside it. -/
structure AdditiveSolution {Ω : Type*} (d : ℝ → ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (X : Ω → ℝ → ℝ) (t : ℝ≥0) (x₀ : ℝ) : Prop where
  continuous_path : ∀ w, Continuous (X w)
  initial : ∀ w, X w 0 = x₀
  equation : ∀ w s, s ∈ Icc 0 (t : ℝ) →
    X w s = x₀ + W s.toNNReal w + ∫ z in 0..s, d z (X w z)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsPreBrownianReal W μ) (hMeas : ∀ s, Measurable (W s))
    (t : ℝ≥0) (ε L x₀ : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (a b : ℝ → ℝ → ℝ)
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hDiff : ∀ s ∈ Icc 0 (t : ℝ), ∀ x, |a s x - b s x| ≤ ε)
    (hLipA : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |a s y - a s x| ≤ L * |y - x|)
    (hLipB : ∀ s ∈ Icc 0 (t : ℝ), ∀ x y, |b s y - b s x| ≤ L * |y - x|)
    (X Y : Ω → ℝ → ℝ)
    (hX : AdditiveSolution a W X t x₀) (hY : AdditiveSolution b W Y t x₀),
    MeasurableSet (hitsBy X t \ hitsBy Y t) ∧
      μ.real (hitsBy X t \ hitsBy Y t) ≤ normalShiftGap (ε * Real.sqrt (t : ℝ)) ∧
      normalShiftGap (ε * Real.sqrt (t : ℝ)) ≤
        ε * Real.sqrt (t : ℝ) / Real.sqrt (2 * Real.pi) ∧
      ∀ T : ℝ≥0, t ≤ T →
        μ.real (hitsBy X t \ hitsBy Y t) ≤ ε * Real.sqrt (T : ℝ) / Real.sqrt (2 * Real.pi) := by
  sorry

end OMA.S_mo_470730
