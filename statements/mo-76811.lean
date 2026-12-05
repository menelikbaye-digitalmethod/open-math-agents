import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Int

/-!
# Group Theory, Game Theory, a bit of Philosophy and a post in Tao's blog

Source: https://mathoverflow.net/questions/76811

On discrete `ℤ`, bounded continuous real functions are all bounded real functions.
We represent a finitely additive probability measure on all subsets of `ℤ` by its
monotone linear integral on these functions, normalized by the constant one.
Its value on a set is the integral of the indicator. Conversely, a finitely
additive probability determines this integral by uniform approximation by
finite-valued functions.

For an arbitrary winning set `W`, `InvariantOn W μ` asks that the measure of
each translate of `W` equal the measure of `W`. The payoff uses the stated
order of integration, first against `μ` in `x` and then against `λ` in `y`.
The conjecture asks whether each fixed `λ` in `I_W` admits a maximizer in
`I_W` among all finitely additive probability measures.
-/

namespace OMA.S_mo_76811

open scoped BoundedContinuousFunction

/-- A finitely additive probability measure, represented by its bounded-function integral. -/
structure FinAddProbability where
  integral : (ℤ →ᵇ ℝ) →ₗ[ℝ] ℝ
  monotone_integral : Monotone integral
  integral_one : integral 1 = 1

/-- The function of `x` given by the indicator of membership of `x + y` in `W`. -/
noncomputable def shiftedIndicator (W : Set ℤ) (y : ℤ) : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.indicator {x | x + y ∈ W} (isClopen_discrete _)

/-- Membership in the set `I_W` of measures that give every translate of `W` the same mass. -/
def InvariantOn (W : Set ℤ) (μ : FinAddProbability) : Prop :=
  ∀ y : ℤ, μ.integral (shiftedIndicator W y) = μ.integral (shiftedIndicator W 0)

/-- Integration in `x` against `μ`, as a bounded function of `y`. -/
noncomputable def innerIntegral (W : Set ℤ) (μ : FinAddProbability) : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun y => μ.integral (shiftedIndicator W y)) 1 (by
      intro y
      have h₀ : (0 : ℤ →ᵇ ℝ) ≤ shiftedIndicator W y := by
        intro x
        classical
        by_cases hx : x + y ∈ W <;> simp [shiftedIndicator, hx, Set.indicator]
      have h₁ : shiftedIndicator W y ≤ 1 := by
        intro x
        classical
        by_cases hx : x + y ∈ W <;> simp [shiftedIndicator, hx, Set.indicator]
      have hl := μ.monotone_integral h₀
      have hu := μ.monotone_integral h₁
      rw [map_zero] at hl
      rw [μ.integral_one] at hu
      rwa [Real.norm_eq_abs, abs_of_nonneg hl])

/-- The integral in `x` against `μ`, followed by integration in `y` against `outer`. -/
noncomputable def payoff (W : Set ℤ) (μ outer : FinAddProbability) : ℝ :=
  outer.integral (innerIntegral W μ)

/-- Does the payoff attain its maximum at a measure in `I_W` for every fixed `outer ∈ I_W`? -/
theorem main :
    ∀ (W : Set ℤ) (outer : FinAddProbability), InvariantOn W outer →
      ∃ μ : FinAddProbability, InvariantOn W μ ∧
        ∀ ν : FinAddProbability, payoff W ν outer ≤ payoff W μ outer := by
  sorry

end OMA.S_mo_76811
