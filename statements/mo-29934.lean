import Mathlib

/-!
# Law of the realized volatility of a geometric Brownian motion

Source: https://mathoverflow.net/questions/29934

Question (MathOverflow 29934, 2010, "Approximation of the law of a stochastic process"). Let
`dv_t = ω v_t dW_t` with `W` a Brownian motion, so that `v_T` has the law of
`v₀ exp (ω z √T - ω² T / 2)` with `z` a standard Gaussian, and put
`V_T = √((1/T) ∫_0^T v_t² dt)`. An article states that
`V_T =(law) exp (ω z₁ √(T/3) - ω² T / 6)`, where `z₁` is a standard Gaussian with correlation
`ρ(z, z₁) = √3 / 2` to `z`. The asker could not see why this holds and asks for an idea how to
prove "the law equality above".

The precise mathematical claim in the question is that law equality, and `main` states it: the
random variable `V_T` has the same law as `exp (ω z₁ √(T/3) - ω² T / 6)` for a standard Gaussian
`z₁`. (The correlation of `z₁` with `z` is a statement about how `z₁` is coupled to the Gaussian
that drives `v_T`; it does not enter the law of `V_T`, and a joint law equality of
`(v_T, V_T)` would imply the marginal one formalized here.)

## Conventions

* `v₀`, `ω`, `T` are real numbers with `0 < v₀`, `0 < ω`, `0 < T`: `v₀` is the initial value, `ω`
  the volatility of `v`, `T` the time horizon. The claim is stated for all such triples.
* `W` is a Brownian motion in Mathlib's sense, `ProbabilityTheory.IsBrownianReal W P`: a process
  `W : ℝ≥0 → Ω → ℝ` on a measure space `(Ω, P)` whose finite-dimensional laws are those of
  Brownian motion (centered Gaussian with covariance `min s t`, so `W 0 = 0` and increments are
  independent with `W t - W s ~ N(0, t - s)`) and whose paths are almost surely continuous. In
  addition `W` is jointly measurable in `(t, ω)`, the usual measurability requirement on a
  process, so that pathwise time integrals of functions of `W` are random variables.
* The solution of `dv = ω v dW`, `v 0 = v₀`, is the geometric Brownian motion
  `v_t = v₀ exp (ω W_t - ω² t / 2)` (Ito's formula; it is the unique strong solution, and it is the
  closed form the question itself uses for the law of `v_T`). Mathlib has no Ito integral, so
  `gbm` is defined by this closed form. `W` is indexed by `ℝ≥0`; `t.toNNReal = t` for the times
  `t ∈ [0, T]` that occur.
* `realizedVol v₀ ω W T x = √((1/T) ∫_0^T v_t(x)² dt)` is the question's `V_T`, with the time
  integral an interval integral over `[0, T]`; for almost every `x` the integrand is a continuous
  function of `t`.
* Equality in law is `ProbabilityTheory.IdentDistrib`: both sides are almost-everywhere
  measurable and their push-forward measures on `ℝ` coincide. The right-hand side is the random
  variable `z ↦ v₀ exp (ω √(T/3) z - ω² T / 6)` on `(ℝ, gaussianReal 0 1)`; `gaussianReal 0 1` is
  the standard Gaussian (mean 0, standard deviation 1).
* The displayed formula in the question has no `v₀`. Since `V_T` is proportional to `v₀`, the
  formula can only hold with the factor `v₀` in front (for `v₀ = 1` it is exactly the displayed
  formula), so the factor `v₀` is included.
* Quantifiers. `W` is existentially quantified together with its probability space: the claim is
  that for each parameter triple some probability space carries a Brownian motion `W` for which
  the law equality holds. The law of `V_T` is a functional of the law of `W` alone, so it is the
  same for every Brownian motion; hence this is equivalent to the claim for all Brownian motions
  (Brownian motions exist, by Wiener's theorem). The existential form is used because Mathlib
  has no existence theorem for Brownian motion, so a statement quantifying over all Brownian
  motions could not be refuted inside Lean; the existential form is refutable, and refuting it
  refutes the law equality for every Brownian motion.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_29934

/-- The geometric Brownian motion `v_t = v₀ exp (ω W_t - ω² t / 2)`, the solution of
`dv = ω v dW` with `v 0 = v₀`, driven by the process `W`, evaluated at time `t` and sample
point `x`. -/
noncomputable def gbm {Ω : Type} (v₀ ω : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  v₀ * Real.exp (ω * W t.toNNReal x - ω ^ 2 * t / 2)

/-- The question's `V_T = √((1/T) ∫_0^T v_t² dt)` for the geometric Brownian motion `gbm`. -/
noncomputable def realizedVol {Ω : Type} (v₀ ω : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ) (x : Ω) : ℝ :=
  Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, gbm v₀ ω W t x ^ 2)

/-- For all `v₀, ω, T > 0` there is a probability space carrying a (jointly measurable) Brownian
motion `W` such that `V_T` has the same law as `v₀ exp (ω z₁ √(T/3) - ω² T / 6)` for a standard
Gaussian `z₁`. -/
theorem main :
    ∀ v₀ ω T : ℝ, 0 < v₀ → 0 < ω → 0 < T →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (W : ℝ≥0 → Ω → ℝ),
        IsBrownianReal W P ∧ Measurable (Function.uncurry W) ∧
          IdentDistrib (realizedVol v₀ ω W T)
            (fun z : ℝ => v₀ * Real.exp (ω * Real.sqrt (T / 3) * z - ω ^ 2 * T / 6))
            P (gaussianReal 0 1) := by
  sorry

end OMA.S_mo_29934
