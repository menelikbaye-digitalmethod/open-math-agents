import Mathlib

/-!
# Radial limits of bounded outer functions

Source: https://mathoverflow.net/questions/387505

Let `f` be a non-invertible bounded outer function on the open unit disk. Does `f` have radial
limit `0` somewhere on the unit circle?

Conventions:
* The open unit disk is `Metric.ball (0 : ℂ) 1`.
* A bounded holomorphic function `f` on `Metric.ball (0 : ℂ) 1` is an outer function if it admits
  a Herglotz representation
  `f z = c * exp ((1 / (2 * π)) * ∫ φ in (-π)..π, ((exp (I * φ) + z) / (exp (I * φ) - z)) * log (w φ))`
  for some unimodular constant `c` and positive function `w : ℝ → ℝ` with `log ∘ w` integrable
  on `[-π, π]`.
* `f` is invertible in `H^∞` if there exists a bounded holomorphic function `g` on
  `Metric.ball (0 : ℂ) 1` with `f z * g z = 1` for all `z ∈ Metric.ball (0 : ℂ) 1`.
* `f` has radial limit `0` at `exp (I * θ)` if `f (r * exp (I * θ)) → 0` as `r → 1⁻`.
-/

namespace OMA.S_mo_387505

/-- A function `f : ℂ → ℂ` is bounded and holomorphic on the open unit disk. -/
def IsBoundedHolomorphic (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
    ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M

/-- A function `f : ℂ → ℂ` is an outer function on the open unit disk if it is given on the open
unit disk by the Herglotz exponential integral of `log ∘ w` for a positive function `w : ℝ → ℝ`
with `log ∘ w` integrable on `[-π, π]`, up to a unimodular constant. -/
def IsOuter (f : ℂ → ℂ) : Prop :=
  ∃ (c : ℂ) (w : ℝ → ℝ),
    ‖c‖ = 1 ∧
    (∀ φ : ℝ, 0 < w φ) ∧
    IntervalIntegrable (fun φ => Real.log (w φ)) MeasureTheory.volume (-Real.pi) Real.pi ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = c * Complex.exp ((1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi,
          ((Complex.exp (Complex.I * (φ : ℂ)) + z) /
            (Complex.exp (Complex.I * (φ : ℂ)) - z)) * (Real.log (w φ) : ℂ))

/-- `f` is invertible in `H^∞` if it has a bounded holomorphic reciprocal on the open unit disk. -/
def IsInvertibleInHInfty (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, IsBoundedHolomorphic g ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z * g z = 1

theorem main :
    ∀ f : ℂ → ℂ, IsBoundedHolomorphic f → IsOuter f → ¬ IsInvertibleInHInfty f →
      ∃ θ : ℝ, Filter.Tendsto (fun r : ℝ => f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 : ℂ)) := by
  sorry

end OMA.S_mo_387505
