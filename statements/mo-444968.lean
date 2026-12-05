import Mathlib

/-!
# Cumulative distribution function of a smooth submersion

Source: https://mathoverflow.net/questions/444968 (Zi Cui, 17 April 2023).

Given integers `1 ≤ k < d`, let `X` be a random vector in `ℝ^d` whose cumulative distribution
function `F_X` is `C^∞`, and let `Ψ : ℝ^d → ℝ^k` be a smooth submersion (`Ψ ∈ C^∞` with
surjective differential `fderiv ℝ Ψ x` everywhere on `ℝ^d`). The question asks whether `Y = Ψ(X)`
always admits a c.d.f. and whether that c.d.f. must be smooth.

While any Borel probability measure on `ℝ^k` has a c.d.f. `F_Y`, its c.d.f. need not be smooth
(or even differentiable): this formalization states the negative answer for every `1 ≤ k < d` by
exhibiting a Borel probability measure `μ` on `Fin d → ℝ` and a smooth submersion
`Ψ : (Fin d → ℝ) → (Fin k → ℝ)` such that `F_X` is `C^∞` on all of `ℝ^d`, yet `F_Y` is not
differentiable at `0`.
-/

namespace OMA.S_mo_444968

open MeasureTheory
open scoped ContDiff

/-- **MathOverflow #444968**: For every `1 ≤ k < d`, there exist a Borel probability measure `μ` on
`Fin d → ℝ` and a smooth submersion `Ψ : (Fin d → ℝ) → (Fin k → ℝ)` such that the joint c.d.f.
`F_X` is `C^∞` everywhere, while the pushforward c.d.f. `F_Y` of `Ψ(X)` is not differentiable at
`0`. -/
theorem main :
    ∀ k d : ℕ, 1 ≤ k → k < d →
      ∃ (μ : Measure (Fin d → ℝ)) (_ : IsProbabilityMeasure μ)
        (Ψ : (Fin d → ℝ) → (Fin k → ℝ)),
        ContDiff ℝ ∞ Ψ ∧
        (∀ x : Fin d → ℝ, Function.Surjective (fderiv ℝ Ψ x)) ∧
        ContDiff ℝ ∞ (fun x : Fin d → ℝ => (μ {z | ∀ i, z i ≤ x i}).toReal) ∧
        ¬ DifferentiableAt ℝ (fun y : Fin k → ℝ => (μ {z | ∀ j, Ψ z j ≤ y j}).toReal) 0 := by
  sorry

end OMA.S_mo_444968
