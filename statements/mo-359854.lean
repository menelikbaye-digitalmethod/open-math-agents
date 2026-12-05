import Mathlib

/-!
# Approximate identities: a converse question

Source: https://mathoverflow.net/questions/359854
Credit: ＠StanislavHronek94
Problem by nickkatz2018 (MathOverflow; CC BY-SA 4.0).

The question: *Let K(x) be a positive-valued function such that ∫ K(x) dx = 1 and let
K_λ(x) = λ K(λx) (λ > 0) ... Suppose f(x) is a measurable function, but we do not know in advance
whether or not f(x) ∈ L². Assume that for every λ > 0, the function K_λ(x) * f(x) is finite
valued at every x. Further, we know that there exists a function g(x) ∈ L² such that
lim_{λ ↑ ∞} ∫ [K_λ(x) * f(x) − g(x)]² dx = 0. Does it follow that g(x) = f(x) almost
everywhere?* This file states the affirmative answer, without the optional extra assumption
(local integrability of f) that the source offers.

Conventions: `K f g : ℝ → ℝ` with Lebesgue measure. `K` is measurable, `0 < K x` for all `x`,
integrable with integral `1`. `f` is measurable. The convolution is
`(K_λ * f)(x) = ∫ λ K(λ (x − t)) f(t) dt`, and *finite valued at every x* is read as: this
integral converges absolutely for every `λ > 0` and every `x` (`Integrable`). `g ∈ L²` is
`MemLp g 2`. The `L²` distance is written with the lower Lebesgue integral of
`ENNReal.ofReal ((K_λ * f − g)²)`, so it is `∞` (not Lean's junk value `0`) when the difference
is not square integrable; the hypothesis is that it tends to `0` as `λ → ∞`. The conclusion is
`f =ᵐ[volume] g`.
-/

namespace OMA.S_mo_359854

theorem main : ∀ K f g : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) →
    MeasureTheory.Integrable K → ∫ x, K x = 1 → Measurable f →
    (∀ l : ℝ, 0 < l → ∀ x, MeasureTheory.Integrable (fun t => l * K (l * (x - t)) * f t)) →
    MeasureTheory.MemLp g 2 →
    Filter.Tendsto
      (fun l : ℝ => ∫⁻ x, ENNReal.ofReal (((∫ t, l * K (l * (x - t)) * f t) - g x) ^ 2))
      Filter.atTop (nhds 0) →
    f =ᵐ[MeasureTheory.volume] g := by
  sorry

end OMA.S_mo_359854
