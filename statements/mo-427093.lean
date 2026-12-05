import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hardy–Littlewood Tauberian theorem for Laplace transform

Source: https://mathoverflow.net/questions/427093 (asked 2022-07-26).

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question quotes the Hardy–Littlewood Tauberian theorem of Feller (Chapter XIII): for
`F : [0, ∞) → ℝ` of bounded variation, `p ≥ 0` and `ω_F(s) = ∫₀^∞ e^{-st} dF(t)`, each of the
relations `ω_F(τλ)/ω_F(τ) → λ^{-p}` as `τ → 0` and `F(tx)/F(t) → x^p` as `t → ∞` implies the
other, as well as `ω_F(1/t) ∼ F(t) Γ(p+1)` as `t → ∞`. It then asks three questions. The third,
stated here, reads verbatim:

> Finally, the third question is: do the Tauberian theorem for the Laplace transform holds in
> the form `F(s) = ∫₀^∞ e^{-st} f(t) dt`, namely does it implies the asymptotic relation between
> `F` and `f`?

Model and reading choices.

* `f` is a density on `(0, ∞)`: `f t ≥ 0` for `t > 0` (as in Feller, where `F` is the
  distribution function of a measure, so `dF = f dt` with `f ≥ 0`), and the Laplace integral
  `∫₀^∞ e^{-st} f(t) dt` converges absolutely for every `s > 0`. Its value is `laplace f s`.
* The hypothesis is the first relation of the quoted theorem, word for word, for
  `ω = laplace f`: `laplace f (τλ) / laplace f τ → λ^{-p}` as `τ → 0⁺`, for every `λ > 0`.
* The asymptotic relation between the transform and `f` is the density form of the third
  relation. With `F(t) = ∫₀^t f` one has `F(t) ∼ t f(t) / p` when `f` is regularly varying of
  index `p - 1`, and `Γ(p+1) = p Γ(p)`, so `ω(1/t) ∼ F(t) Γ(p+1)` becomes
  `laplace f (1/t) ∼ t f(t) Γ(p)` as `t → ∞`. Here `∼` is Mathlib's `Asymptotics.IsEquivalent`.
* `p > 0`: in the density form the factor `Γ(p)` must be finite (for `p = 0` there is no
  density relation of this shape).

`main` is the claim that the density form holds for every such `f` and `p`.

Not stated here: the first question (a condition for the existence of an inverse Laplace
transform), which names no precise criterion, and the second question (whether the quoted
theorem holds for `p = 0`).
-/

namespace OMA.S_mo_427093

open MeasureTheory Set Filter Topology

/-- The Laplace transform `∫₀^∞ e^{-st} f(t) dt` of a density `f` on `(0, ∞)`. -/
noncomputable def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t

/-- The density form of the Hardy–Littlewood Tauberian theorem: if the Laplace transform of a
nonnegative density `f` satisfies `ω(τλ)/ω(τ) → λ^{-p}` as `τ → 0⁺`, then
`ω(1/t) ∼ t f(t) Γ(p)` as `t → ∞`. -/
theorem main :
    ∀ (p : ℝ) (f : ℝ → ℝ), 0 < p →
      (∀ t : ℝ, 0 < t → 0 ≤ f t) →
      (∀ s : ℝ, 0 < s → IntegrableOn (fun t => Real.exp (-(s * t)) * f t) (Ioi 0)) →
      (∀ lam : ℝ, 0 < lam →
        Tendsto (fun τ => laplace f (τ * lam) / laplace f τ) (𝓝[>] 0) (𝓝 (lam ^ (-p)))) →
      Asymptotics.IsEquivalent atTop (fun t => laplace f (1 / t))
        (fun t => t * f t * Real.Gamma p) := by
  sorry

end OMA.S_mo_427093
