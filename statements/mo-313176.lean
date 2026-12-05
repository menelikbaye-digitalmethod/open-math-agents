import Mathlib

/-!
# MathOverflow 313176: Finding an asymptotic solution for a first order ODE

Source: https://mathoverflow.net/questions/313176
Credit: @YevhenDiachenko0

The question: `f` is strictly concave with `f' > 0`, `f'(t) → 0` and `t f'(t) → ∞` as `t → ∞`;
`F = exp(f)` and `H` is a solution of `H' = F`. The asker wants to show claim (a):
`lim_{s → ∞} H⁻¹(s) / F⁻¹(s) = 1`, where `F⁻¹`, `H⁻¹` are the inverse functions.
`main` is claim (a) for all such `f` and `H`.

Conventions: `f` and `H` are functions on the whole real line (`f` differentiable and strictly
concave on `ℝ`, `f' = deriv f > 0` everywhere, `H' = exp ∘ f` everywhere); the two asymptotic
hypotheses are limits along `atTop`. Under these hypotheses `F = exp ∘ f` and `H` are strictly
increasing, hence injective, so an inverse is unique where it exists; `Finv`, `Hinv` range over
all functions with `F (Finv s) = s` and `H (Hinv s) = s` for all sufficiently large `s`.
A counterexample on the whole line restricts to a counterexample on every half-line `(a, ∞)`.
-/

namespace OMA.S_mo_313176

open Filter Topology

theorem main : ∀ f H : ℝ → ℝ,
    StrictConcaveOn ℝ Set.univ f → Differentiable ℝ f → (∀ t, 0 < deriv f t) →
    Tendsto (deriv f) atTop (𝓝 0) → Tendsto (fun t => t * deriv f t) atTop atTop →
    (∀ t, HasDerivAt H (Real.exp (f t)) t) →
    ∀ Finv Hinv : ℝ → ℝ,
      (∀ᶠ s in atTop, Real.exp (f (Finv s)) = s) → (∀ᶠ s in atTop, H (Hinv s) = s) →
      Tendsto (fun s => Hinv s / Finv s) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_313176
