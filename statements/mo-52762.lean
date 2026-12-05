import Mathlib

/-!
# Non-isolated equilibrium points and the LaSalle invariance principle

Source: https://mathoverflow.net/questions/52762 (Olav, 21 January 2011; CC BY-SA 2.5)
Credit: @dzako

The question (MathOverflow 52762) reads:
  Let's say that we have a dynamical system described by `ẋ = f(x)`, where `f` is some nonlinear
  function, which has several equilibria. Assume that we have found a continuously differentiable
  Liapunov function `V` such that `V̇ = 0 ⇒ ẋ = 0`. Then, assuming that `V` is radially unbounded,
  by the LaSalle invariance principle we should be able to say that the system always converges to
  an equilibrium point. However, in some works I have seen the additional requirement that in order
  to show convergence, all equilibrium points must be isolated, otherwise the system could move
  indefinitely inside a connected set of equilibrium points. Can that really be the case for the
  situation described above? [...] It seems to me that in my case, the assumption about isolated
  equilibria is unnecessary.

What is stated. The question asks whether, under the stated assumptions, a solution can fail to
converge to an equilibrium point. We state that it can: there are a dimension `n`, a `C¹` vector
field `f` on `ℝⁿ` with at least two equilibria, a `C¹` radially unbounded function `V` whose
derivative along `f` is `≤ 0` everywhere and vanishes only where `f` vanishes, and a solution
`x(t)`, `t ≥ 0`, of `ẋ = f(x)` that converges to no equilibrium point. The answers on the source page
describe such systems (solutions spiralling towards a circle of equilibria).

Conventions.
* `ℝⁿ` is `Fin n → ℝ`. Which norm it carries plays no role: being `C¹` and being radially
  unbounded do not depend on the choice of norm.
* Lyapunov function: `V` is `C¹` and its derivative along `f`, `V̇(y) = DV(y) (f(y))`, satisfies
  `V̇(y) ≤ 0` at every point `y`. The hypothesis `V̇ = 0 ⇒ ẋ = 0` is read pointwise:
  `V̇(y) = 0 → f(y) = 0`.
* Radially unbounded: `V(y) → +∞` as `‖y‖ → ∞`, that is, `V` tends to `+∞` along the cocompact
  filter of `ℝⁿ`.
* `f` is `C¹`, the standard regularity for LaSalle's principle (it makes solutions unique).
* "Several equilibria": `f` has at least two zeros.
* A solution is a function `x : ℝ → ℝⁿ` with `x'(t) = f(x(t))` for every `t ≥ 0` (derivative
  within `[0, ∞)`, so one-sided at `0`). It converges to an equilibrium point when `x(t) → p` as
  `t → ∞` for some `p` with `f(p) = 0`.
-/

namespace OMA.S_mo_52762

open Filter Topology

/-- **MathOverflow 52762.** LaSalle's principle with a radially unbounded `C¹` Lyapunov function
`V` such that `V̇ = 0 ⇒ ẋ = 0` does not give convergence to an equilibrium point when the
equilibria are not isolated: some solution converges to no equilibrium point. -/
theorem main :
    ∃ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ) (x : ℝ → (Fin n → ℝ)),
      ContDiff ℝ 1 f ∧ (∃ p q, p ≠ q ∧ f p = 0 ∧ f q = 0) ∧
      ContDiff ℝ 1 V ∧ (∀ y, fderiv ℝ V y (f y) ≤ 0) ∧
      (∀ y, fderiv ℝ V y (f y) = 0 → f y = 0) ∧
      Tendsto V (cocompact (Fin n → ℝ)) atTop ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) ∧
      ¬ ∃ p, f p = 0 ∧ Tendsto x atTop (𝓝 p) := by
  sorry

end OMA.S_mo_52762
