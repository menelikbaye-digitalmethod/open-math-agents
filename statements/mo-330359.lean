import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# What properties characterize the function `L(x) = x + exp(x) log(x)`?

Source: https://mathoverflow.net/questions/330359
Credit: @yhay81

The question asks for properties that characterize `L(x) = x + exp(x) log(x)`, the function in
Lagarias' formulation of the Riemann hypothesis. The top comment (Matt F.) proposes the
characterization `x L'' - (2x - 1) L' + (x - 1) L = x² - 3x + 1`, `L(1) = 1`, `L''(1) = e`.
The asker replies that the condition `L'(1) = e + 1` seems to be missing, and later agrees
that the characterization is unique as stated.

That characterization is formalized here on `x > 0` (where `log` is the real logarithm): for
every function `f` that is twice differentiable on `(0, ∞)`, with first and second
derivatives `f'` and `f''` there, `f` satisfies the differential equation on `(0, ∞)`
together with `f(1) = 1` and `f''(1) = e` if and only if `f = L` on `(0, ∞)`. (The value
`f'(1) = e + 1` is forced: the equation at `x = 1` reads `f''(1) - f'(1) = -1`.)

Not stated here: the other parts of the question (other "abstract" properties of `L`, the
matrix identity of a later edit, and the link to Gandhi's logarithmic numbers).
-/

namespace OMA.S_mo_330359

/-- The function `L(x) = x + exp(x) log(x)`. -/
noncomputable def L (x : ℝ) : ℝ := x + Real.exp x * Real.log x

/-- For `f` twice differentiable on `(0, ∞)` (first derivative `f'`, second derivative `f''`),
the equation `x f'' - (2x - 1) f' + (x - 1) f = x² - 3x + 1` on `(0, ∞)` with `f(1) = 1`
and `f''(1) = e` holds exactly when `f = L` on `(0, ∞)`. -/
theorem main :
    ∀ f f' f'' : ℝ → ℝ, (∀ x, 0 < x → HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x) →
      (((∀ x, 0 < x → x * f'' x - (2 * x - 1) * f' x + (x - 1) * f x = x ^ 2 - 3 * x + 1) ∧
          f 1 = 1 ∧ f'' 1 = Real.exp 1) ↔
        ∀ x, 0 < x → f x = L x) := by
  sorry

end OMA.S_mo_330359
