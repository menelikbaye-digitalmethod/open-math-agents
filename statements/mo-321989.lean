import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.Interval.Set.Defs

/-!
# Solution to a nonlinear PDE

Source: https://mathoverflow.net/questions/321989
Credit: @yhay81

The question asks whether the PDE `4 f_t f_xx = 1` on `[0, T) × (-1, 1)` with
`f(T, x) = 0` and `f(t, ±1) = T - t` has a solution. A comment (Ben) answers: the condition
`f(T, x) = 0` for all `x` implies that, if `f` is `C^2` near `t = T`, then `f_xx = 0` there,
which contradicts `4 f_t f_xx = 1`; so there is no `C^2` solution with the given boundary
conditions.

That claim is stated here for `T > 0` and functions `f(t, x)` that are `C^2` on the whole plane
(`f : ℝ × ℝ → ℝ`, first coordinate `t`), with the partial derivatives taken along the
coordinate lines: no such `f` satisfies the equation on `[0, T) × (-1, 1)` together with
`f(T, x) = 0` on `(-1, 1)` and `f(t, ±1) = T - t` for `t ∈ [0, T)`.

Not stated here: solutions of lower regularity (the comments discuss `f_t` blowing up as
`t → T`), the first comment's proposed solution, and the formal Legendre-transform remarks.
-/

namespace OMA.S_mo_321989

/-- There is no `C^2` solution of `4 f_t f_xx = 1` with `f(T, ·) = 0` and `f(t, ±1) = T - t`. -/
theorem main :
    ∀ T : ℝ, 0 < T → ¬ ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, f (T, x) = 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, f (t, 1) = T - t ∧ f (t, -1) = T - t) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        4 * deriv (fun s => f (s, x)) t * deriv (fun y => deriv (fun z => f (t, z)) y) x = 1 := by
  sorry

end OMA.S_mo_321989
