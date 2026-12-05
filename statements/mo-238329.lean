import Mathlib

/-!
# MathOverflow 238329: upper bound on derivatives of a function defined on an arc

Source: https://mathoverflow.net/questions/238329
Credit: @YevhenDiachenko0

This formalizes the question's "General setting": given a smooth Jordan arc parametrized by
`z : [0,1] → ℂ` with `z'(t) ≠ 0`, and a function `f` on the arc that is smooth in the sense that
`g = f ∘ z` is `C^∞`, define the derivatives of `f` recursively by `f' (z(t)) = g'(t) / z'(t)`,
`f''(z(t)) = (d/dt f'(z(t))) / z'(t)`, and so on. The question asks whether there is always an
estimate `sup_t |f^(n)(z(t))| ≤ C n! r^n` with positive constants `C, r` independent of `n`.
`main` states that such `C, r` exist for every such `z` and `g`.

Conventions: `z` and `g` are functions `ℝ → ℂ` that are `C^n` on all of `ℝ` for every `n`
(so smooth on `[0,1]`), `z` is injective on `[0,1]` (Jordan arc) with `deriv z t ≠ 0` there,
`f` is complex valued, `arcDeriv z g n t` is `f^(n)(z(t))`, and the supremum norm is taken over
`t ∈ [0,1]`. (The concrete numerical examples of the question are not formalized.)
-/

namespace OMA.S_mo_238329

/-- The derivatives of `f` along the arc, defined recursively as in the question:
`f^(0)(z(t)) = g(t)` where `g = f ∘ z`, and `f^(n+1)(z(t)) = (d/dt f^(n)(z(t))) / z'(t)`.
`arcDeriv z g n t` is `f^(n)(z(t))`. -/
noncomputable def arcDeriv (z g : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => g
  | n + 1 => fun t => deriv (arcDeriv z g n) t / deriv z t

theorem main : ∀ z g : ℝ → ℂ, (∀ n : ℕ, ContDiff ℝ n z) → (∀ n : ℕ, ContDiff ℝ n g) →
    Set.InjOn z (Set.Icc 0 1) → (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv z t ≠ 0) →
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖arcDeriv z g n t‖ ≤ C * (n.factorial : ℝ) * r ^ n := by
  sorry

end OMA.S_mo_238329
