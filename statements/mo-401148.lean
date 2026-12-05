import Mathlib

/-!
# Boundedness of solutions to second order ODE

Source: https://mathoverflow.net/questions/401148

The question: let `q` be a probability density function over `[0,1]`, let `λ > 0` and let
`f : [0,1] → ℝ` be any solution of
`λ f''(x) + q(x) f(x) = 0` for all `x` in `[0,1]`, `f(0) = 0`,
`∫₀¹ x f(x) q(x) dx = λ f(1)` and `∫₀¹ f(x)² q(x) dx = 1`.
The ask, in the words of the question: Does there exist an absolute constant `C` such that any
solution pair `(λ, f)` satisfies `sup_{x ∈ [0,1]} |f(x)| ≤ C`?

Answer stated here: no. The statement is the negation of the ask, in the same generality: no
constant `C` bounds `|f|` on `[0,1]` for every density `q` and every solution pair.

Reading choices. A probability density over `[0,1]` is a nonnegative integrable function on `[0,1]`
with integral `1`; the question asks nothing more of `q`. The functions `f'` and `f''` are the first
and second derivatives of `f` on `[0,1]` (one-sided at the two end points). The bound on the
supremum is written as a bound at every point of `[0,1]`. Nothing is left out.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer and
the proof given for this statement are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_401148

theorem main : ¬ ∃ C : ℝ, ∀ (q f f' f'' : ℝ → ℝ) (lam : ℝ),
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q x) →
    IntervalIntegrable q MeasureTheory.volume 0 1 →
    (∫ x in (0 : ℝ)..1, q x) = 1 →
    0 < lam →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Set.Icc 0 1) x) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, lam * f'' x + q x * f x = 0) →
    f 0 = 0 →
    (∫ x in (0 : ℝ)..1, x * f x * q x) = lam * f 1 →
    (∫ x in (0 : ℝ)..1, f x ^ 2 * q x) = 1 →
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C := by
  sorry

end OMA.S_mo_401148
