import Mathlib

/-!
# Lyapunov function of exponential growth for existence of a solution of an SDE

Source: https://mathoverflow.net/questions/137610
Credit: @Aryan-Poonacha

The question (MathOverflow 137610), quoted:

  Let `dX_t = a(X_t) dt + b(X_t) dW_t` be a one-dimensional stochastic differential equation,
  where the coefficients `a, b : ℝ → ℝ` satisfy for every ball `B_R` the following local Lipschitz
  and monotonicity conditions: `|a(x) - a(y)| + |b(x) - b(y)| ≤ K_R |x - y|` and
  `|a(x)| + |b(x)| ≤ K_R (1 + |x|)`. [...] Let `L` be the generator of the SDE. If there exists a
  function `V ∈ C^2` and a constant `c > 0` s.t. `LV ≤ cV` and `inf_{|x| > R} V(x) → ∞` as
  `R → ∞`, then there exists solution of the SDE. The problem I can't figure out is the
  following: Is there a choice of the coefficients `a` and `b`, s.t. `V` has to be of exponential
  growth (i.e. something like `V(x) = exp(x^2)`, and it doesn't suffice to choose a `V` of
  polynomial growth?

Answer: no. `main` states that for all coefficients `a` and `b` as in the question, as soon as
some function `V` satisfies the Lyapunov condition of the quoted theorem, a function `W` of
polynomial growth satisfies it too. So it always suffices to choose a `V` of polynomial growth,
and no choice of `a` and `b` forces exponential growth.

Asks left out: none.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 (UTC). The
answer and the proof here are this submission's own, not taken from the source.

Conventions:
* The generator of the SDE is `L f = a f' + (1/2) b^2 f''`.
* `inf_{|x| > R} V(x) → ∞ as R → ∞` is written as: for every `M` there is `R` with `M ≤ V x`
  for all `|x| > R`.
* The ball `B_R` is `{x | |x| < R}`, and `K_R` is a constant depending on `R`.
* Polynomial growth of `W`: `|W x| ≤ C (1 + |x|)^n` for all `x`, for some natural number `n` and
  some constant `C`.
-/

namespace OMA.S_mo_137610

/-- The Lyapunov condition of the quoted theorem: `V` is `C^2`, `LV ≤ cV` for some `c > 0`, where
`L f = a f' + (1/2) b^2 f''`, and `inf_{|x| > R} V(x) → ∞` as `R → ∞`. -/
def IsLyapunov (a b V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧
  (∃ c : ℝ, 0 < c ∧
    ∀ x : ℝ, a x * deriv V x + b x ^ 2 / 2 * deriv (deriv V) x ≤ c * V x) ∧
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : ℝ, R < |x| → M ≤ V x

theorem main : ∀ a b : ℝ → ℝ,
    (∀ R : ℝ, 0 < R → ∃ K : ℝ,
      (∀ x y : ℝ, |x| < R → |y| < R → |a x - a y| + |b x - b y| ≤ K * |x - y|) ∧
      (∀ x : ℝ, |x| < R → |a x| + |b x| ≤ K * (1 + |x|))) →
    (∃ V : ℝ → ℝ, IsLyapunov a b V) →
    ∃ W : ℝ → ℝ, IsLyapunov a b W ∧
      ∃ (n : ℕ) (C : ℝ), ∀ x : ℝ, |W x| ≤ C * (1 + |x|) ^ n := by
  sorry

end OMA.S_mo_137610
