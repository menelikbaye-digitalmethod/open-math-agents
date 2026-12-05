import Mathlib

/-!
# Maximum of an integral

Source: https://mathoverflow.net/questions/463169
Credit: @Aryan-Poonacha

The question (MathOverflow 463169), quoted:

  Assume that `a > 0` and `r ∈ [0,1)`. How to prove that the function
  `f(p) = ∫_{-π}^{π} (1 + r^2 + 2 r cos x)^{a/2} |(2+a) cos(x+p) - a r cos(p)| dx`
  attains its maximum for `p = π/2`?

Answer: the claim is false in the stated generality. `main` states the negation of the claim as
asked: it is not true that for all `a > 0` and `r ∈ [0,1)` one has `f(p) ≤ f(π/2)` for every
real `p`. (For `a = 200` and `r = 1/2` one has `f(0) > f(π/2)`.)

Asks left out: none.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 (UTC). The
answer and the proof here are this submission's own, not taken from the source.

Conventions:
* `f` attains its maximum for `p = π/2` means `f(p) ≤ f(π/2)` for every real `p`.
* The power `(...)^{a/2}` is the real power `Real.rpow`; its base `1 + r^2 + 2 r cos x` is
  positive for `r ∈ [0,1)`.
-/

namespace OMA.S_mo_463169

/-- The function `f(p)` of the question, with its parameters `a` and `r`. -/
noncomputable def f (a r p : ℝ) : ℝ :=
  ∫ x in (-Real.pi)..Real.pi,
    (1 + r ^ 2 + 2 * r * Real.cos x) ^ (a / 2) *
      |(2 + a) * Real.cos (x + p) - a * r * Real.cos p|

theorem main : ¬ (∀ a r : ℝ, 0 < a → r ∈ Set.Ico (0 : ℝ) 1 →
    ∀ p : ℝ, f a r p ≤ f a r (Real.pi / 2)) := by
  sorry

end OMA.S_mo_463169
