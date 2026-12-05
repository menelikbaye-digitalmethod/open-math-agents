import Mathlib

/-!
# When is the continuous extension of a holomorphic function absolutely continuous?

Source: https://mathoverflow.net/questions/491203

The question: Say I have a holomorphic function A(s) on Re s > 1 extending continuously to
Re s = 1. Does it follow that the restriction of A(1+it) to any compact interval is absolutely
continuous?

The answer given here is no. `main` is the claim exactly as asked (the universal implication), and
the proof file refutes it. The function `A : ℂ → ℂ` stands for the continuous extension: it is
holomorphic on the open half-plane Re s > 1 and continuous on the closed half-plane Re s ≥ 1. A
compact interval is `[a, b]` with `a ≤ b`, and absolute continuity on it is Mathlib's
`AbsolutelyContinuousOnInterval`, the usual ε-δ notion.

Asks left out: the two follow-up questions (does it help if A is a Dirichlet series absolutely
convergent for Re s > 1, and what if its coefficients are bounded).

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_491203

theorem main :
    ∀ A : ℂ → ℂ,
      DifferentiableOn ℂ A {s : ℂ | 1 < s.re} →
      ContinuousOn A {s : ℂ | 1 ≤ s.re} →
      ∀ a b : ℝ, a ≤ b →
        AbsolutelyContinuousOnInterval (fun t : ℝ => A (1 + (t : ℂ) * Complex.I)) a b := by
  sorry

end OMA.S_mo_491203
