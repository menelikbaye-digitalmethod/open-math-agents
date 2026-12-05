import Mathlib

/-!
# Reverse Sobolev inequality for holomorphic functions

Source: https://mathoverflow.net/questions/439821 (Sébastien Loisel, 31 January 2023)
Credit: @sobrien032

Question (MathOverflow 439821). "Let $U \subset \mathbb{C}$ be open and $[0,1] \subset U$. Assume
$f(z)$ is holomorphic on $U$. Is it possible to find a constant $C$ (that depends on $f$) such that,
for all $0 \leq a < b \leq 1$,
$$\int_a^b |f'(z)| dz \leq {C \over b-a} \int_a^b |f(z)| dz?$$"

`main` states the affirmative answer. For every open `U ⊆ ℂ` that contains the real segment `[0,1]`
and every `f` holomorphic on `U`, there is a real constant `C` such that the inequality holds for all
real `a`, `b` with `0 ≤ a < b ≤ 1`.

Conventions:
* `U : Set ℂ` is any open set (it need not be connected) with `Complex.ofReal '' Set.Icc 0 1 ⊆ U`.
  This says `[0,1] ⊂ U`, with `[0,1]` the real segment of `ℂ`.
* "`f` is holomorphic on `U`" is `DifferentiableOn ℂ f U` for `f : ℂ → ℂ`, i.e. `f` is complex
  differentiable at every point of the open set `U`. The values of `f` off `U` play no role.
* `f'` is the complex derivative `deriv f`. Since `U` is open, `deriv f z` is the complex derivative of
  `f` at every `z ∈ U`, in particular at every point of `[0,1]`.
* `|·|` is the complex modulus `‖·‖`. The integrals `∫_a^b ... dz` run over the real segment from `a`
  to `b`, where `dz = dx`. They are the interval integrals `∫ x in a..b, ‖deriv f (x : ℂ)‖` and
  `∫ x in a..b, ‖f (x : ℂ)‖`. A holomorphic function and its derivative are continuous on `U`, so
  both integrands are continuous on `[0,1]`. Hence these are the genuine integrals: the junk value of
  a non-integrable integral never occurs.
* `C : ℝ` is chosen after `U` and `f`, so it may depend on `f`, and before `a` and `b`. The right side is
  `C / (b - a) * ∫_a^b |f|` with real division, and `b - a > 0` on the stated range.

Not stated: the "Motivation" (the polynomial case) and the "related problem" (the reverse Hölder
inequality `sup_{[a,b]} |f| ≤ C/(b-a) ∫_a^b |f|`). The asker presents both as already handled and asks
only about the reverse Sobolev inequality above. In comments on the question, Christian Remling sketches
the local Taylor-expansion idea behind the affirmative answer.
-/

namespace OMA.S_mo_439821

/-- The reverse Sobolev inequality. Let `f` be holomorphic on an open set `U ⊆ ℂ` that contains
`[0,1]`. Then for some constant `C`, which depends on `f`, we have `∫_a^b |f'| ≤ C/(b-a) ∫_a^b |f|`
for all `0 ≤ a < b ≤ 1`. -/
theorem main : ∀ (U : Set ℂ), IsOpen U → Complex.ofReal '' Set.Icc (0 : ℝ) 1 ⊆ U →
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
    ∃ C : ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∫ x in a..b, ‖deriv f (x : ℂ)‖) ≤ C / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ := by
  sorry

end OMA.S_mo_439821
