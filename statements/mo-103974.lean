import Mathlib

/-!
# Roots with negative real parts

Source: https://mathoverflow.net/questions/103974

Question (MathOverflow, 2012-08-04): under what constraints on the parameters $a, b, c$ does the
transcendental equation
$$x + a + b e^{-x} + c e^{-kx} = 0 \qquad (k \text{ a constant})$$
have ALL its roots with negative real parts?

The question asks for constraints; the answer on the page gives the following sufficient
condition: one sufficient condition is that $k > 0$ and $\operatorname{Re}(a) - |b| - |c| > 0$.

`main` states this sufficient condition: if $k > 0$ and $\operatorname{Re}(a) - |b| - |c| > 0$,
then every complex root $x$ of the equation satisfies $\operatorname{Re}(x) < 0$. A disproof would
exhibit parameters satisfying the condition and a root with nonnegative real part.

Formalization notes:
* The parameters $a, b, c$ are complex numbers (the answer uses $\operatorname{Re}(a)$ and
  $|b|, |c|$, so complex parameters are allowed; real parameters are a special case). The
  constant $k$ is real, as required by the condition $k > 0$.
* Roots are complex numbers $x$, and $e^{-x}$, $e^{-kx}$ are `Complex.exp (-x)` and
  `Complex.exp (-(k * x))`.
* The condition $\operatorname{Re}(a) - |b| - |c| > 0$ is written `‖b‖ + ‖c‖ < a.re`.
-/

namespace OMA.S_mo_103974

theorem main : ∀ (a b c : ℂ) (k : ℝ), 0 < k → ‖b‖ + ‖c‖ < a.re →
    ∀ x : ℂ, x + a + b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x)) = 0 →
      x.re < 0 := by
  sorry

end OMA.S_mo_103974
