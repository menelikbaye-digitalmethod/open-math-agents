import Mathlib

/-!
# A kind of reflection formula for the logarithmic derivative of the zeta function

Source: https://mathoverflow.net/questions/409573
Credit: @xor2k

The posing sentences (quoted from the question, LaTeX as in the post):

'So I was messing around with Bernoulli numbers and values of $\zeta'$ at integers $-$ and
suddenly I came about a non trivial identity which can be written in terms of the logarithmic
derivative of the zeta function, $z(x):=\frac{\zeta'(x)}{\zeta(x)}$.'
'It states: $$z(n)-z(n-2)+z(1-n)-z(3-n)+\frac1{n-1}+\frac1{n-2}=0.$$'
'This identity seems to hold not only for positive even $n$, but for random complex numbers as
well, except obviously the points where one of the zeta values is $0$.'
'I just cannot believe this result should be new...'

The asker observes the identity numerically and has no proof; the claim stated here is the
identity for complex arguments, the strongest form asked.

Reading choices:
* `ζ` is Mathlib's `riemannZeta` and `ζ'` is `deriv riemannZeta`; `z x = ζ' x / ζ x`.
* The variable `n` of the post is a complex number `s`.
* Excluded points: the four values `ζ s`, `ζ (s - 2)`, `ζ (1 - s)`, `ζ (3 - s)` are nonzero (the
  exception named in the post), and `s` is not `0, 1, 2, 3`. These four points are the poles of
  one of the four zeta values (argument equal to `1`) and, for `s = 1, 2`, of the fractions. In
  Lean `riemannZeta 1` is a finite junk value and division by zero gives zero, so these
  hypotheses are exactly what makes every term of the formula meaningful; nothing else is
  excluded.
* Equivalent reformulation in the post (f(x) = f(1 - x)) is not stated separately.

Numeric check (mpmath, 30 digits): the residual is below 1e-30 at s = 4, 6, 3.7, -1,
0.3 + 1.7 i and -2.2 + 5.1 i.

Disclosure: the dump of the source page (ending April 2024) contains no answers to this
question; no answer was accepted there, and later answers were not available.
-/

namespace OMA.S_mo_409573

/-- The logarithmic derivative of the Riemann zeta function. -/
noncomputable def z (x : ℂ) : ℂ := deriv riemannZeta x / riemannZeta x

/-- The reflection identity for the logarithmic derivative of zeta. -/
theorem main : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → s ≠ 2 → s ≠ 3 →
    riemannZeta s ≠ 0 → riemannZeta (s - 2) ≠ 0 →
    riemannZeta (1 - s) ≠ 0 → riemannZeta (3 - s) ≠ 0 →
    z s - z (s - 2) + z (1 - s) - z (3 - s) + 1 / (s - 1) + 1 / (s - 2) = 0 := by
  sorry

end OMA.S_mo_409573
