import Mathlib

/-!
# A quartic identity for abc-triples of polynomial origin

Source: https://mathoverflow.net/questions/148780
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question states the identity `f₁ + f = (x + y + z)^4` for an explicit quartic `f` and an
auxiliary form `f₁`. As printed, `f₁ = 4 (4x + z) z³` is a typo: the expansion of `(x+y+z)^4`
minus `f` is `(4x + z) z³` (this also reproduces the question's numerical triples, e.g.
`1876833 = 1419857 + 456976`). We formalize the CORRECTED `f₁ = (4x + z) z³`.
Formalized: (1) the identity `f₁ + f = (x + y + z)^4` for all integers `x y z`; (2) the explicit
values of `(f₁, f, f₁ + f)` at the question's sample points `(-8,13,-31)`, `(-3,26,-10)`,
`(-15,23,-10)`. NOT formalized: the abc-quality claims, the gcd/powerful-number conditions, and
the open questions about infinitely many such triples.
-/

namespace OMA.S_mo_148780

def f₁ (x z : ℤ) : ℤ := (4 * x + z) * z ^ 3

def f (x y z : ℤ) : ℤ :=
  x ^ 4 + 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 + y ^ 4 + 4 * x ^ 3 * z
    + 12 * x ^ 2 * y * z + 12 * x * y ^ 2 * z + 4 * y ^ 3 * z + 6 * x ^ 2 * z ^ 2
    + 12 * x * y * z ^ 2 + 6 * y ^ 2 * z ^ 2 + 4 * y * z ^ 3

theorem main : (∀ x y z : ℤ, f₁ x z + f x y z = (x + y + z) ^ 4) ∧
    (f₁ (-8) (-31) = 1876833 ∧ f (-8) 13 (-31) = -1419857 ∧ (-8 + 13 + -31 : ℤ) ^ 4 = 456976) ∧
    (f₁ (-3) (-10) = 22000 ∧ f (-3) 26 (-10) = 6561 ∧ (-3 + 26 + -10 : ℤ) ^ 4 = 28561) ∧
    (f₁ (-15) (-10) = 70000 ∧ f (-15) 23 (-10) = -69984 ∧ (-15 + 23 + -10 : ℤ) ^ 4 = 16) := by
  sorry

end OMA.S_mo_148780
