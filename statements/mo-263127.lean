import Mathlib

/-!
# A real root locus for a pair of complex polynomials

For the question's Q₁(z) = z² and Q₂(z) = 1, the real axis contains
all roots of both polynomials. For every real t, it also contains every
root of Qₜ(z) = z² - t². We formalize these assertions over ℂ.

Source: https://mathoverflow.net/questions/263127
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_263127

theorem main : ∀ t z : ℂ, t.im = 0 → z ^ 2 - t ^ 2 = 0 → z.im = 0 := by sorry

end OMA.S_mo_263127