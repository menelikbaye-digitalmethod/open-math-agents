import Mathlib

/-!
# The presented group has trivial abelianization

Source: https://mathoverflow.net/questions/513707
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

In an additive abelian target, the first, second, sixth, and seventh
relators impose the four exponent-sum equations below. These already
force the images of all four generators to vanish.
-/

namespace OMA.S_mo_513707

theorem main : ∀ {G : Type*} [AddCommGroup G] (a b c d : G) (h₁ : -a+b = 0) (h₂ : -(3:ℤ) • b+c+d = 0) (h₆ : (2:ℤ) • a-(3:ℤ) • b+(2:ℤ) • c = 0) (h₇ : a-(2:ℤ) • b+c = 0),
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  sorry

end OMA.S_mo_513707
