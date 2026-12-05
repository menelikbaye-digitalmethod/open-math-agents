import Mathlib

/-!
# Infinitely many Gaussian primes along lines that contain at least one?

Source: https://mathoverflow.net/questions/91692
Credit: @jarrettbranch

The question: *Suppose L is a horizontal or vertical line in the argand plane passing through a
Gaussian prime. Are there infinitely many Gaussian primes on L?*

Conventions:
* Gaussian integers are `GaussianInt = ℤ[i]` (`⟨a, b⟩` is `a + bi`), and a Gaussian prime is a
  `Prime` element of `ℤ[i]`. A vertical line is `{a + ki : k ∈ ℤ}`, and a horizontal line is
  `{k + bi : k ∈ ℤ}`.
* `main` states the affirmative answer for both kinds of lines.
-/

namespace OMA.S_mo_91692

/-- The question of mo-91692, in the affirmative: every horizontal or vertical line through a
Gaussian prime contains infinitely many Gaussian primes. -/
theorem main : ∀ a b : ℤ, Prime (⟨a, b⟩ : GaussianInt) →
    {k : ℤ | Prime (⟨a, k⟩ : GaussianInt)}.Infinite ∧ {k : ℤ | Prime (⟨k, b⟩ : GaussianInt)}.Infinite := by
  sorry

end OMA.S_mo_91692
