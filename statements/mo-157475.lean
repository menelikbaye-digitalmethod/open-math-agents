import Mathlib

/-!
# Prove that there exists n such that f^(n) has at least n+1 zeros on (-1,1)

Source: https://mathoverflow.net/questions/157475
Credit: @JeremyDevs

Question (MathOverflow 157475, 2014). Let `f ∈ C^∞(ℝ, ℝ)` be such that `f(x) = 0` on
`ℝ ∖ (-1, 1)`. Prove that there exists `n ∈ ℕ` such that `f^{(n)}` has at least `n + 1` zeros
on `(-1, 1)`. (An oral exercise of ENS Paris, 2011; the asker has a proof and asks for a more
conceptual one.)

`main` states the claim.

Conventions:
* Smoothness is `∀ m : ℕ, ContDiff ℝ m f`; `f^{(n)}` is `iteratedDeriv n f`.
* `f^{(n)}` has at least `n + 1` zeros on `(-1, 1)` is rendered as: there is a finite set of
  `n + 1` points of `(-1, 1)` at which `f^{(n)}` vanishes.
-/

namespace OMA.S_mo_157475

/-- A smooth function vanishing outside `(-1,1)` has some derivative `f^{(n)}` with at least
`n + 1` zeros in `(-1,1)`. -/
theorem main : ∀ f : ℝ → ℝ, (∀ m : ℕ, ContDiff ℝ m f) →
    (∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → f x = 0) →
    ∃ (n : ℕ) (s : Finset ℝ), s.card = n + 1 ∧
      ∀ x ∈ s, x ∈ Set.Ioo (-1 : ℝ) 1 ∧ iteratedDeriv n f x = 0 := by
  sorry

end OMA.S_mo_157475
