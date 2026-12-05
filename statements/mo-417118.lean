import Mathlib

/-!
# Mean value theorem for Dirichlet series with `c₁ = 2π`

Source: https://mathoverflow.net/questions/417118

For complex coefficients `a n`, a mean value theorem is an inequality
`∫₀ᵀ |∑ₙ aₙ n^(-it)|² dt ≤ ∑ₙ (c₀ T + c₁ n + c₂) |aₙ|²`
holding for all `T` and all coefficient sequences, with constants `c₀, c₁, c₂`.
Montgomery and Vaughan proved it with `c₀ = 1`, `c₁ = O(1)`, `c₂ = 0`. The question
(second bullet) asks: can one prove such an inequality with `c₁ = 2π`, at the cost of
allowing `c₀` to be larger than `1`?

This is a yes/no question, so `main` states the positive answer: there are real constants
`c₀` and `c₂` such that for every `T > 0`, every `N`, and all coefficients `a : ℕ → ℂ`,
`∫₀ᵀ |∑_{n=1}^N aₙ n^(-it)|² dt ≤ ∑_{n=1}^N (c₀ T + 2π n + c₂) |aₙ|²`.
(A refutation would be filed as a disproof.) The first bullet of the question (whether
Preissmann's constant is the record) is a soft question and is not formalized.

Conventions: the Dirichlet polynomial is a finite sum over `1 ≤ n ≤ N` (the standard
setting; the case of infinite sums with `∑ n |aₙ|² < ∞` follows from it by an `L²`
limiting argument, the series not converging pointwise in general). The term `n^(-it)` is
the complex power `(n : ℂ) ^ (-(t * I))` of the positive real `n`. The constants `c₀, c₂`
are arbitrary reals, independent of `T`, `N` and `a`.
-/

namespace OMA.S_mo_417118

open Complex

theorem main : ∃ c₀ c₂ : ℝ, ∀ T : ℝ, 0 < T → ∀ (N : ℕ) (a : ℕ → ℂ),
    ∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, (c₀ * T + 2 * Real.pi * n + c₂) * ‖a n‖ ^ 2 := by
  sorry

end OMA.S_mo_417118
