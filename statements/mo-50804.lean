import Mathlib.Data.Real.Basic

/-!
# Deciding whether a given power series is modular or not

Source: https://mathoverflow.net/questions/50804
Credit: @yhay81

The source writes the degree 3 modular equation for the Jacobi modular invariant `λ(q)` as
`(α² + β² + 6αβ)² - 16αβ(4(1 + αβ) - 3(α + β))² = 0`, with `α = λ(q)`, `β = λ(q³)`, and states
that it "has a very simple rational parametrization"
`α = p(2+p)³/(1+2p)³`, `β = p³(2+p)/(1+2p)` (with `p` ranging over `[0, 1]`). The algebraic
part of that claim is stated here: for every real `p` with `1 + 2p ≠ 0` (in particular every
`p ∈ [0, 1]`), these `α` and `β` satisfy the equation.

Not stated here: that `α = λ(q)` and `β = λ(q³)` for a suitable `p = p(q)`, and the source's
question (whether the series `μ(q)` it lists is modular).
-/

namespace OMA.S_mo_50804

/-- The rational parametrization of the degree 3 modular equation. -/
theorem main :
    ∀ p : ℝ, 1 + 2 * p ≠ 0 →
      let α := p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3
      let β := p ^ 3 * (2 + p) / (1 + 2 * p)
      (α ^ 2 + β ^ 2 + 6 * α * β) ^ 2 - 16 * α * β * (4 * (1 + α * β) - 3 * (α + β)) ^ 2 = 0 := by
  sorry

end OMA.S_mo_50804
