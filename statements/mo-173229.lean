import Mathlib

namespace OMA.S_mo_173229

/-- MathOverflow 173229 asks for a proof of the result cited on page 26 of
*Valuations and Dynamics*. We index the negative block by the magnitude of
its exponent, so the term at index `j` uses the coefficient at `-j`. -/
theorem main : ∀ ξ : ℂ, IsAlgebraic ℚ ξ → (∀ m : ℕ, 0 < m → ξ ^ m ≠ 1) →
    ∃ n₀ : ℕ, ∀ n N : ℕ, n₀ ≤ n → n ≤ N →
      ∀ c : ℤ → ℤ, (∀ j, |c j| ≤ |j| ^ 20) → ∀ β : ℂ,
      β = ∑ j ∈ Finset.Icc n (n ^ 2), (c (-(j : ℤ)) : ℂ) * (ξ⁻¹) ^ j →
      β = ∑ j ∈ Finset.Icc n N, (c (j : ℤ) : ℂ) * ξ ^ j →
      β = 0 := by
  sorry

end OMA.S_mo_173229
