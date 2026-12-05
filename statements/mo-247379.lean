import Mathlib

/-!
# Homogeneous polynomials satisfying the Plücker relation

Source: https://mathoverflow.net/questions/247379
Credit: @petepp2

Let `S₁₂, S₁₃, S₁₄, S₂₃, S₂₄, S₃₄ ∈ ℂ[x₀, x₁, x₂, x₃]` be nonzero homogeneous polynomials of
degrees `d_{ij}` with `S₁₂ S₃₄ - S₁₃ S₂₄ + S₁₄ S₂₃ = 0` and no common zero in `ℂ⁴ \ {0}`. Suppose
`d := d₁₂ + d₃₄ = d₁₃ + d₂₄ = d₁₄ + d₂₃`. The poser derived, via vector bundles on `ℙ³`, that
`d` divides `d₁₂ d₁₃ d₁₄`, and asks whether this is correct.

We state this claim.
-/

namespace OMA.S_mo_247379

open MvPolynomial

/-- MathOverflow 247379: the degree divisibility holds for such solutions of the Plücker
relation. -/
theorem main : ∀ (S : Fin 6 → MvPolynomial (Fin 4) ℂ) (dg : Fin 6 → ℕ),
    (∀ i, S i ≠ 0 ∧ (S i).IsHomogeneous (dg i)) →
    S 0 * S 5 - S 1 * S 4 + S 2 * S 3 = 0 →
    (∀ x : Fin 4 → ℂ, x ≠ 0 → ∃ i, eval x (S i) ≠ 0) →
    dg 0 + dg 5 = dg 1 + dg 4 → dg 0 + dg 5 = dg 2 + dg 3 →
    dg 0 + dg 5 ∣ dg 0 * dg 1 * dg 2 := by
  sorry

end OMA.S_mo_247379
