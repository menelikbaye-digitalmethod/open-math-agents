import Mathlib

/-!
# Irrational values of the derivative of the Riemann zeta function

Source: https://mathoverflow.net/questions/343425 (user142929)
Credit: @jade-42
-/

namespace OMA.S_mo_343425

/-- The real values taken by the complex derivative of ζ at integers k ≥ 2. -/
def derivativeValues : Set ℝ :=
  {x | ∃ k : ℕ, 2 ≤ k ∧ deriv riemannZeta (k : ℂ) = (x : ℂ)}

/-- The source's property W_l counts distinct irrational values in s. -/
def hasIrrationalValues (s : Set ℝ) (l : ℕ) : Prop :=
  l ≤ (s ∩ {x : ℝ | Irrational x}).encard

theorem main :
    ∃ s ⊆ derivativeValues, 2 ≤ s.encard ∧
      ∃ l : ℕ, 1 ≤ l ∧ hasIrrationalValues s l := by
  sorry

end OMA.S_mo_343425
