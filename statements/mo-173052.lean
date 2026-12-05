import Mathlib

/-!
# Joint and marginal maximum likelihood with a latent variable

Even with two observations, two hidden states and two possible parameters, maximizing the complete-data likelihood can select the unique loser under marginal likelihood. The observed value in the example is true.

Source: https://mathoverflow.net/questions/173052
Credit: @marcusbuffett
-/

namespace OMA.S_mo_173052

theorem main : ∃ p : Bool → Bool → Bool → ℚ,
    (∀ θ x z, 0 ≤ p θ x z) ∧ (∀ θ, ∑ x, ∑ z, p θ x z = 1) ∧
    (∀ θ z, (θ, z) ≠ (true, true) → p θ true z < p true true true) ∧
    (∑ z, p true true z) < ∑ z, p false true z := by sorry

end OMA.S_mo_173052
