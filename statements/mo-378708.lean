import Mathlib

/-!
# Weighted point sum on a centered quadratic curve

For the question's ellipse with s = t = 0, its integer points are invariant
under (X,Y) ↦ (-X,-Y), so the sum of αX + βY over them is zero. The theorem
uses any finite set containing exactly the integer zeros of the centered
quadratic equation; it does not assert finiteness of that set.

Source: https://mathoverflow.net/questions/378708
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_378708

theorem main : ∀ p q r u α β : ℤ, ∀ s : Finset (ℤ × ℤ),
    (∀ v : ℤ × ℤ, v ∈ s ↔ p * v.1 ^ 2 + q * v.1 * v.2 + r * v.2 ^ 2 + u = 0) →
    (∑ v ∈ s, (α * v.1 + β * v.2)) = 0 := by sorry

end OMA.S_mo_378708