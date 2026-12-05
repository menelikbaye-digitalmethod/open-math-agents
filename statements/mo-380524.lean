import Mathlib
/-! # Products of involutions in exponent-four groups
In any group, if a and b are noncommuting involutions and their product has
fourth power 1, then ab has order exactly 4. This is the elementary dihedral
relation underlying the involution condition in the question.
Source: https://mathoverflow.net/questions/380524
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_380524
theorem main : ∀ (G : Type) [Group G] (a b : G),
  a^2=1 → b^2=1 → a*b ≠ b*a → (a*b)^4=1 → orderOf (a*b)=4 := by sorry
end OMA.S_mo_380524