import Mathlib

/-!
# Subgroup complemented by a double coset of a non-maximal subgroup

Source: https://mathoverflow.net/questions/414413
Credit: @zarnab222-dev

The source starts from the following fact: for a group G and a subgroup H, the action of G on G/H is
2-transitive if and only if H has only two double cosets in G, as follows:
for all g in G minus H, G = HgH union H. It then asks about a variant with a chain G > H > K.
This states that equivalence for every group G and subgroup H. Conventions: G/H is the space of left
cosets with the left multiplication action; 2-transitive means that any ordered pair of distinct
cosets can be moved to any other ordered pair of distinct cosets by a single element of G (so it holds
vacuously when G/H has one point); G = HgH union H is written as: every x in G lies in H or equals
h1 g h2 for some h1, h2 in H.
-/

namespace OMA.S_mo_414413

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G),
    (∀ a b c d : G ⧸ H, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d) ↔
      (∀ g : G, g ∉ H → ∀ x : G, x ∈ H ∨ ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = h₁ * g * h₂) := by
  sorry

end OMA.S_mo_414413
