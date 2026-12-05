import Mathlib

/-!
# Kaplansky's zero divisor conjecture for residually finite groups

Source: https://mathoverflow.net/questions/203667
Credit: @petepp2

Kaplansky's zero divisor conjecture states that the group algebra `K[G]` has no zero divisors for
every field `K` and every torsion-free group `G`. Does it hold whenever `G` is torsion-free and
residually finite? We state the positive answer.
-/

namespace OMA.S_mo_203667

/-- MathOverflow 203667: for a torsion-free residually finite group `G` and a field `K`, the group
algebra `K[G]` has no zero divisors. -/
theorem main : ∀ (G : Type) [Group G], (∀ g : G, g ≠ 1 → orderOf g = 0) →
    (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.index ≠ 0 ∧ g ∉ N) →
    ∀ (K : Type) [Field K], ∀ a b : MonoidAlgebra K G, a * b = 0 → a = 0 ∨ b = 0 := by
  sorry

end OMA.S_mo_203667
