import Mathlib
/-! # Hereditarily finitely presented groups
Source: https://mathoverflow.net/questions/447887
A necessary condition for hereditary finite presentability is the ascending chain condition on subgroups.
-/
namespace OMA.S_mo_447887
 theorem main : ∀ (G : Type) [Group G],
    (∀ H : Subgroup G, Group.IsFinitelyPresented H) →
    ∀ c : ℕ → Subgroup G, Monotone c →
      ∃ N : ℕ, ∀ n, N ≤ n → c n = c N := by sorry
end OMA.S_mo_447887
