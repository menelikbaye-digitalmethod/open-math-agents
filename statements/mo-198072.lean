import Mathlib

/-! # Generalization of groups with non-connected prime graph
Source: https://mathoverflow.net/questions/198072

A structural characterization: every cyclic subgroup of order pq, with the
primes in opposite parts, has one of its prime-order subgroups central.
-/
namespace OMA.S_mo_198072

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (_ : ∃ a b : G, ¬ Commute a b)
      (π₁ π₂ : Set ℕ), Disjoint π₁ π₂ →
      π₁ ∪ π₂ = {p | Nat.Prime p ∧ p ∣ Nat.card G} →
      ((∀ a b : G, a ∉ Subgroup.center G → b ∉ Subgroup.center G →
        orderOf a ∈ π₁ → orderOf b ∈ π₂ → ¬ Commute a b) ↔
      (∀ (x : G) (p q : ℕ), p ∈ π₁ → q ∈ π₂ → orderOf x = p * q →
        x ^ p ∈ Subgroup.center G ∨ x ^ q ∈ Subgroup.center G)) := by
  sorry
end OMA.S_mo_198072
