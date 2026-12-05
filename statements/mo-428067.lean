import Mathlib

/-!
# Counting powers and roots in finite groups of prime exponent

Source: https://mathoverflow.net/questions/428067 (GA316).

The question asks for an explicit count for some classes of finite groups.
Here the class is all finite groups satisfying the identity x^p = 1 for
a fixed prime p, including the noncommutative ones. The identity is comparable
by powers to every element. For any other element the count is p.
-/
namespace OMA.S_mo_428067

def powerNeighbors {G : Type*} [Group G] (a : G) : Set G :=
  {b | b ∈ Subgroup.zpowers a ∨ a ∈ Subgroup.zpowers b}

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ),
    Nat.Prime p → (∀ g : G, g ^ p = 1) → ∀ a : G,
    (a = 1 → (powerNeighbors a).ncard = Nat.card G) ∧
    (a ≠ 1 → (powerNeighbors a).ncard = p) := by
  sorry

end OMA.S_mo_428067
