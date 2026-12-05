import Mathlib

namespace OMA.S_mo_292842

/-- Levi decomposition and minimal parabolics.
Source: https://mathoverflow.net/questions/292842

Group-theoretic form using standard structure facts about rational parabolics:
`P₀ ≤ P` are the minimal and the larger parabolic, `M₀` is the fixed Levi of
`P₀`, `N₀` and `N` are their respective unipotent radicals, and `S ≤ M₀`
is a maximal split torus. `IsLevi` records the algebraic Levi subgroups of
`P`. We use existence of a Levi containing `S`, conjugacy of Levis by `N`,
and the absence of nonidentity elements of `N` centralizing `S`.
The conjugacy assumption has no requirement that the conjugating element
normalize `M₀` or `S`. The conclusion gives uniqueness and existence. -/
theorem main :
    ∀ (G : Type*) [Group G] (P₀ P M₀ N₀ N S : Subgroup G)
      (IsLevi : Subgroup G → Prop),
      P₀ ≤ P → M₀ ≤ P₀ → N₀ ≤ P₀ → N ≤ P → S ≤ M₀ →
      Disjoint M₀ N₀ →
      (∀ p : G, p ∈ P₀ → ∃ m ∈ M₀, ∃ n ∈ N₀, p = m * n) →
      (∀ p : G, p ∈ P → ∀ n : G, n ∈ N → p * n * p⁻¹ ∈ N) →
      (∀ L, IsLevi L → L ≤ P ∧ Disjoint L N ∧
        ∀ p : G, p ∈ P → ∃ l ∈ L, ∃ n ∈ N, p = l * n) →
      (∃ L, IsLevi L ∧ S ≤ L ∧ M₀ ≤ L) →
      (∀ K L, IsLevi K → IsLevi L → ∃ u ∈ N,
        ∀ x : G, x ∈ K ↔ u * x * u⁻¹ ∈ L) →
      Disjoint N (Subgroup.centralizer (S : Set G)) →
      ∃! L, IsLevi L ∧ M₀ ≤ L := by
  sorry

end OMA.S_mo_292842
