import Mathlib

/-!
# Detecting membership in the union of the 2-local subgroups

Source: https://mathoverflow.net/questions/260270

The 2-local subgroups are the normalizers of nontrivial 2-subgroups. To test
whether an element lies in this union, it suffices to check the elementary
abelian 2-subgroups. Such a subgroup is characterized by having exponent two.
-/

namespace OMA.S_mo_260270

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (g : G),
      (∃ P : Subgroup G, P ≠ ⊥ ∧ IsPGroup 2 P ∧ g ∈ Subgroup.normalizer (P : Set G)) ↔
      (∃ E : Subgroup G, E ≠ ⊥ ∧ (∀ x ∈ E, x ^ 2 = 1) ∧
        g ∈ Subgroup.normalizer (E : Set G)) := by
  sorry

end OMA.S_mo_260270
