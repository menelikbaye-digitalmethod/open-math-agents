import FormalConjectures.ErdosProblems.«151»

/-!
The complement of an independent set meets every clique containing an edge.
Adapted from the merged Left to Solve proof, originally credited to Genbox,
using the version shortened by MMexicann at commit 8da583074d0.
Licensed under the Apache License, Version 2.0.
-/

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.cliqueFree_three := λ n G g => by
  have ⟨I, i, r⟩ := (Nat.sSup_mem ⟨0, λ _ _ => ⟨∅, by simp, rfl⟩⟩
    ⟨_, λ _ h => let ⟨s, i⟩ := h G g; i.2 ▸ s.card_le_univ⟩ :
    Erdos151.H n ∈ _) G g
  refine Nat.sInf_le ⟨Iᶜ, λ t ⟨⟨c, _⟩, d⟩ => ?_, by simp [I.card_compl, r]; rfl⟩
  -- If a clique missed the complement, two distinct vertices in it would belong to I.
  simp [Set.Pairwise] at i c ⊢
  grind only [Finset.one_lt_card]
