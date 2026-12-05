import FormalConjectures.ErdosProblems.«151»

/-! Erdős 151: the clique-transversal square-root bound.
The existing two-case argument and its original first-solver credit are preserved.
This revision uses maximum independent-set cardinality directly in the covering step.
Original first solver: Genbox, upstream PR 7. Revision: science-prince.
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.sqrt_bound := by
  classical
  intro n G
  have bound (s) (hs : n.sqrt ≤ #s) (ht : G.IsCliqueTransversal sᶜ) :
      G.cliqueTransversalNumber ≤ n - n.sqrt :=
    le_trans (csInf_le' ⟨sᶜ, ht, rfl⟩) (by simpa [card_compl] using Nat.sub_le_sub_left hs n)
  by_cases hd : ∃ v, n.sqrt ≤ #(G.neighborFinset v)
  · obtain ⟨v, hv⟩ := hd
    refine bound _ hv fun t ht => by_contra fun h => ?_
    simp at h
    exact G.irrefl (h v (ht.1.2 (by simpa using ht.1.1.insert fun w hw _ => h w hw)
      (subset_insert v t) (by simp)))
  · push Not at hd
    obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
    refine bound s (by
      have := (card_le_card (s := univ) fun w _ => by
        by_contra hw
        simp at hw
        have := hs.2 (insert w s) (by
          simpa using hs.1.insert fun v hv _ => ⟨fun ha => (hw v hv).2 ha.symm, (hw v hv).2⟩)
        grind [card_insert_eq_ite]).trans
        (card_biUnion_le_card_mul _ _ _ fun v _ => (card_insert_le v _).trans (hd v))
      simp at this
      nlinarith [Nat.sqrt_le n]) fun t ht => ?_
    simp
    by_contra! h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 ht.2
    exact hs.1 (h a ha) (h b hb) hab (ht.1.1 ha hb hab)
