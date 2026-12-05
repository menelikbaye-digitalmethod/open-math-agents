import FormalConjectures.ErdosProblems.«1008»

/-! Pigeonhole proof. For each right vertex `b` choose one neighbor `m b` (if there is any). Send the edge `(a, b)`
to `b` if `a = m b`, and to the pair `{a, m b}` otherwise. With more than `n ^ 2 + n.choose 2` edges two edges have
the same image, which must be a pair; the edges then have distinct right ends with two common neighbors, and the
walk through these four vertices is a four-cycle.

Reused from the incumbent proof: the idea that pairs of left vertices are charged to right vertices and that a pair
charged twice gives a four-cycle; the bound `n ^ 2 + n.choose 2` as one unit per right vertex plus one per pair; and
the edge count of the complete bipartite graph via `edgeSet_completeBipartiteGraph` and
`Set.ncard_range_of_injective`. New: the direct pigeonhole map in place of the degree sum and binomial double
count, transferring edges to pairs by a preimage, and the cycle as a closed walk. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos1008.erdos_1008.variants.folkman := fun n ↦ by
  classical
  have g : (fun x : Fin n × Fin (n ^ 2) ↦ s(Sum.inl x.1, Sum.inr x.2)).Injective := by
    grind [Function.Injective]
  refine ⟨by simp [edgeSet_completeBipartiteGraph, Set.ncard_range_of_injective g, ← pow_succ'], fun H i h ↦ ?_⟩
  rw [← Set.ncard_preimage_of_injective_subset_range g (edgeSet_completeBipartiteGraph ▸ edgeSet_mono i)] at h
  let p b a := H.Adj (.inl a) (.inr b)
  let m b := @Classical.epsilon _ ⟨@Fin.modNat (n ^ 1) n b⟩ (p b)
  have r {a b} (k : p b a) : p b (m b) := Classical.epsilon_spec ⟨a, k⟩
  have ⟨(a, b), (k : p b a), (c, d), (l : p d c), e, q⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to
    (t := SetLike.coe (univ.disjSum (powersetCard 2 univ)))
    (h.trans_eq' (by simp))
    (f := fun x ↦ if x.1 = m x.2 then Sum.inl x.2 else Sum.inr {x.1, m x.2})
    (fun x _ ↦ by split_ifs <;> simp [*])
  have ⟨x, y, z, w⟩ : a ≠ m b ∧ b ≠ d ∧ p d a ∧ p d (m b) := by
    grind [coe_inj, coe_pair, Set.pair_eq_pair_iff]
  exact (cycleGraph_isContained_iff (by decide)).2 ⟨_, .cons k (.cons (.symm (r k)) (.cons w (.cons (.symm z) .nil))), by simp [Walk.cons_isCycle_iff, *, x.symm], rfl⟩
