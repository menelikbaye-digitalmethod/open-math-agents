import FormalConjectures.ErdosProblems.«533»

/-! A vertex of at least average degree has a large neighborhood. A triangle
in that neighborhood would form a four-clique together with the vertex. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos533.erdos_533.variants.delta_four_eq_zero := by
  classical
  intro δ hδ
  refine ⟨2 * δ, by positivity, Nat.eventually_pos.mono fun n hn G hG he => ?_⟩
  obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, 2 * δ * n ≤ G.degree v :=
    exists_le_of_sum_le ⟨⟨0, hn⟩, mem_univ _⟩ (by
      simp [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
      linarith)
  exact ⟨G.neighborFinset v, hv,
    by simpa using hG.cliqueFreeOn.of_succ G (Set.mem_univ v)⟩
