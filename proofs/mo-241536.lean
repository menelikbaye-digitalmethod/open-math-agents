import OMAStatements.S_mo_241536

open OMA.S_mo_241536

private def rotate (n : ℕ) : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨a, b, c⟩; rfl

/-- A clique times an equipartite graph with the same number of parts
and vertices per part. Rotating the three coordinates gives the isomorphism. -/
private def productIso (n : ℕ) :
    (StrongProduct (⊤ : SimpleGraph (Fin n)) (SimpleGraph.completeEquipartiteGraph n n))ᶜ ≃g
      StrongProduct (⊤ : SimpleGraph (Fin n))ᶜ (SimpleGraph.completeEquipartiteGraph n n) where
  toEquiv := rotate n
  map_rel_iff' := by
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [rotate, Equiv.coe_fn_mk, StrongProduct, SimpleGraph.compl_adj,
      SimpleGraph.top_adj, SimpleGraph.completeEquipartiteGraph_adj, ne_eq, Prod.mk.injEq]
    tauto

theorem OMA.solution : type_of% @OMA.S_mo_241536.main := by
  intro N
  let n := N + 2
  let a : Fin n := ⟨0, by dsimp [n]; omega⟩
  let b : Fin n := ⟨1, by dsimp [n]; omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [a, b] at this
  refine ⟨Fin n, Fin n × Fin n, inferInstance, inferInstance, ⊤,
    SimpleGraph.completeEquipartiteGraph n n, ?_, ?_, ?_, ⟨productIso n⟩⟩
  · exact lt_of_lt_of_le (show N < Fintype.card (Fin n) by simp [n]) (le_max_left _ _)
  · exact ⟨a, b, by simpa only [SimpleGraph.top_adj] using hab⟩
  · exact ⟨(a, a), (b, a), by simpa only [SimpleGraph.completeEquipartiteGraph_adj] using hab⟩
