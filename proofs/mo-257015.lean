import OMAStatements.S_mo_257015

namespace Mo257015Proof

open OMA.S_mo_257015

private lemma graph_of_decidable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graph (fun i j => decide (G.Adj i j)) = G := by
  ext i j
  simp only [graph, SimpleGraph.fromRel_adj, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact G.adj_symm h
  · intro h
    exact ⟨G.ne_of_adj h, Or.inl h⟩

private lemma card_commonNeighbors_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (i j : Fin n) :
    Fintype.card (G₁.commonNeighbors i j) = Fintype.card (G₂.commonNeighbors i j) := by
  subst h
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

private lemma degree_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (i : Fin n) :
    G₁.degree i = G₂.degree i := by
  subst h
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

end Mo257015Proof

open OMA.S_mo_257015 Mo257015Proof in
theorem OMA.solution : type_of% @OMA.S_mo_257015.main := by
  simp only [search, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hdeg, hadj, hnotadj⟩
    refine ⟨graph m, inferInstance, ?_⟩
    exact {
      card := Fintype.card_fin 3250
      regular := hdeg
      of_adj := fun i j hij => by
        rw [card_commonNeighbors_eq rfl]
        exact hadj i j hij
      of_not_adj := fun i j hne hna => by
        rw [card_commonNeighbors_eq rfl]
        exact hnotadj i j hne hna
    }
  · rintro ⟨G, hdec, hcard, hreg, hadj, hnotadj⟩
    let := hdec
    have hG := graph_of_decidable G
    refine ⟨fun i j => decide (G.Adj i j), ?_, ?_, ?_⟩
    · intro i
      rw [degree_eq_of_eq hG]
      exact hreg i
    · intro i j hij
      rw [card_commonNeighbors_eq hG]
      exact hadj i j (hG ▸ hij)
    · intro i j hne hna
      rw [card_commonNeighbors_eq hG]
      exact hnotadj hne (hG ▸ hna)
