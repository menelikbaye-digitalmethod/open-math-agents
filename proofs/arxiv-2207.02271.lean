import OMAStatements.S_arxiv_2207_02271

open OMA.S_arxiv_2207_02271

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02271.main := by
  intro m; refine ⟨?_, ?_⟩
  · intro V _ G ⟨_, hdeg, hmatch⟩
    let M : G.Subgraph := { verts := {v | ∃ w, G.Adj v w}, Adj := G.Adj, adj_sub := id, edge_vert := fun h => ⟨_, h⟩, symm := G.symm }
    have heq : M.edgeSet = G.edgeSet := Set.ext fun e => Sym2.ind (fun _ _ => Iff.rfl) e
    rw [← heq]; exact hmatch M fun v ⟨w, hvw⟩ => ⟨w, hvw, fun u hvu => hdeg v u w hvu hvw⟩
  · let G : SimpleGraph (Fin m × Bool) :=
      { Adj := fun x y => x.1 = y.1 ∧ x.2 ≠ y.2, symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h => h.2 rfl⟩ }
    let f : Fin m → Sym2 (Fin m × Bool) := fun i => s((i, false), (i, true))
    have hfinj : Function.Injective f := fun i j hij => by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (Prod.mk.inj h1).1
      · exact Bool.noConfusion (Prod.mk.inj h1).2
    have hedges : G.edgeSet = f '' Set.univ := by
      ext e; induction e using Sym2.ind with | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_image, Set.mem_univ, true_and]
        refine ⟨fun ⟨h1, h2⟩ => ⟨x.1, ?_⟩, fun ⟨i, hi⟩ => ?_⟩
        · cases hx : x.2 <;> cases hy : y.2
          · exact False.elim (h2 (hx.trans hy.symm))
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext rfl hx.symm, Prod.ext h1 hy.symm⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext h1 hy.symm, Prod.ext rfl hx.symm⟩)
          · exact False.elim (h2 (hx.trans hy.symm))
        · rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by simp⟩
    have hcard : G.edgeSet.ncard = m := by
      rw [hedges, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hdeg : ∀ v a b, G.Adj v a → G.Adj v b → a = b := fun v a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
      Prod.ext (ha1.symm.trans hb1) (by cases hv : v.2 <;> cases ha : a.2 <;> cases hb : b.2 <;> simp_all)
    refine ⟨G, ⟨fun t ht => ?_, hdeg, fun M _ => (Set.ncard_le_ncard M.edgeSet_subset).trans_eq hcard⟩, hcard⟩
    rcases Finset.card_eq_three.mp ht.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact hbc (hdeg a b c (ht.isClique (by simp) (by simp) hab) (ht.isClique (by simp) (by simp) hac))
