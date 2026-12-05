import FormalConjectures.ErdosProblems.«110»

-- Problem: Erdős Problem 110 — de bruijn erdos
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/110.lean:89 (declaration Erdos110.erdos_110.variants.de_bruijn_erdos)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open SimpleGraph


theorem OMA.solution : type_of% @Erdos110.erdos_110.variants.de_bruijn_erdos := by
  intro V G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  let I : Finset V → G.Subgraph := fun s => (⊤ : G.Subgraph).induce (s : Set V)
  have hex : ∃ s : Finset V, ¬ (I s).coe.Colorable m := by
    by_contra! hc
    have : ¬ G.Colorable m := fun h => by simpa [hG] using h.chromaticNumber_le
    refine this (nonempty_hom_of_forall_finite_subgraph_hom fun G' hfin => ?_)
    exact (hc hfin.toFinset).some.comp (Subgraph.inclusion (by
      simpa [I] using Subgraph.le_induce_top_verts (G' := G')))
  obtain ⟨s, hs, hm⟩ := (InvImage.wf Finset.card wellFounded_lt).has_min _ hex
  have hmin (t : Finset V) (ht : t.card < s.card) : (I t).coe.Colorable m :=
    not_not.1 fun hc => hm t hc ht
  refine ⟨I s, by simp [I], le_antisymm ?_ ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact (hs (by
        have : IsEmpty (I ∅).verts := ⟨fun x => by simpa [I] using x.2⟩
        exact Colorable.of_isEmpty m)).elim
    obtain ⟨c⟩ := hmin _ (Finset.card_erase_lt_of_mem hv)
    have hverts (w : (I s).verts) (hw : (w : V) ≠ v) : (w : V) ∈ (I (s.erase v)).verts := by
      have := w.2
      simp only [I, Subgraph.induce_verts, Finset.mem_coe] at this ⊢
      exact Finset.mem_erase.mpr ⟨hw, this⟩
    let f : (I s).verts → Fin (m + 1) := fun w =>
      if h : (w : V) = v then Fin.last m else Fin.castSucc (c ⟨w, hverts w h⟩)
    have hcol : (I s).coe.Colorable (m + 1) := by
      refine ⟨Coloring.mk f fun {a b} hab => ?_⟩
      have hab' : G.Adj a b := hab.2.2
      dsimp [f]
      split_ifs with ha hb hb
      · exact ((G.ne_of_adj hab') (ha.trans hb.symm)).elim
      · exact (Fin.castSucc_lt_last _).ne'
      · exact (Fin.castSucc_lt_last _).ne
      · exact fun h => c.valid (v := ⟨a, hverts a ha⟩) (w := ⟨b, hverts b hb⟩)
          ⟨hverts a ha, hverts b hb, hab'⟩ (Fin.castSucc_injective _ h)
    exact_mod_cast hcol.chromaticNumber_le
  · exact_mod_cast Order.add_one_le_of_lt (lt_chromaticNumber_iff_not_colorable.mpr hs)
