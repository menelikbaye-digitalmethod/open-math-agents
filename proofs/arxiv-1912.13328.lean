import OMAStatements.S_arxiv_1912_13328

/-!
Proof of the main theorem of arXiv:1912.13328 (r = 3 case of its Theorem 2), following the
paper's greedy procedure: pick a remaining vertex v, put it in X, delete its colour class and its
remaining neighbourhood. The colour class and the neighbourhood are both independent (the
latter because the graph is triangle-free), so the deleted pieces give a proper colouring of the
graph with 2 |X| colours, whence chi ≤ 2 |X|.
-/

namespace OMA.P_arxiv_1912_13328

open OMA.S_arxiv_1912_13328

theorem greedy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (h3 : G.CliqueFree 3) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ W : Finset V, ∃ S : Finset V, S ⊆ W ∧ G.IsIndepSet (S : Set V) ∧
      Set.InjOn c (S : Set V) ∧ ∃ f : V → ℕ, (∀ v ∈ W, f v < 2 * S.card) ∧
        ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → f u ≠ f v := by
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with hW | ⟨v, hv⟩
    · subst hW
      exact ⟨∅, subset_refl _, by simp [SimpleGraph.IsIndepSet], by simp, fun _ => 0,
        by simp, by simp⟩
    · set W' := W.filter (fun u => c u ≠ c v ∧ ¬ G.Adj v u) with hW'
      have hsub : W' ⊂ W := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have : v ∈ W' := heq ▸ hv
        simp [hW'] at this
      obtain ⟨S', hS'W, hind, hinj, f', hf'lt, hf'⟩ := ih W' hsub
      have hvS' : v ∉ S' := by
        intro h
        have := hS'W h
        simp [hW'] at this
      have hmem : ∀ u ∈ S', u ∈ W ∧ c u ≠ c v ∧ ¬ G.Adj v u := by
        intro u hu
        have := hS'W hu
        simp only [hW', Finset.mem_filter] at this
        exact this
      refine ⟨insert v S', ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hv
        · exact (hmem u hu).1
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact (hmem y hy).2.2
        · exact fun h => (hmem x hx).2.2 h.symm
        · exact hind hx hy hxy
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact absurd hxy.symm (hmem y hy).2.1
        · exact absurd hxy (hmem x hx).2.1
        · exact hinj hx hy hxy
      · refine ⟨fun u => if c u = c v then 0 else if G.Adj v u then 1 else f' u + 2, ?_, ?_⟩
        · intro u hu
          rw [Finset.card_insert_of_notMem hvS']
          by_cases h1 : c u = c v
          · simp [h1]
          · by_cases h2 : G.Adj v u
            · simp only [h1, h2, if_true, if_false]
              omega
            · have huW' : u ∈ W' := by simp [hW', hu, h1, h2]
              have := hf'lt u huW'
              simp only [h1, h2, if_false]
              omega
        · intro x hx y hy hxy
          by_cases hx1 : c x = c v
          · by_cases hy1 : c y = c v
            · exact absurd (hx1.trans hy1.symm) (hc x y hxy)
            · simp only [hx1, hy1, if_true, if_false]
              split_ifs <;> omega
          · by_cases hy1 : c y = c v
            · simp only [hx1, hy1, if_true, if_false]
              split_ifs <;> omega
            · by_cases hx2 : G.Adj v x
              · by_cases hy2 : G.Adj v y
                · exfalso
                  have hxv : x ≠ v := fun h => by subst h; exact hx1 rfl
                  have hyv : y ≠ v := fun h => by subst h; exact hy1 rfl
                  apply h3 {v, x, y}
                  rw [SimpleGraph.is3Clique_triple_iff]
                  exact ⟨hx2, hy2, hxy⟩
                · simp only [hx1, hy1, hx2, hy2, if_true, if_false]
                  omega
              · by_cases hy2 : G.Adj v y
                · simp only [hx1, hy1, hx2, hy2, if_true, if_false]
                  omega
                · have hxW' : x ∈ W' := by simp [hW', hx, hx1, hx2]
                  have hyW' : y ∈ W' := by simp [hW', hy, hy1, hy2]
                  have := hf' x hxW' y hyW' hxy
                  simp only [hx1, hy1, hx2, hy2, if_false]
                  omega

theorem main_proof :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (χ : ℕ),
      G.CliqueFree 3 → (∀ u v, G.Adj u v → c u ≠ c v) → G.chromaticNumber = χ →
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ Set.InjOn c (S : Set V) ∧
        (χ + 1) / 2 ≤ S.card := by
  intro V _ G c χ h3 hc hχ
  classical
  obtain ⟨S, -, hind, hinj, f, hflt, hf⟩ := greedy G c h3 hc Finset.univ
  refine ⟨S, hind, hinj, ?_⟩
  have hcol : G.Colorable (2 * S.card) :=
    ⟨SimpleGraph.Coloring.mk (fun v => (⟨f v, hflt v (Finset.mem_univ v)⟩ : Fin (2 * S.card)))
      (fun {u v} huv h => hf u (Finset.mem_univ u) v (Finset.mem_univ v) huv
        (congrArg Fin.val h))⟩
  have hle := hcol.chromaticNumber_le
  rw [hχ] at hle
  have : χ ≤ 2 * S.card := by exact_mod_cast hle
  omega

end OMA.P_arxiv_1912_13328

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_13328.main :=
  OMA.P_arxiv_1912_13328.main_proof
