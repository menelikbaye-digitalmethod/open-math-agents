import FormalConjectures.ErdosProblems.«1111»

/-!
Proof of Erdős Problem 1111 (`three_three` variant):
every finite triangle-free graph with chromatic number at least 8 contains
anticomplete vertex sets `A` and `B`, each inducing a subgraph of chromatic number at least 3.
-/

open SimpleGraph Sum in
theorem OMA.solution : type_of% @Erdos1111.erdos_1111.variants.three_three := by
  classical
  intro V _ G hG hT
  have hG := (le_chromaticNumber_iff_colorable (n := 8)).1 hG
  have hex : ∃ k u, ∃ w : G.Walk u u, w.length = k ∧ Odd w.length := by
    simpa [two_colorable_iff_forall_loop_even] using hG 2
  obtain ⟨_, p, hp, hodd⟩ := Nat.find_spec hex
  let k := p.length
  have hmem {n} (hn : n ≤ k) : ∃ i < k, p.getVert i = p.getVert n :=
    hn.eq_or_lt.elim (fun h => ⟨0, hodd.pos, by simp [h, k]⟩) (⟨n, ·, rfl⟩)
  set N : Set V := {v | ∃ i < k, G.Adj v (p.getVert i)}
  exact ⟨p.getVert '' Set.Iio k, Nᶜ,
    ⟨Set.disjoint_left.2 fun _ ⟨i, hi, h⟩ hb =>
      let ⟨j, hj, e⟩ := hmem hi; hb ⟨j, hj, h ▸ e ▸ p.adj_getVert_succ hi⟩,
     fun _ ⟨i, hi, h⟩ _ hb hab => hb ⟨i, hi, h ▸ hab.symm⟩⟩,
    (p.induce _ fun _ hv =>
      let ⟨_, e, hn⟩ := p.mem_support_iff_exists_getVert.1 hv; e ▸ hmem hn).three_le_chromaticNumber_of_odd_loop
      (by rwa [← Walk.length_map (Embedding.induce _).toHom, p.map_induce]),
    le_chromaticNumber_iff_coloring.2 fun m C2 => by
      let f i : Fin 5 := ⟨if i < 3 then i + 2 else i % 2, by split_ifs <;> omega⟩
      have := hG _ (Coloring.mk
        (fun v => if h : v ∈ N then inl (f h.choose) else inr (C2 ⟨v, h⟩)) fun {v w} hvw => by
          split_ifs with hv hw <;> simp [f]
          · intro hcol
            wlog hle : hv.choose ≤ hw.choose generalizing v w
            · exact this hvw.symm hw hv hcol.symm (by omega)
            have ⟨_, hvi⟩ := hv.choose_spec
            have ⟨_, hwj⟩ := hw.choose_spec
            rcases hle.eq_or_lt with h | h
            · exact hT _ (is3Clique_triple_iff.2 ⟨hvw, hvi, h ▸ hwj⟩)
            · split_ifs at hcol <;> try omega
              refine Nat.find_min hex ?_ ⟨_, .cons hwj.symm (.cons hvw.symm (.cons
                (by simpa [h.le] using hvi) ((p.take hw.choose).drop hv.choose))),
                rfl, by simp [Nat.odd_iff]; omega⟩
              simp [← hp]; omega
          · exact C2.valid hvw).colorable
      simp at this ⊢
      omega⟩
