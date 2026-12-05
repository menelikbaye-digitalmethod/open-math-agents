import FormalConjectures.WrittenOnTheWallII.GraphConjecture6

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture6.conjecture6 := by
  classical
  intro α _ _ _ G _ hG
  let RD (D : Finset α) (a b : α) : Prop := a ∈ D ∧ b ∈ D ∧ G.Adj a b
  let IsCDS (D : Finset α) : Prop :=
    D.Nonempty ∧ (∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen (RD D) x y) ∧ ∀ w ∉ D, ∃ d ∈ D, G.Adj w d
  have hls (D : Finset α) (hD : IsCDS D) : (Fintype.card α : ℝ) - D.card ≤ Ls G := by
    obtain ⟨⟨d0, hd0⟩, hconn, hdom⟩ := hD
    choose! f hfD hfadj using hdom
    let H : SimpleGraph α := SimpleGraph.fromRel fun x y => (x ∈ D ∧ y ∈ D ∧ G.Adj x y) ∨ (x ∉ D ∧ y = f x)
    have hHG : H ≤ G := fun x y h => by
      obtain ⟨_, (⟨_, _, h⟩ | ⟨hx, rfl⟩) | (⟨_, _, h⟩ | ⟨hy, rfl⟩)⟩ := (fromRel_adj ..).mp h
      · exact h
      · exact hfadj x hx
      · exact h.symm
      · exact (hfadj y hy).symm
    have hreachD (x) (hx : x ∈ D) : H.Reachable d0 x := by
      rw [reachable_iff_reflTransGen]
      exact Relation.ReflTransGen.mono
        (fun _ _ hz => (fromRel_adj ..).mpr ⟨G.ne_of_adj hz.2.2, Or.inl (Or.inl hz)⟩) d0 x (hconn d0 hd0 x hx)
    have hHconn : H.Connected := by
      have hpre (x) : H.Reachable d0 x :=
        if hx : x ∈ D then hreachD x hx
        else (hreachD _ (hfD x hx)).trans (Adj.reachable <|
          (fromRel_adj ..).mpr ⟨fun h => hx (h ▸ hfD x hx), Or.inr (Or.inr ⟨hx, rfl⟩)⟩)
      have : Nonempty α := ⟨d0⟩
      exact ⟨fun x y => (hpre x).symm.trans (hpre y)⟩
    have hnbr (w) (hw : w ∉ D) (y) (h : H.Adj w y) : y = f w := by
      obtain ⟨_, (⟨h1, _, _⟩ | ⟨_, rfl⟩) | (⟨_, h1, _⟩ | ⟨hy, rfl⟩)⟩ := (fromRel_adj ..).mp h
      · exact absurd h1 hw
      · rfl
      · exact absurd h1 hw
      · exact absurd (hfD y hy) hw
    obtain ⟨T, hTH, hT⟩ := hHconn.exists_isTree_le
    let S : G.Subgraph := toSubgraph T (hTH.trans hHG)
    have hSspan : S.IsSpanning := toSubgraph.isSpanning T (hTH.trans hHG)
    have hdeg (w) (hw : w ∉ D) : S.degree w = 1 := by
      rw [degree_toSubgraph]
      have hle : T.degree w ≤ 1 := by
        rw [← card_neighborFinset_eq_degree]
        exact card_le_one.mpr fun a ha b hb => by
          rw [mem_neighborFinset] at ha hb
          rw [hnbr w hw a (hTH ha), hnbr w hw b (hTH hb)]
      have := hT.connected.preconnected.degree_pos_of_nontrivial w; omega
    have hmem : (Fintype.card α : ℝ) - D.card ≤ ((S.verts.toFinset.filter fun v => S.degree v = 1).card : ℝ) := by
      have hsub := card_le_card (s := Dᶜ) (t := S.verts.toFinset.filter fun v => S.degree v = 1) fun w hw => by
        simp only [mem_filter, Set.mem_toFinset]; exact ⟨hSspan w, hdeg w (mem_compl.mp hw)⟩
      rw [card_compl] at hsub
      simpa only [Nat.cast_sub (card_le_univ D)] using (Nat.cast_le (α := ℝ)).2 hsub
    exact hmem.trans <| le_csSup ⟨Fintype.card α, by rintro _ ⟨_, _, rfl⟩; simp only; exact_mod_cast card_le_univ _⟩
      ⟨S, ⟨hSspan, (S.spanningCoeEquivCoeOfSpanning hSspan).isTree_iff.mp hT⟩, rfl⟩
  have hgrow {T : Finset α} (hne : T.Nonempty) (hnd : ¬ ∀ w ∉ T, ∃ d ∈ T, G.Adj w d) :
      ∃ u v d, d ∈ T ∧ u ∉ T ∧ v ∉ T ∧ (∀ y ∈ T, ¬ G.Adj v y) ∧ G.Adj u d ∧ G.Adj u v := by
    push Not at hnd; obtain ⟨w, hw, hn⟩ := hnd; obtain ⟨a, ha⟩ := hne
    let S := univ.filter fun x => x ∈ T ∨ ∃ d ∈ T, G.Adj x d
    obtain ⟨p⟩ := hG.preconnected a w
    obtain ⟨d, _, hu, hv⟩ := p.exists_boundary_dart (S : Set α) (by simp [S, ha])
      (by simpa [S, hw, not_exists, not_and] using hn)
    simp only [S, mem_coe, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at hu hv
    have hnu : d.fst ∉ T := fun h => hv.2 _ h d.adj.symm
    obtain ⟨x, hx, hadj⟩ := hu.resolve_left hnu
    exact ⟨d.fst, d.snd, x, hx, hnu, hv.1, hv.2, hadj, d.adj⟩
  have hci {D : Finset α} (hD : ∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen (RD D) x y) {u d}
      (hd : d ∈ D) (hud : G.Adj u d) :
      ∀ x ∈ insert u D, ∀ y ∈ insert u D, Relation.ReflTransGen (RD (insert u D)) x y := by
    have mono {x y} (h : Relation.ReflTransGen (RD D) x y) : Relation.ReflTransGen (RD (insert u D)) x y :=
      Relation.ReflTransGen.mono (fun _ _ hz => ⟨mem_insert_of_mem hz.1, mem_insert_of_mem hz.2.1, hz.2.2⟩) x y h
    intro x hx y hy; rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact .refl
    · exact .trans (.single ⟨mem_insert_self _ _, mem_insert_of_mem hd, hud⟩) (mono (hD d hd y hy))
    · exact .trans (mono (hD x hx d hd)) (.single ⟨mem_insert_of_mem hd, mem_insert_self _ _, hud.symm⟩)
    · exact mono (hD x hx y hy)
  have hgi : ∀ t : ℕ, ∀ T M : Finset α, Fintype.card α - T.card ≤ t → M ⊆ T → M.Nonempty →
      G.IsIndepSet (M : Set α) → (∀ x ∈ T, x ∈ M ∨ ∃ m ∈ M, G.Adj x m) →
      (∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen (RD T) x y) → T.card + 1 ≤ 2 * M.card →
      ∃ D N : Finset α, IsCDS D ∧ G.IsIndepSet (N : Set α) ∧ D.card + 1 ≤ 2 * N.card := fun t => by
    induction t with
    | zero =>
      intro T M ht hMT hMne hind _ hconn hcard
      have hT : T = univ := eq_univ_of_card T (by have := card_le_univ T; omega)
      exact ⟨T, M, ⟨hMne.mono hMT, hconn, fun w hw => absurd (hT ▸ mem_univ w) hw⟩, hind, hcard⟩
    | succ t ih =>
      intro T M ht hMT hMne hind hcov hconn hcard
      by_cases hdom : ∀ w ∉ M, ∃ m ∈ M, G.Adj w m
      · exact ⟨T, M, ⟨hMne.mono hMT, hconn, fun w hw => let ⟨m, hm, h⟩ := hdom w fun h => hw (hMT h); ⟨m, hMT hm, h⟩⟩, hind, hcard⟩
      obtain ⟨u, v, m, hm, _, hvM, hvadj, hum, huv⟩ := hgrow hMne hdom
      have hvT : v ∉ T := fun h => (hcov v h).elim hvM fun ⟨m', hm', h'⟩ => hvadj m' hm' h'
      refine ih (insert v (insert u T)) (insert v M)
        (by have : T.card < (insert v (insert u T)).card := card_lt_card
              ⟨fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx), fun h => hvT (h (mem_insert_self v _))⟩; omega)
        (fun x hx => (mem_insert.mp hx).elim (· ▸ mem_insert_self _ _) fun h => mem_insert_of_mem (mem_insert_of_mem (hMT h)))
        ⟨v, mem_insert_self _ _⟩
        (by rw [coe_insert]; exact hind.insert fun b hb _ => ⟨hvadj b hb, fun h => hvadj b hb h.symm⟩)
        (fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact Or.inl (mem_insert_self _ _)
          rcases mem_insert.mp hx with rfl | hx
          · exact Or.inr ⟨m, mem_insert_of_mem hm, hum⟩
          exact (hcov x hx).elim (fun h => Or.inl (mem_insert_of_mem h))
            fun ⟨m', hm', h⟩ => Or.inr ⟨m', mem_insert_of_mem hm', h⟩)
        (hci (hci hconn (hMT hm) hum) (mem_insert_self u T) huv.symm)
        (by have := (card_insert_le v (insert u T)).trans (Nat.add_le_add_right (card_insert_le u T) 1)
            have := card_insert_of_notMem hvM; omega)
  have hgm : ∀ t : ℕ, ∀ (T : Finset α) (P : G.Subgraph), Fintype.card α - T.card ≤ t → T.Nonempty →
      P.IsMatching → P.verts = (T : Set α) → 2 * P.edgeSet.ncard = T.card →
      (∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen (RD T) x y) →
      ∃ (D : Finset α) (Q : G.Subgraph), IsCDS D ∧ Q.IsMatching ∧ 2 * Q.edgeSet.ncard = D.card := fun t => by
    induction t with
    | zero =>
      intro T P ht hTne hP _ hPe hconn
      have hT : T = univ := eq_univ_of_card T (by have := card_le_univ T; omega)
      exact ⟨T, P, ⟨hTne, hconn, fun w hw => absurd (hT ▸ mem_univ w) hw⟩, hP, hPe⟩
    | succ t ih =>
      intro T P ht hTne hP hPv hPe hconn
      by_cases hdom : ∀ w ∉ T, ∃ d ∈ T, G.Adj w d
      · exact ⟨T, P, ⟨hTne, hconn, hdom⟩, hP, hPe⟩
      obtain ⟨u, v, d, hd, huT, hvT, _, hud, huv⟩ := hgrow hTne hdom
      have hne : u ≠ v := G.ne_of_adj huv
      have hc2 : T.card + 2 = (insert v (insert u T)).card := by
        rw [card_insert_of_notMem (by simp [hne.symm, hvT]), card_insert_of_notMem huT]
      refine ih (insert v (insert u T)) (P ⊔ G.subgraphOfAdj huv) (by omega) ⟨v, mem_insert_self _ _⟩
        (hP.sup (Subgraph.IsMatching.subgraphOfAdj huv) <| by
          rw [support_subgraphOfAdj, hP.support_eq_verts, hPv, Set.disjoint_left]
          rintro x hx (rfl | rfl); exact huT hx; exact hvT hx)
        (by ext x; simp [subgraphOfAdj, hPv]; tauto)
        (by have hnot : s(u, v) ∉ P.edgeSet := fun h => by
              have := P.mem_verts_of_mem_edge h (Sym2.mem_mk_left u v); rw [hPv] at this; exact huT this
            have : (P ⊔ G.subgraphOfAdj huv).edgeSet = insert s(u, v) P.edgeSet := by simp
            rw [this, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]; omega)
        (hci (hci hconn hd hud) (mem_insert_self u T) huv.symm)
  obtain ⟨u⟩ : Nonempty α := inferInstance
  obtain ⟨v, huv⟩ := hG.preconnected.exists_adj_of_nontrivial u
  obtain ⟨D1, Q, hD1, hQ, hQe⟩ := hgm (Fintype.card α) {u, v} (G.subgraphOfAdj huv) (by omega) ⟨u, by simp⟩
    (Subgraph.IsMatching.subgraphOfAdj huv) (by simp [subgraphOfAdj])
    (by rw [edgeSet_subgraphOfAdj, Set.ncard_singleton, card_pair (G.ne_of_adj huv)])
    (fun a ha b hb => by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact .refl
      · exact .single ⟨by simp, by simp, huv⟩
      · exact .single ⟨by simp, by simp, huv.symm⟩
      · exact .refl)
  obtain ⟨D2, N, hD2, hN, hNc⟩ := hgi (Fintype.card α) {u} {u} (by omega) subset_rfl ⟨u, by simp⟩
    (by simp) (fun _ h => Or.inl h) (fun a ha b hb => by rw [mem_singleton] at ha hb; subst ha hb; exact .refl) (by simp)
  have L1 := hls D1 hD1; have L2 := hls D2 hD2
  have hμ : (Q.edgeSet.ncard : ℝ) ≤ matchingNumber G :=
    le_csSup ⟨Fintype.card (Sym2 α), by rintro _ ⟨_, _, rfl⟩; simp only; exact_mod_cast card_le_univ _⟩
      ⟨Q, hQ, by simp [Set.ncard_eq_toFinset_card']⟩
  have hα : (N.card : ℝ) ≤ G.indepNum := by exact_mod_cast hN.card_le_indepNum
  have hNc' : (D2.card : ℝ) + 1 ≤ 2 * N.card := by exact_mod_cast hNc
  have hQe' : 2 * (Q.edgeSet.ncard : ℝ) = D1.card := by exact_mod_cast hQe
  by_cases hc : (G.indepNum : ℝ) ≤ matchingNumber G
  · linarith
  · have hk : (Q.edgeSet.ncard : ℝ) + 1 ≤ G.indepNum := by
      exact_mod_cast (show Q.edgeSet.ncard < G.indepNum by exact_mod_cast (lt_of_le_of_lt hμ (not_le.mp hc)))
    linarith
