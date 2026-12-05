import OMAReductions.R_opg_the_circular_embedding_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-the-circular-embedding-conjecture.R1.H2.R1.H1`

We prove that every finite 2-connected non-cycle simple graph `G` on `V : Type` transports via
`e := Fintype.equivFin V` to `H := G.comap e.symm : SimpleGraph (Fin n)` with:
1. `TwoConnected H` and `¬ H.IsCycles` via the graph isomorphism `iso : H ≃g G`.
2. Minimum degree `2 ≤ (H.neighborSet v).ncard` for every `v : Fin n` (by connectivity and
   connectivity of `H.induce {w₁}ᶜ` after deleting a first neighbor `w₁`).
3. Existence of a vertex `v : Fin n` with `3 ≤ (H.neighborSet v).ncard` (from `¬ H.IsCycles`),
   and consequently `4 ≤ n` (since `v ∉ H.neighborSet v`).
4. Pullback of any `HasCircularEmbedding H` along `iso` to `HasCircularEmbedding G`.
-/

open OMA.S_opg_the_circular_embedding_conjecture

private lemma exists_adj_of_reachable_ne {V : Type} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hr : G.Reachable u v) : ∃ w : V, G.Adj u w := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

private lemma two_le_ncard_neighborSet_of_twoConnected {n : ℕ} (H : SimpleGraph (Fin n))
    (h2c : TwoConnected H) (v : Fin n) : 2 ≤ (H.neighborSet v).ncard := by
  obtain ⟨hn3, hconn, hind⟩ := h2c
  rw [Fintype.card_fin] at hn3
  have hex_ne : ∃ u : Fin n, v ≠ u := by
    by_cases hv0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  obtain ⟨u₀, hvu₀⟩ := hex_ne
  obtain ⟨w₁, hw₁⟩ := exists_adj_of_reachable_ne hvu₀ (hconn v u₀)
  have hvw₁ : v ≠ w₁ := H.ne_of_adj hw₁
  have hex_third : ∃ u : Fin n, u ≠ v ∧ u ≠ w₁ := by
    by_contra hnone
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {v, w₁} := by
      intro x _
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnone ⟨x, hnot.1, hnot.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hpair : ({v, w₁} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨u, huv, huw₁⟩ := hex_third
  have hv_mem : v ∈ ({w₁}ᶜ : Set (Fin n)) := fun h => hvw₁ h
  have hu_mem : u ∈ ({w₁}ᶜ : Set (Fin n)) := fun h => huw₁ h
  have hreach := (hind w₁) ⟨v, hv_mem⟩ ⟨u, hu_mem⟩
  have hne_sub : (⟨v, hv_mem⟩ : ({w₁}ᶜ : Set (Fin n))) ≠ ⟨u, hu_mem⟩ :=
    fun h => huv (congrArg Subtype.val h).symm
  obtain ⟨⟨w₂, hw₂_mem⟩, hw₂_adj⟩ := exists_adj_of_reachable_ne hne_sub hreach
  have hw₁_ne_w₂ : w₁ ≠ w₂ := fun h => hw₂_mem h.symm
  have hpair_sub : ({w₁, w₂} : Set (Fin n)) ⊆ H.neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hw₁
    · exact hw₂_adj
  have hle := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
  rwa [Set.ncard_pair hw₁_ne_w₂] at hle

private lemma hasCircularEmbedding_map {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W}
    (iso : H ≃g G) (hce : HasCircularEmbedding H) : HasCircularEmbedding G := by
  obtain ⟨k, face, hcyc, hcov, hlink⟩ := hce
  let face' : Fin k → Σ u : W, G.Walk u u :=
    fun i => ⟨iso (face i).1, (face i).2.map iso.toHom⟩
  refine ⟨k, face', ?_, ?_, ?_⟩
  · intro i
    exact (SimpleGraph.Walk.isCycle_map_iff_of_injective iso.injective).mpr (hcyc i)
  · intro e he
    let e₀ : Sym2 V := Sym2.map iso.symm e
    have he₀_mem : e₀ ∈ H.edgeSet := by
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        change s(iso.symm x, iso.symm y) ∈ H.edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact iso.symm.map_rel_iff.mpr he
    have he_eq : Sym2.map iso e₀ = e := by
      simp only [e₀, Sym2.map_map]
      have hcomp : (iso : V → W) ∘ (iso.symm : W → V) = id := by
        ext x
        exact iso.apply_symm_apply x
      rw [hcomp, Sym2.map_id]
      rfl
    have hset : {i : Fin k | e ∈ (face' i).2.edges} = {i : Fin k | e₀ ∈ (face i).2.edges} := by
      ext i
      simp only [Set.mem_ofPred_eq, face', SimpleGraph.Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨a, ha, hmap⟩
        have ha_eq : a = e₀ := by
          have h1 := congrArg (Sym2.map iso.symm) hmap
          simp only [Sym2.map_map] at h1
          have hcomp : (iso.symm : W → V) ∘ (iso : V → W) = id := by
            ext x
            exact iso.symm_apply_apply x
          change Sym2.map ((iso.symm : W → V) ∘ (iso : V → W)) a = e₀ at h1
          rw [hcomp, Sym2.map_id] at h1
          exact h1
        exact ha_eq ▸ ha
      · intro ha
        exact ⟨e₀, ha, he_eq⟩
    rw [hset]
    exact hcov e₀ he₀_mem
  · intro v e he f hf hve hvf
    let e₀ : Sym2 V := Sym2.map iso.symm e
    let f₀ : Sym2 V := Sym2.map iso.symm f
    have hmem_edge : ∀ x : Sym2 W, x ∈ G.edgeSet → Sym2.map iso.symm x ∈ H.edgeSet := by
      intro x hx
      induction x using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hx
        change s(iso.symm a, iso.symm b) ∈ H.edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact iso.symm.map_rel_iff.mpr hx
    have hve₀ : iso.symm v ∈ e₀ := Sym2.mem_map.mpr ⟨v, hve, rfl⟩
    have hvf₀ : iso.symm v ∈ f₀ := Sym2.mem_map.mpr ⟨v, hvf, rfl⟩
    have hrt := hlink (iso.symm v) e₀ (hmem_edge e he) f₀ (hmem_edge f hf) hve₀ hvf₀
    have hlift : ∀ a b : Sym2 V, Relation.ReflTransGen (CornerAdj face (iso.symm v)) a b →
        Relation.ReflTransGen (CornerAdj face' v) (Sym2.map iso a) (Sym2.map iso b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine ih.tail ?_
        obtain ⟨i, hne, hva, hvb, hae, hbe⟩ := hstep
        refine ⟨i, ?_, ?_, ?_, ?_, ?_⟩
        · intro heq
          exact hne (Sym2.map.injective iso.injective heq)
        · exact Sym2.mem_map.mpr ⟨iso.symm v, hva, iso.apply_symm_apply v⟩
        · exact Sym2.mem_map.mpr ⟨iso.symm v, hvb, iso.apply_symm_apply v⟩
        · simp only [face', SimpleGraph.Walk.edges_map, List.mem_map]
          exact ⟨_, hae, rfl⟩
        · simp only [face', SimpleGraph.Walk.edges_map, List.mem_map]
          exact ⟨_, hbe, rfl⟩
    have hres := hlift e₀ f₀ hrt
    have hcancel : ∀ x : Sym2 W, Sym2.map iso (Sym2.map iso.symm x) = x := by
      intro x
      simp only [Sym2.map_map]
      have hcomp : (iso : V → W) ∘ (iso.symm : W → V) = id := by
        ext z
        exact iso.apply_symm_apply z
      rw [hcomp, Sym2.map_id]
      rfl
    rwa [hcancel e, hcancel f] at hres

theorem OMA.solution : OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1.H1 := by
  intro V _ G h2c hnc
  classical
  let n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := G.comap e.symm
  let iso : H ≃g G := SimpleGraph.Iso.comap e.symm G
  have hH2c : TwoConnected H := by
    obtain ⟨hcard3, hGconn, hGind⟩ := h2c
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact hcard3
    · refine { preconnected := fun u v => ?_, nonempty := ⟨⟨0, by omega⟩⟩ }
      obtain ⟨p⟩ := hGconn (iso u) (iso v)
      exact ⟨(p.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply v)⟩
    · intro v
      have hne_sub : Nonempty ({v}ᶜ : Set (Fin n)) := by
        by_cases hv0 : v.val = 0
        · exact ⟨⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩⟩
        · exact ⟨⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩⟩
      refine { preconnected := fun a b => ?_, nonempty := hne_sub }
      have ha' : iso a.1 ∈ ({iso v}ᶜ : Set V) := fun h => a.2 (iso.injective h)
      have hb' : iso b.1 ∈ ({iso v}ᶜ : Set V) := fun h => b.2 (iso.injective h)
      obtain ⟨p⟩ := (hGind (iso v)) ⟨iso a.1, ha'⟩ ⟨iso b.1, hb'⟩
      let φ : (G.induce ({iso v}ᶜ : Set V)) →g (H.induce ({v}ᶜ : Set (Fin n))) :=
        { toFun := fun x => ⟨iso.symm x.1, fun h => x.2
            ((iso.apply_symm_apply x.1).symm.trans (congrArg iso h))⟩
          map_rel' := fun hxy => iso.symm.map_rel_iff.mpr hxy }
      have p' := p.map φ
      have ha_eq : φ ⟨iso a.1, ha'⟩ = a := Subtype.ext (iso.symm_apply_apply a.1)
      have hb_eq : φ ⟨iso b.1, hb'⟩ = b := Subtype.ext (iso.symm_apply_apply b.1)
      exact ⟨p'.copy ha_eq hb_eq⟩
  have hHnc : ¬ H.IsCycles := by
    intro hHcyc
    apply hnc
    intro v hv
    have hset : G.neighborSet v = iso '' H.neighborSet (iso.symm v) := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
      constructor
      · intro hvw
        refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
        exact iso.symm.map_rel_iff.mpr hvw
      · rintro ⟨u, hu, rfl⟩
        have h1 := iso.map_rel_iff.mpr hu
        rwa [iso.apply_symm_apply] at h1
    have hHne : (H.neighborSet (iso.symm v)).Nonempty := by
      obtain ⟨w, hw⟩ := hv
      rw [hset] at hw
      obtain ⟨u, hu, _⟩ := hw
      exact ⟨u, hu⟩
    rw [hset, Set.ncard_image_of_injective _ iso.injective]
    exact hHcyc hHne
  have hdeg2 : ∀ v : Fin n, 2 ≤ (H.neighborSet v).ncard :=
    two_le_ncard_neighborSet_of_twoConnected H hH2c
  have hdeg3 : ∃ v : Fin n, 3 ≤ (H.neighborSet v).ncard := by
    by_contra hno
    apply hHnc
    intro v _
    have hle2 : (H.neighborSet v).ncard ≤ 2 := by
      by_contra hgt
      exact hno ⟨v, by omega⟩
    have hge2 := hdeg2 v
    omega
  have hn4 : 4 ≤ n := by
    obtain ⟨v, hv3⟩ := hdeg3
    let F : Finset (Fin n) := (Set.toFinite (H.neighborSet v)).toFinset
    have hF_card : F.card = (H.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [F]
    have hv_not : v ∉ F := by
      simp only [F, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]
      exact H.irrefl
    have hcard_ins : (insert v F).card ≤ n := by
      have hle := Finset.card_le_univ (insert v F)
      rwa [Fintype.card_fin] at hle
    rw [Finset.card_insert_of_notMem hv_not, hF_card] at hcard_ins
    omega
  exact ⟨n, H, hn4, hH2c, hdeg2, hdeg3, hasCircularEmbedding_map iso⟩
