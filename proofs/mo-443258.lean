import OMAStatements.S_mo_443258

open SimpleGraph Finset

namespace MO443258

noncomputable def hosoya {V : Type*} (G : SimpleGraph V) : ℕ :=
  {M : G.Subgraph | M.IsMatching}.ncard

lemma isMatching_verts_eq_support {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts = M.support := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, _⟩ := hM hv
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact M.edge_vert hw

lemma isMatching_ext {V : Type*} {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching)
    (hadj : ∀ u v, M₁.Adj u v ↔ M₂.Adj u v) : M₁ = M₂ := by
  ext v
  · rw [isMatching_verts_eq_support h₁, isMatching_verts_eq_support h₂]
    simp [Subgraph.mem_support, hadj]
  · exact hadj _ _

lemma hosoya_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : hosoya G = hosoya H := by
  unfold hosoya
  refine Set.ncard_congr (fun M _ => M.map e.toHom) ?_ ?_ ?_
  · intro M hM w hw
    rcases hw with ⟨v, hv, rfl⟩
    obtain ⟨u, huv, hu_uniq⟩ := hM hv
    refine ⟨e u, ⟨v, u, huv, rfl, rfl⟩, ?_⟩
    rintro w' ⟨a, b, hab, ha, rfl⟩
    have hav : a = v := e.injective ha
    subst hav
    have hbu : b = u := hu_uniq b hab
    rw [hbu]
    rfl
  · intro M₁ M₂ h₁ h₂ hmap
    apply isMatching_ext h₁ h₂
    intro u v
    constructor
    · intro huv
      have h : (M₁.map e.toHom).Adj (e u) (e v) := ⟨u, v, huv, rfl, rfl⟩
      rw [hmap] at h
      rcases h with ⟨a, b, hab, ha, hb⟩
      rw [e.injective ha, e.injective hb] at hab
      exact hab
    · intro huv
      have h : (M₂.map e.toHom).Adj (e u) (e v) := ⟨u, v, huv, rfl, rfl⟩
      rw [← hmap] at h
      rcases h with ⟨a, b, hab, ha, hb⟩
      rw [e.injective ha, e.injective hb] at hab
      exact hab
  · intro N hN
    refine ⟨N.map e.symm.toHom, ?_, ?_⟩
    · intro v hv
      rcases hv with ⟨w, hw, rfl⟩
      obtain ⟨w', hww', hw'_uniq⟩ := hN hw
      refine ⟨e.symm w', ⟨w, w', hww', rfl, rfl⟩, ?_⟩
      rintro v' ⟨a, b, hab, ha, rfl⟩
      have haw : a = w := e.symm.injective ha
      subst haw
      have hbw' : b = w' := hw'_uniq b hab
      rw [hbw']
      rfl
    · ext x
      · constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa using hw
        · intro hx
          exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
      · rename_i y
        constructor
        · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
          simpa using hab
        · intro hxy
          exact ⟨e.symm x, e.symm y, ⟨x, y, hxy, rfl, rfl⟩, by simp, by simp⟩

lemma hosoya_bot {V : Type*} [Finite V] : hosoya (⊥ : SimpleGraph V) = 1 := by
  unfold hosoya
  have h : {M : (⊥ : SimpleGraph V).Subgraph | M.IsMatching} = {⊥} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hM
      ext v
      · simp only [Subgraph.verts_bot, Set.mem_empty_iff_false, iff_false]
        intro hv
        obtain ⟨w, hw, _⟩ := hM hv
        exact (M.adj_sub hw)
      · rename_i w
        change M.Adj v w ↔ False
        simp only [iff_false]
        intro h
        exact M.adj_sub h
    · rintro rfl
      intro v hv
      simp at hv
  rw [h, Set.ncard_singleton]

def disjUnion {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => H.Adj u v
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp at h ⊢
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp at h⟩

lemma hosoya_disjUnion {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    hosoya (disjUnion G H) = hosoya G * hosoya H := by
  unfold hosoya
  let f : (disjUnion G H).Subgraph → G.Subgraph × H.Subgraph := fun M =>
    ( { verts := Sum.inl ⁻¹' M.verts
        Adj := fun u v => M.Adj (Sum.inl u) (Sum.inl v)
        adj_sub := fun h => by simpa [disjUnion] using M.adj_sub h
        edge_vert := fun h => M.edge_vert h
        symm := ⟨fun _ _ h => M.adj_symm h⟩ },
      { verts := Sum.inr ⁻¹' M.verts
        Adj := fun u v => M.Adj (Sum.inr u) (Sum.inr v)
        adj_sub := fun h => by simpa [disjUnion] using M.adj_sub h
        edge_vert := fun h => M.edge_vert h
        symm := ⟨fun _ _ h => M.adj_symm h⟩ } )
  have hcard : ({M : (disjUnion G H).Subgraph | M.IsMatching}.ncard) =
      ({M₁ : G.Subgraph | M₁.IsMatching} ×ˢ {M₂ : H.Subgraph | M₂.IsMatching}).ncard := by
    refine Set.ncard_congr (fun M _ => f M) ?_ ?_ ?_
    · intro M hM
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨y, huy, hy_uniq⟩ := hM hu
        cases y with
        | inl v =>
          refine ⟨v, huy, fun v' hv' => ?_⟩
          exact Sum.inl.inj (hy_uniq (Sum.inl v') hv')
        | inr w =>
          exact False.elim (M.adj_sub huy)
      · intro u hu
        obtain ⟨y, huy, hy_uniq⟩ := hM hu
        cases y with
        | inl v =>
          exact False.elim (M.adj_sub huy)
        | inr w =>
          refine ⟨w, huy, fun w' hw' => ?_⟩
          exact Sum.inr.inj (hy_uniq (Sum.inr w') hw')
    · intro M₁ M₂ h₁ h₂ hf
      have hf1 : (f M₁).1 = (f M₂).1 := congrArg Prod.fst hf
      have hf2 : (f M₁).2 = (f M₂).2 := congrArg Prod.snd hf
      apply isMatching_ext h₁ h₂
      intro x y
      cases x <;> cases y
      · change (f M₁).1.Adj _ _ ↔ (f M₂).1.Adj _ _
        rw [hf1]
      · constructor <;> intro h <;> exfalso <;> [exact M₁.adj_sub h; exact M₂.adj_sub h]
      · constructor <;> intro h <;> exfalso <;> [exact M₁.adj_sub h; exact M₂.adj_sub h]
      · change (f M₁).2.Adj _ _ ↔ (f M₂).2.Adj _ _
        rw [hf2]
    · rintro ⟨M₁, M₂⟩ ⟨h₁, h₂⟩
      let M : (disjUnion G H).Subgraph := {
        verts := Sum.inl '' M₁.verts ∪ Sum.inr '' M₂.verts
        Adj := fun x y =>
          match x, y with
          | Sum.inl u, Sum.inl v => M₁.Adj u v
          | Sum.inr u, Sum.inr v => M₂.Adj u v
          | _, _ => False
        adj_sub := by
          intro x y h
          cases x <;> cases y <;> simp [disjUnion] at h ⊢
          · exact M₁.adj_sub h
          · exact M₂.adj_sub h
        edge_vert := by
          intro x y h
          cases x <;> cases y <;> simp at h ⊢
          · exact M₁.edge_vert h
          · exact M₂.edge_vert h
        symm := ⟨fun x y h => by
          cases x <;> cases y <;> simp at h ⊢
          · exact M₁.adj_symm h
          · exact M₂.adj_symm h⟩
      }
      refine ⟨M, ?_, ?_⟩
      · intro x hx
        rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · obtain ⟨v, huv, hv_uniq⟩ := h₁ hu
          refine ⟨Sum.inl v, huv, ?_⟩
          intro y hy
          cases y with
          | inl v' => exact congrArg Sum.inl (hv_uniq v' hy)
          | inr w' => exact False.elim hy
        · obtain ⟨v, huv, hv_uniq⟩ := h₂ hu
          refine ⟨Sum.inr v, huv, ?_⟩
          intro y hy
          cases y with
          | inl v' => exact False.elim hy
          | inr w' => exact congrArg Sum.inr (hv_uniq w' hy)
      · apply Prod.ext
        · ext u
          · simp [f, M]
          · rfl
        · ext u
          · simp [f, M]
          · rfl
  rw [hcard, Set.ncard_prod]

def delSet {V : Type*} (G : SimpleGraph V) (s : Set V) : SimpleGraph {x : V // x ∉ s} :=
  G.induce sᶜ

lemma hosoya_vertex_branch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    hosoya G = hosoya (delSet G {v}) + ∑ w ∈ G.neighborFinset v, hosoya (delSet G {v, w}) := by
  unfold hosoya
  let A : Set G.Subgraph := {M | M.IsMatching}
  let S0 : Set G.Subgraph := {M | M.IsMatching ∧ v ∉ M.verts}
  let Sw : V → Set G.Subgraph := fun w => {M | M.IsMatching ∧ M.Adj v w}
  have hS0_eq : S0.ncard = {M : (delSet G {v}).Subgraph | M.IsMatching}.ncard := by
    let f : G.Subgraph → (delSet G {v}).Subgraph := fun M => {
      verts := {x | x.1 ∈ M.verts}
      Adj := fun x y => M.Adj x.1 y.1
      adj_sub := fun h => M.adj_sub h
      edge_vert := fun h => M.edge_vert h
      symm := ⟨fun _ _ h => M.adj_symm h⟩
    }
    refine Set.ncard_congr (fun M _ => f M) ?_ ?_ ?_
    · intro M ⟨hM, hv⟩ x hx
      obtain ⟨y, hxy, hy_uniq⟩ := hM hx
      have hyv : y ≠ v := fun h => hv (h ▸ M.edge_vert (M.adj_symm hxy))
      refine ⟨⟨y, hyv⟩, hxy, fun z hz => Subtype.ext (hy_uniq z.1 hz)⟩
    · intro M₁ M₂ ⟨h₁, hv₁⟩ ⟨h₂, hv₂⟩ hf
      apply isMatching_ext h₁ h₂
      intro x y
      by_cases hx : x = v
      · subst hx
        constructor <;> intro h <;> exfalso
        · exact hv₁ (M₁.edge_vert h)
        · exact hv₂ (M₂.edge_vert h)
      · by_cases hy : y = v
        · subst hy
          constructor <;> intro h <;> exfalso
          · exact hv₁ (M₁.edge_vert (M₁.adj_symm h))
          · exact hv₂ (M₂.edge_vert (M₂.adj_symm h))
        · change (f M₁).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ (f M₂).Adj ⟨x, hx⟩ ⟨y, hy⟩
          rw [hf]
    · intro N hN
      let M : G.Subgraph := {
        verts := Subtype.val '' N.verts
        Adj := fun x y => ∃ (hx : x ≠ v) (hy : y ≠ v), N.Adj ⟨x, hx⟩ ⟨y, hy⟩
        adj_sub := by
          rintro x y ⟨hx, hy, h⟩
          exact N.adj_sub h
        edge_vert := by
          rintro x y ⟨hx, hy, h⟩
          exact ⟨⟨x, hx⟩, N.edge_vert h, rfl⟩
        symm := ⟨fun x y h => by
          rcases h with ⟨hx, hy, h'⟩
          exact ⟨hy, hx, N.adj_symm h'⟩⟩
      }
      refine ⟨M, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases hx with ⟨⟨x', hx'⟩, hxN, rfl⟩
        obtain ⟨⟨y', hy'⟩, hxy, hy_uniq⟩ := hN hxN
        refine ⟨y', ⟨hx', hy', hxy⟩, ?_⟩
        rintro z ⟨_, hz, hxz⟩
        have := hy_uniq ⟨z, hz⟩ hxz
        exact congrArg Subtype.val this
      · rintro ⟨⟨x', hx'⟩, _, hxv⟩
        exact hx' hxv
      · ext ⟨x, hx⟩
        · simp only [f, M, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
        · rename_i y
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hx, y.2, h⟩⟩
  have hSw_eq : ∀ w ∈ G.neighborFinset v,
      (Sw w).ncard = {M : (delSet G {v, w}).Subgraph | M.IsMatching}.ncard := by
    intro w hw
    have hvw_adj : G.Adj v w := (mem_neighborFinset G v w).mp hw
    have hvw_ne : v ≠ w := G.ne_of_adj hvw_adj
    let f : G.Subgraph → (delSet G {v, w}).Subgraph := fun M => {
      verts := {x | x.1 ∈ M.verts}
      Adj := fun x y => M.Adj x.1 y.1
      adj_sub := fun h => M.adj_sub h
      edge_vert := fun h => M.edge_vert h
      symm := ⟨fun _ _ h => M.adj_symm h⟩
    }
    refine Set.ncard_congr (fun M _ => f M) ?_ ?_ ?_
    · intro M ⟨hM, hMvw⟩ x hx
      have hxne : x.1 ≠ v ∧ x.1 ≠ w := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using x.2
      obtain ⟨y, hxy, hy_uniq⟩ := hM hx
      have hyne : y ∉ ({v, w} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨?_, ?_⟩
        · intro hyv
          subst hyv
          exact hxne.2 (hM.eq_of_adj_left hMvw (M.adj_symm hxy)).symm
        · intro hyw
          subst hyw
          exact hxne.1 (hM.eq_of_adj_right hMvw hxy).symm
      refine ⟨⟨y, hyne⟩, hxy, fun z hz => Subtype.ext (hy_uniq z.1 hz)⟩
    · intro M₁ M₂ ⟨h₁, hM₁⟩ ⟨h₂, hM₂⟩ hf
      apply isMatching_ext h₁ h₂
      intro x y
      by_cases hx : x ∈ ({v, w} : Set V)
      · rcases hx with rfl | rfl
        · constructor <;> intro h
          · rw [h₁.eq_of_adj_left h hM₁]; exact hM₂
          · rw [h₂.eq_of_adj_left h hM₂]; exact hM₁
        · constructor <;> intro h
          · rw [h₁.eq_of_adj_left h (M₁.adj_symm hM₁)]; exact M₂.adj_symm hM₂
          · rw [h₂.eq_of_adj_left h (M₂.adj_symm hM₂)]; exact M₁.adj_symm hM₁
      · by_cases hy : y ∈ ({v, w} : Set V)
        · rcases hy with rfl | rfl
          · constructor <;> intro h <;> exfalso
            · exact hx (Or.inr (h₁.eq_of_adj_left (M₁.adj_symm h) hM₁))
            · exact hx (Or.inr (h₂.eq_of_adj_left (M₂.adj_symm h) hM₂))
          · constructor <;> intro h <;> exfalso
            · exact hx (Or.inl (h₁.eq_of_adj_left (M₁.adj_symm h) (M₁.adj_symm hM₁)))
            · exact hx (Or.inl (h₂.eq_of_adj_left (M₂.adj_symm h) (M₂.adj_symm hM₂)))
        · change (f M₁).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ (f M₂).Adj ⟨x, hx⟩ ⟨y, hy⟩
          rw [hf]
    · intro N hN
      let M : G.Subgraph := {
        verts := {v, w} ∪ Subtype.val '' N.verts
        Adj := fun x y =>
          (x = v ∧ y = w) ∨ (x = w ∧ y = v) ∨
          ∃ (hx : x ∉ ({v, w} : Set V)) (hy : y ∉ ({v, w} : Set V)), N.Adj ⟨x, hx⟩ ⟨y, hy⟩
        adj_sub := by
          rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy, h⟩)
          · exact hvw_adj
          · exact hvw_adj.symm
          · exact N.adj_sub h
        edge_vert := by
          rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy, h⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨⟨x, hx⟩, N.edge_vert h, rfl⟩
        symm := ⟨fun x y h => by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy, h'⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨hy, hx, N.adj_symm h'⟩)⟩
      }
      refine ⟨M, ⟨?_, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      · intro x hx
        rcases hx with (rfl | rfl) | ⟨⟨x', hx'⟩, hxN, rfl⟩
        · refine ⟨w, Or.inl ⟨rfl, rfl⟩, ?_⟩
          rintro z (⟨_, rfl⟩ | ⟨hvw, _⟩ | ⟨hv_not, _, _⟩)
          · rfl
          · exact absurd hvw hvw_ne
          · exact absurd (Or.inl rfl) hv_not
        · refine ⟨v, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
          rintro z (⟨hwv, _⟩ | ⟨_, rfl⟩ | ⟨hw_not, _, _⟩)
          · exact absurd hwv.symm hvw_ne
          · rfl
          · exact absurd (Or.inr rfl) hw_not
        · obtain ⟨⟨y', hy'⟩, hxy, hy_uniq⟩ := hN hxN
          refine ⟨y', Or.inr (Or.inr ⟨hx', hy', hxy⟩), ?_⟩
          rintro z (⟨hxv, _⟩ | ⟨hxw, _⟩ | ⟨_, hz, hxz⟩)
          · exact absurd (Or.inl hxv) hx'
          · exact absurd (Or.inr hxw) hx'
          · exact congrArg Subtype.val (hy_uniq ⟨z, hz⟩ hxz)
      · ext ⟨x, hx⟩
        · constructor
          · rintro ((hxv | hxw) | ⟨⟨y, hy⟩, hyN, hxy⟩)
            · exact absurd (Or.inl hxv) hx
            · exact absurd (Or.inr hxw) hx
            · cases hxy; exact hyN
          · intro hxN
            exact Or.inr ⟨⟨x, hx⟩, hxN, rfl⟩
        · rename_i y
          constructor
          · rintro (⟨hxv, _⟩ | ⟨hxw, _⟩ | ⟨_, _, h⟩)
            · exact absurd (Or.inl hxv) hx
            · exact absurd (Or.inr hxw) hx
            · exact h
          · intro h
            exact Or.inr (Or.inr ⟨hx, y.2, h⟩)
  have hpart : A = S0 ∪ ⋃ w ∈ (G.neighborFinset v : Set V), Sw w := by
    ext M
    simp only [A, S0, Sw, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, mem_coe,
      mem_neighborFinset]
    constructor
    · intro hM
      by_cases hv : v ∈ M.verts
      · right
        obtain ⟨w, hvw, _⟩ := hM hv
        exact ⟨w, M.adj_sub hvw, hM, hvw⟩
      · exact Or.inl ⟨hM, hv⟩
    · rintro (⟨hM, _⟩ | ⟨_, _, hM, _⟩) <;> exact hM
  have hdisj0 : Disjoint S0 (⋃ w ∈ (G.neighborFinset v : Set V), Sw w) := by
    rw [Set.disjoint_left]
    intro M ⟨_, hv⟩ hM
    simp only [Set.mem_iUnion, Sw, Set.mem_ofPred_eq] at hM
    rcases hM with ⟨w, _, _, hvw⟩
    exact hv (M.edge_vert hvw)
  have hdisjW : (G.neighborFinset v : Set V).PairwiseDisjoint Sw := by
    intro w₁ _ w₂ _ hne
    change Disjoint (Sw w₁) (Sw w₂)
    rw [Set.disjoint_left]
    intro M ⟨hM, h₁⟩ ⟨_, h₂⟩
    exact hne (hM.eq_of_adj_left h₁ h₂)
  change A.ncard = _
  rw [hpart, Set.ncard_union_eq hdisj0 (Set.toFinite _) (Set.toFinite _), hS0_eq]
  congr 1
  have hbiUnion : ∀ (s : Finset V), (s : Set V).PairwiseDisjoint Sw →
      (⋃ w ∈ (s : Set V), Sw w).ncard = ∑ w ∈ s, (Sw w).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert a s ha ih =>
      intro hpd
      have hpd_s : (s : Set V).PairwiseDisjoint Sw :=
        hpd.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      have hdisj_a : Disjoint (Sw a) (⋃ w ∈ (s : Set V), Sw w) := by
        rw [Set.disjoint_left]
        intro M hMa hMs
        simp only [Set.mem_iUnion] at hMs
        rcases hMs with ⟨w, hw, hMw⟩
        have hne : a ≠ w := fun h => ha (h ▸ hw)
        exact Set.disjoint_left.mp
          (hpd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)) hne) hMa hMw
      rw [Finset.coe_insert, Set.biUnion_insert,
        Set.ncard_union_eq hdisj_a (Set.toFinite _) (Set.toFinite _),
        ih hpd_s, Finset.sum_insert ha]
  rw [hbiUnion _ hdisjW]
  exact Finset.sum_congr rfl hSw_eq

def edgeJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | Sum.inl a, Sum.inr b => a = u ∧ b = v
    | Sum.inr b, Sum.inl a => a = u ∧ b = v
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp at h⟩

lemma hosoya_edgeJoin {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) :
    hosoya (edgeJoin G H u v) =
      hosoya G * hosoya H + hosoya (delSet G {u}) * hosoya (delSet H {v}) := by
  let E := edgeJoin G H u v
  let A : Set E.Subgraph := {M | M.IsMatching}
  let S0 : Set E.Subgraph := {M | M.IsMatching ∧ ¬ M.Adj (Sum.inl u) (Sum.inr v)}
  let S1 : Set E.Subgraph := {M | M.IsMatching ∧ M.Adj (Sum.inl u) (Sum.inr v)}
  have hpart : A = S0 ∪ S1 := by
    ext M
    simp only [A, S0, S1, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hdisj : Disjoint S0 S1 := by
    rw [Set.disjoint_left]
    intro M ⟨_, h0⟩ ⟨_, h1⟩
    exact h0 h1
  have h0 : S0.ncard = hosoya (disjUnion G H) := by
    unfold hosoya
    let f : E.Subgraph → (disjUnion G H).Subgraph := fun M => {
      verts := M.verts
      Adj := fun x y =>
        match x, y with
        | Sum.inl a, Sum.inl b => M.Adj (Sum.inl a) (Sum.inl b)
        | Sum.inr a, Sum.inr b => M.Adj (Sum.inr a) (Sum.inr b)
        | _, _ => False
      adj_sub := by
        intro x y h
        cases x <;> cases y <;> simp [disjUnion] at h ⊢
        · exact M.adj_sub h
        · exact M.adj_sub h
      edge_vert := by
        intro x y h
        cases x <;> cases y <;> simp at h ⊢
        · exact M.edge_vert h
        · exact M.edge_vert h
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp at h ⊢
        · exact M.adj_symm h
        · exact M.adj_symm h⟩
    }
    refine Set.ncard_congr (fun M _ => f M) ?_ ?_ ?_
    · intro M ⟨hM, hno⟩ x hx
      obtain ⟨y, hxy, hy_uniq⟩ := hM hx
      have hsame : (f M).Adj x y := by
        cases x <;> cases y
        · exact hxy
        · rcases M.adj_sub hxy with ⟨rfl, rfl⟩
          exact absurd hxy hno
        · rcases M.adj_sub hxy with ⟨rfl, rfl⟩
          exact absurd (M.adj_symm hxy) hno
        · exact hxy
      refine ⟨y, hsame, fun z hz => hy_uniq z ?_⟩
      cases x <;> cases z <;> simp [f] at hz <;> exact hz
    · intro M₁ M₂ ⟨h₁, hno₁⟩ ⟨h₂, hno₂⟩ hf
      apply isMatching_ext h₁ h₂
      intro x y
      cases x <;> cases y
      · change (f M₁).Adj (Sum.inl _) (Sum.inl _) ↔ (f M₂).Adj (Sum.inl _) (Sum.inl _)
        rw [hf]
      · constructor <;> intro h <;> exfalso
        · rcases M₁.adj_sub h with ⟨rfl, rfl⟩; exact hno₁ h
        · rcases M₂.adj_sub h with ⟨rfl, rfl⟩; exact hno₂ h
      · constructor <;> intro h <;> exfalso
        · rcases M₁.adj_sub h with ⟨rfl, rfl⟩; exact hno₁ (M₁.adj_symm h)
        · rcases M₂.adj_sub h with ⟨rfl, rfl⟩; exact hno₂ (M₂.adj_symm h)
      · change (f M₁).Adj (Sum.inr _) (Sum.inr _) ↔ (f M₂).Adj (Sum.inr _) (Sum.inr _)
        rw [hf]
    · intro N hN
      have hle : disjUnion G H ≤ E := by
        intro x y h
        cases x <;> cases y <;> simp [disjUnion, E, edgeJoin] at h ⊢ <;> exact h
      refine ⟨N.map (Hom.ofLE hle), ⟨hN.map_ofLE hle, ?_⟩, ?_⟩
      · rintro ⟨a, b, hab, ha, hb⟩
        subst ha; subst hb
        exact N.adj_sub hab
      · ext x
        · simp [f]
        · rename_i y
          cases x <;> cases y <;> simp [f]
          · intro h; exact False.elim (by simpa [disjUnion] using N.adj_sub h)
          · intro h; exact False.elim (by simpa [disjUnion] using N.adj_sub h)
  have h1 : S1.ncard = hosoya (disjUnion (delSet G {u}) (delSet H {v})) := by
    unfold hosoya
    let f : E.Subgraph → (disjUnion (delSet G {u}) (delSet H {v})).Subgraph := fun M => {
      verts := {x | match x with | Sum.inl a => Sum.inl a.1 ∈ M.verts | Sum.inr b => Sum.inr b.1 ∈ M.verts}
      Adj := fun x y =>
        match x, y with
        | Sum.inl a, Sum.inl b => M.Adj (Sum.inl a.1) (Sum.inl b.1)
        | Sum.inr a, Sum.inr b => M.Adj (Sum.inr a.1) (Sum.inr b.1)
        | _, _ => False
      adj_sub := by
        intro x y h
        cases x <;> cases y <;> simp [disjUnion, delSet] at h ⊢
        · exact M.adj_sub h
        · exact M.adj_sub h
      edge_vert := by
        intro x y h
        cases x <;> cases y <;> simp at h ⊢
        · exact M.edge_vert h
        · exact M.edge_vert h
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp at h ⊢
        · exact M.adj_symm h
        · exact M.adj_symm h⟩
    }
    refine Set.ncard_congr (fun M _ => f M) ?_ ?_ ?_
    · intro M ⟨hM, huv⟩ x hx
      cases x with
      | inl a =>
        obtain ⟨y, hxy, hy_uniq⟩ := hM hx
        cases y with
        | inl b =>
          have hbu : b ≠ u := fun h => by
            subst h
            have := hM.eq_of_adj_left huv (M.adj_symm hxy)
            cases this
          refine ⟨Sum.inl ⟨b, hbu⟩, hxy, ?_⟩
          intro z hz
          cases z with
          | inl c => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (hy_uniq (Sum.inl c.1) hz)))
          | inr c => exact False.elim hz
        | inr b =>
          rcases M.adj_sub hxy with ⟨hau, _⟩
          exact absurd hau a.2
      | inr a =>
        obtain ⟨y, hxy, hy_uniq⟩ := hM hx
        cases y with
        | inl b =>
          rcases M.adj_sub hxy with ⟨_, hav⟩
          exact absurd hav a.2
        | inr b =>
          have hbv : b ≠ v := fun h => by
            subst h
            have := hM.eq_of_adj_left (M.adj_symm huv) (M.adj_symm hxy)
            cases this
          refine ⟨Sum.inr ⟨b, hbv⟩, hxy, ?_⟩
          intro z hz
          cases z with
          | inl c => exact False.elim hz
          | inr c => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (hy_uniq (Sum.inr c.1) hz)))
    · intro M₁ M₂ ⟨h₁, huv₁⟩ ⟨h₂, huv₂⟩ hf
      apply isMatching_ext h₁ h₂
      intro x y
      cases x with
      | inl a =>
        by_cases ha : a = u
        · subst ha
          constructor <;> intro h
          · rw [h₁.eq_of_adj_left h huv₁]; exact huv₂
          · rw [h₂.eq_of_adj_left h huv₂]; exact huv₁
        · cases y with
          | inl b =>
            by_cases hb : b = u
            · subst hb
              constructor <;> intro h <;> exfalso
              · have := h₁.eq_of_adj_left huv₁ (M₁.adj_symm h); cases this
              · have := h₂.eq_of_adj_left huv₂ (M₂.adj_symm h); cases this
            · change (f M₁).Adj (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) ↔
                     (f M₂).Adj (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩)
              rw [hf]
          | inr b =>
            constructor <;> intro h <;> exfalso
            · exact ha (M₁.adj_sub h).1
            · exact ha (M₂.adj_sub h).1
      | inr a =>
        by_cases ha : a = v
        · subst ha
          constructor <;> intro h
          · rw [h₁.eq_of_adj_left h (M₁.adj_symm huv₁)]; exact M₂.adj_symm huv₂
          · rw [h₂.eq_of_adj_left h (M₂.adj_symm huv₂)]; exact M₁.adj_symm huv₁
        · cases y with
          | inl b =>
            constructor <;> intro h <;> exfalso
            · exact ha (M₁.adj_sub h).2
            · exact ha (M₂.adj_sub h).2
          | inr b =>
            by_cases hb : b = v
            · subst hb
              constructor <;> intro h <;> exfalso
              · have := h₁.eq_of_adj_left (M₁.adj_symm huv₁) (M₁.adj_symm h); cases this
              · have := h₂.eq_of_adj_left (M₂.adj_symm huv₂) (M₂.adj_symm h); cases this
            · change (f M₁).Adj (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) ↔
                     (f M₂).Adj (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩)
              rw [hf]
    · intro N hN
      let emb : {x : V // x ∉ ({u} : Set V)} ⊕ {y : W // y ∉ ({v} : Set W)} → V ⊕ W :=
        Sum.map Subtype.val Subtype.val
      let M : E.Subgraph := {
        verts := {Sum.inl u, Sum.inr v} ∪ emb '' N.verts
        Adj := fun x y =>
          (x = Sum.inl u ∧ y = Sum.inr v) ∨ (x = Sum.inr v ∧ y = Sum.inl u) ∨
          ∃ x' y', emb x' = x ∧ emb y' = y ∧ N.Adj x' y'
        adj_sub := by
          rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x', y', rfl, rfl, h⟩)
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · cases x' <;> cases y'
            · exact N.adj_sub h
            · exact False.elim (by simpa [disjUnion] using N.adj_sub h)
            · exact False.elim (by simpa [disjUnion] using N.adj_sub h)
            · exact N.adj_sub h
        edge_vert := by
          rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x', y', rfl, rfl, h⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨x', N.edge_vert h, rfl⟩
        symm := ⟨fun x y h => by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x', y', rfl, rfl, h'⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨y', x', rfl, rfl, N.adj_symm h'⟩)⟩
      }
      have hemb_inj : Function.Injective emb := by
        intro x y h
        cases x <;> cases y <;> simp [emb] at h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact congrArg Sum.inr (Subtype.ext h)
      have hemb_ne_u : ∀ x', emb x' ≠ Sum.inl u := by
        intro x' h; cases x' with
        | inl a => exact a.2 (Sum.inl.inj h)
        | inr b => cases h
      have hemb_ne_v : ∀ x', emb x' ≠ Sum.inr v := by
        intro x' h; cases x' with
        | inl a => cases h
        | inr b => exact b.2 (Sum.inr.inj h)
      refine ⟨M, ⟨?_, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      · intro x hx
        rcases hx with (rfl | rfl) | ⟨x', hxN, rfl⟩
        · refine ⟨Sum.inr v, Or.inl ⟨rfl, rfl⟩, ?_⟩
          rintro z (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨a, _, ha, _, _⟩)
          · rfl
          · cases h
          · exact absurd ha (hemb_ne_u a)
        · refine ⟨Sum.inl u, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
          rintro z (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨a, _, ha, _, _⟩)
          · cases h
          · rfl
          · exact absurd ha (hemb_ne_v a)
        · obtain ⟨y', hxy, hy_uniq⟩ := hN hxN
          refine ⟨emb y', Or.inr (Or.inr ⟨x', y', rfl, rfl, hxy⟩), ?_⟩
          rintro z (⟨h, _⟩ | ⟨h, _⟩ | ⟨a, b, ha, rfl, hab⟩)
          · exact absurd h (hemb_ne_u x')
          · exact absurd h (hemb_ne_v x')
          · cases hemb_inj ha
            exact congrArg emb (hy_uniq b hab)
      · ext x
        · cases x with
          | inl a =>
            simp only [f, M, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            constructor
            · rintro ((h | h) | ⟨y', hyN, hy⟩)
              · exact absurd (Sum.inl.inj h) a.2
              · cases h
              · have : y' = Sum.inl a := hemb_inj hy
                subst this; exact hyN
            · intro h; exact Or.inr ⟨Sum.inl a, h, rfl⟩
          | inr b =>
            simp only [f, M, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            constructor
            · rintro ((h | h) | ⟨y', hyN, hy⟩)
              · cases h
              · exact absurd (Sum.inr.inj h) b.2
              · have : y' = Sum.inr b := hemb_inj hy
                subst this; exact hyN
            · intro h; exact Or.inr ⟨Sum.inr b, h, rfl⟩
        · rename_i y
          cases x <;> cases y
          · rename_i a b
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨x', y', hx, hy, h⟩)
              · exact absurd (Sum.inl.inj h) a.2
              · cases h
              · have hx' : x' = Sum.inl a := hemb_inj hx
                have hy' : y' = Sum.inl b := hemb_inj hy
                subst hx'; subst hy'; exact h
            · intro h; exact Or.inr (Or.inr ⟨Sum.inl a, Sum.inl b, rfl, rfl, h⟩)
          · rename_i a b
            simp only [f, false_iff]
            intro h; exact False.elim (by simpa [disjUnion] using N.adj_sub h)
          · rename_i a b
            simp only [f, false_iff]
            intro h; exact False.elim (by simpa [disjUnion] using N.adj_sub h)
          · rename_i a b
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨x', y', hx, hy, h⟩)
              · cases h
              · exact absurd (Sum.inr.inj h) a.2
              · have hx' : x' = Sum.inr a := hemb_inj hx
                have hy' : y' = Sum.inr b := hemb_inj hy
                subst hx'; subst hy'; exact h
            · intro h; exact Or.inr (Or.inr ⟨Sum.inr a, Sum.inr b, rfl, rfl, h⟩)
  change A.ncard = _
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), h0, h1,
    hosoya_disjUnion, hosoya_disjUnion]

def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj x y := (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun x h => by tauto⟩

lemma hosoya_star (m : ℕ) : hosoya (starGraph m) = m + 1 := by
  classical
  rw [hosoya_vertex_branch (starGraph m) 0]
  have hdel0 : delSet (starGraph m) {0} = ⊥ := by
    ext x y
    simp only [delSet, SimpleGraph.induce_adj, starGraph, bot_adj, iff_false]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact x.2 h
    · exact y.2 h
  have hdelw : ∀ w, delSet (starGraph m) {0, w} = ⊥ := by
    intro w
    ext x y
    simp only [delSet, SimpleGraph.induce_adj, starGraph, bot_adj, iff_false]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact x.2 (Or.inl h)
    · exact y.2 (Or.inl h)
  rw [hdel0, hosoya_bot]
  have hsum : ∑ w ∈ (starGraph m).neighborFinset 0, hosoya (delSet (starGraph m) {0, w}) =
      ((starGraph m).neighborFinset 0).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hdelw w, hosoya_bot]
  rw [hsum]
  have hnbr : (starGraph m).neighborFinset 0 = Finset.univ.erase 0 := by
    ext w
    rw [mem_neighborFinset, Finset.mem_erase]
    simp [starGraph]
  rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

end MO443258

-- ============================================================================
-- Stage 2: addLeaf, addTwig, pStep, attachQ, P(j), T(k), addHub
-- ============================================================================

namespace MO443258

def K1 : SimpleGraph Unit := ⊥
def K2 : SimpleGraph Bool := ⊤

lemma hosoya_K1 : hosoya K1 = 1 := hosoya_bot

lemma hosoya_K2 : hosoya K2 = 2 := by
  have e : K2 ≃g starGraph 1 := {
    toFun := fun b => if b then 1 else 0
    invFun := fun i => i ≠ 0
    left_inv := fun b => by cases b <;> decide
    right_inv := fun i => by fin_cases i <;> decide
    map_rel_iff' := by
      intro a b
      cases a <;> cases b <;> simp [starGraph, K2]
  }
  rw [hosoya_iso e, hosoya_star]

lemma hosoya_del_K2_false : hosoya (delSet K2 {false}) = 1 := by
  have h : delSet K2 {false} = ⊥ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    cases a
    · exact absurd rfl ha
    · cases b
      · exact absurd rfl hb
      · simp [delSet, K2]
  rw [h, hosoya_bot]

lemma hosoya_del_K1 : hosoya (delSet K1 {()}) = 1 := by
  have h : delSet K1 {()} = ⊥ := by
    ext ⟨a, ha⟩
    cases a; exact absurd rfl ha
  rw [h, hosoya_bot]

def addLeaf {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (V ⊕ Unit) :=
  edgeJoin G K1 u ()

def addTwig {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (V ⊕ Bool) :=
  edgeJoin G K2 u false

def pStep {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph ((V ⊕ Bool) ⊕ Unit) :=
  addLeaf (addTwig G u) (Sum.inl u)

lemma hosoya_addLeaf {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (addLeaf G u) = hosoya G + hosoya (delSet G {u}) := by
  rw [addLeaf, hosoya_edgeJoin, hosoya_K1, hosoya_del_K1, mul_one, mul_one]

lemma hosoya_addTwig {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (addTwig G u) = 2 * hosoya G + hosoya (delSet G {u}) := by
  rw [addTwig, hosoya_edgeJoin, hosoya_K2, hosoya_del_K2_false, mul_comm (hosoya G) 2, mul_one]

def iso_del_addLeaf_inr {V : Type*} (G : SimpleGraph V) (u : V) :
    delSet (addLeaf G u) {Sum.inr ()} ≃g G where
  toFun x :=
    match x with
    | ⟨Sum.inl v, _⟩ => v
    | ⟨Sum.inr (), h⟩ => False.elim (h rfl)
  invFun v := ⟨Sum.inl v, by simp⟩
  left_inv x := by
    rcases x with ⟨v | ⟨⟩, h⟩
    · rfl
    · exact False.elim (h rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨a | ⟨⟩, ha⟩ ⟨b | ⟨⟩, hb⟩
    · rfl
    · exact False.elim (hb rfl)
    · exact False.elim (ha rfl)
    · exact False.elim (ha rfl)

lemma hosoya_del_addLeaf_inr {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (addLeaf G u) {Sum.inr ()}) = hosoya G :=
  hosoya_iso (iso_del_addLeaf_inr G u)

def iso_del_addLeaf_inl_u {V : Type*} (G : SimpleGraph V) (u : V) :
    delSet (addLeaf G u) {Sum.inl u} ≃g disjUnion (delSet G {u}) K1 where
  toFun x :=
    match x with
    | ⟨Sum.inl v, h⟩ => Sum.inl ⟨v, fun hv => h (congrArg Sum.inl hv)⟩
    | ⟨Sum.inr (), _⟩ => Sum.inr ()
  invFun y :=
    match y with
    | Sum.inl ⟨v, hv⟩ => ⟨Sum.inl v, fun h => hv (Sum.inl.inj h)⟩
    | Sum.inr () => ⟨Sum.inr (), by simp⟩
  left_inv x := by
    rcases x with ⟨v | ⟨⟩, h⟩ <;> rfl
  right_inv y := by
    rcases y with ⟨v, hv⟩ | ⟨⟩ <;> rfl
  map_rel_iff' := by
    rintro ⟨a | ⟨⟩, ha⟩ ⟨b | ⟨⟩, hb⟩
    · rfl
    · simp [delSet, addLeaf, edgeJoin, disjUnion]
      intro h; exact ha (congrArg Sum.inl h)
    · simp [delSet, addLeaf, edgeJoin, disjUnion]
      intro h; exact hb (congrArg Sum.inl h)
    · rfl

lemma hosoya_del_addLeaf_inl_u {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (addLeaf G u) {Sum.inl u}) = hosoya (delSet G {u}) := by
  rw [hosoya_iso (iso_del_addLeaf_inl_u G u), hosoya_disjUnion, hosoya_K1, mul_one]

def iso_del_addTwig_inl_u {V : Type*} (G : SimpleGraph V) (u : V) :
    delSet (addTwig G u) {Sum.inl u} ≃g disjUnion (delSet G {u}) K2 where
  toFun x :=
    match x with
    | ⟨Sum.inl v, h⟩ => Sum.inl ⟨v, fun hv => h (congrArg Sum.inl hv)⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr b
  invFun y :=
    match y with
    | Sum.inl ⟨v, hv⟩ => ⟨Sum.inl v, fun h => hv (Sum.inl.inj h)⟩
    | Sum.inr b => ⟨Sum.inr b, by simp⟩
  left_inv x := by
    rcases x with ⟨v | b, h⟩ <;> rfl
  right_inv y := by
    rcases y with ⟨v, hv⟩ | b <;> rfl
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · rfl
    · change False ↔ a = u ∧ b = false
      simp only [false_iff]
      rintro ⟨h, _⟩; exact ha (congrArg Sum.inl h)
    · change False ↔ b = u ∧ a = false
      simp only [false_iff]
      rintro ⟨h, _⟩; exact hb (congrArg Sum.inl h)
    · rfl

lemma hosoya_del_addTwig_inl_u {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (addTwig G u) {Sum.inl u}) = 2 * hosoya (delSet G {u}) := by
  rw [hosoya_iso (iso_del_addTwig_inl_u G u), hosoya_disjUnion, hosoya_K2, mul_comm]

lemma hosoya_pStep {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (pStep G u) = 2 * hosoya G + 3 * hosoya (delSet G {u}) := by
  rw [pStep, hosoya_addLeaf, hosoya_addTwig, hosoya_del_addTwig_inl_u]
  omega

lemma hosoya_del_pStep_root {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (pStep G u) {Sum.inr ()}) = 2 * hosoya G + hosoya (delSet G {u}) := by
  rw [pStep, hosoya_del_addLeaf_inr, hosoya_addTwig]

-- Functoriality of addLeaf, addTwig, pStep under pointed graph isos
def iso_edgeJoin {V₁ W₁ V₂ W₂ : Type*} {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} {u₁ : V₁} {v₁ : W₁} {u₂ : V₂} {v₂ : W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (hu : eG u₁ = u₂) (hv : eH v₁ = v₂) :
    edgeJoin G₁ H₁ u₁ v₁ ≃g edgeJoin G₂ H₂ u₂ v₂ where
  toEquiv := Equiv.sumCongr eG.toEquiv eH.toEquiv
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · exact eG.map_rel_iff
    · simp [edgeJoin, ← hu, ← hv, eG.injective.eq_iff, eH.injective.eq_iff]
    · simp [edgeJoin, ← hu, ← hv, eG.injective.eq_iff, eH.injective.eq_iff]
    · exact eH.map_rel_iff

def iso_pStep {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W}
    (e : G ≃g H) (hu : e u = v) :
    pStep G u ≃g pStep H v :=
  iso_edgeJoin (iso_edgeJoin e SimpleGraph.Iso.refl hu rfl) SimpleGraph.Iso.refl
    (congrArg Sum.inl hu) rfl

-- Deleting x ≠ u commutes with addLeaf, addTwig, pStep
def iso_del_edgeJoin_left {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (v : W) (x : V) (hxu : u ≠ x) :
    delSet (edgeJoin G H u v) {Sum.inl x} ≃g edgeJoin (delSet G {x}) H ⟨u, hxu⟩ v where
  toFun y :=
    match y with
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, fun h => ha (congrArg Sum.inl h)⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr b
  invFun y :=
    match y with
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, fun h => ha (Sum.inl.inj h)⟩
    | Sum.inr b => ⟨Sum.inr b, by simp⟩
  left_inv y := by rcases y with ⟨a | b, h⟩ <;> rfl
  right_inv y := by rcases y with ⟨a, ha⟩ | b <;> rfl
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · rfl
    · simp [delSet, edgeJoin, Subtype.ext_iff]
    · simp [delSet, edgeJoin, Subtype.ext_iff]
    · rfl

def iso_del_pStep_old {V : Type*} (G : SimpleGraph V) (u x : V) (hux : u ≠ x) :
    delSet (pStep G u) {Sum.inl (Sum.inl x)} ≃g pStep (delSet G {x}) ⟨u, hux⟩ :=
  (iso_del_edgeJoin_left (addTwig G u) K1 (Sum.inl u) () (Sum.inl x)
      (fun h => hux (Sum.inl.inj h))).trans
    (iso_edgeJoin (iso_del_edgeJoin_left G K2 u false x hux) SimpleGraph.Iso.refl rfl rfl)

-- Tail-recursive suffix attachment attachQ
abbrev AttachV (V : Type*) : ℕ → Type _
  | 0 => V ⊕ Unit
  | r + 1 => AttachV ((V ⊕ Bool) ⊕ Unit) r

instance instFintypeAttachV {V : Type*} [Fintype V] : (r : ℕ) → Fintype (AttachV V r)
  | 0 => inferInstanceAs (Fintype (V ⊕ Unit))
  | r + 1 => @instFintypeAttachV ((V ⊕ Bool) ⊕ Unit) inferInstance r

instance instFiniteAttachV {V : Type*} [Finite V] : (r : ℕ) → Finite (AttachV V r)
  | 0 => inferInstanceAs (Finite (V ⊕ Unit))
  | r + 1 => @instFiniteAttachV ((V ⊕ Bool) ⊕ Unit) inferInstance r

instance instDecidableEqAttachV {V : Type*} [DecidableEq V] : (r : ℕ) → DecidableEq (AttachV V r)
  | 0 => inferInstanceAs (DecidableEq (V ⊕ Unit))
  | r + 1 => @instDecidableEqAttachV ((V ⊕ Bool) ⊕ Unit) inferInstance r

lemma card_AttachV {V : Type*} [Fintype V] :
    ∀ r : ℕ, Fintype.card (AttachV V r) = Fintype.card V + 3 * r + 1 := by
  intro r
  induction r generalizing V with
  | zero =>
    change Fintype.card (V ⊕ Unit) = Fintype.card V + 0 + 1
    simp
  | succ r ih =>
    change Fintype.card (AttachV ((V ⊕ Bool) ⊕ Unit) r) = _
    rw [ih]
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]
    omega

def attachQ {V : Type*} (G : SimpleGraph V) (u : V) : (r : ℕ) → SimpleGraph (AttachV V r)
  | 0 => addLeaf G u
  | r + 1 => attachQ (pStep G u) (Sum.inr ()) r

def embAttach {V : Type*} : (r : ℕ) → V → AttachV V r
  | 0 => Sum.inl
  | r + 1 => fun x => embAttach r (Sum.inl (Sum.inl x))

lemma embAttach_injective {V : Type*} : ∀ r : ℕ, Function.Injective (embAttach (V := V) r)
  | 0 => Sum.inl_injective
  | r + 1 => (embAttach_injective r).comp (Sum.inl_injective.comp Sum.inl_injective)

def iso_attachQ {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W}
    (e : G ≃g H) (hu : e u = v) : (r : ℕ) → attachQ G u r ≃g attachQ H v r
  | 0 => iso_edgeJoin e SimpleGraph.Iso.refl hu rfl
  | r + 1 => iso_attachQ (iso_pStep e hu) rfl r

lemma hosoya_attachQ {V : Type*} [Finite V] :
    ∀ (r : ℕ) (G : SimpleGraph V) (u : V),
      hosoya (attachQ G u r) = (hosoya G + hosoya (delSet G {u})) * 4 ^ r := by
  intro r
  induction r generalizing V with
  | zero =>
    intro G u
    simpa [attachQ] using hosoya_addLeaf G u
  | succ r ih =>
    intro G u
    change hosoya (attachQ (pStep G u) (Sum.inr ()) r) = _
    rw [ih, hosoya_pStep, hosoya_del_pStep_root]
    ring

def iso_del_attachQ_ne {V : Type*} :
    ∀ (r : ℕ) (G : SimpleGraph V) (u x : V) (hux : u ≠ x),
      delSet (attachQ G u r) {embAttach r x} ≃g attachQ (delSet G {x}) ⟨u, hux⟩ r
  | 0, G, u, x, hux => iso_del_edgeJoin_left G K1 u () x hux
  | r + 1, G, u, x, hux =>
    (iso_del_attachQ_ne r (pStep G u) (Sum.inr ()) (Sum.inl (Sum.inl x)) (by simp)).trans
      (iso_attachQ (iso_del_pStep_old G u x hux) rfl r)

lemma hosoya_del_attachQ_ne {V : Type*} [Finite V] (r : ℕ) (G : SimpleGraph V) (u x : V)
    (hux : u ≠ x) :
    hosoya (delSet (attachQ G u r) {embAttach r x}) =
      (hosoya (delSet G {x}) + hosoya (delSet (delSet G {x}) {⟨u, hux⟩})) * 4 ^ r := by
  rw [hosoya_iso (iso_del_attachQ_ne r G u x hux), hosoya_attachQ]

lemma hosoya_del_attachQ_u {V : Type*} [Finite V] (r : ℕ) (G : SimpleGraph V) (u : V) :
    hosoya (delSet (attachQ G u r) {embAttach r u}) = hosoya (delSet G {u}) * 4 ^ r := by
  cases r with
  | zero =>
    simpa [attachQ, embAttach] using hosoya_del_addLeaf_inl_u G u
  | succ r =>
    change hosoya (delSet (attachQ (pStep G u) (Sum.inr ()) r)
      {embAttach r (Sum.inl (Sum.inl u))}) = _
    rw [hosoya_del_attachQ_ne r (pStep G u) (Sum.inr ()) (Sum.inl (Sum.inl u)) (by simp)]
    -- Compute hosoya (delSet (pStep G u) {inl (inl u)}) and deleting root inr () from it!
    have eH : delSet (pStep G u) {Sum.inl (Sum.inl u)} ≃g
        disjUnion (disjUnion (delSet G {u}) K2) K1 := {
      toFun := fun y =>
        match y with
        | ⟨Sum.inl (Sum.inl a), ha⟩ =>
          Sum.inl (Sum.inl ⟨a, fun h => ha (congrArg (Sum.inl ∘ Sum.inl) h)⟩)
        | ⟨Sum.inl (Sum.inr b), _⟩ => Sum.inl (Sum.inr b)
        | ⟨Sum.inr (), _⟩ => Sum.inr ()
      invFun := fun y =>
        match y with
        | Sum.inl (Sum.inl ⟨a, ha⟩) =>
          ⟨Sum.inl (Sum.inl a), fun h => ha (Sum.inl.inj (Sum.inl.inj h))⟩
        | Sum.inl (Sum.inr b) => ⟨Sum.inl (Sum.inr b), by simp⟩
        | Sum.inr () => ⟨Sum.inr (), by simp⟩
      left_inv := fun y => by rcases y with ⟨⟨a | b⟩ | ⟨⟩, h⟩ <;> rfl
      right_inv := fun y => by rcases y with (⟨a, ha⟩ | b) | ⟨⟩ <;> rfl
      map_rel_iff' := by
        rintro ⟨⟨a | a⟩ | ⟨⟩, ha⟩ ⟨⟨b | b⟩ | ⟨⟩, hb⟩
        · rfl
        · change False ↔ a = u ∧ b = false
          simp only [false_iff]
          rintro ⟨h, _⟩; exact ha (congrArg (Sum.inl ∘ Sum.inl) h)
        · change False ↔ Sum.inl a = Sum.inl u ∧ () = ()
          simp only [false_iff]
          rintro ⟨h, _⟩; exact ha (congrArg Sum.inl h)
        · change False ↔ b = u ∧ a = false
          simp only [false_iff]
          rintro ⟨h, _⟩; exact hb (congrArg (Sum.inl ∘ Sum.inl) h)
        · rfl
        · simp [delSet, pStep, addLeaf, addTwig, edgeJoin, disjUnion]
        · change False ↔ Sum.inl b = Sum.inl u ∧ () = ()
          simp only [false_iff]
          rintro ⟨h, _⟩; exact hb (congrArg Sum.inl h)
        · simp [delSet, pStep, addLeaf, addTwig, edgeJoin, disjUnion]
        · rfl
    }
    have eH_del : delSet (delSet (pStep G u) {Sum.inl (Sum.inl u)}) {⟨Sum.inr (), by simp⟩} ≃g
        disjUnion (delSet G {u}) K2 := {
      toFun := fun y =>
        match y with
        | ⟨⟨Sum.inl (Sum.inl a), ha⟩, _⟩ =>
          Sum.inl ⟨a, fun h => ha (congrArg (Sum.inl ∘ Sum.inl) h)⟩
        | ⟨⟨Sum.inl (Sum.inr b), _⟩, _⟩ => Sum.inr b
        | ⟨⟨Sum.inr (), _⟩, h⟩ => False.elim (h rfl)
      invFun := fun y =>
        match y with
        | Sum.inl ⟨a, ha⟩ =>
          ⟨⟨Sum.inl (Sum.inl a), fun h => ha (Sum.inl.inj (Sum.inl.inj h))⟩, by simp⟩
        | Sum.inr b => ⟨⟨Sum.inl (Sum.inr b), by simp⟩, by simp⟩
      left_inv := fun y => by
        rcases y with ⟨⟨⟨a | b⟩ | ⟨⟩, h1⟩, h2⟩
        · rfl
        · rfl
        · exact False.elim (h2 rfl)
      right_inv := fun y => by rcases y with ⟨a, ha⟩ | b <;> rfl
      map_rel_iff' := by
        rintro ⟨⟨⟨a | a⟩ | ⟨⟩, ha1⟩, ha2⟩ ⟨⟨⟨b | b⟩ | ⟨⟩, hb1⟩, hb2⟩
        · rfl
        · change False ↔ a = u ∧ b = false
          simp only [false_iff]
          rintro ⟨h, _⟩; exact ha1 (congrArg (Sum.inl ∘ Sum.inl) h)
        · exact False.elim (hb2 rfl)
        · change False ↔ b = u ∧ a = false
          simp only [false_iff]
          rintro ⟨h, _⟩; exact hb1 (congrArg (Sum.inl ∘ Sum.inl) h)
        · rfl
        · exact False.elim (hb2 rfl)
        · exact False.elim (ha2 rfl)
        · exact False.elim (ha2 rfl)
        · exact False.elim (ha2 rfl)
    }
    rw [hosoya_iso eH, hosoya_iso eH_del, hosoya_disjUnion, hosoya_disjUnion, hosoya_K1, hosoya_K2]
    ring

-- Deleting w2 = inl (inr false) and w3 = inl (inr true) from pStep G u
lemma hosoya_del_pStep_w2 {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (pStep G u) {Sum.inl (Sum.inr false)}) =
      hosoya G + hosoya (delSet G {u}) := by
  have e : delSet (pStep G u) {Sum.inl (Sum.inr false)} ≃g disjUnion (addLeaf G u) K1 := {
    toFun := fun y =>
      match y with
      | ⟨Sum.inl (Sum.inl a), _⟩ => Sum.inl (Sum.inl a)
      | ⟨Sum.inl (Sum.inr false), h⟩ => False.elim (h rfl)
      | ⟨Sum.inl (Sum.inr true), _⟩ => Sum.inr ()
      | ⟨Sum.inr (), _⟩ => Sum.inl (Sum.inr ())
    invFun := fun y =>
      match y with
      | Sum.inl (Sum.inl a) => ⟨Sum.inl (Sum.inl a), by simp⟩
      | Sum.inl (Sum.inr ()) => ⟨Sum.inr (), by simp⟩
      | Sum.inr () => ⟨Sum.inl (Sum.inr true), by simp⟩
    left_inv := fun y => by
      rcases y with ⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, h⟩
      · rfl
      · exact False.elim (h rfl)
      · rfl
      · rfl
    right_inv := fun y => by rcases y with (a | ⟨⟩) | ⟨⟩ <;> rfl
    map_rel_iff' := by
      rintro ⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, ha⟩ ⟨⟨b | ⟨_ | _⟩⟩ | ⟨⟩, hb⟩ <;>
        try exact False.elim (ha rfl)
      all_goals try exact False.elim (hb rfl)
      all_goals simp [delSet, pStep, addLeaf, addTwig, edgeJoin, disjUnion, K1, K2]
  }
  rw [hosoya_iso e, hosoya_disjUnion, hosoya_addLeaf, hosoya_K1, mul_one]

lemma hosoya_del_pStep_w2_root {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (delSet (pStep G u) {Sum.inl (Sum.inr false)}) {⟨Sum.inr (), by simp⟩}) =
      hosoya G := by
  have e : delSet (delSet (pStep G u) {Sum.inl (Sum.inr false)}) {⟨Sum.inr (), by simp⟩} ≃g
      disjUnion G K1 := {
    toFun := fun y =>
      match y with
      | ⟨⟨Sum.inl (Sum.inl a), _⟩, _⟩ => Sum.inl a
      | ⟨⟨Sum.inl (Sum.inr false), h⟩, _⟩ => False.elim (h rfl)
      | ⟨⟨Sum.inl (Sum.inr true), _⟩, _⟩ => Sum.inr ()
      | ⟨⟨Sum.inr (), _⟩, h⟩ => False.elim (h rfl)
    invFun := fun y =>
      match y with
      | Sum.inl a => ⟨⟨Sum.inl (Sum.inl a), by simp⟩, by simp⟩
      | Sum.inr () => ⟨⟨Sum.inl (Sum.inr true), by simp⟩, by simp⟩
    left_inv := fun y => by
      rcases y with ⟨⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, h1⟩, h2⟩
      · rfl
      · exact False.elim (h1 rfl)
      · rfl
      · exact False.elim (h2 rfl)
    right_inv := fun y => by rcases y with a | ⟨⟩ <;> rfl
    map_rel_iff' := by
      rintro ⟨⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, ha1⟩, ha2⟩ ⟨⟨⟨b | ⟨_ | _⟩⟩ | ⟨⟩, hb1⟩, hb2⟩ <;>
        try exact False.elim (ha1 rfl)
      all_goals try exact False.elim (ha2 rfl)
      all_goals try exact False.elim (hb1 rfl)
      all_goals try exact False.elim (hb2 rfl)
      all_goals simp [delSet, pStep, addLeaf, addTwig, edgeJoin, disjUnion, K1, K2]
  }
  rw [hosoya_iso e, hosoya_disjUnion, hosoya_K1, mul_one]

lemma hosoya_del_pStep_w3 {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (pStep G u) {Sum.inl (Sum.inr true)}) =
      hosoya G + 2 * hosoya (delSet G {u}) := by
  have e : delSet (pStep G u) {Sum.inl (Sum.inr true)} ≃g
      addLeaf (addLeaf G u) (Sum.inl u) := {
    toFun := fun y =>
      match y with
      | ⟨Sum.inl (Sum.inl a), _⟩ => Sum.inl (Sum.inl a)
      | ⟨Sum.inl (Sum.inr false), _⟩ => Sum.inl (Sum.inr ())
      | ⟨Sum.inl (Sum.inr true), h⟩ => False.elim (h rfl)
      | ⟨Sum.inr (), _⟩ => Sum.inr ()
    invFun := fun y =>
      match y with
      | Sum.inl (Sum.inl a) => ⟨Sum.inl (Sum.inl a), by simp⟩
      | Sum.inl (Sum.inr ()) => ⟨Sum.inl (Sum.inr false), by simp⟩
      | Sum.inr () => ⟨Sum.inr (), by simp⟩
    left_inv := fun y => by
      rcases y with ⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, h⟩
      · rfl
      · rfl
      · exact False.elim (h rfl)
      · rfl
    right_inv := fun y => by rcases y with (a | ⟨⟩) | ⟨⟩ <;> rfl
    map_rel_iff' := by
      rintro ⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, ha⟩ ⟨⟨b | ⟨_ | _⟩⟩ | ⟨⟩, hb⟩ <;>
        try exact False.elim (ha rfl)
      all_goals try exact False.elim (hb rfl)
      all_goals simp [delSet, pStep, addLeaf, addTwig, edgeJoin, K1, K2]
  }
  rw [hosoya_iso e, hosoya_addLeaf, hosoya_addLeaf, hosoya_del_addLeaf_inl_u]
  omega

lemma hosoya_del_pStep_w3_root {V : Type*} [Finite V] (G : SimpleGraph V) (u : V) :
    hosoya (delSet (delSet (pStep G u) {Sum.inl (Sum.inr true)}) {⟨Sum.inr (), by simp⟩}) =
      hosoya G + hosoya (delSet G {u}) := by
  have e : delSet (delSet (pStep G u) {Sum.inl (Sum.inr true)}) {⟨Sum.inr (), by simp⟩} ≃g
      addLeaf G u := {
    toFun := fun y =>
      match y with
      | ⟨⟨Sum.inl (Sum.inl a), _⟩, _⟩ => Sum.inl a
      | ⟨⟨Sum.inl (Sum.inr false), _⟩, _⟩ => Sum.inr ()
      | ⟨⟨Sum.inl (Sum.inr true), h⟩, _⟩ => False.elim (h rfl)
      | ⟨⟨Sum.inr (), _⟩, h⟩ => False.elim (h rfl)
    invFun := fun y =>
      match y with
      | Sum.inl a => ⟨⟨Sum.inl (Sum.inl a), by simp⟩, by simp⟩
      | Sum.inr () => ⟨⟨Sum.inl (Sum.inr false), by simp⟩, by simp⟩
    left_inv := fun y => by
      rcases y with ⟨⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, h1⟩, h2⟩
      · rfl
      · rfl
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
    right_inv := fun y => by rcases y with a | ⟨⟩ <;> rfl
    map_rel_iff' := by
      rintro ⟨⟨⟨a | ⟨_ | _⟩⟩ | ⟨⟩, ha1⟩, ha2⟩ ⟨⟨⟨b | ⟨_ | _⟩⟩ | ⟨⟩, hb1⟩, hb2⟩ <;>
        try exact False.elim (ha1 rfl)
      all_goals try exact False.elim (ha2 rfl)
      all_goals try exact False.elim (hb1 rfl)
      all_goals try exact False.elim (hb2 rfl)
      all_goals simp [delSet, pStep, addLeaf, addTwig, edgeJoin, K1, K2]
  }
  rw [hosoya_iso e, hosoya_addLeaf]

-- Prefix graphs P j
abbrev PrefV : ℕ → Type
  | 0 => Fin 4
  | j + 1 => (PrefV j ⊕ Bool) ⊕ Unit

instance instFintypePrefV : (j : ℕ) → Fintype (PrefV j)
  | 0 => inferInstanceAs (Fintype (Fin 4))
  | j + 1 =>
    letI := instFintypePrefV j
    inferInstanceAs (Fintype ((PrefV j ⊕ Bool) ⊕ Unit))

instance instDecidableEqPrefV : (j : ℕ) → DecidableEq (PrefV j)
  | 0 => inferInstanceAs (DecidableEq (Fin 4))
  | j + 1 =>
    letI := instDecidableEqPrefV j
    inferInstanceAs (DecidableEq ((PrefV j ⊕ Bool) ⊕ Unit))

def prefRoot : (j : ℕ) → PrefV j
  | 0 => (0 : Fin 4)
  | _ + 1 => Sum.inr ()

def prefG : (j : ℕ) → SimpleGraph (PrefV j)
  | 0 => starGraph 3
  | j + 1 => pStep (prefG j) (prefRoot j)

lemma hosoya_prefG_int : ∀ j : ℕ,
    (hosoya (prefG j) : ℤ) = 3 * 4 ^ j + (-1) ^ j ∧
    (hosoya (delSet (prefG j) {prefRoot j}) : ℤ) = 2 * 4 ^ j - (-1) ^ j := by
  intro j
  induction j with
  | zero =>
    constructor
    · change (hosoya (starGraph 3) : ℤ) = _
      rw [hosoya_star]; norm_num
    · have hdel : delSet (starGraph 3) {0} = ⊥ := by
        ext x y
        simp only [delSet, SimpleGraph.induce_adj, starGraph, bot_adj, iff_false]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact x.2 h
        · exact y.2 h
      change (hosoya (delSet (starGraph 3) {0}) : ℤ) = _
      rw [hdel, hosoya_bot]; norm_num
  | succ j ih =>
    rcases ih with ⟨ha, hb⟩
    constructor
    · change (hosoya (pStep (prefG j) (prefRoot j)) : ℤ) = _
      rw [hosoya_pStep]; push_cast; rw [ha, hb]; ring
    · change (hosoya (delSet (pStep (prefG j) (prefRoot j)) {Sum.inr ()}) : ℤ) = _
      rw [hosoya_del_pStep_root]; push_cast; rw [ha, hb]; ring

-- Spine tree T k = attachQ (prefG 0) (prefRoot 0) k
abbrev TreeV (k : ℕ) : Type := AttachV (PrefV 0) k
def treeG (k : ℕ) : SimpleGraph (TreeV k) := attachQ (prefG 0) (prefRoot 0) k

-- Helper: cast iso along equality of k
def treeCastIso {k₁ k₂ : ℕ} (h : k₁ = k₂) : treeG k₁ ≃g treeG k₂ := by
  subst h; exact SimpleGraph.Iso.refl

-- Clean iso `treeIso j r : attachQ (prefG j) (prefRoot j) r ≃g treeG (j + r)`
def treeIso : (j r : ℕ) → attachQ (prefG j) (prefRoot j) r ≃g treeG (j + r)
  | 0, r => (treeCastIso (Nat.zero_add r).symm : treeG r ≃g treeG (0 + r))
  | j + 1, r =>
    (treeIso j (r + 1)).trans (treeCastIso (by omega))

-- Vertex families of `treeG k`
def vLeaf (k : ℕ) (i : Fin 3) : TreeV k := embAttach k i.succ

def vU (k : ℕ) (j : ℕ) (hj : j ≤ k) : TreeV k :=
  treeCastIso (by omega : j + (k - j) = k) ((treeIso j (k - j)) (embAttach (k - j) (prefRoot j)))

def vW2 (k : ℕ) (j : ℕ) (hj : j < k) : TreeV k :=
  treeCastIso (by omega : (j + 1) + (k - 1 - j) = k)
    ((treeIso (j + 1) (k - 1 - j)) (embAttach (k - 1 - j) (Sum.inl (Sum.inr false))))

def vW3 (k : ℕ) (j : ℕ) (hj : j < k) : TreeV k :=
  treeCastIso (by omega : (j + 1) + (k - 1 - j) = k)
    ((treeIso (j + 1) (k - 1 - j)) (embAttach (k - 1 - j) (Sum.inl (Sum.inr true))))

lemma hosoya_del_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) :
    hosoya (delSet H {e x}) = hosoya (delSet G {x}) := by
  have e' : delSet G {x} ≃g delSet H {e x} := {
    toFun := fun y => ⟨e y.1, fun h => y.2 (e.injective h)⟩
    invFun := fun y => ⟨e.symm y.1, fun h => y.2 (by
      have h' : e (e.symm y.1) = e x := congrArg e h
      simpa using h')⟩
    left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    map_rel_iff' := fun {a b} => e.map_rel_iff
  }
  exact (hosoya_iso e').symm

lemma hosoya_treeG (k : ℕ) : hosoya (treeG k) = 5 * 4 ^ k := by
  rw [treeG, hosoya_attachQ]
  have h0 := hosoya_prefG_int 0
  have ha : hosoya (prefG 0) = 4 := by omega
  have hb : hosoya (delSet (prefG 0) {prefRoot 0}) = 1 := by omega
  rw [ha, hb]

lemma hosoya_del_vLeaf (k : ℕ) (i : Fin 3) :
    hosoya (delSet (treeG k) {vLeaf k i}) = 4 * 4 ^ k := by
  classical
  rw [treeG, vLeaf]
  have hne : prefRoot 0 ≠ i.succ := (Fin.succ_ne_zero i).symm
  rw [hosoya_del_attachQ_ne k (prefG 0) (prefRoot 0) i.succ hne]
  have hG : hosoya (delSet (prefG 0) {i.succ}) = 3 := by
    let H := delSet (prefG 0) {i.succ}
    let u0 : {x : Fin 4 // x ∉ ({i.succ} : Set (Fin 4))} := ⟨0, hne⟩
    change hosoya H = 3
    rw [hosoya_vertex_branch H u0]
    have hdel0 : delSet H {u0} = ⊥ := by
      ext ⟨⟨a, ha⟩, ha0⟩ ⟨⟨b, hb⟩, hb0⟩
      simp only [delSet, H, SimpleGraph.induce_adj, prefG, starGraph, bot_adj, iff_false]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact ha0 (Subtype.ext h)
      · exact hb0 (Subtype.ext h)
    have hdelw : ∀ w, delSet H {u0, w} = ⊥ := by
      intro w
      ext ⟨⟨a, ha⟩, ha0⟩ ⟨⟨b, hb⟩, hb0⟩
      simp only [delSet, H, SimpleGraph.induce_adj, prefG, starGraph, bot_adj, iff_false]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact ha0 (Or.inl (Subtype.ext h))
      · exact hb0 (Or.inl (Subtype.ext h))
    rw [hdel0, hosoya_bot]
    have hsum : ∑ w ∈ H.neighborFinset u0, hosoya (delSet H {u0, w}) =
        (H.neighborFinset u0).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun w _ => by rw [hdelw w, hosoya_bot]
    rw [hsum]
    have hnbr : H.neighborFinset u0 = Finset.univ.erase u0 := by
      ext ⟨x, hx⟩
      rw [mem_neighborFinset, Finset.mem_erase]
      simp [H, delSet, prefG, starGraph, u0, Subtype.ext_iff]
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Fintype.card {x : Fin 4 // x ∉ ({i.succ} : Set (Fin 4))} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hcard]
  have hGu : hosoya (delSet (delSet (prefG 0) {i.succ}) {⟨prefRoot 0, hne⟩}) = 1 := by
    have hbot : delSet (delSet (prefG 0) {i.succ}) {⟨prefRoot 0, hne⟩} = ⊥ := by
      ext ⟨⟨a, ha⟩, ha0⟩ ⟨⟨b, hb⟩, hb0⟩
      simp only [delSet, SimpleGraph.induce_adj, prefG, starGraph, bot_adj, iff_false]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact ha0 (Subtype.ext h)
      · exact hb0 (Subtype.ext h)
    rw [hbot, hosoya_bot]
  rw [hG, hGu]

lemma hosoya_del_vU_int (k j : ℕ) (hj : j ≤ k) :
    (hosoya (delSet (treeG k) {vU k j hj}) : ℤ) =
      2 * 4 ^ k - (-1) ^ j * 4 ^ (k - j) := by
  unfold vU
  rw [hosoya_del_iso (treeCastIso (by omega : j + (k - j) = k)),
      hosoya_del_iso (treeIso j (k - j)),
      hosoya_del_attachQ_u]
  push_cast
  rw [(hosoya_prefG_int j).2]
  have hpow : (4 : ℤ) ^ j * 4 ^ (k - j) = 4 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  calc (2 * (4 : ℤ) ^ j - (-1) ^ j) * 4 ^ (k - j)
      = 2 * ((4 : ℤ) ^ j * 4 ^ (k - j)) - (-1) ^ j * 4 ^ (k - j) := by ring
    _ = 2 * 4 ^ k - (-1) ^ j * 4 ^ (k - j) := by rw [hpow]

lemma hosoya_del_vU_zero (k : ℕ) :
    hosoya (delSet (treeG k) {vU k 0 (Nat.zero_le k)}) = 4 ^ k := by
  have h := hosoya_del_vU_int k 0 (Nat.zero_le k)
  simp only [pow_zero, one_mul, Nat.sub_zero] at h
  have h' : (hosoya (delSet (treeG k) {vU k 0 (Nat.zero_le k)}) : ℤ) = (4 ^ k : ℕ) := by
    push_cast; linarith
  exact Int.ofNat.inj h'

lemma hosoya_del_vU_succ_int (k j : ℕ) (hj : j < k) :
    (hosoya (delSet (treeG k) {vU k (j + 1) hj}) : ℤ) =
      8 * 4 ^ (k - 1) + (-1) ^ j * 4 ^ (k - 1 - j) := by
  have h := hosoya_del_vU_int k (j + 1) hj
  have hk : k - 1 + 1 = k := by omega
  have h1 : (4 : ℤ) ^ k = 4 * 4 ^ (k - 1) := by
    conv_lhs => rw [← hk, pow_succ]
    ring
  have h2 : k - (j + 1) = k - 1 - j := by omega
  rw [h, h1, h2, pow_succ]
  ring

lemma hosoya_del_vW2_int (k j : ℕ) (hj : j < k) :
    (hosoya (delSet (treeG k) {vW2 k j hj}) : ℤ) =
      8 * 4 ^ (k - 1) + (-1) ^ j * 4 ^ (k - 1 - j) := by
  unfold vW2
  rw [hosoya_del_iso (treeCastIso (by omega : (j + 1) + (k - 1 - j) = k)),
      hosoya_del_iso (treeIso (j + 1) (k - 1 - j)),
      hosoya_del_attachQ_ne (k - 1 - j) (prefG (j + 1)) (prefRoot (j + 1))
        (Sum.inl (Sum.inr false)) (by unfold prefRoot; simp)]
  change ((hosoya (delSet (pStep (prefG j) (prefRoot j)) {Sum.inl (Sum.inr false)}) +
    hosoya (delSet (delSet (pStep (prefG j) (prefRoot j)) {Sum.inl (Sum.inr false)})
      {⟨Sum.inr (), by simp⟩})) * 4 ^ (k - 1 - j) : ℤ) = _
  rw [hosoya_del_pStep_w2, hosoya_del_pStep_w2_root]
  push_cast
  rcases hosoya_prefG_int j with ⟨ha, hb⟩
  rw [ha, hb]
  have hpow : (4 : ℤ) ^ j * 4 ^ (k - 1 - j) = 4 ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  calc ((3 * (4 : ℤ) ^ j + (-1) ^ j + (2 * 4 ^ j - (-1) ^ j) + (3 * 4 ^ j + (-1) ^ j)) *
        4 ^ (k - 1 - j))
      = 8 * ((4 : ℤ) ^ j * 4 ^ (k - 1 - j)) + (-1) ^ j * 4 ^ (k - 1 - j) := by ring
    _ = 8 * 4 ^ (k - 1) + (-1) ^ j * 4 ^ (k - 1 - j) := by rw [hpow]

lemma hosoya_del_vW3_int (k j : ℕ) (hj : j < k) :
    (hosoya (delSet (treeG k) {vW3 k j hj}) : ℤ) =
      12 * 4 ^ (k - 1) - (-1) ^ j * 4 ^ (k - 1 - j) := by
  unfold vW3
  rw [hosoya_del_iso (treeCastIso (by omega : (j + 1) + (k - 1 - j) = k)),
      hosoya_del_iso (treeIso (j + 1) (k - 1 - j)),
      hosoya_del_attachQ_ne (k - 1 - j) (prefG (j + 1)) (prefRoot (j + 1))
        (Sum.inl (Sum.inr true)) (by unfold prefRoot; simp)]
  change ((hosoya (delSet (pStep (prefG j) (prefRoot j)) {Sum.inl (Sum.inr true)}) +
    hosoya (delSet (delSet (pStep (prefG j) (prefRoot j)) {Sum.inl (Sum.inr true)})
      {⟨Sum.inr (), by simp⟩})) * 4 ^ (k - 1 - j) : ℤ) = _
  rw [hosoya_del_pStep_w3, hosoya_del_pStep_w3_root]
  push_cast
  rcases hosoya_prefG_int j with ⟨ha, hb⟩
  rw [ha, hb]
  have hpow : (4 : ℤ) ^ j * 4 ^ (k - 1 - j) = 4 ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  calc ((3 * (4 : ℤ) ^ j + (-1) ^ j + 2 * (2 * 4 ^ j - (-1) ^ j) +
        (3 * 4 ^ j + (-1) ^ j + (2 * 4 ^ j - (-1) ^ j))) * 4 ^ (k - 1 - j))
      = 12 * ((4 : ℤ) ^ j * 4 ^ (k - 1 - j)) - (-1) ^ j * 4 ^ (k - 1 - j) := by ring
    _ = 12 * 4 ^ (k - 1) - (-1) ^ j * 4 ^ (k - 1 - j) := by rw [hpow]

-- Tagging function proving pairwise distinctness of all vLeaf, vU, vW2, vW3!
inductive TreeTag : Type
  | leaf : Fin 3 → TreeTag
  | u : ℕ → TreeTag
  | w2 : ℕ → TreeTag
  | w3 : ℕ → TreeTag
  | cap : TreeTag
  deriving DecidableEq

def tagPref : (j : ℕ) → PrefV j → TreeTag
  | 0, x =>
    if h : x = 0 then TreeTag.u 0 else TreeTag.leaf ⟨x.val - 1, by omega⟩
  | j + 1, Sum.inl (Sum.inl x) => tagPref j x
  | j + 1, Sum.inl (Sum.inr false) => TreeTag.w2 j
  | j + 1, Sum.inl (Sum.inr true) => TreeTag.w3 j
  | j + 1, Sum.inr () => TreeTag.u (j + 1)

def tagAttach : (j r : ℕ) → AttachV (PrefV j) r → TreeTag
  | j, 0, Sum.inl x => tagPref j x
  | _, 0, Sum.inr () => TreeTag.cap
  | j, r + 1, x => tagAttach (j + 1) r x

def tagTree (k : ℕ) : TreeV k → TreeTag := tagAttach 0 k

lemma tagAttach_embAttach (j : ℕ) : ∀ (r : ℕ) (x : PrefV j),
    tagAttach j r (embAttach r x) = tagPref j x
  | 0, _ => rfl
  | r + 1, x => by
    change tagAttach (j + 1) r (embAttach r (Sum.inl (Sum.inl x))) = tagPref j x
    rw [tagAttach_embAttach (j + 1) r]
    rfl

lemma tagTree_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (x : TreeV k₁) :
    tagTree k₂ (treeCastIso h x) = tagTree k₁ x := by
  subst h; rfl

lemma tagTree_treeIso : ∀ (j r : ℕ) (x : AttachV (PrefV j) r),
    tagTree (j + r) (treeIso j r x) = tagAttach j r x
  | 0, r, x => by
    change tagTree (0 + r) (treeCastIso (Nat.zero_add r).symm x) = tagAttach 0 r x
    rw [tagTree_cast]
    rfl
  | j + 1, r, x => by
    change tagTree (j + 1 + r) (treeCastIso (by omega : j + (r + 1) = j + 1 + r)
      (treeIso j (r + 1) x)) = tagAttach (j + 1) r x
    rw [tagTree_cast, tagTree_treeIso j (r + 1) x]
    rfl

lemma tagTree_vLeaf (k : ℕ) (i : Fin 3) : tagTree k (vLeaf k i) = TreeTag.leaf i := by
  unfold tagTree vLeaf
  rw [tagAttach_embAttach]
  simp [tagPref, Fin.succ_ne_zero]

lemma tagTree_vU (k j : ℕ) (hj : j ≤ k) : tagTree k (vU k j hj) = TreeTag.u j := by
  unfold vU
  rw [tagTree_cast, tagTree_treeIso, tagAttach_embAttach]
  cases j <;> simp [tagPref, prefRoot]

lemma tagTree_vW2 (k j : ℕ) (hj : j < k) : tagTree k (vW2 k j hj) = TreeTag.w2 j := by
  unfold vW2
  rw [tagTree_cast, tagTree_treeIso, tagAttach_embAttach]
  rfl

lemma tagTree_vW3 (k j : ℕ) (hj : j < k) : tagTree k (vW3 k j hj) = TreeTag.w3 j := by
  unfold vW3
  rw [tagTree_cast, tagTree_treeIso, tagAttach_embAttach]
  rfl

-- Adding a hub vertex connected to S : Finset V (plus t pendant leaves on hub!)
def addHub {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b ∈ S
    | some a, none => a ∈ S
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp at h⟩

lemma hosoya_addHub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    hosoya (addHub G (S : Set V)) = hosoya G + ∑ x ∈ S, hosoya (delSet G {x}) := by
  classical
  rw [hosoya_vertex_branch (addHub G (S : Set V)) none]
  have e0 : delSet (addHub G (S : Set V)) {none} ≃g G := {
    toFun := fun y =>
      match y with
      | ⟨some a, _⟩ => a
      | ⟨none, h⟩ => False.elim (h rfl)
    invFun := fun a => ⟨some a, by simp⟩
    left_inv := fun y => by
      rcases y with ⟨a | a, h⟩
      · exact False.elim (h rfl)
      · rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by
      rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
      · exact False.elim (ha rfl)
      · exact False.elim (ha rfl)
      · exact False.elim (hb rfl)
      · rfl
  }
  have hnbr : (addHub G (S : Set V)).neighborFinset none = S.map Function.Embedding.some := by
    ext x
    rw [mem_neighborFinset]
    cases x with
    | none => simp [addHub]
    | some a => simp [addHub]
  rw [hosoya_iso e0, hnbr, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have ex : delSet (addHub G (S : Set V)) {none, some x} ≃g delSet G {x} := {
    toFun := fun y =>
      match y with
      | ⟨some a, ha⟩ => ⟨a, fun h => ha (Or.inr (congrArg some h))⟩
      | ⟨none, ha⟩ => False.elim (ha (Or.inl rfl))
    invFun := fun y => ⟨some y.1, by
      rintro (h | h)
      · cases h
      · exact y.2 (Option.some.inj h)⟩
    left_inv := fun y => by
      rcases y with ⟨a | a, ha⟩
      · exact False.elim (ha (Or.inl rfl))
      · rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by
      rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
      · exact False.elim (ha (Or.inl rfl))
      · exact False.elim (ha (Or.inl rfl))
      · exact False.elim (hb (Or.inl rfl))
      · rfl
  }
  exact hosoya_iso ex

-- Hub + t pendant leaves on a base graph G!
def addHubWithLeaves {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (t : ℕ) :
    SimpleGraph (Option (V ⊕ Fin t)) :=
  addHub (disjUnion G (⊥ : SimpleGraph (Fin t)))
    ((S.map Function.Embedding.inl ∪
      (Finset.univ : Finset (Fin t)).map Function.Embedding.inr : Finset (V ⊕ Fin t)) :
      Set (V ⊕ Fin t))

lemma hosoya_addHubWithLeaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (t : ℕ) :
    hosoya (addHubWithLeaves G S t) =
      (t + 1) * hosoya G + ∑ x ∈ S, hosoya (delSet G {x}) := by
  classical
  unfold addHubWithLeaves
  rw [hosoya_addHub, hosoya_disjUnion, hosoya_bot, mul_one]
  have hdisj : Disjoint (S.map Function.Embedding.inl)
      ((Finset.univ : Finset (Fin t)).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    cases h
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  have h1 : ∀ x ∈ S,
      hosoya (delSet (disjUnion G (⊥ : SimpleGraph (Fin t))) {Function.Embedding.inl x}) =
        hosoya (delSet G {x}) := by
    intro x _
    change hosoya (delSet (disjUnion G (⊥ : SimpleGraph (Fin t))) {Sum.inl x}) = _
    have e : delSet (disjUnion G (⊥ : SimpleGraph (Fin t))) {Sum.inl x} ≃g
        disjUnion (delSet G {x}) (⊥ : SimpleGraph (Fin t)) := {
      toFun := fun y =>
        match y with
        | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, fun h => ha (congrArg Sum.inl h)⟩
        | ⟨Sum.inr b, _⟩ => Sum.inr b
      invFun := fun y =>
        match y with
        | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, fun h => ha (Sum.inl.inj h)⟩
        | Sum.inr b => ⟨Sum.inr b, by simp⟩
      left_inv := fun y => by rcases y with ⟨a | b, h⟩ <;> rfl
      right_inv := fun y => by rcases y with ⟨a, ha⟩ | b <;> rfl
      map_rel_iff' := by
        rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> rfl
    }
    rw [hosoya_iso e, hosoya_disjUnion, hosoya_bot, mul_one]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin t)),
      hosoya (delSet (disjUnion G (⊥ : SimpleGraph (Fin t))) {Function.Embedding.inr i}) =
        hosoya G := by
    intro i _
    change hosoya (delSet (disjUnion G (⊥ : SimpleGraph (Fin t))) {Sum.inr i}) = _
    have e : delSet (disjUnion G (⊥ : SimpleGraph (Fin t))) {Sum.inr i} ≃g
        disjUnion G (⊥ : SimpleGraph {j : Fin t // j ≠ i}) := {
      toFun := fun y =>
        match y with
        | ⟨Sum.inl a, _⟩ => Sum.inl a
        | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, fun h => hb (congrArg Sum.inr h)⟩
      invFun := fun y =>
        match y with
        | Sum.inl a => ⟨Sum.inl a, by simp⟩
        | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, fun h => hb (Sum.inr.inj h)⟩
      left_inv := fun y => by rcases y with ⟨a | b, h⟩ <;> rfl
      right_inv := fun y => by rcases y with a | ⟨b, hb⟩ <;> rfl
      map_rel_iff' := by
        rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> rfl
    }
    rw [hosoya_iso e, hosoya_disjUnion, hosoya_bot, mul_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end MO443258


-- ============================================================================
-- Stage 3: Signed base-4 expansion, assembly of S, and proof of mo-443258
-- ============================================================================

namespace MO443258

lemma exists_signed_base4 : ∀ (m : ℕ) (s : Fin m → ℤ),
    (∀ i, s i = 1 ∨ s i = -1) → ∀ z : ℤ,
    ∃ d : Fin m → ℤ,
      (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1 ∨ d i = 2) ∧
      ((4 : ℤ) ^ m ∣ (z - ∑ i : Fin m, d i * s i * 4 ^ i.val))
  | 0, _, _, z => ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | m + 1, s, hs, z => by
    have h0 : ∃ d0 : ℤ, (d0 = -1 ∨ d0 = 0 ∨ d0 = 1 ∨ d0 = 2) ∧ (4 : ℤ) ∣ (z - d0 * s 0) := by
      rcases hs 0 with h1 | hm1
      · rw [h1]
        let r := z % 4
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨2, by omega, by omega⟩
        · exact ⟨-1, by omega, by omega⟩
      · rw [hm1]
        let r := (-z) % 4
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨2, by omega, by omega⟩
        · exact ⟨-1, by omega, by omega⟩
    obtain ⟨d0, hd0, ⟨q, hq⟩⟩ := h0
    obtain ⟨d', hd', ⟨q', hq'⟩⟩ :=
      exists_signed_base4 m (fun i => s i.succ) (fun i => hs i.succ) q
    refine ⟨Fin.cons d0 d', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hd0
      · intro j; simpa using hd' j
    · refine ⟨q', ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have hsum : ∑ x : Fin m, d' x * s x.succ * (4 : ℤ) ^ (x.val + 1) =
          4 * ∑ x : Fin m, d' x * s x.succ * (4 : ℤ) ^ x.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_succ]; ring
      rw [hsum]
      calc z - (d0 * s 0 + 4 * ∑ x : Fin m, d' x * s x.succ * (4 : ℤ) ^ x.val)
          = (z - d0 * s 0) - 4 * ∑ x : Fin m, d' x * s x.succ * (4 : ℤ) ^ x.val := by ring
        _ = 4 * (q - ∑ x : Fin m, d' x * s x.succ * (4 : ℤ) ^ x.val) := by rw [hq]; ring
        _ = 4 * ((4 : ℤ) ^ m * q') := by rw [hq']
        _ = (4 : ℤ) ^ (m + 1) * q' := by rw [pow_succ]; ring

lemma three_mul_sum_four_pow (m : ℕ) :
    3 * ∑ i : Fin m, (4 : ℤ) ^ i.val + 1 = (4 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : 3 * (∑ i : Fin m, (4 : ℤ) ^ i.val + (4 : ℤ) ^ m) + 1 =
        (3 * ∑ i : Fin m, (4 : ℤ) ^ i.val + 1) + 3 * (4 : ℤ) ^ m := by ring
    rw [h1, ih, pow_succ]
    ring

lemma abs_signed_base4_lt (m : ℕ) (s d : Fin m → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hd : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1 ∨ d i = 2) :
    -(4 : ℤ) ^ m < ∑ i : Fin m, d i * s i * 4 ^ i.val ∧
    ∑ i : Fin m, d i * s i * 4 ^ i.val < (4 : ℤ) ^ m := by
  have hterm : ∀ i : Fin m,
      -(2 * (4 : ℤ) ^ i.val) ≤ d i * s i * 4 ^ i.val ∧
      d i * s i * 4 ^ i.val ≤ 2 * (4 : ℤ) ^ i.val := by
    intro i
    have h4 : (0 : ℤ) ≤ 4 ^ i.val := by positivity
    rcases hs i with hsi | hsi <;> rcases hd i with hdi | hdi | hdi | hdi <;>
      simp only [hsi, hdi] <;> constructor <;> linarith
  have hlo : ∑ i : Fin m, -(2 * (4 : ℤ) ^ i.val) ≤ ∑ i : Fin m, d i * s i * 4 ^ i.val :=
    Finset.sum_le_sum fun i _ => (hterm i).1
  have hhi : ∑ i : Fin m, d i * s i * 4 ^ i.val ≤ ∑ i : Fin m, 2 * (4 : ℤ) ^ i.val :=
    Finset.sum_le_sum fun i _ => (hterm i).2
  have hsum_eq : ∑ i : Fin m, 2 * (4 : ℤ) ^ i.val = 2 * ∑ i : Fin m, (4 : ℤ) ^ i.val := by
    rw [Finset.mul_sum]
  have hsum_neg : ∑ i : Fin m, -(2 * (4 : ℤ) ^ i.val) = -(2 * ∑ i : Fin m, (4 : ℤ) ^ i.val) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
  have h3 := three_mul_sum_four_pow m
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin m, (4 : ℤ) ^ i.val :=
    Finset.sum_nonneg fun i _ => by positivity
  rw [hsum_neg] at hlo
  rw [hsum_eq] at hhi
  constructor <;> linarith

-- Disjointness helper via tagTree
lemma disjoint_of_tag {k : ℕ} {A B : Finset (TreeV k)}
    (h : ∀ x ∈ A, ∀ y ∈ B, tagTree k x ≠ tagTree k y) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  exact h x hxA x hxB rfl

-- Build a Fin m graph from any Fintype graph
lemma exists_fin_graph_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G' : SimpleGraph (Fin (Fintype.card V)), hosoya G' = hosoya G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := {
    Adj := fun x y => G.Adj (e.symm x) (e.symm y)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => G.loopless.irrefl _ h⟩
  }
  have iso : G ≃g G' := {
    toEquiv := e
    map_rel_iff' := by intro a b; simp [G']
  }
  exact ⟨G', (hosoya_iso iso).symm⟩

-- For any N ≥ 412, build a graph on Fin m with hosoya G = N and m ≤ 7 * n + 30 whenever N ≤ 4 ^ n
lemma exists_graph_hosoya_ge_412 (N : ℕ) (hN : 412 ≤ N) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      hosoya G = N ∧ ∀ n : ℕ, N ≤ 4 ^ n → m ≤ 7 * n + 30 := by
  classical
  -- Step 1: Choose k ≥ 2 maximal with (71 + 16 * k) * 4 ^ (k - 1) ≤ N
  have hex : ∃ r : ℕ, N < (71 + 16 * (r + 1)) * 4 ^ r := by
    refine ⟨N, ?_⟩
    have h1 : N < 4 ^ N := Nat.lt_pow_self (by norm_num : 1 < 4)
    have h2 : 1 ≤ 71 + 16 * (N + 1) := by omega
    calc N < 4 ^ N := h1
      _ = 1 * 4 ^ N := (one_mul _).symm
      _ ≤ (71 + 16 * (N + 1)) * 4 ^ N := Nat.mul_le_mul_right _ h2
  let k := Nat.find hex
  have hk_hi : N < (71 + 16 * (k + 1)) * 4 ^ k := Nat.find_spec hex
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk_le1 : k ≤ 1 := by omega
    interval_cases k
    · norm_num at hk_hi; omega
    · norm_num at hk_hi; omega
  have hk_lo : (71 + 16 * k) * 4 ^ (k - 1) ≤ N := by
    have hnot := Nat.find_min hex (show k - 1 < k by omega)
    have hkm1 : k - 1 + 1 = k := by omega
    rw [hkm1] at hnot
    omega
  -- Step 2: Signed base-4 digits for m = k - 1
  let m := k - 1
  have hm_pos : 1 ≤ m := by omega
  have hkm : m + 1 = k := by omega
  let s : Fin m → ℤ := fun i => (-1 : ℤ) ^ (m - i.val)
  have hs : ∀ i : Fin m, s i = 1 ∨ s i = -1 := fun i => by
    dsimp [s]
    rcases Nat.even_or_odd (m - i.val) with he | ho
    · left; exact he.neg_one_pow
    · right; exact ho.neg_one_pow
  obtain ⟨d, hd, hdiv⟩ := exists_signed_base4 m s hs (N : ℤ)
  let qSum : ℤ := ∑ i : Fin m, d i * s i * 4 ^ i.val
  have hq_bounds : -(4 : ℤ) ^ m < qSum ∧ qSum < (4 : ℤ) ^ m :=
    abs_signed_base4_lt m s d hs hd
  obtain ⟨Q, hQ⟩ := hdiv
  -- Q * 4^m = N - qSum
  -- Step 3: Build digit Finsets for i : Fin m, corresponding to j = m - i.val ∈ [1, k - 1]
  let blockSet : Fin m → Finset (TreeV k) := fun i =>
    let j := m - i.val
    have hj : j < k := by omega
    if d i = -1 then {vW3 k j hj}
    else if d i = 1 then {vW2 k j hj}
    else if d i = 2 then {vU k (j + 1) hj, vW2 k j hj}
    else ∅
  let pVal : Fin m → ℕ := fun i =>
    if d i = -1 then 12
    else if d i = 1 then 8
    else if d i = 2 then 16
    else 0
  have hblock_tags : ∀ (i : Fin m) (x : TreeV k), x ∈ blockSet i →
      tagTree k x = TreeTag.w3 (m - i.val) ∨
      tagTree k x = TreeTag.w2 (m - i.val) ∨
      tagTree k x = TreeTag.u (m - i.val + 1) := by
    intro i x hx
    dsimp only [blockSet] at hx
    split_ifs at hx with h1 h2 h3
    · rw [Finset.mem_singleton] at hx; subst hx; exact Or.inl (tagTree_vW3 k _ _)
    · rw [Finset.mem_singleton] at hx; subst hx; exact Or.inr (Or.inl (tagTree_vW2 k _ _))
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (tagTree_vU k _ _))
      · exact Or.inr (Or.inl (tagTree_vW2 k _ _))
    · simp at hx
  have hblock_sum : ∀ i : Fin m,
      ((∑ x ∈ blockSet i, hosoya (delSet (treeG k) {x}) : ℕ) : ℤ) =
        (pVal i : ℤ) * 4 ^ m + d i * s i * 4 ^ i.val := by
    intro i
    let j := m - i.val
    have hj : j < k := by omega
    have hkmj : k - 1 - j = i.val := by omega
    have h_ne_uw : vU k (j + 1) hj ≠ vW2 k j hj := by
      intro heq
      have htag := congrArg (tagTree k) heq
      rw [tagTree_vU, tagTree_vW2] at htag
      cases htag
    rcases hd i with hdi | hdi | hdi | hdi
    · -- d i = -1
      have h1 : blockSet i = {vW3 k j hj} := by simp [blockSet, j, hdi]
      have h2 : pVal i = 12 := by simp [pVal, hdi]
      rw [h1, h2, Finset.sum_singleton, hosoya_del_vW3_int k j hj, hkmj]
      simp only [hdi, s, m, j]
      ring
    · -- d i = 0
      have h1 : blockSet i = ∅ := by simp [blockSet, hdi]
      have h2 : pVal i = 0 := by simp [pVal, hdi]
      rw [h1, h2]; simp [hdi]
    · -- d i = 1
      have h1 : blockSet i = {vW2 k j hj} := by simp [blockSet, j, hdi]
      have h2 : pVal i = 8 := by simp [pVal, hdi]
      rw [h1, h2, Finset.sum_singleton, hosoya_del_vW2_int k j hj, hkmj]
      simp only [hdi, s, m, j]
      ring
    · -- d i = 2
      have h1 : blockSet i = {vU k (j + 1) hj, vW2 k j hj} := by simp [blockSet, j, hdi]
      have h2 : pVal i = 16 := by simp [pVal, hdi]
      rw [h1, h2, Finset.sum_pair h_ne_uw]
      push_cast
      rw [hosoya_del_vU_succ_int k j hj, hosoya_del_vW2_int k j hj, hkmj]
      simp only [hdi, s, m, j]
      ring
  have hblock_pw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint blockSet := by
    intro i₁ _ i₂ _ hne
    change Disjoint (blockSet i₁) (blockSet i₂)
    apply disjoint_of_tag
    intro x hx y hy htag
    have hne_val : m - i₁.val ≠ m - i₂.val := by
      intro h; exact hne (Fin.ext (by omega))
    rcases hblock_tags i₁ x hx with tx | tx | tx <;>
      rcases hblock_tags i₂ y hy with ty | ty | ty <;>
      rw [tx, ty] at htag
    · exact hne_val (TreeTag.w3.inj htag)
    · cases htag
    · cases htag
    · cases htag
    · exact hne_val (TreeTag.w2.inj htag)
    · cases htag
    · cases htag
    · cases htag
    · exact hne_val (Nat.succ.inj (TreeTag.u.inj htag))
  let S_dig : Finset (TreeV k) := Finset.univ.biUnion blockSet
  let pSum : ℕ := ∑ i : Fin m, pVal i
  have hpSum_le : pSum ≤ 16 * m := by
    have hle : ∀ i : Fin m, pVal i ≤ 16 := by
      intro i; dsimp [pVal]; split_ifs <;> omega
    calc pSum = ∑ i : Fin m, pVal i := rfl
      _ ≤ ∑ _i : Fin m, 16 := Finset.sum_le_sum fun i _ => hle i
      _ = 16 * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hS_dig_sum : ((∑ x ∈ S_dig, hosoya (delSet (treeG k) {x}) : ℕ) : ℤ) =
      (pSum : ℤ) * 4 ^ m + qSum := by
    have h1 : ∑ x ∈ S_dig, hosoya (delSet (treeG k) {x}) =
        ∑ i : Fin m, ∑ x ∈ blockSet i, hosoya (delSet (treeG k) {x}) :=
      Finset.sum_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hblock_pw hi₁ hi₂ hne)
    rw [h1, Nat.cast_sum]
    simp_rw [hblock_sum]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum]
  -- Step 4: Bound Q and define M := Q - 20 - pSum ≥ 66
  have hQ_ge : (87 + 16 * m : ℤ) ≤ Q := by
    have h1 : ((71 + 16 * k : ℕ) : ℤ) * 4 ^ m ≤ (N : ℤ) := by
      exact_mod_cast hk_lo
    have h2 : (N : ℤ) - qSum = (4 : ℤ) ^ m * Q := hQ
    have h4pos : (0 : ℤ) < 4 ^ m := by positivity
    have h3 : (4 : ℤ) ^ m * (86 + 16 * m) < (4 : ℤ) ^ m * Q := by
      have hk_eq : (k : ℤ) = (m : ℤ) + 1 := by omega
      have hN_lo : (87 + 16 * (m : ℤ)) * 4 ^ m ≤ (N : ℤ) := by
        push_cast at h1; rw [hk_eq] at h1; linarith
      nlinarith [hq_bounds.2]
    have hlt : (86 + 16 * m : ℤ) < Q := lt_of_mul_lt_mul_left h3 (le_of_lt h4pos)
    omega
  have hQ_le : Q ≤ 413 + 64 * m := by
    have h1 : (N : ℤ) < ((71 + 16 * (k + 1) : ℕ) : ℤ) * 4 ^ k := by
      exact_mod_cast hk_hi
    have h4pos : (0 : ℤ) < 4 ^ m := by positivity
    have h4k : (4 : ℤ) ^ k = 4 * 4 ^ m := by
      rw [← hkm, pow_succ]; ring
    have hk_eq : (k : ℤ) = (m : ℤ) + 1 := by omega
    have hQ' : (N : ℤ) - qSum = 4 ^ m * Q := hQ
    have h2 : (4 : ℤ) ^ m * Q < (4 : ℤ) ^ m * (414 + 64 * m) := by
      push_cast at h1
      rw [h4k, hk_eq] at h1
      linarith [hq_bounds.1, hQ']
    have hlt : Q < 414 + 64 * m := lt_of_mul_lt_mul_left h2 (le_of_lt h4pos)
    omega
  have hM_nonneg : 66 ≤ Q - 20 - (pSum : ℤ) := by omega
  let M : ℕ := (Q - 20 - (pSum : ℤ)).toNat
  have hM_eq : (M : ℤ) = Q - 20 - (pSum : ℤ) := by
    dsimp [M]; omega
  have hM_ge66 : 66 ≤ M := by omega
  have hM_le : M ≤ 393 + 64 * m := by omega
  -- Step 5: Top adjustment sets S_top0 (mod 4) and S_top5 (mod 5 * 4)
  have hk_pos : 0 < k := by omega
  let r4 := M % 4
  let S_top0 : Finset (TreeV k) :=
    if r4 = 1 then {vU k 1 hk_pos}
    else if r4 = 2 then {vU k 1 hk_pos, vW2 k 0 hk_pos}
    else if r4 = 3 then {vW3 k 0 hk_pos}
    else ∅
  let w4 : ℕ :=
    if r4 = 1 then 9
    else if r4 = 2 then 18
    else if r4 = 3 then 11
    else 0
  have hw4_le : w4 ≤ 18 := by dsimp [w4]; split_ifs <;> omega
  have hw4_mod : (M - w4) % 4 = 0 := by
    dsimp [w4, r4]; split_ifs <;> omega
  have hS_top0_sum : ∑ x ∈ S_top0, hosoya (delSet (treeG k) {x}) = w4 * 4 ^ m := by
    have h_ne : vU k 1 hk_pos ≠ vW2 k 0 hk_pos := by
      intro h; have := congrArg (tagTree k) h; rw [tagTree_vU, tagTree_vW2] at this; cases this
    have hu1 : hosoya (delSet (treeG k) {vU k 1 hk_pos}) = 9 * 4 ^ m := by
      have h := hosoya_del_vU_succ_int k 0 hk_pos
      simp only [pow_zero, one_mul, Nat.sub_zero] at h
      have h' : (hosoya (delSet (treeG k) {vU k 1 hk_pos}) : ℤ) = ((9 * 4 ^ m : ℕ) : ℤ) := by
        push_cast; linarith
      exact Int.ofNat.inj h'
    have hw20 : hosoya (delSet (treeG k) {vW2 k 0 hk_pos}) = 9 * 4 ^ m := by
      have h := hosoya_del_vW2_int k 0 hk_pos
      simp only [pow_zero, one_mul, Nat.sub_zero] at h
      have h' : (hosoya (delSet (treeG k) {vW2 k 0 hk_pos}) : ℤ) = ((9 * 4 ^ m : ℕ) : ℤ) := by
        push_cast; linarith
      exact Int.ofNat.inj h'
    have hw30 : hosoya (delSet (treeG k) {vW3 k 0 hk_pos}) = 11 * 4 ^ m := by
      have h := hosoya_del_vW3_int k 0 hk_pos
      simp only [pow_zero, one_mul, Nat.sub_zero] at h
      have h' : (hosoya (delSet (treeG k) {vW3 k 0 hk_pos}) : ℤ) = ((11 * 4 ^ m : ℕ) : ℤ) := by
        push_cast; linarith
      exact Int.ofNat.inj h'
    dsimp only [S_top0, w4]
    split_ifs
    · rw [Finset.sum_singleton, hu1]
    · rw [Finset.sum_pair h_ne, hu1, hw20]; ring
    · rw [Finset.sum_singleton, hw30]
    · simp
  let r5 := ((M - w4) / 4) % 5
  let S_top5 : Finset (TreeV k) :=
    if r5 = 1 then {vU k 0 (Nat.zero_le k)}
    else if r5 = 2 then {vLeaf k 0, vLeaf k 1, vLeaf k 2}
    else if r5 = 3 then {vLeaf k 0, vLeaf k 1}
    else if r5 = 4 then {vLeaf k 0}
    else ∅
  let w5 : ℕ :=
    if r5 = 1 then 4
    else if r5 = 2 then 48
    else if r5 = 3 then 32
    else if r5 = 4 then 16
    else 0
  have hw5_le : w5 ≤ 48 := by dsimp [w5]; split_ifs <;> omega
  have hS_top5_sum : ∑ x ∈ S_top5, hosoya (delSet (treeG k) {x}) = w5 * 4 ^ m := by
    have h01 : vLeaf k 0 ≠ vLeaf k 1 := by
      intro h; have := congrArg (tagTree k) h; rw [tagTree_vLeaf, tagTree_vLeaf] at this; cases this
    have h02 : vLeaf k 0 ≠ vLeaf k 2 := by
      intro h; have := congrArg (tagTree k) h; rw [tagTree_vLeaf, tagTree_vLeaf] at this; cases this
    have h12 : vLeaf k 1 ≠ vLeaf k 2 := by
      intro h; have := congrArg (tagTree k) h; rw [tagTree_vLeaf, tagTree_vLeaf] at this; cases this
    have h4k : 4 ^ k = 4 * 4 ^ m := by rw [← hkm, pow_succ]; ring
    have hl : ∀ i : Fin 3, hosoya (delSet (treeG k) {vLeaf k i}) = 16 * 4 ^ m := by
      intro i; rw [hosoya_del_vLeaf, h4k]; ring
    have hu0 : hosoya (delSet (treeG k) {vU k 0 (Nat.zero_le k)}) = 4 * 4 ^ m := by
      rw [hosoya_del_vU_zero, h4k]
    dsimp only [S_top5, w5]
    split_ifs
    · rw [Finset.sum_singleton, hu0]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, hl, hl, hl]; ring
    · rw [Finset.sum_pair h01, hl, hl]; ring
    · rw [Finset.sum_singleton, hl]
    · simp
  have hM_top_div : 20 ∣ (M - w4 - w5) := by
    have hle : w4 + w5 ≤ M := by omega
    have h4_eq : M - w4 = 4 * ((M - w4) / 4) := by omega
    dsimp [w5, r5]
    split_ifs <;> omega
  -- Step 6: Pairwise disjointness of S_top5, S_top0, S_dig
  have htop0_tags : ∀ x ∈ S_top0,
      tagTree k x = TreeTag.u 1 ∨ tagTree k x = TreeTag.w2 0 ∨ tagTree k x = TreeTag.w3 0 := by
    intro x hx
    dsimp only [S_top0] at hx
    split_ifs at hx with h1 h2 h3
    · rw [Finset.mem_singleton] at hx; subst hx; exact Or.inl (tagTree_vU k 1 hk_pos)
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (tagTree_vU k 1 hk_pos)
      · exact Or.inr (Or.inl (tagTree_vW2 k 0 hk_pos))
    · rw [Finset.mem_singleton] at hx; subst hx; exact Or.inr (Or.inr (tagTree_vW3 k 0 hk_pos))
    · simp at hx
  have htop5_tags : ∀ x ∈ S_top5,
      tagTree k x = TreeTag.u 0 ∨ ∃ a : Fin 3, tagTree k x = TreeTag.leaf a := by
    intro x hx
    dsimp only [S_top5] at hx
    split_ifs at hx with h1 h2 h3 h4
    · rw [Finset.mem_singleton] at hx; subst hx; exact Or.inl (tagTree_vU k 0 _)
    · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr ⟨0, tagTree_vLeaf k 0⟩
      · exact Or.inr ⟨1, tagTree_vLeaf k 1⟩
      · exact Or.inr ⟨2, tagTree_vLeaf k 2⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨0, tagTree_vLeaf k 0⟩
      · exact Or.inr ⟨1, tagTree_vLeaf k 1⟩
    · rw [Finset.mem_singleton] at hx; subst hx; exact Or.inr ⟨0, tagTree_vLeaf k 0⟩
    · simp at hx
  have hdig_tags : ∀ x ∈ S_dig,
      ∃ j : ℕ, 1 ≤ j ∧ (tagTree k x = TreeTag.w3 j ∨ tagTree k x = TreeTag.w2 j ∨
        tagTree k x = TreeTag.u (j + 1)) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hi⟩
    exact ⟨m - i.val, by omega, hblock_tags i x hi⟩
  have hdisj_50 : Disjoint S_top5 S_top0 := by
    apply disjoint_of_tag
    intro x hx y hy htag
    rcases htop5_tags x hx with tx | ⟨a, tx⟩ <;>
      rcases htop0_tags y hy with ty | ty | ty <;>
      rw [tx, ty] at htag <;> cases htag
  have hdisj_5d : Disjoint S_top5 S_dig := by
    apply disjoint_of_tag
    intro x hx y hy htag
    rcases htop5_tags x hx with tx | ⟨a, tx⟩
    · rcases hdig_tags y hy with ⟨j, hj1, ty | ty | ty⟩ <;>
        rw [tx, ty] at htag <;> cases htag
    · rcases hdig_tags y hy with ⟨j, hj1, ty | ty | ty⟩ <;>
        rw [tx, ty] at htag <;> cases htag
  have hdisj_0d : Disjoint S_top0 S_dig := by
    apply disjoint_of_tag
    intro x hx y hy htag
    rcases hdig_tags y hy with ⟨j, hj1, ty | ty | ty⟩ <;>
      rcases htop0_tags x hx with tx | tx | tx <;>
      rw [tx, ty] at htag <;>
      cases htag <;> omega
  -- Step 7: Assemble the final graph G = addHubWithLeaves (treeG k) S t
  let S : Finset (TreeV k) := S_top5 ∪ (S_top0 ∪ S_dig)
  let t : ℕ := (M - w4 - w5) / 20
  have ht_eq : 20 * t = M - w4 - w5 := by
    obtain ⟨c, hc⟩ := hM_top_div
    dsimp [t]; omega
  let Gbig := addHubWithLeaves (treeG k) S t
  have hhosoya_big : hosoya Gbig = N := by
    have hsumS : ∑ x ∈ S, hosoya (delSet (treeG k) {x}) =
        w5 * 4 ^ m + (w4 * 4 ^ m + ∑ x ∈ S_dig, hosoya (delSet (treeG k) {x})) := by
      dsimp only [S]
      rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_50, hdisj_5d⟩),
          Finset.sum_union hdisj_0d, hS_top5_sum, hS_top0_sum]
    have hG : hosoya Gbig = (t + 1) * (5 * 4 ^ k) +
        (w5 * 4 ^ m + (w4 * 4 ^ m + ∑ x ∈ S_dig, hosoya (delSet (treeG k) {x}))) := by
      dsimp only [Gbig]
      rw [hosoya_addHubWithLeaves, hosoya_treeG, hsumS]
    have h4k : (4 : ℤ) ^ k = 4 * 4 ^ m := by rw [← hkm, pow_succ]; ring
    have hG_int : (hosoya Gbig : ℤ) = (N : ℤ) := by
      rw [hG]
      push_cast
      rw [← Nat.cast_sum, hS_dig_sum, h4k]
      have ht_int : (20 * t : ℤ) = (M : ℤ) - (w4 : ℤ) - (w5 : ℤ) := by
        have hle : w4 + w5 ≤ M := by omega
        omega
      have hQ' : (N : ℤ) - qSum = 4 ^ m * Q := hQ
      calc ((t : ℤ) + 1) * (5 * (4 * 4 ^ m)) +
            ((w5 : ℤ) * 4 ^ m + ((w4 : ℤ) * 4 ^ m + ((pSum : ℤ) * 4 ^ m + qSum)))
          = (20 * (t : ℤ) + 20 + w5 + w4 + pSum) * 4 ^ m + qSum := by ring
        _ = Q * 4 ^ m + qSum := by rw [ht_int, hM_eq]; ring
        _ = (N : ℤ) := by linarith [hQ']
    exact Int.ofNat.inj hG_int
  -- Step 8: Transport to Fin (Fintype.card _) and check vertex bound!
  obtain ⟨Gfin, hGfin⟩ := exists_fin_graph_of_fintype Gbig
  refine ⟨Fintype.card (Option (TreeV k ⊕ Fin t)), Gfin, by rw [hGfin, hhosoya_big], ?_⟩
  intro n hN_le
  have hcard : Fintype.card (Option (TreeV k ⊕ Fin t)) = 3 * k + 6 + t := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, TreeV, card_AttachV]
    omega
  rw [hcard]
  have hm_le_n : m ≤ n := by
    have hpow : 4 ^ m ≤ 4 ^ n := by
      calc 4 ^ m = 1 * 4 ^ m := (one_mul _).symm
        _ ≤ (71 + 16 * k) * 4 ^ m := Nat.mul_le_mul_right _ (by omega)
        _ ≤ N := hk_lo
        _ ≤ 4 ^ n := hN_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).mp hpow
  have ht_le : t ≤ 19 + 4 * m := by
    dsimp [t]
    omega
  omega

lemma catalan_le_catalan_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  have h0 : (fun i : Fin n.succ => catalan i * catalan (n - i)) 0 ≤
      ∑ i : Fin n.succ, catalan i * catalan (n - i) :=
    Finset.single_le_sum (f := fun i : Fin n.succ => catalan i * catalan (n - i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin n.succ))
  simpa using h0

lemma catalan_mono : Monotone catalan :=
  monotone_nat_of_le_succ catalan_le_catalan_succ

lemma catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  calc n.centralBinom / (n + 1) ≤ n.centralBinom := Nat.div_le_self _ _
    _ = (2 * n).choose n := rfl
    _ ≤ ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
    _ = 4 ^ n := by rw [pow_mul]; norm_num

lemma catalan_seven : catalan 7 = 429 := by
  rw [catalan_eq_centralBinom_div]; decide

theorem main_proof :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
        m ≤ C * n ∧ {M : G.Subgraph | M.IsMatching}.ncard = catalan n := by
  refine ⟨22, by norm_num, fun n hn => ?_⟩
  by_cases h7 : 7 ≤ n
  · have hge : 412 ≤ catalan n := by
      have h := catalan_mono h7
      rw [catalan_seven] at h
      omega
    obtain ⟨m, G, hG, hbound⟩ := exists_graph_hosoya_ge_412 (catalan n) hge
    refine ⟨m, G, ?_, hG⟩
    have hm := hbound n (catalan_le_four_pow n)
    omega
  · have hlt : n ≤ 6 := by omega
    have hpos : 1 ≤ catalan n := by
      have h := catalan_mono hn
      simpa using h
    refine ⟨catalan n, starGraph (catalan n - 1) |> (fun G =>
        { Adj := fun x y => G.Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun x h => G.loopless.irrefl _ h⟩ }), ?_, ?_⟩
    · interval_cases n <;> (rw [catalan_eq_centralBinom_div]; decide)
    · let G0 := starGraph (catalan n - 1)
      let G1 : SimpleGraph (Fin (catalan n)) := {
        Adj := fun x y => G0.Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => G0.loopless.irrefl _ h⟩
      }
      have e : G1 ≃g G0 := {
        toFun := fun x => ⟨x.val, by omega⟩
        invFun := fun x => ⟨x.val, by omega⟩
        left_inv := fun x => Fin.ext rfl
        right_inv := fun x => Fin.ext rfl
        map_rel_iff' := by intro a b; rfl
      }
      change hosoya G1 = catalan n
      rw [hosoya_iso e, hosoya_star]
      omega

end MO443258

theorem OMA.solution : type_of% @OMA.S_mo_443258.main := MO443258.main_proof
