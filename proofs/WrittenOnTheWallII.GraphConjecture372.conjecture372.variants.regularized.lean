import FormalConjectures.WrittenOnTheWallII.GraphConjecture372

open SimpleGraph Finset

theorem OMA.solution :
    type_of% @WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.regularized := by
  classical
  intro α _ _ T hT hn
  have vc_le (C : Finset α) (hC : T.IsVertexCover (C : Set α)) : T.vertexCoverNum.toNat ≤ C.card := by
    have h := hC.vertexCoverNum_le; rw [Set.encard_coe_eq_coe_finsetCard] at h; exact ENat.toNat_le_of_le_natCast h
  obtain ⟨D, hD, hDc⟩ : ∃ D : Finset α, T.IsTotalDominating (D : Set α) ∧ D.card = T.totalDominationNumber := by
    have huniv : T.IsTotalDominating ((univ : Finset α) : Set α) := fun v => by
      obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      obtain ⟨W⟩ := hT.connected v w
      cases W with | nil => exact absurd rfl hw | cons h _ => exact ⟨_, by simp, h⟩
    obtain ⟨D, hD⟩ := Nat.sInf_mem (s := {n | ∃ D : Finset α, T.IsTotalNDominatingSet n D}) ⟨_, univ, huniv, rfl⟩
    exact ⟨D, hD.isTotalDominating, hD.card_eq⟩
  by_cases hp : T.pathCoverNumber ≤ 2
  · rw [show max 1 (T.pathCoverNumber - 1) = 1 by omega, mul_one, ← hDc]
    let NB2 (y : α) := ∀ a b c, T.Adj y a → T.Adj y b → T.Adj y c → a = b ∨ a = c ∨ b = c
    have hinj (X : Finset α) (hX : ∀ x ∈ X, x ∉ D → ∃ y, y ∈ D ∧ y ∉ X ∧ T.Adj x y ∧ NB2 y) : X.card ≤ D.card := by
      have hx (x : ↥(X \ D)) := mem_sdiff.mp x.2
      choose f hf using fun x : ↥(X \ D) => hX x (hx x).1 (hx x).2
      have fi : Function.Injective f := fun x y he => by
        obtain ⟨z, hz, hza⟩ := hD (f x)
        rcases (hf x).2.2.2 x y z (hf x).2.2.1.symm (he ▸ (hf y).2.2.1).symm hza with h | h | h
        · exact Subtype.ext h
        · exact ((hx x).2 (h ▸ hz)).elim
        · exact ((hx y).2 (h ▸ hz)).elim
      have hc := Fintype.card_le_of_injective (fun x => (⟨f x, mem_sdiff.mpr ⟨(hf x).1, (hf x).2.1⟩⟩ : ↥(D \ X)))
        fun _ _ h => fi (Subtype.mk.inj h)
      rw [Fintype.card_coe, Fintype.card_coe] at hc
      have := card_sdiff_add_card_inter X D; have := card_sdiff_add_card_inter D X; rw [inter_comm D X] at *; omega
    let PX {a b : α} (p : T.Walk a b) (c : Prop) (v : α) := ∃ i, i ≤ p.length ∧ p.getVert i = v ∧ (Even i ↔ c)
    have pxv {a b : α} {p : T.Walk a b} (hp : p.IsPath) (c : Prop) {i : ℕ} (hi : i ≤ p.length) :
        PX p c (p.getVert i) ↔ (Even i ↔ c) :=
      ⟨fun ⟨j, hj, hjv, hjc⟩ => hp.getVert_injOn hj hi hjv ▸ hjc, fun h => ⟨i, hi, rfl, h⟩⟩
    have pxe {a b : α} {p : T.Walk a b} (hp : p.IsPath) (c : Prop) {x y : α} (h : s(x, y) ∈ p.edges) :
        PX p c x ↔ ¬PX p c y := by
      obtain ⟨i, hi, he⟩ := p.mk_mem_edges_iff_exists.mp h
      have h1 := pxv hp c (i := i) (by omega); have h2 := pxv hp c (i := i + 1) (by omega)
      have hpar : Even (i + 1) ↔ ¬Even i := Nat.even_add_one
      rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> (rw [← hx, ← hy, h1, h2, hpar]; by_cases hi' : Even i <;> by_cases hc : c <;> simp [hi', hc])
    have pnb {a b : α} {p : T.Walk a b} (hp : p.IsPath) {y u v w : α} (hy : y ∈ p.support)
        (hu : s(y, u) ∈ p.edges) (hv : s(y, v) ∈ p.edges) (hw : s(y, w) ∈ p.edges) : u = v ∨ u = w ∨ v = w := by
      obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      have nc {z : α} (h : s(y, z) ∈ p.edges) : z = p.getVert (k + 1) ∨ z = p.getVert (k - 1) := by
        obtain ⟨i, hi, he⟩ := p.mk_mem_edges_iff_exists.mp h
        rcases Sym2.eq_iff.mp he with ⟨hx, hz⟩ | ⟨hz, hx⟩
        · exact Or.inl (hp.getVert_injOn (show i ≤ p.length by omega) hkl (hx.trans hk.symm) ▸ hz.symm)
        · have : i + 1 = k := hp.getVert_injOn (show i + 1 ≤ p.length by omega) hkl (hx.trans hk.symm)
          subst this; exact Or.inr (by rw [← hz]; simp)
      rcases nc hu with h1 | h1 <;> rcases nc hv with h2 | h2 <;> rcases nc hw with h3 | h3 <;> (subst h1 h2 h3; simp)
    have hne : {k | ∃ P : Finset (Finset α), P.card = k ∧ T.IsPathCover P}.Nonempty :=
      ⟨_, univ.image ({·}), rfl,
        fun _ h1 _ h2 hne => by obtain ⟨_, -, rfl⟩ := mem_image.mp h1; obtain ⟨_, -, rfl⟩ := mem_image.mp h2; rw [disjoint_singleton]; exact fun h => hne (h ▸ rfl),
        fun v _ => mem_biUnion.mpr ⟨{v}, mem_image_of_mem _ (mem_univ v), mem_singleton_self v⟩,
        fun _ hs => by obtain ⟨v, -, rfl⟩ := mem_image.mp hs; exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩⟩
    obtain ⟨P, hPc, hP⟩ := Nat.sInf_mem hne
    have hmem (v : α) : ∃ s ∈ P, v ∈ s := by simpa [mem_biUnion] using hP.2.1 (mem_univ v)
    obtain ⟨v0⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have hPpos : 0 < P.card := by obtain ⟨s, hs, -⟩ := hmem v0; exact card_pos.mpr ⟨s, hs⟩
    have esub {a b : α} (p : T.Walk a b) : p.edges.toFinset ⊆ T.edgeFinset := fun _ he =>
      mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hPc' : P.card ≤ 2 := hPc.trans_le hp
    rcases (by omega : P.card = 1 ∨ P.card = 2) with h1 | h2
    · obtain ⟨s, rfl⟩ := card_eq_one.mp h1
      obtain ⟨a, b, p, hpp, hs⟩ := hP.2.2 s (mem_singleton_self s)
      have hcov (v : α) : v ∈ p.support := by
        obtain ⟨s', hs', hv⟩ := hmem v; rw [mem_singleton.mp hs', hs] at hv; exact List.mem_toFinset.mp hv
      have hsupp : p.support.toFinset = univ := by ext v; simp [hcov v]
      have hn' : Fintype.card α = p.length + 1 := by rw [← card_univ, ← hsupp, List.toFinset_card_of_nodup hpp.support_nodup, Walk.length_support]
      have hE : p.edges.toFinset = T.edgeFinset := eq_of_subset_of_card_le (esub p) <| by
        have := hT.card_edgeFinset; rw [List.toFinset_card_of_nodup hpp.isTrail.edges_nodup, Walk.length_edges]; omega
      have hall (x y : α) (h : T.Adj x y) : s(x, y) ∈ p.edges := List.mem_toFinset.mp (hE ▸ mem_edgeFinset.mpr h)
      let X := univ.filter (PX p True)
      have hmx (v : α) : v ∈ X ↔ PX p True v := by simp [X]
      refine (vc_le X fun x y h => by
        simp only [mem_coe, hmx]; exact (Classical.em _).imp_right fun hx => not_not.mp fun hy => hx ((pxe hpp True (hall x y h)).mpr hy)).trans (hinj X fun x hx _ => ?_)
      obtain ⟨y, hyD, hxy⟩ := hD x
      exact ⟨y, hyD, (hmx y).not.mpr ((pxe hpp True (hall x y hxy)).mp ((hmx x).mp hx)), hxy,
        fun _ _ _ ha hb hc => pnb hpp (hcov y) (hall _ _ ha) (hall _ _ hb) (hall _ _ hc)⟩
    · obtain ⟨s1, s2, hne12, rfl⟩ := card_eq_two.mp h2
      obtain ⟨a1, b1, p1, hp1, hs1⟩ := hP.2.2 s1 (by simp)
      obtain ⟨a2, b2, p2, hp2, hs2⟩ := hP.2.2 s2 (by simp)
      have hdisj (v : α) (h1 : v ∈ p1.support) (h2 : v ∈ p2.support) : False := by
        have hdj := hP.1 s1 (by simp) s2 (by simp) hne12; rw [hs1, hs2] at hdj
        exact disjoint_left.mp hdj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
      have hcov (v : α) : v ∈ p1.support ∨ v ∈ p2.support := by
        obtain ⟨s', hs', hv⟩ := hmem v
        rcases mem_insert.mp hs' with rfl | hs'
        · exact Or.inl (List.mem_toFinset.mp (hs1 ▸ hv))
        · exact Or.inr (List.mem_toFinset.mp (hs2 ▸ mem_singleton.mp hs' ▸ hv))
      obtain ⟨W⟩ := hT.connected a1 a2
      obtain ⟨d, -, hu1, hw1⟩ := W.exists_boundary_dart {v | v ∈ p1.support} p1.start_mem_support fun h => hdisj a2 h p2.start_mem_support
      set u := d.fst; set w := d.snd
      have hw2 : w ∈ p2.support := (hcov w).resolve_left hw1
      have hu2 : u ∉ p2.support := hdisj u hu1
      have hsd : Disjoint p1.support.toFinset p2.support.toFinset := disjoint_left.mpr fun v h1 h2 => hdisj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
      have hn' : Fintype.card α = (p1.length + 1) + (p2.length + 1) := by
        rw [← card_univ, ← show p1.support.toFinset ∪ p2.support.toFinset = univ by ext v; simpa using hcov v,
          card_union_of_disjoint hsd, List.toFinset_card_of_nodup hp1.support_nodup, List.toFinset_card_of_nodup hp2.support_nodup,
          Walk.length_support, Walk.length_support]
      have hEd : Disjoint p1.edges.toFinset p2.edges.toFinset := disjoint_left.mpr fun e h1 h2 => by
        induction e using Sym2.ind with | h x y => exact hdisj x (p1.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h1)) (p2.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h2))
      have hnot : s(u, w) ∉ p1.edges.toFinset ∪ p2.edges.toFinset := fun h => (mem_union.mp h).elim
        (fun h => hw1 (p1.snd_mem_support_of_mem_edges (List.mem_toFinset.mp h)))
        (fun h => hu2 (p2.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h)))
      have hE : insert s(u, w) (p1.edges.toFinset ∪ p2.edges.toFinset) = T.edgeFinset := eq_of_subset_of_card_le
        (fun _ he => (mem_insert.mp he).elim (fun e => e ▸ mem_edgeFinset.mpr d.adj) fun he => (mem_union.mp he).elim (fun h => esub p1 h) (fun h => esub p2 h)) <| by
          rw [card_insert_of_notMem hnot, card_union_of_disjoint hEd, List.toFinset_card_of_nodup hp1.isTrail.edges_nodup,
            List.toFinset_card_of_nodup hp2.isTrail.edges_nodup, Walk.length_edges, Walk.length_edges]
          have := hT.card_edgeFinset; omega
      have hall (x y : α) (h : T.Adj x y) : s(x, y) = s(u, w) ∨ s(x, y) ∈ p1.edges ∨ s(x, y) ∈ p2.edges := by
        simpa using (hE ▸ mem_edgeFinset.mpr h : s(x, y) ∈ insert s(u, w) (p1.edges.toFinset ∪ p2.edges.toFinset))
      have sne {x y z t : α} (h1 : x ≠ z) (h2 : x ≠ t) : s(x, y) ≠ s(z, t) := fun h => (Sym2.eq_iff.mp h).elim (fun h => h1 h.1) (fun h => h2 h.1)
      have hNB (y : α) (hyu : y ≠ u) (hyw : y ≠ w) : NB2 y := fun a' b' c' ha hb hc => by
        have loc {z : α} (h : T.Adj y z) : (y ∈ p1.support → s(y, z) ∈ p1.edges) ∧ (y ∈ p2.support → s(y, z) ∈ p2.edges) := by
          rcases hall y z h with h' | h' | h'
          · exact absurd h' (sne hyu hyw)
          · exact ⟨fun _ => h', fun hy2 => absurd hy2 (hdisj y (p1.fst_mem_support_of_mem_edges h'))⟩
          · exact ⟨fun hy1 => absurd (p2.fst_mem_support_of_mem_edges h') (hdisj y hy1), fun _ => h'⟩
        rcases hcov y with hy | hy
        · exact pnb hp1 hy ((loc ha).1 hy) ((loc hb).1 hy) ((loc hc).1 hy)
        · exact pnb hp2 hy ((loc ha).2 hy) ((loc hb).2 hy) ((loc hc).2 hy)
      let elig (x z : α) := x ∈ D ∨ ∃ y ∈ D, T.Adj x y ∧ y ≠ z
      obtain ⟨iu, hiu, hiul⟩ := Walk.mem_support_iff_exists_getVert.mp hu1
      obtain ⟨iw, hiw, hiwl⟩ := Walk.mem_support_iff_exists_getVert.mp hw2
      let c := Even iu ↔ elig u w; let c' := Even iw ↔ elig w u
      let X := univ.filter fun v => PX p1 c v ∨ PX p2 c' v
      have mX1 {v : α} (hv : v ∈ p1.support) : v ∈ X ↔ PX p1 c v := by
        simp only [X, mem_filter, mem_univ, true_and]; exact ⟨fun h => h.resolve_right fun ⟨i, _, e, _⟩ => hdisj v hv (e ▸ p2.getVert_mem_support i), Or.inl⟩
      have mX2 {v : α} (hv : v ∈ p2.support) : v ∈ X ↔ PX p2 c' v := by
        simp only [X, mem_filter, mem_univ, true_and]; exact ⟨fun h => h.resolve_left fun ⟨i, _, e, _⟩ => hdisj v (e ▸ p1.getVert_mem_support i) hv, Or.inr⟩
      have eX {x y : α} (h : s(x, y) ∈ p1.edges ∨ s(x, y) ∈ p2.edges) : x ∈ X ↔ y ∉ X := h.elim
        (fun h => by rw [mX1 (p1.fst_mem_support_of_mem_edges h), mX1 (p1.snd_mem_support_of_mem_edges h)]; exact pxe hp1 c h)
        (fun h => by rw [mX2 (p2.fst_mem_support_of_mem_edges h), mX2 (p2.snd_mem_support_of_mem_edges h)]; exact pxe hp2 c' h)
      have hu : u ∈ X ↔ elig u w := by
        have h := (mX1 hu1).trans (hiu ▸ pxv hp1 c hiul); by_cases e : Even iu <;> simp [h, c, e]
      have hw : w ∈ X ↔ elig w u := by
        have h := (mX2 hw2).trans (hiw ▸ pxv hp2 c' hiwl); by_cases e : Even iw <;> simp [h, c', e]
      have huwX : u ∈ X ∨ w ∈ X := by
        by_cases h : elig u w; · exact Or.inl (hu.mpr h)
        obtain ⟨y, hyD, hy⟩ := hD u
        have he : y = w := by by_contra hn; exact h (Or.inr ⟨y, hyD, hy, hn⟩)
        exact Or.inr (hw.mpr (Or.inl (he ▸ hyD)))
      refine (vc_le X fun x y h => by
        simp only [mem_coe]; rcases hall x y h with h' | h'
        · rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huwX; exact huwX.symm
        · exact (Classical.em (x ∈ X)).imp_right fun hx => not_not.mp fun hy => hx ((eX h').mpr hy)).trans (hinj X fun x hx hxD => ?_)
      obtain ⟨y, hyD, hxy, hne⟩ : ∃ y ∈ D, T.Adj x y ∧ s(x, y) ≠ s(u, w) := by
        by_cases hxu : x = u
        · subst x; obtain ⟨y, hyD, hy, hyw⟩ := (hu.mp hx).resolve_left hxD
          exact ⟨y, hyD, hy, fun h => hyw (Sym2.congr_right.mp h)⟩
        by_cases hxw : x = w
        · subst x; obtain ⟨y, hyD, hy, hyu⟩ := (hw.mp hx).resolve_left hxD
          exact ⟨y, hyD, hy, fun h => hyu (Sym2.congr_right.mp (by rwa [Sym2.eq_swap (a := u)] at h))⟩
        obtain ⟨y, hyD, hy⟩ := hD x; exact ⟨y, hyD, hy, sne hxu hxw⟩
      have hyX : y ∉ X := (eX ((hall x y hxy).resolve_left hne)).mp hx
      exact ⟨y, hyD, hyX, hxy, hNB y (fun e => hyX (e ▸ hu.mpr (Or.inl (e ▸ hyD)))) (fun e => hyX (e ▸ hw.mpr (Or.inl (e ▸ hyD))))⟩
  · refine le_trans (b := 2 * D.card) ?_ (by rw [← hDc, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega : 2 ≤ max 1 (T.pathCoverNumber - 1)))
    choose f hfD hfA using hD
    let O := Dᶜ; let EOO := T.edgeFinset.filter fun e => ∀ v ∈ e, v ∉ D; let EDO := O.image fun v => s(v, f v)
    have hsub : EOO ∪ EDO ⊆ T.edgeFinset := fun e he => (mem_union.mp he).elim (fun h => (mem_filter.mp h).1)
      fun h => by obtain ⟨v, -, rfl⟩ := mem_image.mp h; exact mem_edgeFinset.mpr (hfA v)
    have hdisj : Disjoint EOO EDO := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨v, -, rfl⟩ := mem_image.mp h2; exact (mem_filter.mp h1).2 (f v) (Sym2.mem_mk_right _ _) (hfD v)
    have hEDO : EDO.card = O.card := card_image_of_injOn fun v hv v' _ h =>
      (Sym2.eq_iff.mp h).elim And.left fun ⟨h1, _⟩ => absurd (h1 ▸ hfD v') (mem_compl.mp hv)
    have hO : O.card + D.card = Fintype.card α := by rw [card_compl]; have := card_le_univ D; omega
    have hE := hT.card_edgeFinset
    have hcnt : EOO.card + O.card ≤ T.edgeFinset.card := by rw [← hEDO, ← card_union_of_disjoint hdisj]; exact card_le_card hsub
    let C := D ∪ EOO.image fun e => e.out.1
    have hC : T.IsVertexCover (C : Set α) := fun x y hxy => by
      by_cases hx : x ∈ D; · exact Or.inl (mem_union_left _ hx)
      by_cases hy : y ∈ D; · exact Or.inr (mem_union_left _ hy)
      have he : s(x, y) ∈ EOO := mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, fun v hv => (Sym2.mem_iff.mp hv).elim (fun h => h ▸ hx) (fun h => h ▸ hy)⟩
      have hm : (s(x, y)).out.1 ∈ C := mem_union_right _ (mem_image_of_mem _ he)
      exact (Sym2.mem_iff.mp (Sym2.out_fst_mem s(x, y))).elim (fun h => Or.inl (h ▸ hm)) (fun h => Or.inr (h ▸ hm))
    have hCc : C.card ≤ D.card + EOO.card := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have := vc_le C hC; omega
