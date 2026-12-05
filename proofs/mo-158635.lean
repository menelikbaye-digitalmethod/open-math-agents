import OMAStatements.S_mo_158635

namespace JohnsonHC

open OMA.S_mo_158635
open SimpleGraph Finset

section ListWalk

/-- Construct a `SimpleGraph.Walk` from a nonempty list whose consecutive elements are adjacent. -/
def walkOfList {V : Type*} {G : SimpleGraph V} :
    (L : List V) → (hL : L ≠ []) → (hchain : L.IsChain G.Adj) →
    G.Walk (L.head hL) (L.getLast hL)
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => Walk.nil
  | _ :: y :: rest, _, hchain =>
    Walk.cons (List.isChain_cons_cons.mp hchain).1
      (walkOfList (y :: rest) (List.cons_ne_nil y rest) (List.isChain_cons_cons.mp hchain).2)

lemma walkOfList_support {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hchain : L.IsChain G.Adj),
      (walkOfList L hL hchain).support = L
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => rfl
  | x :: y :: rest, _, hchain => by
    have hrec := walkOfList_support (y :: rest) (List.cons_ne_nil y rest) (List.isChain_cons_cons.mp hchain).2
    change x :: (walkOfList (y :: rest) (List.cons_ne_nil y rest) (List.isChain_cons_cons.mp hchain).2).support =
      x :: y :: rest
    exact congrArg (List.cons x) hrec

lemma walk_isChain_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.support.IsChain G.Adj
  | _, _, .nil => List.IsChain.singleton _
  | _, _, .cons (v := w) h p => by
    have hp := walk_isChain_support p
    rw [Walk.support_cons]
    cases hsup : p.support with
    | nil => exact (Walk.support_ne_nil p hsup).elim
    | cons y rest =>
      rw [hsup] at hp
      have hy : y = w := by
        have := Walk.head_support p
        simp [hsup] at this
        exact this
      subst hy
      exact List.IsChain.cons_cons h hp

lemma isHamiltonian_nodup {V : Type*} {inst : DecidableEq V} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : @Walk.IsHamiltonian V inst G u v p) : p.support.Nodup :=
  (@Walk.IsHamiltonian.isPath V inst G u v p hp).support_nodup

lemma isHamiltonian_mem {V : Type*} {inst : DecidableEq V} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : @Walk.IsHamiltonian V inst G u v p) (x : V) : x ∈ p.support :=
  @Walk.IsHamiltonian.mem_support V inst G u v p hp x

lemma isHamiltonian_reverse {V : Type*} {inst : DecidableEq V} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : @Walk.IsHamiltonian V inst G u v p) :
    @Walk.IsHamiltonian V inst G v u p.reverse := fun x => by
  rw [Walk.support_reverse, List.count_reverse]; exact hp x

/-- A nodup list covering all vertices yields a Hamiltonian walk for ANY `DecidableEq` instance. -/
lemma exists_hamWalk_of_list {V : Type*} {inst : DecidableEq V} {G : SimpleGraph V}
    {u v : V} (L : List V) (hL : L ≠ [])
    (hhead : L.head hL = u) (hlast : L.getLast hL = v)
    (hchain : L.IsChain G.Adj) (hnodup : L.Nodup) (hmem : ∀ x : V, x ∈ L) :
    ∃ p : G.Walk u v, @Walk.IsHamiltonian V inst G u v p := by
  subst hhead hlast
  refine ⟨walkOfList L hL hchain, ?_⟩
  have hpath : (walkOfList L hL hchain).IsPath :=
    Walk.IsPath.mk' (by rw [walkOfList_support]; exact hnodup)
  exact @Walk.IsPath.isHamiltonian_of_mem V inst G _ _ _ hpath (fun x => by
    rw [walkOfList_support]; exact hmem x)

/-- Transport `HamiltonConnected` along a graph isomorphism. -/
lemma hamiltonConnected_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : HamiltonConnected G) :
    HamiltonConnected H := by
  intro u v huv
  have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
  obtain ⟨p, hp⟩ := hG (e.symm u) (e.symm v) hne
  have hnodup : (p.support.map e).Nodup := (isHamiltonian_nodup hp).map e.injective
  have hmem : ∀ x : W, x ∈ p.support.map e := fun x =>
    List.mem_map.mpr ⟨e.symm x, isHamiltonian_mem hp (e.symm x), e.apply_symm_apply x⟩
  have hchain : (p.support.map e).IsChain H.Adj := by
    rw [List.isChain_iff_getElem]
    have hc := List.isChain_iff_getElem.mp (walk_isChain_support p)
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact e.map_rel_iff.mpr (hc i hi)
  have hneL : p.support.map e ≠ [] := fun h => Walk.support_ne_nil p (List.map_eq_nil_iff.mp h)
  have hhead : (p.support.map e).head hneL = u := by
    simp only [List.head_map]; rw [Walk.head_support]; exact e.apply_symm_apply u
  have hlast : (p.support.map e).getLast hneL = v := by
    simp only [List.getLast_map]; rw [Walk.getLast_support]; exact e.apply_symm_apply v
  exact exists_hamWalk_of_list (p.support.map e) hneL hhead hlast hchain hnodup hmem

/-- Every complete graph `⊤` on a finite type is Hamilton-connected. -/
lemma hamiltonConnected_top {V : Type*} [Fintype V] :
    HamiltonConnected (⊤ : SimpleGraph V) := by
  classical
  intro u v huv
  let rest : List V := ((Finset.univ.erase u).erase v).toList
  let L : List V := u :: (rest ++ [v])
  have hL : L ≠ [] := List.cons_ne_nil _ _
  have hu_rest : u ∉ rest := by simp [rest]
  have hv_rest : v ∉ rest := by simp [rest]
  have hnodup_rest : rest.Nodup := Finset.nodup_toList _
  have hnodup : L.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp [hu_rest, huv]
    · rw [List.nodup_append]
      refine ⟨hnodup_rest, List.nodup_singleton v, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb hab
      exact hv_rest ha
  have hmem : ∀ x : V, x ∈ L := by
    intro x
    by_cases hxu : x = u
    · simp [L, hxu]
    · by_cases hxv : x = v
      · simp [L, hxv]
      · simp [L, rest, hxu, hxv]
  have hchain : L.IsChain (⊤ : SimpleGraph V).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact (hnodup.getElem_inj_iff (i := i) (j := i + 1) (hi := by omega) (hj := hi)).ne.mpr (by omega)
  have hlast : L.getLast hL = v := by simp [L]
  exact exists_hamWalk_of_list L hL rfl hlast hchain hnodup hmem

/-- Concatenate two `IsChain` lists across a bridge edge. -/
lemma isChain_append_of_adj {V : Type*} {R : V → V → Prop}
    {L₁ L₂ : List V} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (hc₁ : L₁.IsChain R) (hc₂ : L₂.IsChain R)
    (hbridge : R (L₁.getLast h₁) (L₂.head h₂)) :
    (L₁ ++ L₂).IsChain R := by
  rw [List.isChain_iff_getElem] at hc₁ hc₂ ⊢
  intro i hi
  simp only [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hc₁ i hlt
  · by_cases heq : i + 1 = L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h1' : L₁[i] = L₁.getLast h₁ := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h2' : L₂[i + 1 - L₁.length] = L₂.head h₂ := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [h1', h2']
      exact hbridge
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have := hc₂ (i - L₁.length) (by omega)
      convert this using 2; omega

lemma isChain_take {V : Type*} {R : V → V → Prop} {L : List V} (h : L.IsChain R) (k : ℕ) :
    (L.take k).IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact h i (by omega)

lemma isChain_drop {V : Type*} {R : V → V → Prop} {L : List V} (h : L.IsChain R) (k : ℕ) :
    (L.drop k).IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have := h (k + i) (by omega)
  simpa [Nat.add_assoc] using this

lemma isChain_map {V W : Type*} {R : V → V → Prop} {S : W → W → Prop} (f : V → W)
    (hf : ∀ a b, R a b → S (f a) (f b)) {L : List V} (h : L.IsChain R) :
    (L.map f).IsChain S := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  exact hf _ _ (h i hi)

end ListWalk

section Symmetry

/-- Permuting `Fin n` gives an automorphism of `johnson n k`. -/
def permJV {n k : ℕ} (σ : Equiv.Perm (Fin n)) : JV n k ≃ JV n k where
  toFun s := ⟨s.1.map σ.toEmbedding, by simp [s.2]⟩
  invFun s := ⟨s.1.map σ.symm.toEmbedding, by simp [s.2]⟩
  left_inv s := by ext x; simp
  right_inv s := by ext x; simp

def johnsonPermIso {n k : ℕ} (σ : Equiv.Perm (Fin n)) : johnson n k ≃g johnson n k where
  toEquiv := permJV σ
  map_rel_iff' := by
    intro s t
    simp only [johnson, permJV, Equiv.coe_fn_mk, ne_eq]
    have hmap : (s.1 ∩ t.1).map σ.toEmbedding = s.1.map σ.toEmbedding ∩ t.1.map σ.toEmbedding := by
      ext x; simp
    constructor
    · rintro ⟨hne, hcard⟩
      refine ⟨fun h => hne (by subst h; rfl), ?_⟩
      rw [← Finset.card_map σ.toEmbedding, hmap]
      exact hcard
    · rintro ⟨hne, hcard⟩
      refine ⟨fun h => hne ((permJV σ).injective h), ?_⟩
      rw [← hmap, Finset.card_map]
      exact hcard

/-- Complementation `s ↦ univ \ s` gives an isomorphism `johnson n k ≃g johnson n (n - k)`. -/
def compJV {n k : ℕ} (hkn : k ≤ n) : JV n k ≃ JV n (n - k) where
  toFun s := ⟨Finset.univ \ s.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, s.2]⟩
  invFun s := ⟨Finset.univ \ s.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, s.2]
    omega⟩
  left_inv s := by ext x; simp
  right_inv s := by ext x; simp

lemma card_compl_inter {n k : ℕ} (hkn : k ≤ n) (s t : JV n k) :
    ((Finset.univ \ s.1) ∩ (Finset.univ \ t.1)).card + k = n - k + (s.1 ∩ t.1).card := by
  have h1 : (Finset.univ \ s.1) ∩ (Finset.univ \ t.1) = Finset.univ \ (s.1 ∪ t.1) := by
    ext x; simp [not_or]
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hu := Finset.card_union_add_card_inter s.1 t.1
  have hle : (s.1 ∪ t.1).card ≤ n := by
    calc (s.1 ∪ t.1).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  rw [s.2, t.2] at hu
  omega

def johnsonCompIso {n k : ℕ} (hkn : k ≤ n) : johnson n k ≃g johnson n (n - k) where
  toEquiv := compJV hkn
  map_rel_iff' := by
    intro s t
    have hci := card_compl_inter hkn s t
    have hle1 : (s.1 ∩ t.1).card ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_left) s.2.le
    change (compJV hkn s ≠ compJV hkn t ∧ ((compJV hkn s).1 ∩ (compJV hkn t).1).card = n - k - 1) ↔
      (s ≠ t ∧ (s.1 ∩ t.1).card = k - 1)
    rw [(compJV hkn).injective.ne_iff]
    simp only [compJV, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne, hc⟩
      refine ⟨hne, ?_⟩
      have hlt : (s.1 ∩ t.1).card < k := by
        by_contra hge
        have heq : (s.1 ∩ t.1).card = k := by omega
        have hsub : s.1 ∩ t.1 = s.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.2, heq])
        have hst : s.1 = t.1 := Finset.eq_of_subset_of_card_le
          (fun x hx => (Finset.mem_inter.mp (hsub.symm ▸ hx)).2) (by rw [s.2, t.2])
        exact hne (Subtype.ext hst)
      omega
    · rintro ⟨hne, hc⟩
      refine ⟨hne, ?_⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        have hs : s.1 = ∅ := Finset.card_eq_zero.mp (by rw [s.2, hk0'])
        have ht : t.1 = ∅ := Finset.card_eq_zero.mp (by rw [t.2, hk0'])
        exact hne (Subtype.ext (hs.trans ht.symm))
      have hnkpos : 0 < n - k := by
        by_contra hnk0
        have hkn' : k = n := by omega
        have hs : s.1 = Finset.univ := Finset.eq_univ_of_card s.1 (by rw [s.2, hkn', Fintype.card_fin])
        have ht : t.1 = Finset.univ := Finset.eq_univ_of_card t.1 (by rw [t.2, hkn', Fintype.card_fin])
        exact hne (Subtype.ext (hs.trans ht.symm))
      omega

/-- Lifting a graph isomorphism `e : G ≃g H` to induced subgraphs on `{v | v ∉ S}` and
`{w | w ∉ S.map e.toEquiv.toEmbedding}`. -/
def induceComplIso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    (G.induce {v | v ∉ S}) ≃g (H.induce {w | w ∉ S.map e.toEquiv.toEmbedding}) where
  toFun x := ⟨e x.1, by
    intro h
    rcases Finset.mem_map.mp h with ⟨y, hy, hyx⟩
    exact x.2 (e.injective hyx ▸ hy)⟩
  invFun y := ⟨e.symm y.1, by
    intro h
    exact y.2 (Finset.mem_map.mpr ⟨e.symm y.1, h, e.apply_symm_apply y.1⟩)⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_rel_iff' := by
    intro x y
    exact e.map_rel_iff

lemma hamiltonConnected_of_perm {n k : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (JV n k))
    (h : HamiltonConnected ((johnson n k).induce {v | v ∉ S.map (permJV σ).toEmbedding})) :
    HamiltonConnected ((johnson n k).induce {v | v ∉ S}) :=
  hamiltonConnected_of_iso (induceComplIso (johnsonPermIso σ) S).symm h

lemma hamiltonConnected_of_comp {n k : ℕ} (hkn : k ≤ n) (S : Finset (JV n k))
    (h : HamiltonConnected ((johnson n (n - k)).induce {v | v ∉ S.map (compJV hkn).toEmbedding})) :
    HamiltonConnected ((johnson n k).induce {v | v ∉ S}) :=
  hamiltonConnected_of_iso (induceComplIso (johnsonCompIso hkn) S).symm h

end Symmetry

section Splicing

open Classical in
/-- Splice a Hamiltonian path in `{x | ¬ P x}` into a Hamiltonian path in `{x | P x}` across
a consecutive edge `(L[i], L[i+1])`. -/
lemma splice_same_side {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : V → Prop)
    (hP : HamiltonConnected (G.induce {x | P x}))
    (hNP : HamiltonConnected (G.induce {x | ¬ P x}))
    {u v : V} (hu : P u) (hv : P v) (huv : u ≠ v)
    (hsplice : ∀ (L : List {x : V // P x}),
      L.Nodup → (∀ x, x ∈ L) → L.IsChain (G.induce {x | P x}).Adj → 2 ≤ L.length →
      ∃ i : ℕ, ∃ hi : i + 1 < L.length, ∃ x₁ x₂ : {x : V // ¬ P x},
        x₁ ≠ x₂ ∧ G.Adj L[i].1 x₁.1 ∧ G.Adj x₂.1 L[i + 1].1) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨p1, hp1⟩ := hP ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))
  have hL1ne : p1.support ≠ [] := Walk.support_ne_nil p1
  have hlen1 : 2 ≤ p1.support.length := by
    have h1_lt : 1 ≤ p1.length := by
      by_contra h0
      have hlen0 : p1.length = 0 := by omega
      cases p1 with
      | nil => exact huv rfl
      | cons _ _ => simp at hlen0
    rw [Walk.length_support]; omega
  obtain ⟨i, hi, x₁, x₂, hxne, hadj1, hadj2⟩ :=
    hsplice p1.support (isHamiltonian_nodup hp1) (isHamiltonian_mem hp1) (walk_isChain_support p1) hlen1
  obtain ⟨p0, hp0⟩ := hNP x₁ x₂ hxne
  let pre := (p1.support.take (i + 1)).map Subtype.val
  let mid := p0.support.map Subtype.val
  let suf := (p1.support.drop (i + 1)).map Subtype.val
  let L := pre ++ mid ++ suf
  have hpre_ne : pre ≠ [] :=
    fun h => by have ht := List.take_eq_nil_iff.mp (List.map_eq_nil_iff.mp h); rcases ht with h0 | h0; exact Nat.succ_ne_zero i h0; exact hL1ne h0
  have hmid_ne : mid ≠ [] := fun h => Walk.support_ne_nil p0 (List.map_eq_nil_iff.mp h)
  have hsuf_ne : suf ≠ [] := fun h => by have hd := List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp h); omega
  have hpm_ne : pre ++ mid ≠ [] := List.append_ne_nil_of_left_ne_nil hpre_ne _
  have hL_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hpm_ne _
  have hhead : L.head hL_ne = u := by
    rw [List.head_append_of_ne_nil hpm_ne, List.head_append_of_ne_nil hpre_ne]
    simp only [pre, List.head_map, List.head_take]
    exact congrArg Subtype.val (Walk.head_support p1)
  have hlast : L.getLast hL_ne = v := by
    rw [List.getLast_append_of_ne_nil _ hsuf_ne]
    simp only [suf, List.getLast_map, List.getLast_drop]
    exact congrArg Subtype.val (Walk.getLast_support p1)
  have hpre_last : pre.getLast hpre_ne = p1.support[i].1 := by
    simp only [pre, List.getLast_map]
    congr 1
    rw [List.getLast_eq_getElem]
    have hlt' : (p1.support.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    simp only [List.getElem_take]
    congr 1; omega
  have hmid_head : mid.head hmid_ne = x₁.1 := by
    simp only [mid, List.head_map]; exact congrArg Subtype.val (Walk.head_support p0)
  have hmid_last : mid.getLast hmid_ne = x₂.1 := by
    simp only [mid, List.getLast_map]; exact congrArg Subtype.val (Walk.getLast_support p0)
  have hsuf_head : suf.head hsuf_ne = p1.support[i + 1].1 := by
    simp only [suf, List.head_map]
    congr 1
    rw [List.head_eq_getElem_zero]
    simp
  have hc_pre : pre.IsChain G.Adj :=
    isChain_map Subtype.val (fun _ _ h => h) (isChain_take (walk_isChain_support p1) (i + 1))
  have hc_mid : mid.IsChain G.Adj :=
    isChain_map Subtype.val (fun _ _ h => h) (walk_isChain_support p0)
  have hc_suf : suf.IsChain G.Adj :=
    isChain_map Subtype.val (fun _ _ h => h) (isChain_drop (walk_isChain_support p1) (i + 1))
  have hc_pm : (pre ++ mid).IsChain G.Adj :=
    isChain_append_of_adj hpre_ne hmid_ne hc_pre hc_mid (by rw [hpre_last, hmid_head]; exact hadj1)
  have hc_L : L.IsChain G.Adj :=
    isChain_append_of_adj hpm_ne hsuf_ne hc_pm hc_suf
      (by rw [List.getLast_append_of_ne_nil _ hmid_ne, hmid_last, hsuf_head]; exact hadj2)
  have hps_nodup : (pre ++ suf).Nodup := by
    have : pre ++ suf = p1.support.map Subtype.val := by
      simp only [pre, suf, ← List.map_append, List.take_append_drop]
    rw [this]
    exact (isHamiltonian_nodup hp1).map Subtype.val_injective
  have hmid_nodup : mid.Nodup := (isHamiltonian_nodup hp0).map Subtype.val_injective
  have hdisj : ∀ a ∈ pre ++ suf, ∀ b ∈ mid, a ≠ b := by
    intro a ha b hb hab
    subst hab
    have haP : P a := by
      have : pre ++ suf = p1.support.map Subtype.val := by
        simp only [pre, suf, ← List.map_append, List.take_append_drop]
      rw [this] at ha
      rcases List.mem_map.mp ha with ⟨w, _, rfl⟩
      exact w.2
    rcases List.mem_map.mp hb with ⟨w, _, rfl⟩
    exact w.2 haP
  have hnodup : L.Nodup := by
    have hpre_nodup : pre.Nodup := (List.nodup_append.mp hps_nodup).1
    have hsuf_nodup : suf.Nodup := (List.nodup_append.mp hps_nodup).2.1
    have hps_disj := (List.nodup_append.mp hps_nodup).2.2
    rw [show L = (pre ++ mid) ++ suf from rfl, List.nodup_append, List.nodup_append]
    refine ⟨⟨hpre_nodup, hmid_nodup, fun a ha b hb => hdisj a (List.mem_append_left _ ha) b hb⟩,
      hsuf_nodup, ?_⟩
    intro a ha b hb
    rcases List.mem_append.mp ha with hap | ham
    · exact hps_disj a hap b hb
    · exact (hdisj b (List.mem_append_right _ hb) a ham).symm
  have hmem : ∀ z : V, z ∈ L := by
    intro z
    by_cases hz : P z
    · have hm : z ∈ pre ++ suf := by
        have : pre ++ suf = p1.support.map Subtype.val := by
          simp only [pre, suf, ← List.map_append, List.take_append_drop]
        rw [this]
        exact List.mem_map.mpr ⟨⟨z, hz⟩, isHamiltonian_mem hp1 ⟨z, hz⟩, rfl⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨z, hz⟩, isHamiltonian_mem hp0 ⟨z, hz⟩, rfl⟩))
  exact exists_hamWalk_of_list L hL_ne hhead hlast hc_L hnodup hmem

open Classical in
/-- Connect two endpoints on opposite sides of a partition `P` via a crossing edge `(x, y)`. -/
lemma splice_cross_side {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : V → Prop)
    (hP : HamiltonConnected (G.induce {x | P x}))
    (hNP : HamiltonConnected (G.induce {x | ¬ P x}))
    {u v : V} (hu : ¬ P u) (hv : P v)
    (hcross : ∃ x y : V, ¬ P x ∧ P y ∧ x ≠ u ∧ y ≠ v ∧ G.Adj x y) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨x, y, hx, hy, hxu, hyv, hxy⟩ := hcross
  obtain ⟨p0, hp0⟩ := hNP ⟨u, hu⟩ ⟨x, hx⟩ (fun h => hxu (congrArg Subtype.val h).symm)
  obtain ⟨p1, hp1⟩ := hP ⟨y, hy⟩ ⟨v, hv⟩ (fun h => hyv (congrArg Subtype.val h))
  let L0 := p0.support.map Subtype.val
  let L1 := p1.support.map Subtype.val
  let L := L0 ++ L1
  have h0_ne : L0 ≠ [] := fun h => Walk.support_ne_nil p0 (List.map_eq_nil_iff.mp h)
  have h1_ne : L1 ≠ [] := fun h => Walk.support_ne_nil p1 (List.map_eq_nil_iff.mp h)
  have hL_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil h0_ne _
  have hhead : L.head hL_ne = u := by
    rw [List.head_append_of_ne_nil h0_ne]
    simp only [L0, List.head_map]; exact congrArg Subtype.val (Walk.head_support p0)
  have hlast : L.getLast hL_ne = v := by
    rw [List.getLast_append_of_ne_nil _ h1_ne]
    simp only [L1, List.getLast_map]; exact congrArg Subtype.val (Walk.getLast_support p1)
  have hbridge : G.Adj (L0.getLast h0_ne) (L1.head h1_ne) := by
    simp only [L0, L1, List.getLast_map, List.head_map]
    have h0' : (p0.support.getLast (Walk.support_ne_nil p0)).1 = x :=
      congrArg Subtype.val (Walk.getLast_support p0)
    have h1' : (p1.support.head (Walk.support_ne_nil p1)).1 = y :=
      congrArg Subtype.val (Walk.head_support p1)
    rw [h0', h1']
    exact hxy
  have hc : L.IsChain G.Adj :=
    isChain_append_of_adj h0_ne h1_ne
      (isChain_map Subtype.val (fun _ _ h => h) (walk_isChain_support p0))
      (isChain_map Subtype.val (fun _ _ h => h) (walk_isChain_support p1))
      hbridge
  have hnodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨(isHamiltonian_nodup hp0).map Subtype.val_injective,
      (isHamiltonian_nodup hp1).map Subtype.val_injective, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_map.mp ha with ⟨wa, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨wb, _, hwb⟩
    exact wa.2 (hwb ▸ wb.2)
  have hmem : ∀ z : V, z ∈ L := by
    intro z
    by_cases hz : P z
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨z, hz⟩, isHamiltonian_mem hp1 ⟨z, hz⟩, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨z, hz⟩, isHamiltonian_mem hp0 ⟨z, hz⟩, rfl⟩)
  exact exists_hamWalk_of_list L hL_ne hhead hlast hc hnodup hmem

open Classical in
/-- General partition splicing lemma. -/
lemma hamiltonConnected_of_partition {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : V → Prop)
    (h0 : HamiltonConnected (G.induce {x | ¬ P x}))
    (h1 : HamiltonConnected (G.induce {x | P x}))
    (hcross : ∀ u v : V, ¬ P u → P v → ∃ x y : V, ¬ P x ∧ P y ∧ x ≠ u ∧ y ≠ v ∧ G.Adj x y)
    (hsame0 : ∀ (L : List {x : V // ¬ P x}),
      L.Nodup → (∀ x, x ∈ L) → L.IsChain (G.induce {x | ¬ P x}).Adj → 2 ≤ L.length →
      ∃ i : ℕ, ∃ hi : i + 1 < L.length, ∃ y₁ y₂ : {x : V // P x},
        y₁ ≠ y₂ ∧ G.Adj L[i].1 y₁.1 ∧ G.Adj y₂.1 L[i + 1].1)
    (hsame1 : ∀ (L : List {x : V // P x}),
      L.Nodup → (∀ x, x ∈ L) → L.IsChain (G.induce {x | P x}).Adj → 2 ≤ L.length →
      ∃ i : ℕ, ∃ hi : i + 1 < L.length, ∃ x₁ x₂ : {x : V // ¬ P x},
        x₁ ≠ x₂ ∧ G.Adj L[i].1 x₁.1 ∧ G.Adj x₂.1 L[i + 1].1) :
    HamiltonConnected G := by
  intro u v huv
  by_cases hu : P u <;> by_cases hv : P v
  · exact splice_same_side P h1 h0 hu hv huv hsame1
  · obtain ⟨p, hp⟩ := splice_cross_side P h1 h0 hv hu (hcross v u hv hu)
    exact ⟨p.reverse, isHamiltonian_reverse hp⟩
  · exact splice_cross_side P h1 h0 hu hv (hcross u v hu hv)
  · have h0' : HamiltonConnected (G.induce {x | ¬ ¬ P x}) := by
      refine hamiltonConnected_of_iso ?_ h1
      exact { toFun := fun x => ⟨x.1, not_not.mpr x.2⟩
              invFun := fun x => ⟨x.1, not_not.mp x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
    refine splice_same_side (fun x => ¬ P x) h0 h0' hu hv huv ?_
    intro L hnd hmem hch hlen
    obtain ⟨i, hi, y₁, y₂, hne, ha1, ha2⟩ := hsame0 L hnd hmem hch hlen
    exact ⟨i, hi, ⟨y₁.1, not_not.mpr y₁.2⟩, ⟨y₂.1, not_not.mpr y₂.2⟩,
      fun h => hne (Subtype.ext (show y₁.1 = y₂.1 from congrArg (fun z : {x : V // ¬ ¬ P x} => z.1) h)), ha1, ha2⟩

/-- Counting criterion for finding a good splice edge along any Hamiltonian path:
if `2 * |B₀| + |B₁| < |A| - 1`, then every Hamiltonian list of `A` has an edge
`(L[i], L[i+1])` with distinct neighbors `y₁ ≠ y₂` in `B`. -/
lemma exists_splice_edge_of_bad_bound {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (R : A → B → Prop) [∀ a b, Decidable (R a b)]
    (L : List A) (hnodup : L.Nodup) (hlen : 2 ≤ L.length)
    (hbad : 2 * (Finset.univ.filter fun a : A => (Finset.univ.filter (R a)).card = 0).card +
      (Finset.univ.filter fun a : A => (Finset.univ.filter (R a)).card = 1).card < L.length - 1) :
    ∃ i : ℕ, ∃ hi : i + 1 < L.length, ∃ y₁ y₂ : B,
      y₁ ≠ y₂ ∧ R L[i] y₁ ∧ R L[i + 1] y₂ := by
  set B0 := Finset.univ.filter fun a : A => (Finset.univ.filter (R a)).card = 0
  set B1 := Finset.univ.filter fun a : A => (Finset.univ.filter (R a)).card = 1
  let I := Finset.range (L.length - 1)
  let I0L := I.filter fun i => ∃ hi : i < L.length, L[i] ∈ B0
  let I0R := I.filter fun i => ∃ hi : i + 1 < L.length, L[i + 1] ∈ B0
  let I1 := I.filter fun i => ∃ hi : i < L.length, L[i] ∈ B1
  have hcard0L : I0L.card ≤ B0.card := by
    refine Finset.card_le_card_of_injOn (fun i => if hi : i < L.length then L[i] else L[0]) ?_ ?_
    · intro i hi
      have hmem : ∃ h : i < L.length, L[i] ∈ B0 := (Finset.mem_filter.mp hi).2
      rcases hmem with ⟨hlt, hb⟩
      simpa [hlt] using hb
    · intro i hi j hj heq
      have hiI : i < L.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hjI : j < L.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hi' : i < L.length := by omega
      have hj' : j < L.length := by omega
      simp only [hi', hj', ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  have hcard0R : I0R.card ≤ B0.card := by
    refine Finset.card_le_card_of_injOn (fun i => if hi : i + 1 < L.length then L[i + 1] else L[0]) ?_ ?_
    · intro i hi
      have hmem : ∃ h : i + 1 < L.length, L[i + 1] ∈ B0 := (Finset.mem_filter.mp hi).2
      rcases hmem with ⟨hlt, hb⟩
      simpa [hlt] using hb
    · intro i hi j hj heq
      have hiI : i < L.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hjI : j < L.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hi' : i + 1 < L.length := by omega
      have hj' : j + 1 < L.length := by omega
      simp only [hi', hj', ↓reduceDIte] at heq
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
  have hcard1 : I1.card ≤ B1.card := by
    refine Finset.card_le_card_of_injOn (fun i => if hi : i < L.length then L[i] else L[0]) ?_ ?_
    · intro i hi
      have hmem : ∃ h : i < L.length, L[i] ∈ B1 := (Finset.mem_filter.mp hi).2
      rcases hmem with ⟨hlt, hb⟩
      simpa [hlt] using hb
    · intro i hi j hj heq
      have hiI : i < L.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hjI : j < L.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hi' : i < L.length := by omega
      have hj' : j < L.length := by omega
      simp only [hi', hj', ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  have hunion_lt : (I0L ∪ I0R ∪ I1).card < I.card := by
    have h1 := Finset.card_union_le (I0L ∪ I0R) I1
    have h2 := Finset.card_union_le I0L I0R
    have hIcard : I.card = L.length - 1 := Finset.card_range _
    omega
  obtain ⟨i, hiI, hni⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have hilt : i + 1 < L.length := by
    have := Finset.mem_range.mp hiI; omega
  have hli_not0 : (Finset.univ.filter (R L[i])).card ≠ 0 := by
    intro h0
    apply hni
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hiI, by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩))
  have hli1_not0 : (Finset.univ.filter (R L[i + 1])).card ≠ 0 := by
    intro h0
    apply hni
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hiI, hilt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩))
  have hli_not1 : (Finset.univ.filter (R L[i])).card ≠ 1 := by
    intro h1
    apply hni
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hiI, by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
  have hli_ge2 : 2 ≤ (Finset.univ.filter (R L[i])).card := by omega
  have hli1_ge1 : 1 ≤ (Finset.univ.filter (R L[i + 1])).card := by omega
  obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp hli1_ge1
  have hy₂R : R L[i + 1] y₂ := (Finset.mem_filter.mp hy₂).2
  have hpos1 : 0 < ((Finset.univ.filter (R L[i])).erase y₂).card := by
    have h1 := Finset.pred_card_le_card_erase (a := y₂) (s := Finset.univ.filter (R L[i]))
    omega
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hpos1
  have hy₁_ne : y₁ ≠ y₂ := (Finset.mem_erase.mp hy₁).1
  have hy₁R : R L[i] y₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy₁).2).2
  exact ⟨i, hilt, y₁, y₂, hy₁_ne, hy₁R, hy₂R⟩

/-- If at least 2 vertices in `A` have at least 2 neighbors in `B`, then for any `u ∈ A`, `v ∈ B`,
there exists a crossing edge `(x, y)` with `x ≠ u` and `y ≠ v`. -/
lemma exists_cross_edge_of_two_deg2 {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (R : A → B → Prop) [∀ a b, Decidable (R a b)]
    (h2 : 2 ≤ (Finset.univ.filter fun a : A => 2 ≤ (Finset.univ.filter (R a)).card).card)
    (u : A) (v : B) :
    ∃ x : A, ∃ y : B, x ≠ u ∧ y ≠ v ∧ R x y := by
  set G2 := Finset.univ.filter fun a : A => 2 ≤ (Finset.univ.filter (R a)).card
  have hposA : 0 < (G2.erase u).card := by
    have := Finset.pred_card_le_card_erase (a := u) (s := G2)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hposA
  have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
  have hxdeg : 2 ≤ (Finset.univ.filter (R x)).card :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
  have hposB : 0 < ((Finset.univ.filter (R x)).erase v).card := by
    have := Finset.pred_card_le_card_erase (a := v) (s := Finset.univ.filter (R x))
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hposB
  exact ⟨x, y, hxu, (Finset.mem_erase.mp hy).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2⟩

/-- Computable certificate checker for Hamiltonian paths on `Fin m`. -/
def isChainBool {α : Type*} (f : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => f a b && isChainBool f (b :: rest)

def nodupBool {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupBool xs

def isValidHamList {m : ℕ} (adj : Fin m → Fin m → Bool) (u v : Fin m) (L : List (Fin m)) : Bool :=
  L.head? == some u &&
  L.getLast? == some v &&
  nodupBool L &&
  (List.finRange m).all (fun x => L.elem x) &&
  isChainBool adj L

def checkAllPairs {m : ℕ} (adj : Fin m → Fin m → Bool)
    (table : Fin m → Fin m → List (Fin m)) : Bool :=
  (List.finRange m).all fun u =>
    (List.finRange m).all fun v =>
      if u.val < v.val then isValidHamList adj u v (table u v) else true

lemma isChainBool_sound {m : ℕ} {adj : Fin m → Fin m → Bool} {G : SimpleGraph (Fin m)}
    (hadj : ∀ a b, adj a b = true → G.Adj a b) :
    ∀ {L : List (Fin m)}, isChainBool adj L = true → L.IsChain G.Adj
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => by
    simp only [isChainBool, Bool.and_eq_true] at h
    exact List.IsChain.cons_cons (hadj a b h.1) (isChainBool_sound hadj h.2)

lemma nodupBool_sound {m : ℕ} : ∀ {L : List (Fin m)}, nodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupBool_sound h.2⟩

lemma hamiltonConnected_of_checkAllPairs {m : ℕ} {G : SimpleGraph (Fin m)}
    (adj : Fin m → Fin m → Bool) (hadj : ∀ a b, adj a b = true → G.Adj a b)
    (table : Fin m → Fin m → List (Fin m))
    (hcheck : checkAllPairs adj table = true) :
    HamiltonConnected G := by
  have hpair : ∀ u v : Fin m, u.val < v.val →
      ∃ p : G.Walk u v, @Walk.IsHamiltonian (Fin m) (fun a b => Classical.propDecidable (a = b)) G u v p := by
    intro u v huv
    have h1 := List.all_eq_true.mp hcheck u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [huv, ↓reduceIte, isValidHamList, Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨⟨⟨⟨hhead, hlast⟩, hnd⟩, hall⟩, hchain⟩
    have hne : (table u v) ≠ [] := by
      intro hnil; simp [hnil] at hhead
    have hmem : ∀ x : Fin m, x ∈ table u v := fun x =>
      List.elem_iff.mp (List.all_eq_true.mp hall x (List.mem_finRange x))
    have hhead' : (table u v).head hne = u := by
      rw [List.head?_eq_some_head hne] at hhead
      exact Option.some.inj hhead
    have hlast' : (table u v).getLast hne = v := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    exact exists_hamWalk_of_list (table u v) hne hhead' hlast'
      (isChainBool_sound hadj hchain) (nodupBool_sound hnd) hmem
  intro u v huv
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
  · exact hpair u v hlt
  · obtain ⟨p, hp⟩ := hpair v u hgt
    exact ⟨p.reverse, isHamiltonian_reverse hp⟩

end Splicing

section FiniteCerts

-- Ordered-pair / ordered-triple helpers for fast kernel checking of small Johnson graphs
def mkPair {n : ℕ} (a b : Fin n) (h : a < b) : JV n 2 :=
  ⟨{a, b}, Finset.card_pair h.ne⟩

def mkTriple {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) : JV n 3 :=
  ⟨{a, b, c}, by
    have hac : a ≠ c := (hab.trans hbc).ne
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, hac]⟩

def adjPairBool {n : ℕ} (p q : Fin n × Fin n) : Bool :=
  !(p.1 == q.1 && p.2 == q.2) &&
  (p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2)

def adjTripleBool {n : ℕ} (p q : Fin n × Fin n × Fin n) : Bool :=
  let c := (if p.1 == q.1 || p.1 == q.2.1 || p.1 == q.2.2 then 1 else 0) +
           (if p.2.1 == q.1 || p.2.1 == q.2.1 || p.2.1 == q.2.2 then 1 else 0) +
           (if p.2.2 == q.1 || p.2.2 == q.2.1 || p.2.2 == q.2.2 then 1 else 0)
  c == 2

lemma adjPairBool_sound {n : ℕ} {p q : Fin n × Fin n} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h : adjPairBool p q = true) :
    (johnson n 2).Adj (mkPair p.1 p.2 hp) (mkPair q.1 q.2 hq) := by
  simp only [adjPairBool, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at h
  rcases h with ⟨hne_pq, hshare⟩
  have h12 : p.1 ≠ p.2 := hp.ne
  have h34 : q.1 ≠ q.2 := hq.ne
  have hne : mkPair p.1 p.2 hp ≠ mkPair q.1 q.2 hq := by
    intro heq
    have hs : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := congrArg Subtype.val heq
    have hmem1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self _ _
    have hmem2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact h12 (h1.trans h2.symm)
    · rcases hne_pq with ha | hb; exact ha h1; exact hb h2
    · have : q.2 < q.1 := h1 ▸ h2 ▸ hp; exact absurd this (not_lt_of_gt hq)
    · exact h12 (h1.trans h2.symm)
  refine ⟨hne, ?_⟩
  simp only [mkPair, Nat.reduceSub]
  have hle : ({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin n)).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_pair h12).le
  have hlt : ({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin n)).card < 2 := by
    by_contra hge
    have heq2 : ({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin n)).card = 2 := by omega
    have hsub : {p.1, p.2} ∩ {q.1, q.2} = ({p.1, p.2} : Finset (Fin n)) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [Finset.card_pair h12, heq2])
    have hs : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} :=
      Finset.eq_of_subset_of_card_le (fun x hx => (Finset.mem_inter.mp (hsub.symm ▸ hx)).2)
        (by rw [Finset.card_pair h12, Finset.card_pair h34])
    exact hne (Subtype.ext hs)
  have hpos : 0 < ({p.1, p.2} ∩ {q.1, q.2} : Finset (Fin n)).card := by
    rw [Finset.card_pos]
    rcases hshare with ((h1 | h1) | h1) | h1
    · exact ⟨p.1, Finset.mem_inter.mpr ⟨by simp, by simp [h1]⟩⟩
    · exact ⟨p.1, Finset.mem_inter.mpr ⟨by simp, by simp [h1]⟩⟩
    · exact ⟨p.2, Finset.mem_inter.mpr ⟨by simp, by simp [h1]⟩⟩
    · exact ⟨p.2, Finset.mem_inter.mpr ⟨by simp, by simp [h1]⟩⟩
  omega

lemma adjTripleBool_sound {n : ℕ} {p q : Fin n × Fin n × Fin n}
    (hp1 : p.1 < p.2.1) (hp2 : p.2.1 < p.2.2) (hq1 : q.1 < q.2.1) (hq2 : q.2.1 < q.2.2)
    (h : adjTripleBool p q = true) :
    (johnson n 3).Adj (mkTriple p.1 p.2.1 p.2.2 hp1 hp2) (mkTriple q.1 q.2.1 q.2.2 hq1 hq2) := by
  simp only [adjTripleBool, beq_iff_eq] at h
  have hcard : ({p.1, p.2.1, p.2.2} ∩ {q.1, q.2.1, q.2.2} : Finset (Fin n)).card = 2 := by
    have h12 : p.1 ≠ p.2.1 := hp1.ne
    have h13 : p.1 ≠ p.2.2 := (hp1.trans hp2).ne
    have h23 : p.2.1 ≠ p.2.2 := hp2.ne
    have hfilter : ({p.1, p.2.1, p.2.2} ∩ {q.1, q.2.1, q.2.2} : Finset (Fin n)) =
        ({p.1, p.2.1, p.2.2} : Finset (Fin n)).filter (fun x => x ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n))) := by
      ext x; simp
    rw [hfilter, Finset.card_filter, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    have hm : ∀ x : Fin n, (x ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n))) ↔ (x == q.1 || x == q.2.1 || x == q.2.2) = true := by
      intro x; simp [Bool.or_eq_true, beq_iff_eq, or_assoc]
    simp only [hm]
    omega
  refine ⟨?_, hcard⟩
  intro heq
  have hs : ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {q.1, q.2.1, q.2.2} := congrArg Subtype.val heq
  rw [hs, Finset.inter_self] at hcard
  have h3 := (mkTriple q.1 q.2.1 q.2.2 hq1 hq2).2
  simp only [mkTriple] at h3
  omega

lemma mkPair_inj {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (heq : mkPair a b hab = mkPair c d hcd) : (a, b) = (c, d) := by
  have hs : ({a, b} : Finset (Fin n)) = {c, d} := congrArg Subtype.val heq
  have hm1 : a ∈ ({c, d} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self _ _
  have hm2 : b ∈ ({c, d} : Finset (Fin n)) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hab.ne
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ h2 ▸ hab) (not_lt_of_gt hcd)
  · exact absurd (h1.trans h2.symm) hab.ne

lemma mkTriple_inj {n : ℕ} {a b c d e f : Fin n} (h1 : a < b) (h2 : b < c)
    (h3 : d < e) (h4 : e < f) (heq : mkTriple a b c h1 h2 = mkTriple d e f h3 h4) :
    (a, b, c) = (d, e, f) := by
  have hs : ({a, b, c} : Finset (Fin n)) = {d, e, f} := congrArg Subtype.val heq
  have ha_mem : a ∈ ({d, e, f} : Finset (Fin n)) := hs ▸ by simp
  have hd_mem : d ∈ ({a, b, c} : Finset (Fin n)) := hs.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hd_mem
  have hda : d ≤ a := by rcases ha_mem with rfl | rfl | rfl; exact le_rfl; exact h3.le; exact (h3.trans h4).le
  have had : a ≤ d := by rcases hd_mem with rfl | rfl | rfl; exact le_rfl; exact h1.le; exact (h1.trans h2).le
  have ha_eq : a = d := le_antisymm had hda
  subst ha_eq
  have hs2 : ({b, c} : Finset (Fin n)) = {e, f} := by
    have := congrArg (fun s : Finset (Fin n) => s.erase a) hs
    simpa [Finset.erase_insert, h1.ne, (h1.trans h2).ne, h3.ne, (h3.trans h4).ne] using this
  have hp : (b, c) = (e, f) := mkPair_inj h2 h4 (Subtype.ext hs2)
  exact Prod.ext rfl hp

lemma hamiltonConnected_of_fin_iso {n k m : ℕ} (S : Finset (JV n k))
    (toJV : Fin m → JV n k)
    (hinj : Function.Injective toJV)
    (hnotmem : ∀ i : Fin m, toJV i ∉ S)
    (hcard : m + S.card = n.choose k)
    (adj : Fin m → Fin m → Bool)
    (hadj : ∀ a b : Fin m, adj a b = true → (johnson n k).Adj (toJV a) (toJV b))
    (table : Fin m → Fin m → List (Fin m))
    (hcheck : checkAllPairs adj table = true) :
    HamiltonConnected ((johnson n k).induce {v | v ∉ S}) := by
  classical
  let G : SimpleGraph (Fin m) := SimpleGraph.comap toJV (johnson n k)
  have hG : HamiltonConnected G := hamiltonConnected_of_checkAllPairs adj hadj table hcheck
  let f : Fin m → {v : JV n k // v ∉ S} := fun i => ⟨toJV i, hnotmem i⟩
  have hfinj : Function.Injective f := fun i j h => hinj (congrArg Subtype.val h)
  have hcard_jv : Fintype.card (JV n k) = n.choose k := by
    rw [Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun s : Finset (Fin n) => s.card = k) = Finset.univ.powersetCard k := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard_surv : Fintype.card {v : JV n k // v ∉ S} = m := by
    have h1 := Fintype.card_subtype_compl (fun v : JV n k => v ∈ S)
    rw [Fintype.card_coe, hcard_jv] at h1; omega
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard_surv]⟩
  let e : G ≃g ((johnson n k).induce {v | v ∉ S}) :=
    { toEquiv := Equiv.ofBijective f hfbij, map_rel_iff' := Iff.rfl }
  exact hamiltonConnected_of_iso e hG

def g42_0_pts : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

def g42_0_adj (a b : Fin 6) : Bool := adjPairBool (g42_0_pts a) (g42_0_pts b)

def g42_0_tbl : Fin 6 → Fin 6 → List (Fin 6)
  | ⟨0,_⟩,⟨1,_⟩=>[0,3,5,4,2,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,4,5,3,1,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,4,5,2,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,3,5,1,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,3,4,2,1,5]
  | ⟨1,_⟩,⟨2,_⟩=>[1,5,4,3,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,5,4,2,0,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,3,5,2,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,3,4,0,2,5]
  | ⟨2,_⟩,⟨3,_⟩=>[2,4,5,1,0,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,5,3,1,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,4,3,0,1,5]
  | ⟨3,_⟩,⟨4,_⟩=>[3,5,2,1,0,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,4,2,0,1,5]
  | ⟨4,_⟩,⟨5,_⟩=>[4,3,0,2,1,5]
  | _, _ => []

lemma g42_0_check : checkAllPairs g42_0_adj g42_0_tbl = true := by decide

def g42_0_S : Finset (JV 4 2) := ∅

lemma g42_0_hc : HamiltonConnected ((johnson 4 2).induce {v | v ∉ g42_0_S}) := by
  have hlt : ∀ i : Fin 6, (g42_0_pts i).1 < (g42_0_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g42_0_S (fun i => mkPair (g42_0_pts i).1 (g42_0_pts i).2 (hlt i))
    ?_ ?_ ?_ g42_0_adj ?_ g42_0_tbl g42_0_check
  · intro i j h
    have hpinj : ∀ i j : Fin 6, g42_0_pts i = g42_0_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi; simp [g42_0_S] at hi
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g42_1_pts : Fin 5 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 2)
  | ⟨1, _⟩ => (0, 3)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (1, 3)
  | ⟨4, _⟩ => (2, 3)

def g42_1_adj (a b : Fin 5) : Bool := adjPairBool (g42_1_pts a) (g42_1_pts b)

def g42_1_tbl : Fin 5 → Fin 5 → List (Fin 5)
  | ⟨0,_⟩,⟨1,_⟩=>[0,4,2,3,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,4,1,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,2,4,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,2,3,1,4]
  | ⟨1,_⟩,⟨2,_⟩=>[1,3,4,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,4,0,2,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,3,2,0,4]
  | ⟨2,_⟩,⟨3,_⟩=>[2,4,0,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,3,1,0,4]
  | ⟨3,_⟩,⟨4,_⟩=>[3,2,0,1,4]
  | _, _ => []

lemma g42_1_check : checkAllPairs g42_1_adj g42_1_tbl = true := by decide

def g42_1_S : Finset (JV 4 2) := {mkPair (0 : Fin 4) (1 : Fin 4) (by decide)}

lemma g42_1_hc : HamiltonConnected ((johnson 4 2).induce {v | v ∉ g42_1_S}) := by
  have hlt : ∀ i : Fin 5, (g42_1_pts i).1 < (g42_1_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g42_1_S (fun i => mkPair (g42_1_pts i).1 (g42_1_pts i).2 (hlt i))
    ?_ ?_ ?_ g42_1_adj ?_ g42_1_tbl g42_1_check
  · intro i j h
    have hpinj : ∀ i j : Fin 5, g42_1_pts i = g42_1_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 5, (g42_1_pts i ≠ (0, 1)) := by decide
    have hci := hchk i
    simp only [g42_1_S, Finset.mem_singleton] at hi
    exact hci (mkPair_inj (hlt i) (by decide) hi)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g52_m2_pts : Fin 8 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 2)
  | ⟨1, _⟩ => (0, 3)
  | ⟨2, _⟩ => (0, 4)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (1, 4)
  | ⟨6, _⟩ => (2, 4)
  | ⟨7, _⟩ => (3, 4)

def g52_m2_adj (a b : Fin 8) : Bool := adjPairBool (g52_m2_pts a) (g52_m2_pts b)

def g52_m2_tbl : Fin 8 → Fin 8 → List (Fin 8)
  | ⟨0,_⟩,⟨1,_⟩=>[0,6,7,4,3,5,2,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,6,7,5,3,4,1,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,6,7,5,2,1,4,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,3,6,7,5,2,1,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,3,6,7,4,1,2,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,3,5,7,4,1,2,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,6,3,4,5,2,1,7]
  | ⟨1,_⟩,⟨2,_⟩=>[1,7,6,5,4,3,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,4,7,6,5,2,0,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,7,6,5,2,0,3,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,4,7,6,3,0,2,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,7,4,3,5,2,0,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,4,5,6,3,0,2,7]
  | ⟨2,_⟩,⟨3,_⟩=>[2,7,6,5,4,1,0,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,7,6,5,3,0,1,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,6,7,4,1,0,3,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,7,5,3,4,1,0,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,6,5,4,3,0,1,7]
  | ⟨3,_⟩,⟨4,_⟩=>[3,6,7,5,2,0,1,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,6,7,4,1,0,2,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,4,7,5,2,1,0,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,4,5,6,2,0,1,7]
  | ⟨4,_⟩,⟨5,_⟩=>[4,3,6,7,1,0,2,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,3,5,7,2,1,0,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,3,6,5,2,0,1,7]
  | ⟨5,_⟩,⟨6,_⟩=>[5,3,4,7,2,1,0,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,4,3,6,2,0,1,7]
  | ⟨6,_⟩,⟨7,_⟩=>[6,3,4,5,2,0,1,7]
  | _, _ => []

lemma g52_m2_check : checkAllPairs g52_m2_adj g52_m2_tbl = true := by decide

def g52_m2_S : Finset (JV 5 2) := {mkPair (0 : Fin 5) (1 : Fin 5) (by decide), mkPair (2 : Fin 5) (3 : Fin 5) (by decide)}

lemma g52_m2_hc : HamiltonConnected ((johnson 5 2).induce {v | v ∉ g52_m2_S}) := by
  have hlt : ∀ i : Fin 8, (g52_m2_pts i).1 < (g52_m2_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g52_m2_S (fun i => mkPair (g52_m2_pts i).1 (g52_m2_pts i).2 (hlt i))
    ?_ ?_ ?_ g52_m2_adj ?_ g52_m2_tbl g52_m2_check
  · intro i j h
    have hpinj : ∀ i j : Fin 8, g52_m2_pts i = g52_m2_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 8, (g52_m2_pts i ≠ (0, 1)) ∧ (g52_m2_pts i ≠ (2, 3)) := by decide
    have hci := hchk i
    simp only [g52_m2_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2 (mkPair_inj (hlt i) (by decide) h1)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g52_3a_pts : Fin 7 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 3)
  | ⟨1, _⟩ => (0, 4)
  | ⟨2, _⟩ => (1, 3)
  | ⟨3, _⟩ => (1, 4)
  | ⟨4, _⟩ => (2, 3)
  | ⟨5, _⟩ => (2, 4)
  | ⟨6, _⟩ => (3, 4)

def g52_3a_adj (a b : Fin 7) : Bool := adjPairBool (g52_3a_pts a) (g52_3a_pts b)

def g52_3a_tbl : Fin 7 → Fin 7 → List (Fin 7)
  | ⟨0,_⟩,⟨1,_⟩=>[0,6,5,4,2,3,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,6,4,5,1,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,6,2,4,5,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,6,5,1,3,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,6,4,2,3,1,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,2,4,5,3,1,6]
  | ⟨1,_⟩,⟨2,_⟩=>[1,6,3,5,4,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,6,5,4,0,2,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,6,5,3,2,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,6,4,0,2,3,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,3,5,4,2,0,6]
  | ⟨2,_⟩,⟨3,_⟩=>[2,6,5,4,0,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,6,5,3,1,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,3,6,4,0,1,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,4,5,3,1,0,6]
  | ⟨3,_⟩,⟨4,_⟩=>[3,2,6,5,1,0,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,6,4,2,0,1,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,2,4,5,1,0,6]
  | ⟨4,_⟩,⟨5,_⟩=>[4,6,3,2,0,1,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,2,3,5,1,0,6]
  | ⟨5,_⟩,⟨6,_⟩=>[5,4,2,3,1,0,6]
  | _, _ => []

lemma g52_3a_check : checkAllPairs g52_3a_adj g52_3a_tbl = true := by decide

def g52_3a_S : Finset (JV 5 2) := {mkPair (0 : Fin 5) (1 : Fin 5) (by decide), mkPair (0 : Fin 5) (2 : Fin 5) (by decide), mkPair (1 : Fin 5) (2 : Fin 5) (by decide)}

lemma g52_3a_hc : HamiltonConnected ((johnson 5 2).induce {v | v ∉ g52_3a_S}) := by
  have hlt : ∀ i : Fin 7, (g52_3a_pts i).1 < (g52_3a_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g52_3a_S (fun i => mkPair (g52_3a_pts i).1 (g52_3a_pts i).2 (hlt i))
    ?_ ?_ ?_ g52_3a_adj ?_ g52_3a_tbl g52_3a_check
  · intro i j h
    have hpinj : ∀ i j : Fin 7, g52_3a_pts i = g52_3a_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 7, (g52_3a_pts i ≠ (0, 1)) ∧ (g52_3a_pts i ≠ (0, 2)) ∧ (g52_3a_pts i ≠ (1, 2)) := by decide
    have hci := hchk i
    simp only [g52_3a_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2 (mkPair_inj (hlt i) (by decide) h2)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g52_3b_pts : Fin 7 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 3)
  | ⟨1, _⟩ => (0, 4)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (1, 3)
  | ⟨4, _⟩ => (1, 4)
  | ⟨5, _⟩ => (2, 3)
  | ⟨6, _⟩ => (2, 4)

def g52_3b_adj (a b : Fin 7) : Bool := adjPairBool (g52_3b_pts a) (g52_3b_pts b)

def g52_3b_tbl : Fin 7 → Fin 7 → List (Fin 7)
  | ⟨0,_⟩,⟨1,_⟩=>[0,3,5,6,2,4,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,5,6,1,4,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,5,6,1,4,2,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,5,3,2,6,1,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,1,6,4,3,2,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,5,3,2,4,1,6]
  | ⟨1,_⟩,⟨2,_⟩=>[1,4,6,5,0,3,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,6,4,2,5,0,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,6,5,0,3,2,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,6,4,2,3,0,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,0,5,3,4,2,6]
  | ⟨2,_⟩,⟨3,_⟩=>[2,5,6,4,1,0,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,6,5,3,0,1,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,3,4,6,1,0,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,4,3,5,0,1,6]
  | ⟨3,_⟩,⟨4,_⟩=>[3,2,6,5,0,1,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,2,6,4,1,0,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,4,2,5,0,1,6]
  | ⟨4,_⟩,⟨5,_⟩=>[4,3,2,6,1,0,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,2,5,3,0,1,6]
  | ⟨5,_⟩,⟨6,_⟩=>[5,2,4,3,0,1,6]
  | _, _ => []

lemma g52_3b_check : checkAllPairs g52_3b_adj g52_3b_tbl = true := by decide

def g52_3b_S : Finset (JV 5 2) := {mkPair (0 : Fin 5) (1 : Fin 5) (by decide), mkPair (0 : Fin 5) (2 : Fin 5) (by decide), mkPair (3 : Fin 5) (4 : Fin 5) (by decide)}

lemma g52_3b_hc : HamiltonConnected ((johnson 5 2).induce {v | v ∉ g52_3b_S}) := by
  have hlt : ∀ i : Fin 7, (g52_3b_pts i).1 < (g52_3b_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g52_3b_S (fun i => mkPair (g52_3b_pts i).1 (g52_3b_pts i).2 (hlt i))
    ?_ ?_ ?_ g52_3b_adj ?_ g52_3b_tbl g52_3b_check
  · intro i j h
    have hpinj : ∀ i j : Fin 7, g52_3b_pts i = g52_3b_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 7, (g52_3b_pts i ≠ (0, 1)) ∧ (g52_3b_pts i ≠ (0, 2)) ∧ (g52_3b_pts i ≠ (3, 4)) := by decide
    have hci := hchk i
    simp only [g52_3b_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2 (mkPair_inj (hlt i) (by decide) h2)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g52_3c_pts : Fin 7 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 4)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (1, 3)
  | ⟨3, _⟩ => (1, 4)
  | ⟨4, _⟩ => (2, 3)
  | ⟨5, _⟩ => (2, 4)
  | ⟨6, _⟩ => (3, 4)

def g52_3c_adj (a b : Fin 7) : Bool := adjPairBool (g52_3c_pts a) (g52_3c_pts b)

def g52_3c_tbl : Fin 7 → Fin 7 → List (Fin 7)
  | ⟨0,_⟩,⟨1,_⟩=>[0,6,4,5,3,2,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,6,4,5,3,1,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,6,5,4,2,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,6,5,3,2,1,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,3,6,4,2,1,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,3,5,4,1,2,6]
  | ⟨1,_⟩,⟨2,_⟩=>[1,4,6,5,0,3,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,2,6,4,5,0,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,5,6,0,3,2,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,4,6,2,3,0,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,5,4,2,3,0,6]
  | ⟨2,_⟩,⟨3,_⟩=>[2,6,4,1,5,0,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,6,5,0,3,1,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,6,4,1,3,0,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,4,5,1,3,0,6]
  | ⟨3,_⟩,⟨4,_⟩=>[3,5,0,6,2,1,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,1,4,2,6,0,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,2,4,1,5,0,6]
  | ⟨4,_⟩,⟨5,_⟩=>[4,6,2,1,3,0,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,5,1,2,3,0,6]
  | ⟨5,_⟩,⟨6,_⟩=>[5,4,2,1,3,0,6]
  | _, _ => []

lemma g52_3c_check : checkAllPairs g52_3c_adj g52_3c_tbl = true := by decide

def g52_3c_S : Finset (JV 5 2) := {mkPair (0 : Fin 5) (1 : Fin 5) (by decide), mkPair (0 : Fin 5) (2 : Fin 5) (by decide), mkPair (0 : Fin 5) (3 : Fin 5) (by decide)}

lemma g52_3c_hc : HamiltonConnected ((johnson 5 2).induce {v | v ∉ g52_3c_S}) := by
  have hlt : ∀ i : Fin 7, (g52_3c_pts i).1 < (g52_3c_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g52_3c_S (fun i => mkPair (g52_3c_pts i).1 (g52_3c_pts i).2 (hlt i))
    ?_ ?_ ?_ g52_3c_adj ?_ g52_3c_tbl g52_3c_check
  · intro i j h
    have hpinj : ∀ i j : Fin 7, g52_3c_pts i = g52_3c_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 7, (g52_3c_pts i ≠ (0, 1)) ∧ (g52_3c_pts i ≠ (0, 2)) ∧ (g52_3c_pts i ≠ (0, 3)) := by decide
    have hci := hchk i
    simp only [g52_3c_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2 (mkPair_inj (hlt i) (by decide) h2)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g52_3d_pts : Fin 7 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 3)
  | ⟨1, _⟩ => (0, 4)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (1, 4)
  | ⟨4, _⟩ => (2, 3)
  | ⟨5, _⟩ => (2, 4)
  | ⟨6, _⟩ => (3, 4)

def g52_3d_adj (a b : Fin 7) : Bool := adjPairBool (g52_3d_pts a) (g52_3d_pts b)

def g52_3d_tbl : Fin 7 → Fin 7 → List (Fin 7)
  | ⟨0,_⟩,⟨1,_⟩=>[0,6,5,4,2,3,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,6,4,5,1,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,6,4,2,5,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,6,5,1,3,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,6,4,2,3,1,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,4,5,2,3,1,6]
  | ⟨1,_⟩,⟨2,_⟩=>[1,6,0,4,5,3,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,5,6,0,4,2,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,5,2,3,6,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,0,4,6,3,2,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,5,3,2,4,0,6]
  | ⟨2,_⟩,⟨3,_⟩=>[2,5,6,4,0,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,5,6,3,1,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,3,6,4,0,1,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,4,5,3,1,0,6]
  | ⟨3,_⟩,⟨4,_⟩=>[3,2,5,6,1,0,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,2,4,6,0,1,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,2,4,5,1,0,6]
  | ⟨4,_⟩,⟨5,_⟩=>[4,2,3,6,0,1,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,5,2,3,1,0,6]
  | ⟨5,_⟩,⟨6,_⟩=>[5,4,2,3,1,0,6]
  | _, _ => []

lemma g52_3d_check : checkAllPairs g52_3d_adj g52_3d_tbl = true := by decide

def g52_3d_S : Finset (JV 5 2) := {mkPair (0 : Fin 5) (1 : Fin 5) (by decide), mkPair (0 : Fin 5) (2 : Fin 5) (by decide), mkPair (1 : Fin 5) (3 : Fin 5) (by decide)}

lemma g52_3d_hc : HamiltonConnected ((johnson 5 2).induce {v | v ∉ g52_3d_S}) := by
  have hlt : ∀ i : Fin 7, (g52_3d_pts i).1 < (g52_3d_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g52_3d_S (fun i => mkPair (g52_3d_pts i).1 (g52_3d_pts i).2 (hlt i))
    ?_ ?_ ?_ g52_3d_adj ?_ g52_3d_tbl g52_3d_check
  · intro i j h
    have hpinj : ∀ i j : Fin 7, g52_3d_pts i = g52_3d_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 7, (g52_3d_pts i ≠ (0, 1)) ∧ (g52_3d_pts i ≠ (0, 2)) ∧ (g52_3d_pts i ≠ (1, 3)) := by decide
    have hci := hchk i
    simp only [g52_3d_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2 (mkPair_inj (hlt i) (by decide) h2)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g52_4paw_pts : Fin 6 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 4)
  | ⟨1, _⟩ => (1, 3)
  | ⟨2, _⟩ => (1, 4)
  | ⟨3, _⟩ => (2, 3)
  | ⟨4, _⟩ => (2, 4)
  | ⟨5, _⟩ => (3, 4)

def g52_4paw_adj (a b : Fin 6) : Bool := adjPairBool (g52_4paw_pts a) (g52_4paw_pts b)

def g52_4paw_tbl : Fin 6 → Fin 6 → List (Fin 6)
  | ⟨0,_⟩,⟨1,_⟩=>[0,5,3,4,2,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,5,4,3,1,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,5,4,2,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,5,3,1,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,2,4,3,1,5]
  | ⟨1,_⟩,⟨2,_⟩=>[1,5,3,4,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,5,2,0,4,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,3,5,2,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,3,4,2,0,5]
  | ⟨2,_⟩,⟨3,_⟩=>[2,4,0,5,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,1,3,5,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,1,3,4,0,5]
  | ⟨3,_⟩,⟨4,_⟩=>[3,5,1,2,0,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,1,2,4,0,5]
  | ⟨4,_⟩,⟨5,_⟩=>[4,3,1,2,0,5]
  | _, _ => []

lemma g52_4paw_check : checkAllPairs g52_4paw_adj g52_4paw_tbl = true := by decide

def g52_4paw_S : Finset (JV 5 2) := {mkPair (0 : Fin 5) (1 : Fin 5) (by decide), mkPair (0 : Fin 5) (2 : Fin 5) (by decide), mkPair (1 : Fin 5) (2 : Fin 5) (by decide), mkPair (0 : Fin 5) (3 : Fin 5) (by decide)}

lemma g52_4paw_hc : HamiltonConnected ((johnson 5 2).induce {v | v ∉ g52_4paw_S}) := by
  have hlt : ∀ i : Fin 6, (g52_4paw_pts i).1 < (g52_4paw_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g52_4paw_S (fun i => mkPair (g52_4paw_pts i).1 (g52_4paw_pts i).2 (hlt i))
    ?_ ?_ ?_ g52_4paw_adj ?_ g52_4paw_tbl g52_4paw_check
  · intro i j h
    have hpinj : ∀ i j : Fin 6, g52_4paw_pts i = g52_4paw_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 6, (g52_4paw_pts i ≠ (0, 1)) ∧ (g52_4paw_pts i ≠ (0, 2)) ∧ (g52_4paw_pts i ≠ (1, 2)) ∧ (g52_4paw_pts i ≠ (0, 3)) := by decide
    have hci := hchk i
    simp only [g52_4paw_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2.1 (mkPair_inj (hlt i) (by decide) h2)
    · exact hci.2.2.2 (mkPair_inj (hlt i) (by decide) h3)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g52_4tri_pts : Fin 6 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 3)
  | ⟨1, _⟩ => (0, 4)
  | ⟨2, _⟩ => (1, 3)
  | ⟨3, _⟩ => (1, 4)
  | ⟨4, _⟩ => (2, 3)
  | ⟨5, _⟩ => (2, 4)

def g52_4tri_adj (a b : Fin 6) : Bool := adjPairBool (g52_4tri_pts a) (g52_4tri_pts b)

def g52_4tri_tbl : Fin 6 → Fin 6 → List (Fin 6)
  | ⟨0,_⟩,⟨1,_⟩=>[0,2,4,5,3,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,4,5,1,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,2,4,5,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,1,5,3,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,4,2,3,1,5]
  | ⟨1,_⟩,⟨2,_⟩=>[1,3,5,4,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,5,4,0,2,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,5,3,2,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,0,4,2,3,5]
  | ⟨2,_⟩,⟨3,_⟩=>[2,0,4,5,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,3,5,1,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,4,0,1,3,5]
  | ⟨3,_⟩,⟨4,_⟩=>[3,5,1,0,2,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,2,4,0,1,5]
  | ⟨4,_⟩,⟨5,_⟩=>[4,0,2,3,1,5]
  | _, _ => []

lemma g52_4tri_check : checkAllPairs g52_4tri_adj g52_4tri_tbl = true := by decide

def g52_4tri_S : Finset (JV 5 2) := {mkPair (0 : Fin 5) (1 : Fin 5) (by decide), mkPair (0 : Fin 5) (2 : Fin 5) (by decide), mkPair (1 : Fin 5) (2 : Fin 5) (by decide), mkPair (3 : Fin 5) (4 : Fin 5) (by decide)}

lemma g52_4tri_hc : HamiltonConnected ((johnson 5 2).induce {v | v ∉ g52_4tri_S}) := by
  have hlt : ∀ i : Fin 6, (g52_4tri_pts i).1 < (g52_4tri_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g52_4tri_S (fun i => mkPair (g52_4tri_pts i).1 (g52_4tri_pts i).2 (hlt i))
    ?_ ?_ ?_ g52_4tri_adj ?_ g52_4tri_tbl g52_4tri_check
  · intro i j h
    have hpinj : ∀ i j : Fin 6, g52_4tri_pts i = g52_4tri_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 6, (g52_4tri_pts i ≠ (0, 1)) ∧ (g52_4tri_pts i ≠ (0, 2)) ∧ (g52_4tri_pts i ≠ (1, 2)) ∧ (g52_4tri_pts i ≠ (3, 4)) := by decide
    have hci := hchk i
    simp only [g52_4tri_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2.1 (mkPair_inj (hlt i) (by decide) h2)
    · exact hci.2.2.2 (mkPair_inj (hlt i) (by decide) h3)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g62_b_pts : Fin 10 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 3)
  | ⟨1, _⟩ => (0, 4)
  | ⟨2, _⟩ => (0, 5)
  | ⟨3, _⟩ => (1, 3)
  | ⟨4, _⟩ => (1, 4)
  | ⟨5, _⟩ => (1, 5)
  | ⟨6, _⟩ => (2, 3)
  | ⟨7, _⟩ => (2, 4)
  | ⟨8, _⟩ => (2, 5)
  | ⟨9, _⟩ => (4, 5)

def g62_b_adj (a b : Fin 10) : Bool := adjPairBool (g62_b_pts a) (g62_b_pts b)

def g62_b_tbl : Fin 10 → Fin 10 → List (Fin 10)
  | ⟨0,_⟩,⟨1,_⟩=>[0,6,8,9,7,4,3,5,2,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,6,7,9,8,5,3,4,1,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,6,7,9,8,5,2,1,4,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,3,6,7,9,8,5,2,1,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,3,6,8,9,7,4,1,2,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,2,9,5,8,7,1,4,3,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,6,8,9,4,3,5,2,1,7]
  | ⟨0,_⟩,⟨8,_⟩=>[0,6,7,9,5,3,4,1,2,8]
  | ⟨0,_⟩,⟨9,_⟩=>[0,6,8,7,4,3,5,2,1,9]
  | ⟨1,_⟩,⟨2,_⟩=>[1,9,7,6,8,5,4,3,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,9,8,6,7,4,5,2,0,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,9,7,6,8,5,2,0,3,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,9,8,6,7,4,3,0,2,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,9,8,7,4,3,5,2,0,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,9,5,2,8,6,0,3,4,7]
  | ⟨1,_⟩,⟨8,_⟩=>[1,9,5,4,7,6,3,0,2,8]
  | ⟨1,_⟩,⟨9,_⟩=>[1,7,6,8,5,4,3,0,2,9]
  | ⟨2,_⟩,⟨3,_⟩=>[2,9,7,6,8,5,4,1,0,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,9,7,6,8,5,3,0,1,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,9,8,6,7,4,1,0,3,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,9,7,8,5,3,4,1,0,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,9,4,5,8,6,3,0,1,7]
  | ⟨2,_⟩,⟨8,_⟩=>[2,9,4,1,7,6,0,3,5,8]
  | ⟨2,_⟩,⟨9,_⟩=>[2,5,8,6,7,4,3,0,1,9]
  | ⟨3,_⟩,⟨4,_⟩=>[3,6,7,9,8,5,2,0,1,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,6,8,9,7,4,1,0,2,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,4,9,7,8,5,2,1,0,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,6,8,9,4,5,2,0,1,7]
  | ⟨3,_⟩,⟨8,_⟩=>[3,6,7,9,5,4,1,0,2,8]
  | ⟨3,_⟩,⟨9,_⟩=>[3,6,8,7,4,5,2,0,1,9]
  | ⟨4,_⟩,⟨5,_⟩=>[4,3,6,8,9,7,1,0,2,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,3,5,9,7,8,2,1,0,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,9,8,6,3,5,2,0,1,7]
  | ⟨4,_⟩,⟨8,_⟩=>[4,9,5,3,6,7,1,0,2,8]
  | ⟨4,_⟩,⟨9,_⟩=>[4,7,8,6,3,5,2,0,1,9]
  | ⟨5,_⟩,⟨6,_⟩=>[5,3,4,9,7,8,2,1,0,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,9,4,3,6,8,2,0,1,7]
  | ⟨5,_⟩,⟨8,_⟩=>[5,9,7,6,3,4,1,0,2,8]
  | ⟨5,_⟩,⟨9,_⟩=>[5,3,4,7,6,8,2,0,1,9]
  | ⟨6,_⟩,⟨7,_⟩=>[6,8,9,4,3,5,2,0,1,7]
  | ⟨6,_⟩,⟨8,_⟩=>[6,7,9,5,3,4,1,0,2,8]
  | ⟨6,_⟩,⟨9,_⟩=>[6,8,7,4,3,5,2,0,1,9]
  | ⟨7,_⟩,⟨8,_⟩=>[7,6,3,5,9,4,1,0,2,8]
  | ⟨7,_⟩,⟨9,_⟩=>[7,8,6,3,4,5,2,0,1,9]
  | ⟨8,_⟩,⟨9,_⟩=>[8,6,7,4,3,5,2,0,1,9]
  | _, _ => []

lemma g62_b_check : checkAllPairs g62_b_adj g62_b_tbl = true := by decide

def g62_b_S : Finset (JV 6 2) := {mkPair (0 : Fin 6) (1 : Fin 6) (by decide), mkPair (0 : Fin 6) (2 : Fin 6) (by decide), mkPair (1 : Fin 6) (2 : Fin 6) (by decide), mkPair (3 : Fin 6) (4 : Fin 6) (by decide), mkPair (3 : Fin 6) (5 : Fin 6) (by decide)}

lemma g62_b_hc : HamiltonConnected ((johnson 6 2).induce {v | v ∉ g62_b_S}) := by
  have hlt : ∀ i : Fin 10, (g62_b_pts i).1 < (g62_b_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g62_b_S (fun i => mkPair (g62_b_pts i).1 (g62_b_pts i).2 (hlt i))
    ?_ ?_ ?_ g62_b_adj ?_ g62_b_tbl g62_b_check
  · intro i j h
    have hpinj : ∀ i j : Fin 10, g62_b_pts i = g62_b_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 10, (g62_b_pts i ≠ (0, 1)) ∧ (g62_b_pts i ≠ (0, 2)) ∧ (g62_b_pts i ≠ (1, 2)) ∧ (g62_b_pts i ≠ (3, 4)) ∧ (g62_b_pts i ≠ (3, 5)) := by decide
    have hci := hchk i
    simp only [g62_b_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3 | h4
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2.1 (mkPair_inj (hlt i) (by decide) h2)
    · exact hci.2.2.2.1 (mkPair_inj (hlt i) (by decide) h3)
    · exact hci.2.2.2.2 (mkPair_inj (hlt i) (by decide) h4)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g62_c_pts : Fin 10 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 4)
  | ⟨1, _⟩ => (0, 5)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (1, 3)
  | ⟨4, _⟩ => (2, 3)
  | ⟨5, _⟩ => (2, 4)
  | ⟨6, _⟩ => (2, 5)
  | ⟨7, _⟩ => (3, 4)
  | ⟨8, _⟩ => (3, 5)
  | ⟨9, _⟩ => (4, 5)

def g62_c_adj (a b : Fin 10) : Bool := adjPairBool (g62_c_pts a) (g62_c_pts b)

def g62_c_tbl : Fin 10 → Fin 10 → List (Fin 10)
  | ⟨0,_⟩,⟨1,_⟩=>[0,9,8,7,5,4,3,2,6,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,9,7,8,1,6,5,4,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,9,7,8,1,6,5,4,2,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,9,8,1,6,5,7,3,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,9,7,8,1,6,4,3,2,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,9,7,5,4,2,3,8,1,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,9,8,1,6,5,4,2,3,7]
  | ⟨0,_⟩,⟨8,_⟩=>[0,9,7,5,4,3,2,6,1,8]
  | ⟨0,_⟩,⟨9,_⟩=>[0,5,7,8,4,3,2,6,1,9]
  | ⟨1,_⟩,⟨2,_⟩=>[1,9,6,8,7,0,5,4,3,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,9,6,8,7,0,5,4,2,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,9,8,6,5,0,7,3,2,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,9,8,6,4,2,3,7,0,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,9,8,7,0,5,4,3,2,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,9,8,6,4,3,2,5,0,7]
  | ⟨1,_⟩,⟨8,_⟩=>[1,6,9,7,0,5,4,2,3,8]
  | ⟨1,_⟩,⟨9,_⟩=>[1,6,8,7,4,3,2,5,0,9]
  | ⟨2,_⟩,⟨3,_⟩=>[2,6,9,7,8,1,0,5,4,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,5,9,8,6,1,0,7,3,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,3,8,9,7,4,6,1,0,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,3,8,9,7,4,5,0,1,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,5,9,8,3,4,6,1,0,7]
  | ⟨2,_⟩,⟨8,_⟩=>[2,6,9,7,3,4,5,0,1,8]
  | ⟨2,_⟩,⟨9,_⟩=>[2,5,7,8,3,4,6,1,0,9]
  | ⟨3,_⟩,⟨4,_⟩=>[3,7,9,8,6,1,0,5,2,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,8,9,7,4,2,6,1,0,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,8,9,7,4,2,5,0,1,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,8,9,5,4,2,6,1,0,7]
  | ⟨3,_⟩,⟨8,_⟩=>[3,7,9,6,4,2,5,0,1,8]
  | ⟨3,_⟩,⟨9,_⟩=>[3,8,7,5,4,2,6,1,0,9]
  | ⟨4,_⟩,⟨5,_⟩=>[4,8,9,7,3,2,6,1,0,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,8,9,7,3,2,5,0,1,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,5,9,8,3,2,6,1,0,7]
  | ⟨4,_⟩,⟨8,_⟩=>[4,6,9,7,3,2,5,0,1,8]
  | ⟨4,_⟩,⟨9,_⟩=>[4,5,7,8,3,2,6,1,0,9]
  | ⟨5,_⟩,⟨6,_⟩=>[5,9,8,4,2,3,7,0,1,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,9,8,4,3,2,6,1,0,7]
  | ⟨5,_⟩,⟨8,_⟩=>[5,9,6,4,2,3,7,0,1,8]
  | ⟨5,_⟩,⟨9,_⟩=>[5,7,8,4,3,2,6,1,0,9]
  | ⟨6,_⟩,⟨7,_⟩=>[6,9,5,4,2,3,8,1,0,7]
  | ⟨6,_⟩,⟨8,_⟩=>[6,9,7,4,3,2,5,0,1,8]
  | ⟨6,_⟩,⟨9,_⟩=>[6,5,7,4,2,3,8,1,0,9]
  | ⟨7,_⟩,⟨8,_⟩=>[7,9,6,4,3,2,5,0,1,8]
  | ⟨7,_⟩,⟨9,_⟩=>[7,5,4,8,3,2,6,1,0,9]
  | ⟨8,_⟩,⟨9,_⟩=>[8,7,5,4,3,2,6,1,0,9]
  | _, _ => []

lemma g62_c_check : checkAllPairs g62_c_adj g62_c_tbl = true := by decide

def g62_c_S : Finset (JV 6 2) := {mkPair (0 : Fin 6) (1 : Fin 6) (by decide), mkPair (0 : Fin 6) (2 : Fin 6) (by decide), mkPair (0 : Fin 6) (3 : Fin 6) (by decide), mkPair (1 : Fin 6) (4 : Fin 6) (by decide), mkPair (1 : Fin 6) (5 : Fin 6) (by decide)}

lemma g62_c_hc : HamiltonConnected ((johnson 6 2).induce {v | v ∉ g62_c_S}) := by
  have hlt : ∀ i : Fin 10, (g62_c_pts i).1 < (g62_c_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g62_c_S (fun i => mkPair (g62_c_pts i).1 (g62_c_pts i).2 (hlt i))
    ?_ ?_ ?_ g62_c_adj ?_ g62_c_tbl g62_c_check
  · intro i j h
    have hpinj : ∀ i j : Fin 10, g62_c_pts i = g62_c_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 10, (g62_c_pts i ≠ (0, 1)) ∧ (g62_c_pts i ≠ (0, 2)) ∧ (g62_c_pts i ≠ (0, 3)) ∧ (g62_c_pts i ≠ (1, 4)) ∧ (g62_c_pts i ≠ (1, 5)) := by decide
    have hci := hchk i
    simp only [g62_c_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3 | h4
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2.1 (mkPair_inj (hlt i) (by decide) h2)
    · exact hci.2.2.2.1 (mkPair_inj (hlt i) (by decide) h3)
    · exact hci.2.2.2.2 (mkPair_inj (hlt i) (by decide) h4)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g62_6a_pts : Fin 9 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 5)
  | ⟨1, _⟩ => (1, 4)
  | ⟨2, _⟩ => (1, 5)
  | ⟨3, _⟩ => (2, 3)
  | ⟨4, _⟩ => (2, 4)
  | ⟨5, _⟩ => (2, 5)
  | ⟨6, _⟩ => (3, 4)
  | ⟨7, _⟩ => (3, 5)
  | ⟨8, _⟩ => (4, 5)

def g62_6a_adj (a b : Fin 9) : Bool := adjPairBool (g62_6a_pts a) (g62_6a_pts b)

def g62_6a_tbl : Fin 9 → Fin 9 → List (Fin 9)
  | ⟨0,_⟩,⟨1,_⟩=>[0,8,7,6,4,3,5,2,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,8,6,7,5,3,4,1,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,8,6,7,5,2,1,4,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,8,7,6,3,5,2,1,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,8,7,6,3,4,1,2,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,7,8,4,3,5,2,1,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,5,8,6,3,4,1,2,7]
  | ⟨0,_⟩,⟨8,_⟩=>[0,7,6,4,3,5,2,1,8]
  | ⟨1,_⟩,⟨2,_⟩=>[1,8,7,6,4,3,5,0,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,8,6,7,2,0,5,4,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,8,6,7,2,0,5,3,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,8,6,4,3,7,2,0,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,8,7,2,0,5,4,3,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,8,6,4,3,5,2,0,7]
  | ⟨1,_⟩,⟨8,_⟩=>[1,4,6,7,3,5,2,0,8]
  | ⟨2,_⟩,⟨3,_⟩=>[2,8,5,0,7,6,1,4,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,8,7,0,5,3,6,1,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,8,6,1,4,3,7,0,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,8,7,0,5,3,4,1,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,8,6,1,4,3,5,0,7]
  | ⟨2,_⟩,⟨8,_⟩=>[2,7,6,1,4,3,5,0,8]
  | ⟨3,_⟩,⟨4,_⟩=>[3,6,8,7,5,0,2,1,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,7,8,6,4,1,2,0,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,7,8,4,5,0,2,1,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,6,8,5,4,1,2,0,7]
  | ⟨3,_⟩,⟨8,_⟩=>[3,6,7,5,4,1,2,0,8]
  | ⟨4,_⟩,⟨5,_⟩=>[4,8,7,3,6,1,2,0,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,8,7,3,5,0,2,1,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,8,5,3,6,1,2,0,7]
  | ⟨4,_⟩,⟨8,_⟩=>[4,5,7,3,6,1,2,0,8]
  | ⟨5,_⟩,⟨6,_⟩=>[5,8,4,3,7,0,2,1,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,8,6,3,4,1,2,0,7]
  | ⟨5,_⟩,⟨8,_⟩=>[5,7,6,3,4,1,2,0,8]
  | ⟨6,_⟩,⟨7,_⟩=>[6,8,5,3,4,1,2,0,7]
  | ⟨6,_⟩,⟨8,_⟩=>[6,7,5,3,4,1,2,0,8]
  | ⟨7,_⟩,⟨8,_⟩=>[7,6,3,5,4,1,2,0,8]
  | _, _ => []

lemma g62_6a_check : checkAllPairs g62_6a_adj g62_6a_tbl = true := by decide

def g62_6a_S : Finset (JV 6 2) := {mkPair (0 : Fin 6) (1 : Fin 6) (by decide), mkPair (0 : Fin 6) (2 : Fin 6) (by decide), mkPair (0 : Fin 6) (3 : Fin 6) (by decide), mkPair (0 : Fin 6) (4 : Fin 6) (by decide), mkPair (1 : Fin 6) (2 : Fin 6) (by decide), mkPair (1 : Fin 6) (3 : Fin 6) (by decide)}

lemma g62_6a_hc : HamiltonConnected ((johnson 6 2).induce {v | v ∉ g62_6a_S}) := by
  have hlt : ∀ i : Fin 9, (g62_6a_pts i).1 < (g62_6a_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g62_6a_S (fun i => mkPair (g62_6a_pts i).1 (g62_6a_pts i).2 (hlt i))
    ?_ ?_ ?_ g62_6a_adj ?_ g62_6a_tbl g62_6a_check
  · intro i j h
    have hpinj : ∀ i j : Fin 9, g62_6a_pts i = g62_6a_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 9, (g62_6a_pts i ≠ (0, 1)) ∧ (g62_6a_pts i ≠ (0, 2)) ∧ (g62_6a_pts i ≠ (0, 3)) ∧ (g62_6a_pts i ≠ (0, 4)) ∧ (g62_6a_pts i ≠ (1, 2)) ∧ (g62_6a_pts i ≠ (1, 3)) := by decide
    have hci := hchk i
    simp only [g62_6a_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3 | h4 | h5
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2.1 (mkPair_inj (hlt i) (by decide) h2)
    · exact hci.2.2.2.1 (mkPair_inj (hlt i) (by decide) h3)
    · exact hci.2.2.2.2.1 (mkPair_inj (hlt i) (by decide) h4)
    · exact hci.2.2.2.2.2 (mkPair_inj (hlt i) (by decide) h5)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g62_6b_pts : Fin 9 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 5)
  | ⟨1, _⟩ => (1, 3)
  | ⟨2, _⟩ => (1, 4)
  | ⟨3, _⟩ => (2, 3)
  | ⟨4, _⟩ => (2, 4)
  | ⟨5, _⟩ => (2, 5)
  | ⟨6, _⟩ => (3, 4)
  | ⟨7, _⟩ => (3, 5)
  | ⟨8, _⟩ => (4, 5)

def g62_6b_adj (a b : Fin 9) : Bool := adjPairBool (g62_6b_pts a) (g62_6b_pts b)

def g62_6b_tbl : Fin 9 → Fin 9 → List (Fin 9)
  | ⟨0,_⟩,⟨1,_⟩=>[0,8,6,7,5,3,4,2,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,8,6,7,5,4,3,1,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,8,6,7,5,4,2,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,8,6,7,5,3,1,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,8,7,6,4,2,1,3,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,8,7,5,3,4,2,1,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,5,8,6,3,4,2,1,7]
  | ⟨0,_⟩,⟨8,_⟩=>[0,5,7,6,4,3,1,2,8]
  | ⟨1,_⟩,⟨2,_⟩=>[1,6,8,7,0,5,3,4,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,7,5,0,8,6,2,4,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,7,8,0,5,3,6,2,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,6,8,2,4,3,7,0,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,7,8,0,5,3,4,2,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,6,8,2,4,3,5,0,7]
  | ⟨1,_⟩,⟨8,_⟩=>[1,7,6,2,4,3,5,0,8]
  | ⟨2,_⟩,⟨3,_⟩=>[2,8,7,0,5,4,6,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,8,5,0,7,6,1,3,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,8,6,4,3,1,7,0,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,8,7,0,5,4,3,1,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,8,4,6,1,3,5,0,7]
  | ⟨2,_⟩,⟨8,_⟩=>[2,4,6,7,1,3,5,0,8]
  | ⟨3,_⟩,⟨4,_⟩=>[3,5,8,0,7,6,1,2,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,6,8,4,2,1,7,0,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,7,8,0,5,4,2,1,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,1,6,8,2,4,5,0,7]
  | ⟨3,_⟩,⟨8,_⟩=>[3,7,6,1,2,4,5,0,8]
  | ⟨4,_⟩,⟨5,_⟩=>[4,3,6,8,2,1,7,0,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,3,7,5,0,8,2,1,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,8,6,2,1,3,5,0,7]
  | ⟨4,_⟩,⟨8,_⟩=>[4,2,6,7,1,3,5,0,8]
  | ⟨5,_⟩,⟨6,_⟩=>[5,8,0,7,3,4,2,1,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,4,6,3,1,2,8,0,7]
  | ⟨5,_⟩,⟨8,_⟩=>[5,3,6,4,2,1,7,0,8]
  | ⟨6,_⟩,⟨7,_⟩=>[6,8,4,2,1,3,5,0,7]
  | ⟨6,_⟩,⟨8,_⟩=>[6,7,1,2,4,3,5,0,8]
  | ⟨7,_⟩,⟨8,_⟩=>[7,6,4,2,1,3,5,0,8]
  | _, _ => []

lemma g62_6b_check : checkAllPairs g62_6b_adj g62_6b_tbl = true := by decide

def g62_6b_S : Finset (JV 6 2) := {mkPair (0 : Fin 6) (1 : Fin 6) (by decide), mkPair (0 : Fin 6) (2 : Fin 6) (by decide), mkPair (0 : Fin 6) (3 : Fin 6) (by decide), mkPair (0 : Fin 6) (4 : Fin 6) (by decide), mkPair (1 : Fin 6) (2 : Fin 6) (by decide), mkPair (1 : Fin 6) (5 : Fin 6) (by decide)}

lemma g62_6b_hc : HamiltonConnected ((johnson 6 2).induce {v | v ∉ g62_6b_S}) := by
  have hlt : ∀ i : Fin 9, (g62_6b_pts i).1 < (g62_6b_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g62_6b_S (fun i => mkPair (g62_6b_pts i).1 (g62_6b_pts i).2 (hlt i))
    ?_ ?_ ?_ g62_6b_adj ?_ g62_6b_tbl g62_6b_check
  · intro i j h
    have hpinj : ∀ i j : Fin 9, g62_6b_pts i = g62_6b_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 9, (g62_6b_pts i ≠ (0, 1)) ∧ (g62_6b_pts i ≠ (0, 2)) ∧ (g62_6b_pts i ≠ (0, 3)) ∧ (g62_6b_pts i ≠ (0, 4)) ∧ (g62_6b_pts i ≠ (1, 2)) ∧ (g62_6b_pts i ≠ (1, 5)) := by decide
    have hci := hchk i
    simp only [g62_6b_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3 | h4 | h5
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2.1 (mkPair_inj (hlt i) (by decide) h2)
    · exact hci.2.2.2.1 (mkPair_inj (hlt i) (by decide) h3)
    · exact hci.2.2.2.2.1 (mkPair_inj (hlt i) (by decide) h4)
    · exact hci.2.2.2.2.2 (mkPair_inj (hlt i) (by decide) h5)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g62_7_pts : Fin 8 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 5)
  | ⟨1, _⟩ => (1, 4)
  | ⟨2, _⟩ => (2, 3)
  | ⟨3, _⟩ => (2, 4)
  | ⟨4, _⟩ => (2, 5)
  | ⟨5, _⟩ => (3, 4)
  | ⟨6, _⟩ => (3, 5)
  | ⟨7, _⟩ => (4, 5)

def g62_7_adj (a b : Fin 8) : Bool := adjPairBool (g62_7_pts a) (g62_7_pts b)

def g62_7_tbl : Fin 8 → Fin 8 → List (Fin 8)
  | ⟨0,_⟩,⟨1,_⟩=>[0,7,5,6,4,2,3,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,7,4,6,5,1,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,7,6,4,2,5,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,7,6,5,1,3,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,7,6,4,2,3,1,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,4,7,5,1,3,2,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,4,6,5,2,3,1,7]
  | ⟨1,_⟩,⟨2,_⟩=>[1,7,5,6,0,4,3,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,7,5,6,0,4,2,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,7,5,3,2,6,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,7,6,0,4,3,2,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,7,5,3,2,4,0,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,3,5,6,2,4,0,7]
  | ⟨2,_⟩,⟨3,_⟩=>[2,4,7,0,6,5,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,3,7,1,5,6,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,6,7,0,4,3,1,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,5,7,1,3,4,0,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,6,5,1,3,4,0,7]
  | ⟨3,_⟩,⟨4,_⟩=>[3,7,1,5,2,6,0,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,2,6,4,0,7,1,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,7,1,5,2,4,0,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,1,5,6,2,4,0,7]
  | ⟨4,_⟩,⟨5,_⟩=>[4,7,0,6,2,3,1,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,2,5,3,1,7,0,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,3,1,5,2,6,0,7]
  | ⟨5,_⟩,⟨6,_⟩=>[5,7,1,3,2,4,0,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,1,3,2,6,4,0,7]
  | ⟨6,_⟩,⟨7,_⟩=>[6,5,1,3,2,4,0,7]
  | _, _ => []

lemma g62_7_check : checkAllPairs g62_7_adj g62_7_tbl = true := by decide

def g62_7_S : Finset (JV 6 2) := {mkPair (0 : Fin 6) (1 : Fin 6) (by decide), mkPair (0 : Fin 6) (2 : Fin 6) (by decide), mkPair (0 : Fin 6) (3 : Fin 6) (by decide), mkPair (0 : Fin 6) (4 : Fin 6) (by decide), mkPair (1 : Fin 6) (2 : Fin 6) (by decide), mkPair (1 : Fin 6) (3 : Fin 6) (by decide), mkPair (1 : Fin 6) (5 : Fin 6) (by decide)}

lemma g62_7_hc : HamiltonConnected ((johnson 6 2).induce {v | v ∉ g62_7_S}) := by
  have hlt : ∀ i : Fin 8, (g62_7_pts i).1 < (g62_7_pts i).2 := by decide
  refine hamiltonConnected_of_fin_iso g62_7_S (fun i => mkPair (g62_7_pts i).1 (g62_7_pts i).2 (hlt i))
    ?_ ?_ ?_ g62_7_adj ?_ g62_7_tbl g62_7_check
  · intro i j h
    have hpinj : ∀ i j : Fin 8, g62_7_pts i = g62_7_pts j → i = j := by decide
    exact hpinj i j (mkPair_inj (hlt i) (hlt j) h)
  · intro i hi
    have hchk : ∀ i : Fin 8, (g62_7_pts i ≠ (0, 1)) ∧ (g62_7_pts i ≠ (0, 2)) ∧ (g62_7_pts i ≠ (0, 3)) ∧ (g62_7_pts i ≠ (0, 4)) ∧ (g62_7_pts i ≠ (1, 2)) ∧ (g62_7_pts i ≠ (1, 3)) ∧ (g62_7_pts i ≠ (1, 5)) := by decide
    have hci := hchk i
    simp only [g62_7_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact hci.1 (mkPair_inj (hlt i) (by decide) h0)
    · exact hci.2.1 (mkPair_inj (hlt i) (by decide) h1)
    · exact hci.2.2.1 (mkPair_inj (hlt i) (by decide) h2)
    · exact hci.2.2.2.1 (mkPair_inj (hlt i) (by decide) h3)
    · exact hci.2.2.2.2.1 (mkPair_inj (hlt i) (by decide) h4)
    · exact hci.2.2.2.2.2.1 (mkPair_inj (hlt i) (by decide) h5)
    · exact hci.2.2.2.2.2.2 (mkPair_inj (hlt i) (by decide) h6)
  · decide
  · intro a b hab; exact adjPairBool_sound (hlt a) (hlt b) hab

def g63_orb2_pts : Fin 14 → Fin 6 × Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1, 5)
  | ⟨1, _⟩ => (0, 2, 5)
  | ⟨2, _⟩ => (0, 3, 4)
  | ⟨3, _⟩ => (0, 3, 5)
  | ⟨4, _⟩ => (0, 4, 5)
  | ⟨5, _⟩ => (1, 2, 3)
  | ⟨6, _⟩ => (1, 2, 4)
  | ⟨7, _⟩ => (1, 3, 4)
  | ⟨8, _⟩ => (1, 3, 5)
  | ⟨9, _⟩ => (1, 4, 5)
  | ⟨10, _⟩ => (2, 3, 4)
  | ⟨11, _⟩ => (2, 3, 5)
  | ⟨12, _⟩ => (2, 4, 5)
  | ⟨13, _⟩ => (3, 4, 5)

def g63_orb2_adj (a b : Fin 14) : Bool := adjTripleBool (g63_orb2_pts a) (g63_orb2_pts b)

def g63_orb2_tbl : Fin 14 → Fin 14 → List (Fin 14)
  | ⟨0,_⟩,⟨1,_⟩=>[0,8,13,12,11,10,7,5,6,9,4,2,3,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,8,13,12,11,10,7,5,6,9,4,1,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,8,13,11,10,12,9,6,5,7,2,4,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,8,13,11,10,12,9,6,5,7,2,3,1,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,8,13,11,10,12,9,4,1,3,2,7,6,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,8,13,11,10,12,9,4,1,3,2,7,5,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,8,13,12,11,10,5,6,9,4,1,3,2,7]
  | ⟨0,_⟩,⟨8,_⟩=>[0,9,13,12,11,10,6,5,7,2,4,1,3,8]
  | ⟨0,_⟩,⟨9,_⟩=>[0,8,13,12,11,10,6,5,7,2,3,1,4,9]
  | ⟨0,_⟩,⟨10,_⟩=>[0,8,11,12,13,7,5,6,9,4,1,3,2,10]
  | ⟨0,_⟩,⟨11,_⟩=>[0,8,13,12,10,7,5,6,9,4,2,3,1,11]
  | ⟨0,_⟩,⟨12,_⟩=>[0,8,13,11,10,7,5,6,9,4,2,3,1,12]
  | ⟨0,_⟩,⟨13,_⟩=>[0,8,11,12,10,7,5,6,9,4,1,3,2,13]
  | ⟨1,_⟩,⟨2,_⟩=>[1,12,13,10,11,8,7,5,6,9,4,0,3,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,12,13,10,11,8,9,6,5,7,2,4,0,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,12,13,10,11,8,9,6,5,7,2,3,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,12,13,10,11,8,9,4,0,3,2,7,6,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,12,13,10,11,8,9,4,0,3,2,7,5,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,12,13,10,11,8,5,6,9,4,0,3,2,7]
  | ⟨1,_⟩,⟨8,_⟩=>[1,12,13,11,10,7,5,6,9,4,2,3,0,8]
  | ⟨1,_⟩,⟨9,_⟩=>[1,11,10,13,8,7,5,6,12,4,2,3,0,9]
  | ⟨1,_⟩,⟨10,_⟩=>[1,12,13,11,8,7,5,6,9,4,0,3,2,10]
  | ⟨1,_⟩,⟨11,_⟩=>[1,12,10,13,8,9,6,5,7,2,4,0,3,11]
  | ⟨1,_⟩,⟨12,_⟩=>[1,11,10,13,8,9,6,5,7,2,3,0,4,12]
  | ⟨1,_⟩,⟨13,_⟩=>[1,12,10,11,8,7,5,6,9,4,0,3,2,13]
  | ⟨2,_⟩,⟨3,_⟩=>[2,13,12,10,11,8,7,5,6,9,4,1,0,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,13,11,10,12,9,7,6,5,8,3,1,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,13,11,10,12,9,4,3,1,0,8,7,6,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,13,11,10,12,9,4,3,1,0,8,7,5,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,13,8,11,10,12,4,3,1,0,9,6,5,7]
  | ⟨2,_⟩,⟨8,_⟩=>[2,13,12,11,10,7,5,6,9,4,3,1,0,8]
  | ⟨2,_⟩,⟨9,_⟩=>[2,13,10,11,8,7,5,6,12,4,3,1,0,9]
  | ⟨2,_⟩,⟨10,_⟩=>[2,13,11,12,9,4,3,1,0,8,7,6,5,10]
  | ⟨2,_⟩,⟨11,_⟩=>[2,10,12,13,8,7,5,6,9,4,3,0,1,11]
  | ⟨2,_⟩,⟨12,_⟩=>[2,13,10,11,8,7,5,6,9,4,3,0,1,12]
  | ⟨2,_⟩,⟨13,_⟩=>[2,10,12,11,8,7,5,6,9,4,1,0,3,13]
  | ⟨3,_⟩,⟨4,_⟩=>[3,13,8,9,12,10,2,7,6,5,11,1,0,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,13,10,12,9,8,11,1,0,4,2,7,6,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,13,10,12,9,8,11,1,0,4,2,7,5,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,8,13,10,12,9,6,5,11,1,0,4,2,7]
  | ⟨3,_⟩,⟨8,_⟩=>[3,13,11,10,12,9,6,5,7,2,4,1,0,8]
  | ⟨3,_⟩,⟨9,_⟩=>[3,8,13,12,11,10,6,5,7,2,4,1,0,9]
  | ⟨3,_⟩,⟨10,_⟩=>[3,13,12,9,8,7,6,5,11,1,0,4,2,10]
  | ⟨3,_⟩,⟨11,_⟩=>[3,8,13,10,12,9,6,5,7,2,4,0,1,11]
  | ⟨3,_⟩,⟨12,_⟩=>[3,13,10,11,8,9,6,5,7,2,4,0,1,12]
  | ⟨3,_⟩,⟨13,_⟩=>[3,8,9,12,10,7,6,5,11,1,0,4,2,13]
  | ⟨4,_⟩,⟨5,_⟩=>[4,13,10,12,9,8,11,1,0,3,2,7,6,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,13,10,12,9,8,11,1,0,3,2,7,5,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,12,10,13,8,9,6,5,11,1,0,3,2,7]
  | ⟨4,_⟩,⟨8,_⟩=>[4,13,11,10,12,9,6,5,7,2,3,1,0,8]
  | ⟨4,_⟩,⟨9,_⟩=>[4,12,13,8,11,10,6,5,7,2,3,1,0,9]
  | ⟨4,_⟩,⟨10,_⟩=>[4,13,12,9,8,7,6,5,11,1,0,3,2,10]
  | ⟨4,_⟩,⟨11,_⟩=>[4,12,10,13,8,9,6,5,7,2,3,0,1,11]
  | ⟨4,_⟩,⟨12,_⟩=>[4,13,10,11,8,9,6,5,7,2,3,0,1,12]
  | ⟨4,_⟩,⟨13,_⟩=>[4,12,10,7,8,9,6,5,11,1,0,3,2,13]
  | ⟨5,_⟩,⟨6,_⟩=>[5,10,13,12,11,8,9,4,1,0,3,2,7,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,8,13,12,11,10,6,9,4,1,0,3,2,7]
  | ⟨5,_⟩,⟨8,_⟩=>[5,11,13,12,10,7,6,9,4,2,3,1,0,8]
  | ⟨5,_⟩,⟨9,_⟩=>[5,10,13,11,8,7,6,12,4,2,3,1,0,9]
  | ⟨5,_⟩,⟨10,_⟩=>[5,11,12,13,8,7,6,9,4,1,0,3,2,10]
  | ⟨5,_⟩,⟨11,_⟩=>[5,10,12,13,8,7,6,9,4,2,3,0,1,11]
  | ⟨5,_⟩,⟨12,_⟩=>[5,10,13,11,8,7,6,9,4,2,3,0,1,12]
  | ⟨5,_⟩,⟨13,_⟩=>[5,10,12,11,8,7,6,9,4,1,0,3,2,13]
  | ⟨6,_⟩,⟨7,_⟩=>[6,12,13,11,10,5,8,9,4,1,0,3,2,7]
  | ⟨6,_⟩,⟨8,_⟩=>[6,12,13,11,10,5,7,9,4,2,3,1,0,8]
  | ⟨6,_⟩,⟨9,_⟩=>[6,7,13,11,8,5,10,12,4,2,3,1,0,9]
  | ⟨6,_⟩,⟨10,_⟩=>[6,12,13,11,8,5,7,9,4,1,0,3,2,10]
  | ⟨6,_⟩,⟨11,_⟩=>[6,12,10,13,8,5,7,9,4,2,3,0,1,11]
  | ⟨6,_⟩,⟨12,_⟩=>[6,10,13,11,8,5,7,9,4,2,3,0,1,12]
  | ⟨6,_⟩,⟨13,_⟩=>[6,12,10,11,8,5,7,9,4,1,0,3,2,13]
  | ⟨7,_⟩,⟨8,_⟩=>[7,13,12,11,10,5,6,9,4,2,3,1,0,8]
  | ⟨7,_⟩,⟨9,_⟩=>[7,13,10,11,8,5,6,12,4,2,3,1,0,9]
  | ⟨7,_⟩,⟨10,_⟩=>[7,13,12,11,8,5,6,9,4,1,0,3,2,10]
  | ⟨7,_⟩,⟨11,_⟩=>[7,10,12,13,8,5,6,9,4,2,3,0,1,11]
  | ⟨7,_⟩,⟨12,_⟩=>[7,13,10,11,8,5,6,9,4,2,3,0,1,12]
  | ⟨7,_⟩,⟨13,_⟩=>[7,10,12,11,8,5,6,9,4,1,0,3,2,13]
  | ⟨8,_⟩,⟨9,_⟩=>[8,13,11,10,7,5,6,12,4,2,3,1,0,9]
  | ⟨8,_⟩,⟨10,_⟩=>[8,11,12,13,7,5,6,9,4,1,0,3,2,10]
  | ⟨8,_⟩,⟨11,_⟩=>[8,13,12,10,7,5,6,9,4,2,3,0,1,11]
  | ⟨8,_⟩,⟨12,_⟩=>[8,13,11,10,7,5,6,9,4,2,3,0,1,12]
  | ⟨8,_⟩,⟨13,_⟩=>[8,11,12,10,7,5,6,9,4,1,0,3,2,13]
  | ⟨9,_⟩,⟨10,_⟩=>[9,13,11,8,7,5,6,12,4,1,0,3,2,10]
  | ⟨9,_⟩,⟨11,_⟩=>[9,8,13,10,7,5,6,12,4,2,3,0,1,11]
  | ⟨9,_⟩,⟨12,_⟩=>[9,8,11,10,6,5,7,13,4,2,3,0,1,12]
  | ⟨9,_⟩,⟨13,_⟩=>[9,8,11,10,7,5,6,12,4,1,0,3,2,13]
  | ⟨10,_⟩,⟨11,_⟩=>[10,12,13,8,7,5,6,9,4,2,3,0,1,11]
  | ⟨10,_⟩,⟨12,_⟩=>[10,13,11,8,7,5,6,9,4,2,3,0,1,12]
  | ⟨10,_⟩,⟨13,_⟩=>[10,12,11,8,7,5,6,9,4,1,0,3,2,13]
  | ⟨11,_⟩,⟨12,_⟩=>[11,10,13,8,7,5,6,9,4,2,3,0,1,12]
  | ⟨11,_⟩,⟨13,_⟩=>[11,12,10,7,8,5,6,9,4,1,0,3,2,13]
  | ⟨12,_⟩,⟨13,_⟩=>[12,10,11,8,7,5,6,9,4,1,0,3,2,13]
  | _, _ => []

set_option maxHeartbeats 1000000 in
lemma g63_orb2_check : checkAllPairs g63_orb2_adj g63_orb2_tbl = true := by decide

def g63_orb2_S : Finset (JV 6 3) := {mkTriple (0 : Fin 6) (1 : Fin 6) (2 : Fin 6) (by decide) (by decide), mkTriple (0 : Fin 6) (1 : Fin 6) (3 : Fin 6) (by decide) (by decide), mkTriple (0 : Fin 6) (1 : Fin 6) (4 : Fin 6) (by decide) (by decide), mkTriple (0 : Fin 6) (2 : Fin 6) (3 : Fin 6) (by decide) (by decide), mkTriple (0 : Fin 6) (2 : Fin 6) (4 : Fin 6) (by decide) (by decide), mkTriple (1 : Fin 6) (2 : Fin 6) (5 : Fin 6) (by decide) (by decide)}

lemma g63_orb2_hc : HamiltonConnected ((johnson 6 3).induce {v | v ∉ g63_orb2_S}) := by
  have hlt1 : ∀ i : Fin 14, (g63_orb2_pts i).1 < (g63_orb2_pts i).2.1 := by decide
  have hlt2 : ∀ i : Fin 14, (g63_orb2_pts i).2.1 < (g63_orb2_pts i).2.2 := by decide
  refine hamiltonConnected_of_fin_iso g63_orb2_S (fun i => mkTriple (g63_orb2_pts i).1 (g63_orb2_pts i).2.1 (g63_orb2_pts i).2.2 (hlt1 i) (hlt2 i))
    ?_ ?_ ?_ g63_orb2_adj ?_ g63_orb2_tbl g63_orb2_check
  · intro i j h
    have hpinj : ∀ i j : Fin 14, g63_orb2_pts i = g63_orb2_pts j → i = j := by decide
    exact hpinj i j (mkTriple_inj (hlt1 i) (hlt2 i) (hlt1 j) (hlt2 j) h)
  · intro i hi
    have hchk : ∀ i : Fin 14, (g63_orb2_pts i ≠ (0, 1, 2)) ∧ (g63_orb2_pts i ≠ (0, 1, 3)) ∧ (g63_orb2_pts i ≠ (0, 1, 4)) ∧ (g63_orb2_pts i ≠ (0, 2, 3)) ∧ (g63_orb2_pts i ≠ (0, 2, 4)) ∧ (g63_orb2_pts i ≠ (1, 2, 5)) := by decide
    have hci := hchk i
    simp only [g63_orb2_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3 | h4 | h5
    · exact hci.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h0)
    · exact hci.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h1)
    · exact hci.2.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h2)
    · exact hci.2.2.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h3)
    · exact hci.2.2.2.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h4)
    · exact hci.2.2.2.2.2 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h5)
  · decide
  · intro a b hab; exact adjTripleBool_sound (hlt1 a) (hlt2 a) (hlt1 b) (hlt2 b) hab

def g63_orb6_pts : Fin 14 → Fin 6 × Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1, 4)
  | ⟨1, _⟩ => (0, 1, 5)
  | ⟨2, _⟩ => (0, 2, 3)
  | ⟨3, _⟩ => (0, 2, 5)
  | ⟨4, _⟩ => (0, 3, 4)
  | ⟨5, _⟩ => (0, 4, 5)
  | ⟨6, _⟩ => (1, 2, 3)
  | ⟨7, _⟩ => (1, 2, 4)
  | ⟨8, _⟩ => (1, 2, 5)
  | ⟨9, _⟩ => (1, 3, 4)
  | ⟨10, _⟩ => (1, 3, 5)
  | ⟨11, _⟩ => (1, 4, 5)
  | ⟨12, _⟩ => (2, 4, 5)
  | ⟨13, _⟩ => (3, 4, 5)

def g63_orb6_adj (a b : Fin 14) : Bool := adjTripleBool (g63_orb6_pts a) (g63_orb6_pts b)

def g63_orb6_tbl : Fin 14 → Fin 14 → List (Fin 14)
  | ⟨0,_⟩,⟨1,_⟩=>[0,9,10,13,12,8,6,7,11,5,4,2,3,1]
  | ⟨0,_⟩,⟨2,_⟩=>[0,11,12,13,10,8,7,6,9,4,5,1,3,2]
  | ⟨0,_⟩,⟨3,_⟩=>[0,11,12,13,9,10,8,7,6,2,4,5,1,3]
  | ⟨0,_⟩,⟨4,_⟩=>[0,9,10,13,12,8,6,7,11,5,1,3,2,4]
  | ⟨0,_⟩,⟨5,_⟩=>[0,11,12,13,10,8,7,6,9,4,2,3,1,5]
  | ⟨0,_⟩,⟨6,_⟩=>[0,11,12,13,10,8,7,9,4,5,1,3,2,6]
  | ⟨0,_⟩,⟨7,_⟩=>[0,11,13,12,8,10,9,4,5,1,3,2,6,7]
  | ⟨0,_⟩,⟨8,_⟩=>[0,9,6,10,13,12,7,11,5,4,2,3,1,8]
  | ⟨0,_⟩,⟨9,_⟩=>[0,7,12,13,10,6,8,11,5,1,3,2,4,9]
  | ⟨0,_⟩,⟨10,_⟩=>[0,9,13,12,8,6,7,11,5,4,2,3,1,10]
  | ⟨0,_⟩,⟨11,_⟩=>[0,9,13,10,8,6,7,12,5,4,2,3,1,11]
  | ⟨0,_⟩,⟨12,_⟩=>[0,11,13,9,10,8,7,6,2,4,5,1,3,12]
  | ⟨0,_⟩,⟨13,_⟩=>[0,9,10,6,8,12,7,11,5,1,3,2,4,13]
  | ⟨1,_⟩,⟨2,_⟩=>[1,11,12,13,10,8,7,6,9,4,0,5,3,2]
  | ⟨1,_⟩,⟨3,_⟩=>[1,10,9,13,12,8,6,7,11,5,0,4,2,3]
  | ⟨1,_⟩,⟨4,_⟩=>[1,11,12,13,9,10,8,7,6,2,3,5,0,4]
  | ⟨1,_⟩,⟨5,_⟩=>[1,11,12,13,10,9,7,6,8,3,2,4,0,5]
  | ⟨1,_⟩,⟨6,_⟩=>[1,11,12,13,10,8,7,9,4,0,5,3,2,6]
  | ⟨1,_⟩,⟨7,_⟩=>[1,10,6,9,13,12,8,11,5,3,2,4,0,7]
  | ⟨1,_⟩,⟨8,_⟩=>[1,10,6,9,13,12,7,11,5,0,4,2,3,8]
  | ⟨1,_⟩,⟨9,_⟩=>[1,10,13,12,8,6,7,11,5,3,2,4,0,9]
  | ⟨1,_⟩,⟨10,_⟩=>[1,11,13,12,8,7,9,4,0,5,3,2,6,10]
  | ⟨1,_⟩,⟨11,_⟩=>[1,8,10,13,9,6,7,12,5,3,2,4,0,11]
  | ⟨1,_⟩,⟨12,_⟩=>[1,8,10,13,9,6,7,11,5,0,4,2,3,12]
  | ⟨1,_⟩,⟨13,_⟩=>[1,10,9,11,12,8,7,6,2,3,5,0,4,13]
  | ⟨2,_⟩,⟨3,_⟩=>[2,6,10,9,13,12,8,7,11,5,4,0,1,3]
  | ⟨2,_⟩,⟨4,_⟩=>[2,6,10,9,13,12,8,7,11,5,3,1,0,4]
  | ⟨2,_⟩,⟨5,_⟩=>[2,4,13,12,11,10,9,7,6,8,3,1,0,5]
  | ⟨2,_⟩,⟨6,_⟩=>[2,4,9,10,13,12,8,11,5,3,1,0,7,6]
  | ⟨2,_⟩,⟨7,_⟩=>[2,6,8,12,13,11,10,9,4,5,3,1,0,7]
  | ⟨2,_⟩,⟨8,_⟩=>[2,6,10,13,11,9,7,12,3,5,4,0,1,8]
  | ⟨2,_⟩,⟨9,_⟩=>[2,6,7,12,11,8,10,13,4,5,3,1,0,9]
  | ⟨2,_⟩,⟨10,_⟩=>[2,6,9,13,12,11,7,8,3,5,4,0,1,10]
  | ⟨2,_⟩,⟨11,_⟩=>[2,6,10,13,12,8,7,9,4,5,3,1,0,11]
  | ⟨2,_⟩,⟨12,_⟩=>[2,6,9,13,10,8,7,11,5,4,0,1,3,12]
  | ⟨2,_⟩,⟨13,_⟩=>[2,6,9,10,8,12,7,11,5,3,1,0,4,13]
  | ⟨3,_⟩,⟨4,_⟩=>[3,2,6,10,9,13,12,8,7,11,5,1,0,4]
  | ⟨3,_⟩,⟨5,_⟩=>[3,12,13,10,11,7,9,4,2,6,8,1,0,5]
  | ⟨3,_⟩,⟨6,_⟩=>[3,12,13,9,10,8,7,11,5,1,0,4,2,6]
  | ⟨3,_⟩,⟨7,_⟩=>[3,12,13,11,9,10,8,6,2,4,5,1,0,7]
  | ⟨3,_⟩,⟨8,_⟩=>[3,12,13,5,11,10,9,7,6,2,4,0,1,8]
  | ⟨3,_⟩,⟨9,_⟩=>[3,12,13,11,10,8,7,6,2,4,5,1,0,9]
  | ⟨3,_⟩,⟨10,_⟩=>[3,12,5,13,9,11,8,7,6,2,4,0,1,10]
  | ⟨3,_⟩,⟨11,_⟩=>[3,12,13,9,10,8,7,6,2,4,5,1,0,11]
  | ⟨3,_⟩,⟨12,_⟩=>[3,2,4,13,11,10,9,7,6,8,1,0,5,12]
  | ⟨3,_⟩,⟨13,_⟩=>[3,2,6,9,10,8,12,7,11,5,1,0,4,13]
  | ⟨4,_⟩,⟨5,_⟩=>[4,13,12,11,9,10,8,7,6,2,3,1,0,5]
  | ⟨4,_⟩,⟨6,_⟩=>[4,9,10,13,12,8,7,11,5,0,1,3,2,6]
  | ⟨4,_⟩,⟨7,_⟩=>[4,13,12,5,11,9,10,8,6,2,3,1,0,7]
  | ⟨4,_⟩,⟨8,_⟩=>[4,13,12,11,10,9,7,6,2,3,5,0,1,8]
  | ⟨4,_⟩,⟨9,_⟩=>[4,13,12,5,11,10,8,7,6,2,3,1,0,9]
  | ⟨4,_⟩,⟨10,_⟩=>[4,9,13,12,11,8,7,6,2,3,5,0,1,10]
  | ⟨4,_⟩,⟨11,_⟩=>[4,5,12,13,9,10,8,7,6,2,3,1,0,11]
  | ⟨4,_⟩,⟨12,_⟩=>[4,2,6,9,13,10,8,7,11,5,0,1,3,12]
  | ⟨4,_⟩,⟨13,_⟩=>[4,9,10,11,12,8,7,6,2,3,1,0,5,13]
  | ⟨5,_⟩,⟨6,_⟩=>[5,13,12,11,10,8,7,9,4,0,1,3,2,6]
  | ⟨5,_⟩,⟨7,_⟩=>[5,13,12,11,10,8,6,9,4,2,3,1,0,7]
  | ⟨5,_⟩,⟨8,_⟩=>[5,13,11,10,9,6,7,12,3,2,4,0,1,8]
  | ⟨5,_⟩,⟨9,_⟩=>[5,12,11,8,7,6,10,13,4,2,3,1,0,9]
  | ⟨5,_⟩,⟨10,_⟩=>[5,13,12,11,9,7,6,8,3,2,4,0,1,10]
  | ⟨5,_⟩,⟨11,_⟩=>[5,12,13,10,8,7,6,9,4,2,3,1,0,11]
  | ⟨5,_⟩,⟨12,_⟩=>[5,13,11,9,10,8,7,6,2,4,0,1,3,12]
  | ⟨5,_⟩,⟨13,_⟩=>[5,12,11,9,10,8,7,6,2,3,1,0,4,13]
  | ⟨6,_⟩,⟨7,_⟩=>[6,10,9,13,12,8,11,5,4,2,3,1,0,7]
  | ⟨6,_⟩,⟨8,_⟩=>[6,10,9,13,12,7,11,5,3,2,4,0,1,8]
  | ⟨6,_⟩,⟨9,_⟩=>[6,10,13,12,8,7,11,5,4,2,3,1,0,9]
  | ⟨6,_⟩,⟨10,_⟩=>[6,9,13,12,8,7,11,5,3,2,4,0,1,10]
  | ⟨6,_⟩,⟨11,_⟩=>[6,9,13,10,8,7,12,5,4,2,3,1,0,11]
  | ⟨6,_⟩,⟨12,_⟩=>[6,2,4,13,9,10,8,7,11,5,0,1,3,12]
  | ⟨6,_⟩,⟨13,_⟩=>[6,2,3,12,8,10,9,7,11,5,1,0,4,13]
  | ⟨7,_⟩,⟨8,_⟩=>[7,12,13,10,6,9,11,5,3,2,4,0,1,8]
  | ⟨7,_⟩,⟨9,_⟩=>[7,12,13,10,6,8,11,5,4,2,3,1,0,9]
  | ⟨7,_⟩,⟨10,_⟩=>[7,12,13,9,6,8,11,5,3,2,4,0,1,10]
  | ⟨7,_⟩,⟨11,_⟩=>[7,9,13,10,6,8,12,5,4,2,3,1,0,11]
  | ⟨7,_⟩,⟨12,_⟩=>[7,11,5,13,9,10,8,6,2,4,0,1,3,12]
  | ⟨7,_⟩,⟨13,_⟩=>[7,12,5,11,9,10,8,6,2,3,1,0,4,13]
  | ⟨8,_⟩,⟨9,_⟩=>[8,12,13,10,6,7,11,5,4,2,3,1,0,9]
  | ⟨8,_⟩,⟨10,_⟩=>[8,12,13,9,6,7,11,5,3,2,4,0,1,10]
  | ⟨8,_⟩,⟨11,_⟩=>[8,10,13,9,6,7,12,5,4,2,3,1,0,11]
  | ⟨8,_⟩,⟨12,_⟩=>[8,11,5,13,10,9,7,6,2,4,0,1,3,12]
  | ⟨8,_⟩,⟨13,_⟩=>[8,12,5,11,10,9,7,6,2,3,1,0,4,13]
  | ⟨9,_⟩,⟨10,_⟩=>[9,13,12,8,6,7,11,5,3,2,4,0,1,10]
  | ⟨9,_⟩,⟨11,_⟩=>[9,13,10,8,6,7,12,5,4,2,3,1,0,11]
  | ⟨9,_⟩,⟨12,_⟩=>[9,13,5,11,10,8,7,6,2,4,0,1,3,12]
  | ⟨9,_⟩,⟨13,_⟩=>[9,10,11,5,12,8,7,6,2,3,1,0,4,13]
  | ⟨10,_⟩,⟨11,_⟩=>[10,13,9,6,8,7,12,5,4,2,3,1,0,11]
  | ⟨10,_⟩,⟨12,_⟩=>[10,9,13,5,11,8,7,6,2,4,0,1,3,12]
  | ⟨10,_⟩,⟨13,_⟩=>[10,9,11,5,12,8,7,6,2,3,1,0,4,13]
  | ⟨11,_⟩,⟨12,_⟩=>[11,5,13,9,10,8,7,6,2,4,0,1,3,12]
  | ⟨11,_⟩,⟨13,_⟩=>[11,5,12,8,10,9,7,6,2,3,1,0,4,13]
  | ⟨12,_⟩,⟨13,_⟩=>[12,5,11,9,10,8,7,6,2,3,1,0,4,13]
  | _, _ => []

set_option maxHeartbeats 1000000 in
lemma g63_orb6_check : checkAllPairs g63_orb6_adj g63_orb6_tbl = true := by decide

def g63_orb6_S : Finset (JV 6 3) := {mkTriple (0 : Fin 6) (1 : Fin 6) (2 : Fin 6) (by decide) (by decide), mkTriple (0 : Fin 6) (1 : Fin 6) (3 : Fin 6) (by decide) (by decide), mkTriple (0 : Fin 6) (2 : Fin 6) (4 : Fin 6) (by decide) (by decide), mkTriple (0 : Fin 6) (3 : Fin 6) (5 : Fin 6) (by decide) (by decide), mkTriple (2 : Fin 6) (3 : Fin 6) (4 : Fin 6) (by decide) (by decide), mkTriple (2 : Fin 6) (3 : Fin 6) (5 : Fin 6) (by decide) (by decide)}

lemma g63_orb6_hc : HamiltonConnected ((johnson 6 3).induce {v | v ∉ g63_orb6_S}) := by
  have hlt1 : ∀ i : Fin 14, (g63_orb6_pts i).1 < (g63_orb6_pts i).2.1 := by decide
  have hlt2 : ∀ i : Fin 14, (g63_orb6_pts i).2.1 < (g63_orb6_pts i).2.2 := by decide
  refine hamiltonConnected_of_fin_iso g63_orb6_S (fun i => mkTriple (g63_orb6_pts i).1 (g63_orb6_pts i).2.1 (g63_orb6_pts i).2.2 (hlt1 i) (hlt2 i))
    ?_ ?_ ?_ g63_orb6_adj ?_ g63_orb6_tbl g63_orb6_check
  · intro i j h
    have hpinj : ∀ i j : Fin 14, g63_orb6_pts i = g63_orb6_pts j → i = j := by decide
    exact hpinj i j (mkTriple_inj (hlt1 i) (hlt2 i) (hlt1 j) (hlt2 j) h)
  · intro i hi
    have hchk : ∀ i : Fin 14, (g63_orb6_pts i ≠ (0, 1, 2)) ∧ (g63_orb6_pts i ≠ (0, 1, 3)) ∧ (g63_orb6_pts i ≠ (0, 2, 4)) ∧ (g63_orb6_pts i ≠ (0, 3, 5)) ∧ (g63_orb6_pts i ≠ (2, 3, 4)) ∧ (g63_orb6_pts i ≠ (2, 3, 5)) := by decide
    have hci := hchk i
    simp only [g63_orb6_S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h0 | h1 | h2 | h3 | h4 | h5
    · exact hci.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h0)
    · exact hci.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h1)
    · exact hci.2.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h2)
    · exact hci.2.2.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h3)
    · exact hci.2.2.2.2.1 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h4)
    · exact hci.2.2.2.2.2 (mkTriple_inj (hlt1 i) (hlt2 i) (by decide) (by decide) h5)
  · decide
  · intro a b hab; exact adjTripleBool_sound (hlt1 a) (hlt2 a) (hlt1 b) (hlt2 b) hab

end FiniteCerts
section CoordDecomp

/-- Embed `JV n k` into `JV (n + 1) k` as subsets not containing `Fin.last n`. -/
def embed0 {n k : ℕ} : JV n k ↪ JV (n + 1) k where
  toFun s := ⟨s.1.map Fin.castSuccEmb, by simp [s.2]⟩
  inj' s t h := by
    apply Subtype.ext
    have hs : s.1.map Fin.castSuccEmb = t.1.map Fin.castSuccEmb := congrArg Subtype.val h
    exact Finset.map_injective Fin.castSuccEmb hs

/-- Embed `JV n (k - 1)` into `JV (n + 1) k` as subsets containing `Fin.last n`. -/
def embed1 {n k : ℕ} (hk : 1 ≤ k) : JV n (k - 1) ↪ JV (n + 1) k where
  toFun t := ⟨insert (Fin.last n) (t.1.map Fin.castSuccEmb), by
    rw [Finset.card_insert_of_notMem, Finset.card_map, t.2]
    · omega
    · simp [Fin.castSucc_ne_last]⟩
  inj' s t h := by
    apply Subtype.ext
    have hs : insert (Fin.last n) (s.1.map Fin.castSuccEmb) =
        insert (Fin.last n) (t.1.map Fin.castSuccEmb) := congrArg Subtype.val h
    have hnot_s : Fin.last n ∉ s.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    have hnot_t : Fin.last n ∉ t.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    have her := congrArg (fun u : Finset (Fin (n + 1)) => u.erase (Fin.last n)) hs
    rw [Finset.erase_insert hnot_s, Finset.erase_insert hnot_t] at her
    exact Finset.map_injective Fin.castSuccEmb her

@[simp] lemma embed0_val {n k : ℕ} (s : JV n k) :
    (embed0 s).1 = s.1.map Fin.castSuccEmb := rfl

@[simp] lemma embed1_val {n k : ℕ} (hk : 1 ≤ k) (t : JV n (k - 1)) :
    (embed1 hk t).1 = insert (Fin.last n) (t.1.map Fin.castSuccEmb) := rfl

lemma last_notMem_embed0 {n k : ℕ} (s : JV n k) : Fin.last n ∉ (embed0 s).1 := by
  simp [Fin.castSucc_ne_last]

lemma last_mem_embed1 {n k : ℕ} (hk : 1 ≤ k) (t : JV n (k - 1)) : Fin.last n ∈ (embed1 hk t).1 := by
  simp

lemma embed0_surj {n k : ℕ} (v : JV (n + 1) k) (hv : Fin.last n ∉ v.1) :
    ∃ s : JV n k, embed0 s = v := by
  let s0 : Finset (Fin n) := Finset.univ.filter fun x => Fin.castSucc x ∈ v.1
  have hmap : s0.map Fin.castSuccEmb = v.1 := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, s0]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      have hne : y ≠ Fin.last n := fun h => hv (h ▸ hy)
      obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨x, hy, rfl⟩
  refine ⟨⟨s0, ?_⟩, Subtype.ext hmap⟩
  have := congrArg Finset.card hmap
  simpa [Finset.card_map, v.2] using this

lemma embed1_surj {n k : ℕ} (hk : 1 ≤ k) (v : JV (n + 1) k) (hv : Fin.last n ∈ v.1) :
    ∃ t : JV n (k - 1), embed1 hk t = v := by
  let t0 : Finset (Fin n) := Finset.univ.filter fun x => Fin.castSucc x ∈ v.1
  have hmap : insert (Fin.last n) (t0.map Fin.castSuccEmb) = v.1 := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, t0]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact hv
      · exact hx
    · intro hy
      by_cases hlast : y = Fin.last n
      · exact Or.inl hlast
      · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
        exact Or.inr ⟨x, hy, rfl⟩
  have hnot : Fin.last n ∉ t0.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  refine ⟨⟨t0, ?_⟩, Subtype.ext hmap⟩
  have := congrArg Finset.card hmap
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map, v.2] at this
  omega

lemma map_castSucc_inter {n : ℕ} (A B : Finset (Fin n)) :
    (A ∩ B).map Fin.castSuccEmb = A.map Fin.castSuccEmb ∩ B.map Fin.castSuccEmb := by
  ext y
  simp only [Finset.mem_map, Finset.mem_inter]
  constructor
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩; exact ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
  · rintro ⟨⟨x, hxA, rfl⟩, ⟨x', hxB, hxx'⟩⟩
    have hEq : x' = x := Fin.castSuccEmb.injective hxx'
    exact ⟨x, ⟨hxA, hEq ▸ hxB⟩, rfl⟩

lemma adj_embed0_iff {n k : ℕ} (s₁ s₂ : JV n k) :
    (johnson (n + 1) k).Adj (embed0 s₁) (embed0 s₂) ↔ (johnson n k).Adj s₁ s₂ := by
  change (embed0 s₁ ≠ embed0 s₂ ∧ ((embed0 s₁).1 ∩ (embed0 s₂).1).card = k - 1) ↔
    (s₁ ≠ s₂ ∧ (s₁.1 ∩ s₂.1).card = k - 1)
  rw [embed0.injective.ne_iff, embed0_val, embed0_val, ← map_castSucc_inter, Finset.card_map]

lemma adj_embed1_iff {n k : ℕ} (hk : 1 ≤ k) (t₁ t₂ : JV n (k - 1)) :
    (johnson (n + 1) k).Adj (embed1 hk t₁) (embed1 hk t₂) ↔ (johnson n (k - 1)).Adj t₁ t₂ := by
  change (embed1 hk t₁ ≠ embed1 hk t₂ ∧ ((embed1 hk t₁).1 ∩ (embed1 hk t₂).1).card = k - 1) ↔
    (t₁ ≠ t₂ ∧ (t₁.1 ∩ t₂.1).card = k - 1 - 1)
  rw [(embed1 hk).injective.ne_iff, embed1_val, embed1_val]
  have hinter : insert (Fin.last n) (t₁.1.map Fin.castSuccEmb) ∩
      insert (Fin.last n) (t₂.1.map Fin.castSuccEmb) =
      insert (Fin.last n) ((t₁.1 ∩ t₂.1).map Fin.castSuccEmb) := by
    rw [map_castSucc_inter]
    ext y; simp [Finset.mem_inter, Finset.mem_insert]
  have hnot : Fin.last n ∉ (t₁.1 ∩ t₂.1).map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  rw [hinter, Finset.card_insert_of_notMem hnot, Finset.card_map]
  constructor
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_⟩
    have hlt : (t₁.1 ∩ t₂.1).card < k - 1 := by
      by_contra hge
      have hle : (t₁.1 ∩ t₂.1).card ≤ k - 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans t₁.2.le
      have heq : (t₁.1 ∩ t₂.1).card = k - 1 := by omega
      have hsub : t₁.1 ∩ t₂.1 = t₁.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [t₁.2, heq])
      have ht : t₁.1 = t₂.1 := Finset.eq_of_subset_of_card_le
        (fun x hx => (Finset.mem_inter.mp (hsub.symm ▸ hx)).2) (by rw [t₁.2, t₂.2])
      exact hne (Subtype.ext ht)
    omega
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_⟩
    have hk2 : 2 ≤ k := by
      by_contra hk1
      have h0 : k - 1 = 0 := by omega
      have hs : t₁.1 = ∅ := Finset.card_eq_zero.mp (by rw [t₁.2, h0])
      have ht : t₂.1 = ∅ := Finset.card_eq_zero.mp (by rw [t₂.2, h0])
      exact hne (Subtype.ext (hs.trans ht.symm))
    omega

lemma adj_embed0_embed1 {n k : ℕ} (hk : 1 ≤ k) (s : JV n k) (t : JV n (k - 1)) :
    (johnson (n + 1) k).Adj (embed0 s) (embed1 hk t) ↔ t.1 ⊆ s.1 := by
  have hne : embed0 s ≠ embed1 hk t := fun h =>
    last_notMem_embed0 s (h ▸ last_mem_embed1 hk t)
  change (embed0 s ≠ embed1 hk t ∧ ((embed0 s).1 ∩ (embed1 hk t).1).card = k - 1) ↔ t.1 ⊆ s.1
  rw [embed0_val, embed1_val]
  have hinter : s.1.map Fin.castSuccEmb ∩ insert (Fin.last n) (t.1.map Fin.castSuccEmb) =
      (s.1 ∩ t.1).map Fin.castSuccEmb := by
    have hnot : Fin.last n ∉ s.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    rw [Finset.inter_insert_of_notMem hnot, map_castSucc_inter]
  rw [hinter, Finset.card_map]
  constructor
  · rintro ⟨_, hc⟩
    have hsub : s.1 ∩ t.1 = t.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t.2, hc])
    intro x hx
    exact (Finset.mem_inter.mp (hsub.symm ▸ hx)).1
  · intro hsub
    refine ⟨hne, ?_⟩
    have : s.1 ∩ t.1 = t.1 := Finset.inter_eq_right.mpr hsub
    rw [this, t.2]

/-- Faults in the `0`-slice (not containing `Fin.last n`). -/
def sliceS0 {n k : ℕ} (S : Finset (JV (n + 1) k)) : Finset (JV n k) :=
  Finset.univ.filter fun s => embed0 s ∈ S

/-- Faults in the `1`-slice (containing `Fin.last n`). -/
def sliceS1 {n k : ℕ} (hk : 1 ≤ k) (S : Finset (JV (n + 1) k)) : Finset (JV n (k - 1)) :=
  Finset.univ.filter fun t => embed1 hk t ∈ S

lemma card_sliceS0_eq {n k : ℕ} (S : Finset (JV (n + 1) k)) :
    (sliceS0 S).card = (S.filter fun v => Fin.last n ∉ v.1).card := by
  rw [← Finset.card_map embed0]
  congr 1
  ext v
  simp only [Finset.mem_map, sliceS0, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hs, last_notMem_embed0 s⟩
  · rintro ⟨hvS, hvnot⟩
    obtain ⟨s, rfl⟩ := embed0_surj v hvnot
    exact ⟨s, hvS, rfl⟩

lemma card_sliceS1_eq {n k : ℕ} (hk : 1 ≤ k) (S : Finset (JV (n + 1) k)) :
    (sliceS1 hk S).card = (S.filter fun v => Fin.last n ∈ v.1).card := by
  rw [← Finset.card_map (embed1 hk)]
  congr 1
  ext v
  simp only [Finset.mem_map, sliceS1, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, last_mem_embed1 hk t⟩
  · rintro ⟨hvS, hvmem⟩
    obtain ⟨t, rfl⟩ := embed1_surj hk v hvmem
    exact ⟨t, hvS, rfl⟩

lemma card_sliceS0_add_card_sliceS1 {n k : ℕ} (hk : 1 ≤ k) (S : Finset (JV (n + 1) k)) :
    (sliceS0 S).card + (sliceS1 hk S).card = S.card := by
  rw [card_sliceS0_eq, card_sliceS1_eq, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := S) (p := fun v => Fin.last n ∈ v.1)

noncomputable def induceSlice0Iso {n k : ℕ} (S : Finset (JV (n + 1) k)) :
    (((johnson (n + 1) k).induce {v | v ∉ S}).induce {x | ¬ (Fin.last n ∈ x.1.1)}) ≃g
      ((johnson n k).induce {s | s ∉ sliceS0 S}) where
  toFun x :=
    ⟨(embed0_surj x.1.1 x.2).choose, by
      show (embed0_surj x.1.1 x.2).choose ∉ sliceS0 S
      simp only [sliceS0, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(embed0_surj x.1.1 x.2).choose_spec]
      exact x.1.2⟩
  invFun s :=
    ⟨⟨embed0 s.1, by
      intro h
      exact s.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩, last_notMem_embed0 s.1⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact (embed0_surj x.1.1 x.2).choose_spec
  right_inv s := by
    apply Subtype.ext
    exact embed0.injective (embed0_surj (embed0 s.1) (last_notMem_embed0 s.1)).choose_spec
  map_rel_iff' := by
    intro x y
    change (johnson n k).Adj (embed0_surj x.1.1 x.2).choose (embed0_surj y.1.1 y.2).choose ↔
      (johnson (n + 1) k).Adj x.1.1 y.1.1
    rw [← adj_embed0_iff, (embed0_surj x.1.1 x.2).choose_spec, (embed0_surj y.1.1 y.2).choose_spec]

noncomputable def induceSlice1Iso {n k : ℕ} (hk : 1 ≤ k) (S : Finset (JV (n + 1) k)) :
    (((johnson (n + 1) k).induce {v | v ∉ S}).induce {x | Fin.last n ∈ x.1.1}) ≃g
      ((johnson n (k - 1)).induce {t | t ∉ sliceS1 hk S}) where
  toFun x :=
    ⟨(embed1_surj hk x.1.1 x.2).choose, by
      show (embed1_surj hk x.1.1 x.2).choose ∉ sliceS1 hk S
      simp only [sliceS1, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(embed1_surj hk x.1.1 x.2).choose_spec]
      exact x.1.2⟩
  invFun t :=
    ⟨⟨embed1 hk t.1, by
      intro h
      exact t.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩, last_mem_embed1 hk t.1⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact (embed1_surj hk x.1.1 x.2).choose_spec
  right_inv t := by
    apply Subtype.ext
    exact (embed1 hk).injective (embed1_surj hk (embed1 hk t.1) (last_mem_embed1 hk t.1)).choose_spec
  map_rel_iff' := by
    intro x y
    change (johnson n (k - 1)).Adj (embed1_surj hk x.1.1 x.2).choose (embed1_surj hk y.1.1 y.2).choose ↔
      (johnson (n + 1) k).Adj x.1.1 y.1.1
    rw [← adj_embed1_iff hk, (embed1_surj hk x.1.1 x.2).choose_spec,
      (embed1_surj hk y.1.1 y.2).choose_spec]

end CoordDecomp
section Rank1And2

/-- Rank `k = 1`: `johnson n 1` is the complete graph `⊤`, so every induced subgraph is
Hamilton-connected. -/
lemma johnson_one_eq_top (n : ℕ) : johnson n 1 = ⊤ := by
  ext s t
  simp only [johnson, top_adj, ne_eq, Nat.sub_self, and_iff_left_iff_imp]
  intro hne
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxs, hxt⟩
  have hs : s.1 = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxs, fun y hy => by
    have hcard := s.2
    by_contra hyx
    have : 2 ≤ s.1.card := by
      have hsub : ({x, y} : Finset (Fin n)) ⊆ s.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hxs; exact hy
      calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hyx)).symm
        _ ≤ s.1.card := Finset.card_le_card hsub
    omega⟩
  have ht : t.1 = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxt, fun y hy => by
    have hcard := t.2
    by_contra hyx
    have : 2 ≤ t.1.card := by
      have hsub : ({x, y} : Finset (Fin n)) ⊆ t.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hxt; exact hy
      calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hyx)).symm
        _ ≤ t.1.card := Finset.card_le_card hsub
    omega⟩
  exact hne (Subtype.ext (hs.trans ht.symm))

lemma hamiltonConnected_k1 (n : ℕ) (S : Finset (JV n 1)) :
    HamiltonConnected ((johnson n 1).induce {v | v ∉ S}) := by
  have heq : (johnson n 1).induce {v | v ∉ S} = ⊤ := by
    ext x y
    simp [johnson_one_eq_top, Subtype.ext_iff]
  rw [heq]
  exact hamiltonConnected_top

/-- Helper: build a Hamiltonian list of a complete graph `C` with endpoints `u ≠ v` and
specified adjacent pair `(c₁, c₂)` (`c₁ ≠ c₂`, `c₁ ≠ v`, `c₂ ≠ u`, `¬(c₁ = u ∧ c₂ = v)`),
returning `(pre, suf)` with `pre ++ suf` covering `C` once, `pre.head = u`, `pre.getLast = c₁`,
`suf.head = c₂`, `suf.getLast = v`. -/
lemma clique_split_lists {C : Type*} [Fintype C] [DecidableEq C]
    {u v c₁ c₂ : C} (huv : u ≠ v) (hc12 : c₁ ≠ c₂) (hc1v : c₁ ≠ v) (hc2u : c₂ ≠ u)
    (hnotuv : ¬ (c₁ = u ∧ c₂ = v)) :
    ∃ pre suf : List C, ∃ hpre : pre ≠ [], ∃ hsuf : suf ≠ [],
      pre.head hpre = u ∧ pre.getLast hpre = c₁ ∧
      suf.head hsuf = c₂ ∧ suf.getLast hsuf = v ∧
      (pre ++ suf).Nodup ∧ (∀ x : C, x ∈ pre ++ suf) := by
  let S : Finset C := (((Finset.univ.erase u).erase v).erase c₁).erase c₂
  let R : List C := S.toList
  have hR_nodup : R.Nodup := Finset.nodup_toList S
  have huR : u ∉ R := by simp [R, S]
  have hvR : v ∉ R := by simp [R, S]
  have hc1R : c₁ ∉ R := by simp [R, S]
  have hc2R : c₂ ∉ R := by simp [R, S]
  have hmemR : ∀ x : C, x ≠ u → x ≠ v → x ≠ c₁ → x ≠ c₂ → x ∈ R := by
    intro x h1 h2 h3 h4; simp [R, S, h1, h2, h3, h4]
  by_cases h1u : c₁ = u
  · subst c₁
    have hc2v : c₂ ≠ v := fun h => hnotuv ⟨rfl, h⟩
    refine ⟨[u], c₂ :: (R ++ [v]), List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      rfl, rfl, rfl, by simp, ?_, ?_⟩
    · rw [List.singleton_append, List.nodup_cons, List.nodup_cons, List.nodup_append]
      refine ⟨?_, ?_, hR_nodup, List.nodup_singleton v, ?_⟩
      · simp [hc2u.symm, huR, huv]
      · simp [hc2R, hc2v]
      · intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb hab; exact hvR ha
    · intro x
      by_cases hx1 : x = u; · simp [hx1]
      by_cases hx2 : x = v; · simp [hx2]
      by_cases hx3 : x = c₂; · simp [hx3]
      simp [hmemR x hx1 hx2 hx1 hx3]
  · by_cases h2v : c₂ = v
    · subst c₂
      refine ⟨u :: (R ++ [c₁]), [v], List.cons_ne_nil _ _, List.cons_ne_nil _ _,
        rfl, by simp, rfl, rfl, ?_, ?_⟩
      · rw [List.cons_append, List.nodup_cons, List.nodup_append, List.nodup_append]
        refine ⟨?_, ⟨hR_nodup, List.nodup_singleton c₁, ?_⟩, List.nodup_singleton v, ?_⟩
        · simp [huR, huv, Ne.symm h1u]
        · intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb hab; exact hc1R ha
        · intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb hab
          rcases List.mem_append.mp ha with haR | ha1
          · exact hvR haR
          · rw [List.mem_singleton] at ha1; exact hc1v ha1.symm
      · intro x
        by_cases hx1 : x = u; · simp [hx1]
        by_cases hx2 : x = v; · simp [hx2]
        by_cases hx3 : x = c₁; · simp [hx3]
        simp [hmemR x hx1 hx2 hx3 hx2]
    · refine ⟨[u, c₁], c₂ :: (R ++ [v]), List.cons_ne_nil _ _, List.cons_ne_nil _ _,
        rfl, rfl, rfl, by simp, ?_, ?_⟩
      · rw [List.cons_append, List.singleton_append, List.nodup_cons, List.nodup_cons,
          List.nodup_cons, List.nodup_append]
        refine ⟨?_, ?_, ?_, hR_nodup, List.nodup_singleton v, ?_⟩
        · simp [Ne.symm h1u, Ne.symm hc2u, huR, huv]
        · simp [hc12, hc1R, hc1v]
        · simp [hc2R, h2v]
        · intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb hab; exact hvR ha
      · intro x
        by_cases hx1 : x = u; · simp [hx1]
        by_cases hx2 : x = v; · simp [hx2]
        by_cases hx3 : x = c₁; · simp [hx3]
        by_cases hx4 : x = c₂; · simp [hx4]
        simp [hmemR x hx1 hx2 hx3 hx4]

/-- Two-Triangle Splicing Theorem for `J(n + 1, 2) \ S` along coordinate `Fin.last n`:
if `V₀' = J(n, 2) \ S₀` is Hamilton-connected and contains two distinct healthy triangles
`t₁ ≠ t₂` whose endpoints are all healthy in `V₁'`, then `J(n + 1, 2) \ S` is Hamilton-connected. -/
lemma hamiltonConnected_k2_of_two_triangles {n : ℕ} (S : Finset (JV (n + 1) 2))
    (h0 : HamiltonConnected ((johnson n 2).induce {s | s ∉ sliceS0 S}))
    (t₁ t₂ : JV n 2) (htne : t₁ ≠ t₂) (ht1 : t₁ ∉ sliceS0 S) (ht2 : t₂ ∉ sliceS0 S)
    (hnb1 : ∀ a ∈ t₁.1, (⟨{a}, Finset.card_singleton a⟩ : JV n 1) ∉ sliceS1 (by omega : 1 ≤ 2) S)
    (hnb2 : ∀ a ∈ t₂.1, (⟨{a}, Finset.card_singleton a⟩ : JV n 1) ∉ sliceS1 (by omega : 1 ≤ 2) S) :
    HamiltonConnected ((johnson (n + 1) 2).induce {v | v ∉ S}) := by
  classical
  have hk1 : 1 ≤ 2 := by omega
  let G := (johnson (n + 1) 2).induce {v | v ∉ S}
  let P : {v : JV (n + 1) 2 // v ∉ S} → Prop := fun x => Fin.last n ∈ x.1.1
  have hP_hc : HamiltonConnected (G.induce {x | P x}) :=
    hamiltonConnected_of_iso (induceSlice1Iso hk1 S).symm (hamiltonConnected_k1 n (sliceS1 hk1 S))
  have hNP_hc : HamiltonConnected (G.induce {x | ¬ P x}) :=
    hamiltonConnected_of_iso (induceSlice0Iso S).symm h0
  let mk0 : ∀ s : JV n 2, s ∉ sliceS0 S → {v : JV (n + 1) 2 // v ∉ S} :=
    fun s hs => ⟨embed0 s, fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  let mk1 : ∀ a : Fin n, (⟨{a}, Finset.card_singleton a⟩ : JV n 1) ∉ sliceS1 hk1 S →
      {v : JV (n + 1) 2 // v ∉ S} :=
    fun a ha => ⟨embed1 hk1 ⟨{a}, Finset.card_singleton a⟩,
      fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  have hmk0_notP : ∀ s hs, ¬ P (mk0 s hs) := fun s _ => last_notMem_embed0 s
  have hmk1_P : ∀ a ha, P (mk1 a ha) := fun a _ => last_mem_embed1 hk1 _
  have hmk_adj : ∀ (s : JV n 2) (hs : s ∉ sliceS0 S) (a : Fin n) (ha) (has : a ∈ s.1),
      G.Adj (mk0 s hs) (mk1 a ha) := by
    intro s hs a ha has
    change (johnson (n + 1) 2).Adj (embed0 s) (embed1 hk1 ⟨{a}, Finset.card_singleton a⟩)
    rw [adj_embed0_embed1 hk1]
    exact Finset.singleton_subset_iff.mpr has
  have hpair_elems : ∀ t : JV n 2, ∃ a b : Fin n, a ≠ b ∧ t.1 = {a, b} :=
    fun t => Finset.card_eq_two.mp t.2
  obtain ⟨a₁, b₁, hab1, ht1_eq⟩ := hpair_elems t₁
  obtain ⟨a₂, b₂, hab2, ht2_eq⟩ := hpair_elems t₂
  have ha1_h := hnb1 a₁ (by rw [ht1_eq]; simp)
  have hb1_h := hnb1 b₁ (by rw [ht1_eq]; simp)
  have ha2_h := hnb2 a₂ (by rw [ht2_eq]; simp)
  have hb2_h := hnb2 b₂ (by rw [ht2_eq]; simp)
  have hmk1_inj : ∀ (a b : Fin n) ha hb, mk1 a ha = mk1 b hb → a = b := by
    intro a b ha hb h
    have := (embed1 hk1).injective (congrArg Subtype.val h)
    exact Finset.singleton_injective (congrArg Subtype.val this)
  have hcross : ∀ u v : {v : JV (n + 1) 2 // v ∉ S}, ¬ P u → P v →
      ∃ x y : {v : JV (n + 1) 2 // v ∉ S}, ¬ P x ∧ P y ∧ x ≠ u ∧ y ≠ v ∧ G.Adj x y := by
    intro u v _ _
    by_cases hu1 : mk0 t₁ ht1 = u
    · -- Use t₂ ≠ t₁
      have hne2 : mk0 t₂ ht2 ≠ u := fun h => htne (embed0.injective (congrArg Subtype.val (hu1.trans h.symm)))
      by_cases hv : mk1 a₂ ha2_h = v
      · have hnev : mk1 b₂ hb2_h ≠ v := fun h => hab2 (hmk1_inj _ _ _ _ (hv.trans h.symm))
        exact ⟨mk0 t₂ ht2, mk1 b₂ hb2_h, hmk0_notP _ _, hmk1_P _ _, hne2, hnev,
          hmk_adj _ _ _ _ (by rw [ht2_eq]; simp)⟩
      · exact ⟨mk0 t₂ ht2, mk1 a₂ ha2_h, hmk0_notP _ _, hmk1_P _ _, hne2, hv,
          hmk_adj _ _ _ _ (by rw [ht2_eq]; simp)⟩
    · by_cases hv : mk1 a₁ ha1_h = v
      · have hnev : mk1 b₁ hb1_h ≠ v := fun h => hab1 (hmk1_inj _ _ _ _ (hv.trans h.symm))
        exact ⟨mk0 t₁ ht1, mk1 b₁ hb1_h, hmk0_notP _ _, hmk1_P _ _, hu1, hnev,
          hmk_adj _ _ _ _ (by rw [ht1_eq]; simp)⟩
      · exact ⟨mk0 t₁ ht1, mk1 a₁ ha1_h, hmk0_notP _ _, hmk1_P _ _, hu1, hv,
          hmk_adj _ _ _ _ (by rw [ht1_eq]; simp)⟩
  intro u v huv
  by_cases hu : P u <;> by_cases hv : P v
  · -- Both u, v in V1 (the clique!): pick c₁, c₂ ∈ V1 and w₁ ≠ w₂ ∈ V0 from {t₁, t₂}
    let w₁ : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ P x} := ⟨mk0 t₁ ht1, hmk0_notP _ _⟩
    let w₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ P x} := ⟨mk0 t₂ ht2, hmk0_notP _ _⟩
    let x₁ : {x : {v : JV (n + 1) 2 // v ∉ S} // P x} := ⟨mk1 a₁ ha1_h, hmk1_P _ _⟩
    let y₁ : {x : {v : JV (n + 1) 2 // v ∉ S} // P x} := ⟨mk1 b₁ hb1_h, hmk1_P _ _⟩
    let x₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // P x} := ⟨mk1 a₂ ha2_h, hmk1_P _ _⟩
    let y₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // P x} := ⟨mk1 b₂ hb2_h, hmk1_P _ _⟩
    have hwne : w₁ ≠ w₂ := fun h => htne (embed0.injective (congrArg (fun z => z.1.1) h))
    have hxy1 : x₁ ≠ y₁ := fun h => hab1 (hmk1_inj _ _ _ _ (congrArg Subtype.val h))
    have hxy2 : x₂ ≠ y₂ := fun h => hab2 (hmk1_inj _ _ _ _ (congrArg Subtype.val h))
    have hpair_ne : ({x₁, y₁} : Finset _) ≠ {x₂, y₂} := by
      intro h
      have h1 : x₁ ∈ ({x₂, y₂} : Finset _) := h ▸ by simp
      have h2 : y₁ ∈ ({x₂, y₂} : Finset _) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hsub : t₁.1 = t₂.1 := by
        rw [ht1_eq, ht2_eq]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy1
        · rw [hmk1_inj _ _ _ _ (congrArg Subtype.val h1), hmk1_inj _ _ _ _ (congrArg Subtype.val h2)]
        · rw [hmk1_inj _ _ _ _ (congrArg Subtype.val h1), hmk1_inj _ _ _ _ (congrArg Subtype.val h2), Finset.pair_comm]
        · exact absurd (h1.trans h2.symm) hxy1
      exact htne (Subtype.ext hsub)
    let u' : {x : {v : JV (n + 1) 2 // v ∉ S} // P x} := ⟨u, hu⟩
    let v' : {x : {v : JV (n + 1) 2 // v ∉ S} // P x} := ⟨v, hv⟩
    have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    have hpick : ∃ (c₁ c₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // P x})
        (m₁ m₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ P x}),
        c₁ ≠ c₂ ∧ c₁ ≠ v' ∧ c₂ ≠ u' ∧ ¬ (c₁ = u' ∧ c₂ = v') ∧
        m₁ ≠ m₂ ∧ G.Adj c₁.1 m₁.1 ∧ G.Adj m₂.1 c₂.1 := by
      have hadj_A1 : ∀ c ∈ ({x₁, y₁} : Finset _), G.Adj c.1 w₁.1 := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact (hmk_adj _ _ _ _ (by rw [ht1_eq]; simp)).symm
        · exact (hmk_adj _ _ _ _ (by rw [ht1_eq]; simp)).symm
      have hadj_A2 : ∀ c ∈ ({x₂, y₂} : Finset _), G.Adj c.1 w₂.1 := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact (hmk_adj _ _ _ _ (by rw [ht2_eq]; simp)).symm
        · exact (hmk_adj _ _ _ _ (by rw [ht2_eq]; simp)).symm
      have hsolve : ∀ (A B : Finset {x : {v : JV (n + 1) 2 // v ∉ S} // P x})
          (mA mB : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ P x}),
          A.card = 2 → B.card = 2 → mA ≠ mB →
          (∀ c ∈ A, G.Adj c.1 mA.1) → (∀ c ∈ B, G.Adj c.1 mB.1) →
          (∃ z ∈ A, z ≠ u' ∧ z ≠ v') →
          ∃ (c₁ c₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // P x})
            (m₁ m₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ P x}),
            c₁ ≠ c₂ ∧ c₁ ≠ v' ∧ c₂ ≠ u' ∧ ¬ (c₁ = u' ∧ c₂ = v') ∧
            m₁ ≠ m₂ ∧ G.Adj c₁.1 m₁.1 ∧ G.Adj m₂.1 c₂.1 := by
        intro A B mA mB hAc hBc hmAB hA hB ⟨z, hzA, hzu, hzv⟩
        by_cases hB_zu : B = {z, u'}
        · -- Then u' ∈ B and z ∈ A, pick c₁ = u' (from B), c₂ = z (from A)!
          have huB : u' ∈ B := by rw [hB_zu]; simp
          exact ⟨u', z, mB, mA, hzu.symm, huv', hzu, fun h => hzv h.2,
            hmAB.symm, hB u' huB, (hA z hzA).symm⟩
        · -- Since B.card = 2 and B ≠ {z, u'}, B has an element c₂ ∉ {z, u'}!
          have hex : ∃ c₂ ∈ B, c₂ ≠ z ∧ c₂ ≠ u' := by
            by_contra hall
            push Not at hall
            have hsub : B ⊆ {z, u'} := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hwz : w = z; exact Or.inl hwz; exact Or.inr (hall w hw hwz)
            have hcard2 : ({z, u'} : Finset _).card = 2 := Finset.card_pair hzu
            exact hB_zu (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hBc]))
          obtain ⟨c₂, hc2B, hc2z, hc2u⟩ := hex
          exact ⟨z, c₂, mA, mB, hc2z.symm, hzv, hc2u, fun h => hzu h.1,
            hmAB, hA z hzA, (hB c₂ hc2B).symm⟩
      have hA1c : ({x₁, y₁} : Finset _).card = 2 := Finset.card_pair hxy1
      have hA2c : ({x₂, y₂} : Finset _).card = 2 := Finset.card_pair hxy2
      by_cases h1uv : ({x₁, y₁} : Finset _) = {u', v'}
      · have h2uv : ({x₂, y₂} : Finset _) ≠ {u', v'} := fun h => hpair_ne (h1uv.trans h.symm)
        have hex : ∃ z ∈ ({x₂, y₂} : Finset _), z ≠ u' ∧ z ≠ v' := by
          by_contra hall; push Not at hall
          have hsub : ({x₂, y₂} : Finset _) ⊆ {u', v'} := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hwu : w = u'; exact Or.inl hwu; exact Or.inr (hall w hw hwu)
          exact h2uv (Finset.eq_of_subset_of_card_le hsub (by rw [hA2c, Finset.card_pair huv']))
        exact hsolve {x₂, y₂} {x₁, y₁} w₂ w₁ hA2c hA1c hwne.symm hadj_A2 hadj_A1 hex
      · have hex : ∃ z ∈ ({x₁, y₁} : Finset _), z ≠ u' ∧ z ≠ v' := by
          by_contra hall; push Not at hall
          have hsub : ({x₁, y₁} : Finset _) ⊆ {u', v'} := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hwu : w = u'; exact Or.inl hwu; exact Or.inr (hall w hw hwu)
          exact h1uv (Finset.eq_of_subset_of_card_le hsub (by rw [hA1c, Finset.card_pair huv']))
        exact hsolve {x₁, y₁} {x₂, y₂} w₁ w₂ hA1c hA2c hwne hadj_A1 hadj_A2 hex
    obtain ⟨c₁, c₂, m₁, m₂, hc12, hc1v, hc2u, hnotuv, hmne, hadj1, hadj2⟩ := hpick
    obtain ⟨pre', suf', hpre'_ne, hsuf'_ne, hpre'_h, hpre'_l, hsuf'_h, hsuf'_l, hps_nd, hps_mem⟩ :=
      clique_split_lists huv' hc12 hc1v hc2u hnotuv
    obtain ⟨p0, hp0⟩ := hNP_hc m₁ m₂ hmne
    let pre := pre'.map Subtype.val
    let mid := p0.support.map Subtype.val
    let suf := suf'.map Subtype.val
    let L := pre ++ mid ++ suf
    have hpre_ne : pre ≠ [] := fun h => hpre'_ne (List.map_eq_nil_iff.mp h)
    have hmid_ne : mid ≠ [] := fun h => Walk.support_ne_nil p0 (List.map_eq_nil_iff.mp h)
    have hsuf_ne : suf ≠ [] := fun h => hsuf'_ne (List.map_eq_nil_iff.mp h)
    have hpm_ne : pre ++ mid ≠ [] := List.append_ne_nil_of_left_ne_nil hpre_ne _
    have hL_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hpm_ne _
    have hV1_adj : ∀ a b : {x : {v : JV (n + 1) 2 // v ∉ S} // P x}, a ≠ b → G.Adj a.1 b.1 := by
      intro a b hab
      have he := (induceSlice1Iso hk1 S).map_rel_iff (a := a) (b := b)
      apply he.mp
      have hne1 : ((induceSlice1Iso hk1 S) a).1 ≠ ((induceSlice1Iso hk1 S) b).1 :=
        fun h => hab ((induceSlice1Iso hk1 S).injective (Subtype.ext h))
      let xa : JV n 1 := ((induceSlice1Iso hk1 S) a).1
      let xb : JV n 1 := ((induceSlice1Iso hk1 S) b).1
      show (johnson n 1).Adj xa xb
      rw [johnson_one_eq_top]
      exact hne1
    have hc_pre : pre.IsChain G.Adj := by
      have hnd : pre'.Nodup := (List.nodup_append.mp hps_nd).1
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [pre, List.length_map] at hi
      simp only [pre, List.getElem_map]
      exact hV1_adj _ _ ((hnd.getElem_inj_iff (i := i) (j := i + 1) (hi := by omega) (hj := hi)).ne.mpr (by omega))
    have hc_suf : suf.IsChain G.Adj := by
      have hnd : suf'.Nodup := (List.nodup_append.mp hps_nd).2.1
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [suf, List.length_map] at hi
      simp only [suf, List.getElem_map]
      exact hV1_adj _ _ ((hnd.getElem_inj_iff (i := i) (j := i + 1) (hi := by omega) (hj := hi)).ne.mpr (by omega))
    have hc_mid : mid.IsChain G.Adj :=
      isChain_map Subtype.val (fun _ _ h => h) (walk_isChain_support p0)
    have hc_pm : (pre ++ mid).IsChain G.Adj :=
      isChain_append_of_adj hpre_ne hmid_ne hc_pre hc_mid (by
        simp only [pre, mid, List.getLast_map, List.head_map, hpre'_l]
        rw [show (p0.support.head (Walk.support_ne_nil p0)).1 = m₁.1 from congrArg Subtype.val (Walk.head_support p0)]
        exact hadj1)
    have hc_L : L.IsChain G.Adj :=
      isChain_append_of_adj hpm_ne hsuf_ne hc_pm hc_suf (by
        rw [List.getLast_append_of_ne_nil _ hmid_ne]
        simp only [mid, suf, List.getLast_map, List.head_map, hsuf'_h]
        rw [show (p0.support.getLast (Walk.support_ne_nil p0)).1 = m₂.1 from congrArg Subtype.val (Walk.getLast_support p0)]
        exact hadj2)
    have hhead : L.head hL_ne = u := by
      rw [List.head_append_of_ne_nil hpm_ne, List.head_append_of_ne_nil hpre_ne]
      simp only [pre, List.head_map, hpre'_h]; rfl
    have hlast : L.getLast hL_ne = v := by
      rw [List.getLast_append_of_ne_nil _ hsuf_ne]
      simp only [suf, List.getLast_map, hsuf'_l]; rfl
    have hps_nd' : (pre ++ suf).Nodup := by
      rw [show pre ++ suf = (pre' ++ suf').map Subtype.val from List.map_append.symm]
      exact hps_nd.map Subtype.val_injective
    have hmid_nd : mid.Nodup := (isHamiltonian_nodup hp0).map Subtype.val_injective
    have hdisj : ∀ a ∈ pre ++ suf, ∀ b ∈ mid, a ≠ b := by
      intro a ha b hb hab; subst hab
      rw [show pre ++ suf = (pre' ++ suf').map Subtype.val from List.map_append.symm] at ha
      rcases List.mem_map.mp ha with ⟨wa, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨wb, _, hwb⟩
      exact wb.2 (hwb ▸ wa.2)
    have hnodup : L.Nodup := by
      have h1 := List.nodup_append.mp hps_nd'
      rw [show L = (pre ++ mid) ++ suf from rfl, List.nodup_append, List.nodup_append]
      refine ⟨⟨h1.1, hmid_nd, fun a ha b hb => hdisj a (List.mem_append_left _ ha) b hb⟩, h1.2.1, ?_⟩
      intro a ha b hb
      rcases List.mem_append.mp ha with hap | ham
      · exact h1.2.2 a hap b hb
      · exact (hdisj b (List.mem_append_right _ hb) a ham).symm
    have hmem : ∀ z, z ∈ L := by
      intro z
      by_cases hz : P z
      · have hm : z ∈ pre ++ suf := by
          rw [show pre ++ suf = (pre' ++ suf').map Subtype.val from List.map_append.symm]
          exact List.mem_map.mpr ⟨⟨z, hz⟩, hps_mem ⟨z, hz⟩, rfl⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ h2
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨z, hz⟩, isHamiltonian_mem hp0 ⟨z, hz⟩, rfl⟩))
    exact exists_hamWalk_of_list L hL_ne hhead hlast hc_L hnodup hmem
  · -- u ∈ V1, v ∈ V0
    obtain ⟨p, hp⟩ := splice_cross_side P hP_hc hNP_hc hv hu (hcross v u hv hu)
    exact ⟨p.reverse, isHamiltonian_reverse hp⟩
  · -- u ∈ V0, v ∈ V1
    exact splice_cross_side P hP_hc hNP_hc hu hv (hcross u v hu hv)
  · -- Both u, v ∈ V0: use healthy triangle t₁ along ANY Hamiltonian path L of V0!
    have hP'_hc : HamiltonConnected (G.induce {x | ¬ ¬ P x}) := by
      refine hamiltonConnected_of_iso ?_ hP_hc
      exact { toFun := fun x => ⟨x.1, not_not.mpr x.2⟩
              invFun := fun x => ⟨x.1, not_not.mp x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
    refine splice_same_side (fun x => ¬ P x) hNP_hc hP'_hc hu hv huv ?_
    intro L hnd hmem hch hlen
    let w₁ : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ P x} := ⟨mk0 t₁ ht1, hmk0_notP _ _⟩
    obtain ⟨r, hr, hLr⟩ := List.mem_iff_getElem.mp (hmem w₁)
    have htri_pair : ∀ (z : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ P x}),
        G.Adj w₁.1 z.1 →
        ∃ y₁ y₂ : {x : {v : JV (n + 1) 2 // v ∉ S} // ¬ ¬ P x},
          y₁ ≠ y₂ ∧ G.Adj w₁.1 y₁.1 ∧ G.Adj y₂.1 z.1 := by
      intro z hadj
      obtain ⟨sz, hsz⟩ := embed0_surj z.1.1 z.2
      have hadj_n : (johnson n 2).Adj t₁ sz := by
        rw [← adj_embed0_iff, hsz]; exact hadj
      have hpos : 0 < (t₁.1 ∩ sz.1).card := by rw [hadj_n.2]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_inter.mp hc with ⟨hct1, hcsz⟩
      have hadj_z : ∀ hc_h, G.Adj (mk1 c hc_h) z.1 := by
        intro hc_h
        change (johnson (n + 1) 2).Adj (embed1 hk1 ⟨{c}, Finset.card_singleton c⟩) z.1.1
        rw [← hsz, SimpleGraph.adj_comm, adj_embed0_embed1 hk1]
        exact Finset.singleton_subset_iff.mpr hcsz
      rw [ht1_eq, Finset.mem_insert, Finset.mem_singleton] at hct1
      rcases hct1 with hca | hcb
      · refine ⟨⟨mk1 b₁ hb1_h, not_not.mpr (hmk1_P _ _)⟩, ⟨mk1 a₁ ha1_h, not_not.mpr (hmk1_P _ _)⟩,
          fun h => hab1 (hmk1_inj _ _ _ _ (congrArg Subtype.val h)).symm,
          hmk_adj _ _ _ _ (by rw [ht1_eq]; simp), hca ▸ hadj_z (hca.symm ▸ ha1_h)⟩
      · refine ⟨⟨mk1 a₁ ha1_h, not_not.mpr (hmk1_P _ _)⟩, ⟨mk1 b₁ hb1_h, not_not.mpr (hmk1_P _ _)⟩,
          fun h => hab1 (hmk1_inj _ _ _ _ (congrArg Subtype.val h)),
          hmk_adj _ _ _ _ (by rw [ht1_eq]; simp), hcb ▸ hadj_z (hcb.symm ▸ hb1_h)⟩
    by_cases hr1 : r + 1 < L.length
    · have hadj : G.Adj w₁.1 L[r + 1].1 := by
        rw [← hLr]; exact (List.isChain_iff_getElem.mp hch) r hr1
      obtain ⟨y₁, y₂, hne, ha1, ha2⟩ := htri_pair L[r + 1] hadj
      exact ⟨r, hr1, y₁, y₂, hne, hLr.symm ▸ ha1, ha2⟩
    · have hrpos : 0 < r := by omega
      have hrm1 : r - 1 + 1 < L.length := by omega
      have hadj : G.Adj w₁.1 L[r - 1].1 := by
        have hstep := (List.isChain_iff_getElem.mp hch) (r - 1) hrm1
        have hidx : r - 1 + 1 = r := by omega
        have hstep' : G.Adj L[r - 1].1 L[r].1 := by simpa [hidx] using hstep
        rw [← hLr]; exact hstep'.symm
      obtain ⟨y₁, y₂, hne, ha1, ha2⟩ := htri_pair L[r - 1] hadj
      refine ⟨r - 1, hrm1, y₂, y₁, hne.symm, ha2.symm, ?_⟩
      have hidx : r - 1 + 1 = r := by omega
      simpa [hidx, hLr] using ha1.symm

end Rank1And2
section Rank2Induction

/-- Build a permutation `σ : Equiv.Perm (Fin n)` from a function `f : Fin n → Fin n` that is
injective, taking its inverse so that `σ (f i) = i`. -/
noncomputable def invPermOfInj {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) :=
  (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).symm

lemma invPermOfInj_apply {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) (i : Fin n) :
    invPermOfInj f hf (f i) = i :=
  (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).symm_apply_apply i

/-- For `S : Finset (JV n 2)`, `faultAdj S a b` holds iff `{a, b}` is a fault in `S`. -/
def faultAdj {n : ℕ} (S : Finset (JV n 2)) (a b : Fin n) : Prop :=
  ∃ h : a ≠ b, (⟨{a, b}, Finset.card_pair h⟩ : JV n 2) ∈ S

lemma faultAdj_symm {n : ℕ} (S : Finset (JV n 2)) {a b : Fin n} (h : faultAdj S a b) :
    faultAdj S b a := by
  rcases h with ⟨hab, hmem⟩
  refine ⟨hab.symm, ?_⟩
  convert hmem using 1
  ext x; simp [or_comm]

lemma faultAdj_irrefl {n : ℕ} (S : Finset (JV n 2)) (a : Fin n) : ¬ faultAdj S a a :=
  fun ⟨h, _⟩ => h rfl

open Classical in
/-- Degree of coordinate `i` in the fault graph `S ⊆ JV n 2`. -/
noncomputable def fdeg {n : ℕ} (S : Finset (JV n 2)) (i : Fin n) : ℕ :=
  (S.filter fun v => i ∈ v.1).card

open Classical in
lemma fdeg_eq_card_nbrs {n : ℕ} (S : Finset (JV n 2)) (i : Fin n) :
    fdeg S i = (Finset.univ.filter fun j => faultAdj S i j).card := by
  unfold fdeg
  refine Finset.card_bij (fun v hv =>
    let hv' := Finset.mem_filter.mp hv
    (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv'.2, v.2])).choose) ?_ ?_ ?_
  · intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hspec := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv'.2, v.2])).choose_spec
    set j := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv'.2, v.2])).choose
    have hj_mem : j ∈ v.1.erase i := hspec ▸ Finset.mem_singleton_self j
    have hij : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
    have hveq : v.1 = {i, j} := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hv'.2]
      · have : x ∈ v.1 ↔ x ∈ v.1.erase i := by simp [hxi]
        rw [this, hspec]; simp [hxi]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, ?_⟩
    convert hv'.1 using 1
    exact Subtype.ext hveq.symm
  · intro v₁ hv₁ v₂ hv₂ heq
    have hv₁' := Finset.mem_filter.mp hv₁
    have hv₂' := Finset.mem_filter.mp hv₂
    have hs₁ := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv₁'.2, v₁.2])).choose_spec
    have hs₂ := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv₂'.2, v₂.2])).choose_spec
    apply Subtype.ext
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [hv₁'.2, hv₂'.2]
    · have h1 : x ∈ v₁.1 ↔ x ∈ v₁.1.erase i := by simp [hxi]
      have h2 : x ∈ v₂.1 ↔ x ∈ v₂.1.erase i := by simp [hxi]
      rw [h1, h2, hs₁, hs₂, heq]
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hij, hmem⟩
    refine ⟨⟨{i, j}, Finset.card_pair hij⟩, Finset.mem_filter.mpr ⟨hmem, by simp⟩, ?_⟩
    have hspec := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem (by simp : i ∈ ({i, j} : Finset (Fin n))), Finset.card_pair hij])).choose_spec
    have h1 : ({i, j} : Finset (Fin n)).erase i = {j} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxi, rfl | rfl⟩; exact absurd rfl hxi; rfl
      · rintro rfl; exact ⟨hij.symm, Or.inr rfl⟩
    exact Finset.singleton_injective (hspec.symm.trans h1)

open Classical in
lemma sum_fdeg_eq_two_mul {n : ℕ} (S : Finset (JV n 2)) :
    ∑ i : Fin n, fdeg S i = 2 * S.card := by
  simp only [fdeg, Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ v ∈ S, ∑ i : Fin n, (if i ∈ v.1 then (1 : ℕ) else 0) = 2 := by
    intro v _
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun i : Fin n => i ∈ v.1) = v.1 := by ext x; simp
    rw [this, v.2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- Double-counting upper bound on the sum of fault degrees over any subset `U ⊆ Fin n`. -/
lemma sum_fdeg_subset_eq {n : ℕ} (S : Finset (JV n 2)) (U : Finset (Fin n)) :
    ∑ i ∈ U, fdeg S i =
      2 * (S.filter fun v => v.1 ⊆ U).card +
      (S.filter fun v => (v.1 ∩ U).card = 1).card := by
  simp only [fdeg, Finset.card_filter]
  rw [Finset.sum_comm]
  have hpart : ∀ v ∈ S,
      (∑ i ∈ U, if i ∈ v.1 then (1 : ℕ) else 0) =
      2 * (if v.1 ⊆ U then 1 else 0) + (if (v.1 ∩ U).card = 1 then 1 else 0) := by
    intro v _
    have hsum : (∑ i ∈ U, if i ∈ v.1 then (1 : ℕ) else 0) = (v.1 ∩ U).card := by
      rw [← Finset.card_filter]
      congr 1; ext x; simp [and_comm]
    rw [hsum]
    have hle : (v.1 ∩ U).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans v.2.le
    have hiff : v.1 ⊆ U ↔ (v.1 ∩ U).card = 2 := by
      constructor
      · intro hsub; rw [Finset.inter_eq_left.mpr hsub, v.2]
      · intro hc
        have heq : v.1 ∩ U = v.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [v.2, hc])
        intro x hx; exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
    by_cases hsub : v.1 ⊆ U
    · have hc2 : (v.1 ∩ U).card = 2 := hiff.mp hsub
      simp [hsub, hc2]
    · have hne2 : (v.1 ∩ U).card ≠ 2 := fun hc2 => hsub (hiff.mpr hc2)
      simp only [hsub, ↓reduceIte]
      split_ifs <;> omega
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, ← Finset.mul_sum]

open Classical in
lemma card_edges_in_subset_le_choose {n : ℕ} (S : Finset (JV n 2)) (U : Finset (Fin n)) :
    (S.filter fun v => v.1 ⊆ U).card ≤ U.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 U]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro v hv
  exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩

open Classical in
/-- Non-neighbors of `i` in the fault graph `S`. -/
noncomputable def healthyNbrs {n : ℕ} (S : Finset (JV n 2)) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).filter fun j => ¬ faultAdj S i j

open Classical in
lemma card_healthyNbrs {n : ℕ} (S : Finset (JV n 2)) (i : Fin n) :
    (healthyNbrs S i).card = n - 1 - fdeg S i := by
  rw [fdeg_eq_card_nbrs]
  have h1 : (Finset.univ.filter fun j : Fin n => faultAdj S i j) =
      (Finset.univ.erase i).filter fun j => faultAdj S i j := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
    exact ⟨fun h => ⟨fun (hji : j = i) => faultAdj_irrefl S i (hji ▸ h), h⟩, fun h => h.2⟩
  rw [h1]
  have hadd := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.erase i) (p := fun j => faultAdj S i j)
  have her : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  unfold healthyNbrs
  omega

open Classical in
/-- Healthy triangles through `i`: pairs `{a, b} ⊆ healthyNbrs S i` not in `S`. -/
noncomputable def healthyTris {n : ℕ} (S : Finset (JV n 2)) (i : Fin n) : Finset (JV n 2) :=
  Finset.univ.filter fun t : JV n 2 => t.1 ⊆ healthyNbrs S i ∧ t ∉ S

open Classical in
lemma card_healthyTris_add_faults {n : ℕ} (S : Finset (JV n 2)) (i : Fin n) :
    (healthyTris S i).card + (S.filter fun v => v.1 ⊆ healthyNbrs S i).card =
      (healthyNbrs S i).card.choose 2 := by
  have htot : (Finset.univ.filter fun t : JV n 2 => t.1 ⊆ healthyNbrs S i).card =
      (healthyNbrs S i).card.choose 2 := by
    rw [← Finset.card_powersetCard 2 (healthyNbrs S i)]
    refine Finset.card_bij (fun t _ => t.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro t ht; exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp ht).2, t.2⟩
    · intro u hu
      rcases Finset.mem_powersetCard.mp hu with ⟨hsub, hcard⟩
      exact ⟨⟨u, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, rfl⟩
  rw [← htot]
  have hdisj : Disjoint (healthyTris S i) (S.filter fun v => v.1 ⊆ healthyNbrs S i) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact (Finset.mem_filter.mp ht1).2.2 (Finset.mem_filter.mp ht2).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext t
  simp only [Finset.mem_union, healthyTris, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

open Classical in
/-- Reducing `J(n + 1, 2) \ S` via a vertex `i` with `2 ≤ (healthyTris S i).card` by swapping
`i` to `Fin.last n` and applying `hamiltonConnected_k2_of_two_triangles`. -/
lemma hamiltonConnected_k2_of_vertex_two_tris {n : ℕ} (S : Finset (JV (n + 1) 2))
    (i : Fin (n + 1)) (htri : 2 ≤ (healthyTris S i).card)
    (hrec : ∀ S' : Finset (JV n 2), S'.card = S.card - fdeg S i →
      HamiltonConnected ((johnson n 2).induce {s | s ∉ S'})) :
    HamiltonConnected ((johnson (n + 1) 2).induce {v | v ∉ S}) := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  let S' : Finset (JV (n + 1) 2) := S.map (permJV σ).toEmbedding
  apply hamiltonConnected_of_perm σ S
  have hS'card : S'.card = S.card := Finset.card_map _
  have hfdeg_eq : (sliceS1 (by omega : 1 ≤ 2) S').card = fdeg S i := by
    rw [card_sliceS1_eq]
    unfold fdeg
    refine Finset.card_bij (fun v _ => (permJV σ).symm v) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS', hlast⟩
      rcases Finset.mem_map.mp hvS' with ⟨u, huS, rfl⟩
      have hu_eq : (permJV σ).symm ((permJV σ).toEmbedding u) = u := (permJV σ).symm_apply_apply u
      rw [hu_eq]
      refine Finset.mem_filter.mpr ⟨huS, ?_⟩
      rcases Finset.mem_map.mp hlast with ⟨x, hxu, hxσ⟩
      have hxi : x = i := σ.injective (by simpa [σ] using hxσ)
      exact hxi ▸ hxu
    · intro _ _ _ _ h; exact (permJV σ).symm.injective h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hiu⟩
      refine ⟨permJV σ u, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨u, huS, rfl⟩, ?_⟩,
        (permJV σ).symm_apply_apply u⟩
      exact Finset.mem_map.mpr ⟨i, hiu, by simp [σ]⟩
  have hS0card : (sliceS0 S').card = S.card - fdeg S i := by
    have hadd := card_sliceS0_add_card_sliceS1 (by omega : 1 ≤ 2) S'
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := Finset.one_lt_card.mp (by omega : 1 < (healthyTris S i).card)
  have hmap_tri : ∀ u ∈ healthyTris S i,
      ∃ t : JV n 2, embed0 t = permJV σ u ∧ t ∉ sliceS0 S' ∧
        ∀ a ∈ t.1, (⟨{a}, Finset.card_singleton a⟩ : JV n 1) ∉ sliceS1 (by omega : 1 ≤ 2) S' := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hsub, hunotS⟩
    have hnotlast : Fin.last n ∉ (permJV σ u).1 := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨x, hxu, hxσ⟩
      have hxi : x = i := σ.injective (by simpa [σ] using hxσ)
      have hxH := hsub (hxi ▸ hxu)
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hxH).1).1 rfl
    obtain ⟨t, ht_eq⟩ := embed0_surj (permJV σ u) hnotlast
    refine ⟨t, ht_eq, ?_, ?_⟩
    · intro htS0
      have hmem : permJV σ u ∈ S' := ht_eq ▸ (Finset.mem_filter.mp htS0).2
      rcases Finset.mem_map.mp hmem with ⟨w, hwS, hwu⟩
      exact hunotS ((permJV σ).injective hwu ▸ hwS)
    · intro a hat haS1
      have hmem : embed1 (by omega : 1 ≤ 2) ⟨{a}, Finset.card_singleton a⟩ ∈ S' :=
        (Finset.mem_filter.mp haS1).2
      rcases Finset.mem_map.mp hmem with ⟨w, hwS, hw_eq⟩
      have ha_in_u : σ.symm a.castSucc ∈ u.1 := by
        have h1 : a.castSucc ∈ (embed0 t).1 := Finset.mem_map.mpr ⟨a, hat, rfl⟩
        rw [ht_eq] at h1
        rcases Finset.mem_map.mp h1 with ⟨x, hxu, hxa⟩
        have : x = σ.symm a.castSucc := by rw [← hxa]; simp
        exact this ▸ hxu
      have haH := hsub ha_in_u
      have hne_i : i ≠ σ.symm a.castSucc := (Finset.mem_erase.mp (Finset.mem_filter.mp haH).1).1.symm
      have hnot_f : ¬ faultAdj S i (σ.symm a.castSucc) := (Finset.mem_filter.mp haH).2
      apply hnot_f
      refine ⟨hne_i, ?_⟩
      convert hwS using 1
      apply Subtype.ext
      have hw_map : w.1.map σ.toEmbedding = {Fin.last n, a.castSucc} := by
        have := congrArg Subtype.val hw_eq
        simpa [permJV, embed1_val] using this
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have hσx : σ x ∈ w.1.map σ.toEmbedding := by
          rw [hw_map]
          rcases hx with rfl | rfl
          · simp [σ]
          · simp
        rcases Finset.mem_map.mp hσx with ⟨y, hyw, hyx⟩
        exact σ.injective hyx ▸ hyw
      · intro hxw
        have hσx : σ x ∈ ({Fin.last n, a.castSucc} : Finset (Fin (n + 1))) :=
          hw_map ▸ Finset.mem_map.mpr ⟨x, hxw, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσx ⊢
        rcases hσx with h1 | h1
        · left; exact σ.injective (by simpa [σ] using h1)
        · right; rw [← h1]; simp
  obtain ⟨t₁, ht1_eq, ht1_n, ht1_nb⟩ := hmap_tri u₁ hu₁
  obtain ⟨t₂, ht2_eq, ht2_n, ht2_nb⟩ := hmap_tri u₂ hu₂
  have htne : t₁ ≠ t₂ := fun h =>
    hune ((permJV σ).injective (ht1_eq.symm.trans ((congrArg embed0 h).trans ht2_eq)))
  exact hamiltonConnected_k2_of_two_triangles S' (hrec (sliceS0 S') hS0card)
    t₁ t₂ htne ht1_n ht2_n ht1_nb ht2_nb

end Rank2Induction
section Rank2Complete

open Classical in
/-- Auxiliary: for any `i`, every `v ∈ healthyNbrs S i` has `fdeg S v ≥ (healthyNbrs S i).card - 1 - (healthyTris S i).card`. -/
lemma fdeg_ge_in_healthyNbrs {n : ℕ} (S : Finset (JV n 2)) (i v : Fin n)
    (hv : v ∈ healthyNbrs S i) :
    (healthyNbrs S i).card - 1 - (healthyTris S i).card ≤ fdeg S v := by
  rw [fdeg_eq_card_nbrs]
  let B := healthyNbrs S i
  let B_er := B.erase v
  let B_non := B_er.filter fun w => ¬ faultAdj S v w
  let B_adj := B_er.filter fun w => faultAdj S v w
  have hadd : B_adj.card + B_non.card = B_er.card :=
    Finset.card_filter_add_card_filter_not (s := B_er) (p := fun w => faultAdj S v w)
  have hBer_card : B_er.card = B.card - 1 := Finset.card_erase_of_mem hv
  have hadj_le : B_adj.card ≤ (Finset.univ.filter fun w => faultAdj S v w).card :=
    Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
  have hnon_le : B_non.card ≤ (healthyTris S i).card := by
    refine Finset.card_le_card_of_injOn
      (fun w => if h : v ≠ w then (⟨{v, w}, Finset.card_pair h⟩ : JV n 2) else ⟨{v, i}, Finset.card_pair (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1⟩)
      ?_ ?_
    · intro w hw
      rw [Finset.mem_coe] at hw ⊢
      have hwer := (Finset.mem_filter.mp hw).1
      have hwne : v ≠ w := (Finset.mem_erase.mp hwer).1.symm
      have hwB : w ∈ B := (Finset.mem_erase.mp hwer).2
      have hnotf : ¬ faultAdj S v w := (Finset.mem_filter.mp hw).2
      dsimp only
      rw [dif_pos hwne]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun hmem => hnotf ⟨hwne, hmem⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hv; exact hwB
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe] at hw₁ hw₂
      have hne1 : v ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₁).1).1.symm
      have hne2 : v ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₂).1).1.symm
      dsimp only at heq
      rw [dif_pos hne1, dif_pos hne2] at heq
      have hs : ({v, w₁} : Finset (Fin n)) = {v, w₂} := congrArg Subtype.val heq
      have hm : w₁ ∈ ({v, w₂} : Finset (Fin n)) := hs ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hne1.symm
  change B.card - 1 - (healthyTris S i).card ≤ (Finset.univ.filter fun w => faultAdj S v w).card
  omega

open Classical in
/-- Auxiliary: `2 * |S| ≤ m * (m - 1) + 2 * (n - m) * (req - 1)` and related bounds for
`M = {v | req ≤ fdeg S v}` when every `v ∉ M` has `fdeg S v ≤ req - 1`. -/
lemma degree_sum_bounds_M {n : ℕ} (S : Finset (JV n 2)) (req : ℕ) :
    let M := Finset.univ.filter fun v : Fin n => req ≤ fdeg S v
    let m := M.card
    (∑ v ∈ M, fdeg S v ≤ 2 * S.card) ∧
    (∑ v ∈ M, fdeg S v ≤ m * (m - 1) + (n - m) * (req - 1)) ∧
    (2 * (∑ v ∈ M, fdeg S v) ≤ m * (m - 1) + 2 * S.card) ∧
    (2 * S.card ≤ m * (m - 1) + 2 * (n - m) * (req - 1)) := by
  intro M m
  let L := Finset.univ.filter fun v : Fin n => ¬ (req ≤ fdeg S v)
  have hML : M.card + L.card = n := by
    simpa [M, L, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun v => req ≤ fdeg S v)
  have hL_card : L.card = n - m := by omega
  have hsum_all : ∑ v ∈ M, fdeg S v + ∑ v ∈ L, fdeg S v = 2 * S.card := by
    have hdisj : Disjoint M L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : M ∪ L = Finset.univ := by
      ext x; simp only [Finset.mem_union, M, L, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    rw [← Finset.sum_union hdisj, hunion, sum_fdeg_eq_two_mul]
  have hsum_L : ∑ v ∈ L, fdeg S v ≤ (n - m) * (req - 1) := by
    calc ∑ v ∈ L, fdeg S v ≤ ∑ _v ∈ L, (req - 1) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlt : fdeg S v < req := Nat.lt_of_not_ge (Finset.mem_filter.mp hv).2
          omega
      _ = L.card * (req - 1) := by simp
      _ = (n - m) * (req - 1) := by rw [hL_card]
  set eM := (S.filter fun v => v.1 ⊆ M).card
  set eML := (S.filter fun v => (v.1 ∩ M).card = 1).card
  have hsum_M_eq : ∑ v ∈ M, fdeg S v = 2 * eM + eML := sum_fdeg_subset_eq S M
  have heM_le : 2 * eM ≤ m * (m - 1) := by
    have h1 : eM ≤ m.choose 2 := card_edges_in_subset_le_choose S M
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    omega
  have heML_le_L : eML ≤ ∑ v ∈ L, fdeg S v := by
    have hsum_L_eq := sum_fdeg_subset_eq S L
    have heML_eq : (S.filter fun v => (v.1 ∩ M).card = 1) = (S.filter fun v => (v.1 ∩ L).card = 1) := by
      ext v
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hpart : (v.1 ∩ M).card + (v.1 ∩ L).card = v.1.card := by
        have hdisj : Disjoint (v.1 ∩ M) (v.1 ∩ L) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have hunion : (v.1 ∩ M) ∪ (v.1 ∩ L) = v.1 := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, M, L, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [v.2] at hpart
      omega
    rw [← heML_eq] at hsum_L_eq
    change ∑ v ∈ L, fdeg S v = 2 * (S.filter fun v => v.1 ⊆ L).card + eML at hsum_L_eq
    omega
  have heM_ML_le_S : eM + eML ≤ S.card := by
    have hdisj : Disjoint (S.filter fun v => v.1 ⊆ M) (S.filter fun v => (v.1 ∩ M).card = 1) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hsub : v.1 ⊆ M := (Finset.mem_filter.mp h1).2
      have hc1 : (v.1 ∩ M).card = 1 := (Finset.mem_filter.mp h2).2
      rw [Finset.inter_eq_left.mpr hsub, v.2] at hc1
      omega
    have hu : (S.filter fun v => v.1 ⊆ M).card + (S.filter fun v => (v.1 ∩ M).card = 1).card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    exact hu
  have h2mul : 2 * (n - m) * (req - 1) = 2 * ((n - m) * (req - 1)) := by ring
  refine ⟨by omega, by omega, by omega, by rw [h2mul]; omega⟩

open Classical in
set_option maxHeartbeats 800000 in
/-- For every `n ≥ 7` and fault set `S ⊆ JV n 2` with `S.card ≤ 2 * n - 7`, there exists a
coordinate `i : Fin n` with `S.card - fdeg S i ≤ 2 * n - 9` and `2 ≤ (healthyTris S i).card`. -/
lemma exists_two_tris_ge_seven {n : ℕ} (hn : 7 ≤ n) (S : Finset (JV n 2))
    (hS : S.card ≤ 2 * n - 7) :
    ∃ i : Fin n, S.card - fdeg S i ≤ 2 * n - 9 ∧ 2 ≤ (healthyTris S i).card := by
  by_contra hnone
  push Not at hnone
  set req := S.card - (2 * n - 9)
  have hreq_le : req ≤ 2 := by omega
  have hbad_all : ∀ i : Fin n, req ≤ fdeg S i → (healthyTris S i).card ≤ 1 := by
    intro i hi
    have h1 := hnone i (by omega)
    omega
  set M := Finset.univ.filter fun v : Fin n => req ≤ fdeg S v
  set m := M.card
  rcases degree_sum_bounds_M S req with ⟨hbd1, hbd2, hbd3, hbd4⟩
  change ∑ v ∈ M, fdeg S v ≤ 2 * S.card at hbd1
  change ∑ v ∈ M, fdeg S v ≤ m * (m - 1) + (n - m) * (req - 1) at hbd2
  change 2 * (∑ v ∈ M, fdeg S v) ≤ m * (m - 1) + 2 * S.card at hbd3
  change 2 * S.card ≤ m * (m - 1) + 2 * (n - m) * (req - 1) at hbd4
  have hM_ne : M.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rcases (show req = 0 ∨ req = 1 ∨ req = 2 by omega) with hr | hr | hr
    · have hMu : M = Finset.univ := by ext v; simp [M, hr]
      have hun : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      rw [← hMu, hne] at hun
      exact Finset.not_nonempty_empty hun
    · have hsum0 : 2 * S.card = 0 := by
        rw [← sum_fdeg_eq_two_mul]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hv : v ∉ M := by rw [hne]; simp
        have : ¬ (1 ≤ fdeg S v) := fun h1 => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        omega
      omega
    · have hsum_le : 2 * S.card ≤ n := by
        rw [← sum_fdeg_eq_two_mul]
        calc ∑ v : Fin n, fdeg S v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => by
              have hv : v ∉ M := by rw [hne]; simp
              have : ¬ (2 ≤ fdeg S v) := fun h2 => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              omega
          _ = n := by simp
      omega
  obtain ⟨i, hiM, hi_min⟩ := M.exists_min_image (fdeg S) hM_ne
  set d := fdeg S i
  have hd_ge : req ≤ d := (Finset.mem_filter.mp hiM).2
  have hd_le_S : d ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  set B := healthyNbrs S i
  set b := B.card
  have hbd : b = n - 1 - d := card_healthyNbrs S i
  have hd_le_n1 : d ≤ n - 1 := by
    rw [show d = fdeg S i from rfl, fdeg_eq_card_nbrs]
    have hsub : (Finset.univ.filter fun j : Fin n => faultAdj S i j) ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun hji => faultAdj_irrefl S i (hji ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ _⟩
    calc (Finset.univ.filter fun j : Fin n => faultAdj S i j).card
        ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have htri_i : (healthyTris S i).card ≤ 1 := hbad_all i hd_ge
  have heB_le : (S.filter fun v => v.1 ⊆ B).card ≤ S.card - d := by
    have hsub : (S.filter fun v => v.1 ⊆ B) ⊆ (S.filter fun v => i ∉ v.1) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
      refine Finset.mem_filter.mpr ⟨hvS, fun hi_v => ?_⟩
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hvB hi_v)).1).1 rfl
    have hcompl := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : JV n 2 => i ∈ v.1)
    have hle := Finset.card_le_card hsub
    have hd_def : (S.filter fun v => i ∈ v.1).card = d := rfl
    omega
  have hb_quad : b * (b - 1) ≤ 2 * (S.card - d + 1) := by
    have h1 : (healthyTris S i).card + (S.filter fun v => v.1 ⊆ B).card = b.choose 2 :=
      card_healthyTris_add_faults S i
    have h2 : 2 * b.choose 2 = b * (b - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd
    omega
  have hmd_le_sum : m * d ≤ ∑ v ∈ M, fdeg S v := by
    calc m * d = ∑ _v ∈ M, d := by simp [m]
      _ ≤ ∑ v ∈ M, fdeg S v := Finset.sum_le_sum fun v hv => hi_min v hv
  have hmd_2S : m * d ≤ 2 * S.card := hmd_le_sum.trans hbd1
  have hmd_M1 : m * d ≤ m * (m - 1) + (n - m) * (req - 1) := hmd_le_sum.trans hbd2
  have hmd_M2 : 2 * (m * d) ≤ m * (m - 1) + 2 * S.card := by omega
  have h2S_M : 2 * S.card ≤ m * (m - 1) + 2 * (n - m) * (req - 1) := hbd4
  have hb4_props : 4 ≤ b → b + 1 ≤ m ∧ (b + 2) * d ≤ 2 * S.card ∧
      ∑ v ∈ B, fdeg S v ≤ 2 * (S.card - d) := by
    intro hb4
    have hBM : B ⊆ M := by
      intro v hv
      have hfv : b - 1 - (healthyTris S i).card ≤ fdeg S v := fdeg_ge_in_healthyNbrs S i v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hi_notB : i ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hm_ge : b + 1 ≤ m := by
      have hsub : insert i B ⊆ M := Finset.insert_subset_iff.mpr ⟨hiM, hBM⟩
      calc b + 1 = (insert i B).card := (Finset.card_insert_of_notMem hi_notB).symm
        _ ≤ m := Finset.card_le_card hsub
    have hsumB_le : ∑ v ∈ B, fdeg S v ≤ 2 * (S.card - d) := by
      have hsum_eq := sum_fdeg_subset_eq S B
      have hdisj : Disjoint (S.filter fun v => v.1 ⊆ B) (S.filter fun v => (v.1 ∩ B).card = 1) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have hsub : v.1 ⊆ B := (Finset.mem_filter.mp h1).2
        have hc1 : (v.1 ∩ B).card = 1 := (Finset.mem_filter.mp h2).2
        rw [Finset.inter_eq_left.mpr hsub, v.2] at hc1; omega
      have hunion_sub : (S.filter fun v => v.1 ⊆ B) ∪ (S.filter fun v => (v.1 ∩ B).card = 1) ⊆
          S.filter fun v => i ∉ v.1 := by
        intro v hv
        have hvS : v ∈ S := by
          rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1
        refine Finset.mem_filter.mpr ⟨hvS, fun hiv => ?_⟩
        have hvB_empty : v.1 ∩ B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxv, hxB⟩
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1
          have hnotf : ¬ faultAdj S i x := (Finset.mem_filter.mp hxB).2
          apply hnotf
          refine ⟨hxi.symm, ?_⟩
          have hveq : v.1 = {i, x} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by rw [v.2, Finset.card_pair hxi.symm])).symm
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl; exact hiv; exact hxv
          have hv_sub : (⟨{i, x}, Finset.card_pair hxi.symm⟩ : JV n 2) = v := Subtype.ext hveq.symm
          exact hv_sub ▸ hvS
        rcases Finset.mem_union.mp hv with h1 | h2
        · have hsub : v.1 ⊆ B := (Finset.mem_filter.mp h1).2
          have := Finset.inter_eq_left.mpr hsub
          rw [hvB_empty] at this
          have := congrArg Finset.card this
          rw [Finset.card_empty, v.2] at this; omega
        · have hc1 : (v.1 ∩ B).card = 1 := (Finset.mem_filter.mp h2).2
          rw [hvB_empty, Finset.card_empty] at hc1; omega
      have hcard_le := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hunion_sub)
      have hcompl := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : JV n 2 => i ∈ v.1)
      have : (S.filter fun v => i ∈ v.1).card = d := rfl
      omega
    have hbd_le : b * d ≤ ∑ v ∈ B, fdeg S v := by
      calc b * d = ∑ _v ∈ B, d := by simp [b]
        _ ≤ ∑ v ∈ B, fdeg S v := Finset.sum_le_sum fun v hv => hi_min v (hBM hv)
    have hbd2 : (b + 2) * d ≤ 2 * S.card := by
      have hring : (b + 2) * d = b * d + 2 * d := by ring
      omega
    exact ⟨hm_ge, hbd2, hsumB_le⟩
  by_cases hreq0 : req = 0
  · have hm_n : m = n := by
      have : M = Finset.univ := by ext v; simp [M, hreq0]
      simp [m, this]
    rw [hm_n] at hmd_2S
    have hS_le : S.card ≤ 2 * n - 9 := by omega
    have hd_le3 : d ≤ 3 := by
      by_contra h4
      have : 4 * n ≤ n * d := by nlinarith
      omega
    rcases (show n = 7 ∨ n = 8 ∨ n = 9 ∨ 10 ≤ n by omega) with rfl | rfl | rfl | hn10
    · have hd1 : d ≤ 1 := by
        by_contra h
        have : 2 * 7 ≤ 7 * d := by nlinarith only [h]
        omega
      rcases (show d = 0 ∨ d = 1 by omega) with hd | hd
      · have : b = 6 := by omega
        rw [this] at hb_quad; omega
      · have : b = 5 := by omega
        rw [this] at hb_quad; omega
    · have hd1 : d ≤ 1 := by
        by_contra h
        have : 2 * 8 ≤ 8 * d := by nlinarith only [h]
        omega
      rcases (show d = 0 ∨ d = 1 by omega) with hd | hd
      · have : b = 7 := by omega
        rw [this] at hb_quad; omega
      · have : b = 6 := by omega
        rw [this] at hb_quad; omega
    · have hd2 : d ≤ 2 := by
        by_contra h
        have : 3 * 9 ≤ 9 * d := by nlinarith only [h]
        omega
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with hd | hd | hd
      · have : b = 8 := by omega
        rw [this] at hb_quad; omega
      · have : b = 7 := by omega
        rw [this] at hb_quad; omega
      · have : b = 6 := by omega
        rw [this] at hb_quad; omega
    · have hbz : (n : ℤ) - 4 ≤ b := by omega
      have hq : (b : ℤ) * ((b : ℤ) - 1) ≤ 4 * (n : ℤ) - 16 := by
        have h1 : b * (b - 1) ≤ 4 * n - 16 := by omega
        have hb1 : 1 ≤ b := by omega
        zify [hb1] at h1
        omega
      have hn10z : (10 : ℤ) ≤ n := by omega
      nlinarith only [hbz, hq, hn10z]
  · have hreq_pos : 1 ≤ req := by omega
    by_cases hn9 : 9 ≤ n
    · by_cases hb4 : 4 ≤ b
      · obtain ⟨_, hbd2, _⟩ := hb4_props hb4
        have hbz : (b : ℤ) + d = n - 1 := by omega
        have hSz : (S.card : ℤ) ≤ 2 * n - 7 := by omega
        have hbd2z : ((b : ℤ) + 2) * (d : ℤ) ≤ 2 * (S.card : ℤ) := by exact_mod_cast hbd2
        have hqz : (b : ℤ) * ((b : ℤ) - 1) ≤ 2 * ((S.card : ℤ) - d + 1) := by
          have hb1 : 1 ≤ b := by omega
          zify [hb1, hd_le_S] at hb_quad
          exact hb_quad
        have hn9z : (9 : ℤ) ≤ n := by omega
        rcases (show b = 4 ∨ b = 5 ∨ 6 ≤ b by omega) with hb | hb | hb6
        · have hb4z : (b : ℤ) = 4 := by omega
          nlinarith only [hbz, hSz, hbd2z, hqz, hn9z, hb4z]
        · have hb5z : (b : ℤ) = 5 := by omega
          nlinarith only [hbz, hSz, hbd2z, hqz, hn9z, hb5z]
        · have hb6z : (6 : ℤ) ≤ b := by omega
          have h5 : ((b : ℤ) - 2) * (2 * (n : ℤ)) ≤ 2 * ((b : ℤ) ^ 2 + 3 * b - 12) := by
            nlinarith only [hbz, hSz, hbd2z]
          have h6 : ((b : ℤ) - 2) * ((b : ℤ) ^ 2 - 3 * b + 10) ≤ 2 * ((b : ℤ) ^ 2 + 3 * b - 12) := by
            nlinarith only [hbz, hSz, hqz, hb6z, h5]
          have h7 : (b : ℤ) ^ 3 - 7 * (b : ℤ) ^ 2 + 10 * b + 4 ≤ 0 := by linarith only [h6]
          have h8 : 0 < (b : ℤ) ^ 3 - 7 * (b : ℤ) ^ 2 + 10 * b + 4 := by
            by_cases hb6eq : (b : ℤ) = 6
            · rw [hb6eq]; norm_num
            · have hb7 : (7 : ℤ) ≤ b := by omega
              nlinarith only [hb7]
          linarith only [h7, h8]
      · -- b ≤ 3 => d ≥ n - 4 => m ≤ 4 => contradiction with 2*S.card and m*d bounds!
        have hb3 : b ≤ 3 := by omega
        have hd_ge_n4 : n - 4 ≤ d := by omega
        have hm4 : m ≤ 4 := by
          by_contra hm5
          have h5d : 5 * (n - 4) ≤ m * d := by
            calc 5 * (n - 4) ≤ m * (n - 4) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ m * d := Nat.mul_le_mul_left _ hd_ge_n4
          omega
        rcases (show req = 1 ∨ req = 2 by omega) with hreq | hreq <;>
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with hm | hm | hm | hm | hm
        · rw [hm, hreq] at h2S_M; omega
        · rw [hm, hreq] at h2S_M; omega
        · rw [hm, hreq] at h2S_M; omega
        · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
        · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
        · rw [hm, hreq] at h2S_M; omega
        · rw [hm, hreq] at h2S_M; omega
        · rw [hm, hreq] at h2S_M; omega
        · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
        · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
    · by_cases hn8 : n = 8
      · subst hn8
        by_cases hb4 : 4 ≤ b
        · obtain ⟨hm_ge, hbd2, hsumB_le⟩ := hb4_props hb4
          have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
          have hd3 : d = 3 := by
            rcases hd_cases with hd | hd | hd
            · have hb6 : b = 6 := by omega
              rw [hb6] at hb_quad; omega
            · have hb5 : b = 5 := by omega
              rw [hb5] at hb_quad; omega
            · exact hd
          have hb4eq : b = 4 := by omega
          have hS9 : S.card = 9 := by
            rw [hb4eq, hd3] at hbd2; omega
          have hBM : B ⊆ M := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : b - 1 - (healthyTris S i).card ≤ fdeg S v := fdeg_ge_in_healthyNbrs S i v hv; omega⟩
          have hsumB_ge : 12 ≤ ∑ v ∈ B, fdeg S v := by
            calc 12 = b * d := by rw [hb4eq, hd3]
              _ = ∑ _v ∈ B, d := by simp [b]
              _ ≤ ∑ v ∈ B, fdeg S v := Finset.sum_le_sum fun v hv => hi_min v (hBM hv)
          have hsumB_eq12 : ∑ v ∈ B, fdeg S v = 12 := by omega
          have hBc4 : B.card = 4 := hb4eq
          have hfv3 : ∀ v ∈ B, fdeg S v = 3 := by
            intro v hv
            have hge := hi_min v (hBM hv)
            by_contra hne
            have hgt : 4 ≤ fdeg S v := by omega
            have hsum_er : 9 ≤ ∑ w ∈ B.erase v, fdeg S w := by
              calc 9 = (B.erase v).card * 3 := by rw [Finset.card_erase_of_mem hv, hBc4]
                _ = ∑ _w ∈ B.erase v, 3 := by simp
                _ ≤ ∑ w ∈ B.erase v, fdeg S w := Finset.sum_le_sum fun w hw => by
                    have := hi_min w (hBM (Finset.mem_of_mem_erase hw)); omega
            have htot := Finset.add_sum_erase B (fdeg S) hv
            omega
          have hsumB_decomp := sum_fdeg_subset_eq S B
          have heB_le6 : (S.filter fun v => v.1 ⊆ B).card ≤ 6 := by
            have := card_edges_in_subset_le_choose S B; rw [hBc4] at this; exact this
          have heB_eq6 : (S.filter fun v => v.1 ⊆ B).card = 6 := by
            have : (S.filter fun v => v.1 ⊆ B).card + (S.filter fun v => (v.1 ∩ B).card = 1).card ≤ 6 := by
              have hdisj : Disjoint (S.filter fun v => v.1 ⊆ B) (S.filter fun v => (v.1 ∩ B).card = 1) := by
                rw [Finset.disjoint_left]; intro v h1 h2
                have h2' := (Finset.mem_filter.mp h2).2
                rw [Finset.inter_eq_left.mpr (Finset.mem_filter.mp h1).2, v.2] at h2'; omega
              have hsub : (S.filter fun v => v.1 ⊆ B) ∪ (S.filter fun v => (v.1 ∩ B).card = 1) ⊆
                  S.filter fun v => i ∉ v.1 := by
                intro v hv
                have hvS : v ∈ S := by rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1
                refine Finset.mem_filter.mpr ⟨hvS, fun hiv => ?_⟩
                have hvB_empty : v.1 ∩ B = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
                  rcases Finset.mem_inter.mp hx with ⟨hxv, hxB⟩
                  have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1
                  apply (Finset.mem_filter.mp hxB).2; refine ⟨hxi.symm, ?_⟩
                  have hveq : v.1 = {i, x} := (Finset.eq_of_subset_of_card_le (by
                    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl; exact hiv; exact hxv) (by rw [v.2, Finset.card_pair hxi.symm])).symm
                  have hv_sub : (⟨{i, x}, Finset.card_pair hxi.symm⟩ : JV 8 2) = v := Subtype.ext hveq.symm
                  exact hv_sub ▸ hvS
                rcases Finset.mem_union.mp hv with h1 | h2
                · have := Finset.inter_eq_left.mpr (Finset.mem_filter.mp h1).2
                  rw [hvB_empty] at this; have := congrArg Finset.card this
                  rw [Finset.card_empty, v.2] at this; omega
                · have := (Finset.mem_filter.mp h2).2; rw [hvB_empty, Finset.card_empty] at this; omega
              have hc1 := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
              have hcompl := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : JV 8 2 => i ∈ v.1)
              have : (S.filter fun v => i ∈ v.1).card = 3 := hd3
              omega
            omega
          obtain ⟨j, hjB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          have hj_deg : fdeg S j = 3 := hfv3 j hjB
          have hj_tri := hbad_all j (by omega)
          have hj_card := card_healthyNbrs S j
          have hj_add := card_healthyTris_add_faults S j
          have heBj_le : (S.filter fun v => v.1 ⊆ healthyNbrs S j).card ≤ 3 := by
            have hdisj : Disjoint (S.filter fun v => v.1 ⊆ healthyNbrs S j) (S.filter fun v => v.1 ⊆ B) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              have hv_sub_Bj : v.1 ⊆ healthyNbrs S j := (Finset.mem_filter.mp hv1).2
              have hv_sub_B : v.1 ⊆ B := (Finset.mem_filter.mp hv2).2
              have hB_complete : ∀ w ∈ B, w ≠ j → faultAdj S j w := by
                intro w hwB hwj
                by_contra hnotf
                have htri_mem : (⟨{j, w}, Finset.card_pair hwj.symm⟩ : JV 8 2) ∈ healthyTris S i := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun hm => hnotf ⟨hwj.symm, hm⟩⟩
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl; exact hjB; exact hwB
                have hpos : 0 < (healthyTris S i).card := Finset.card_pos.mpr ⟨_, htri_mem⟩
                have hadd := card_healthyTris_add_faults S i
                rw [show (healthyNbrs S i).card = 4 from hb4eq] at hadd
                have : (4 : ℕ).choose 2 = 6 := rfl
                rw [this] at hadd
                change (healthyTris S i).card + (S.filter fun v => v.1 ⊆ B).card = 6 at hadd
                omega
              obtain ⟨x, hxv⟩ := Finset.card_pos.mp (by rw [v.2]; omega : 0 < v.1.card)
              have hxBj := hv_sub_Bj hxv
              have hxB := hv_sub_B hxv
              have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hxBj).1).1
              exact (Finset.mem_filter.mp hxBj).2 (hB_complete x hxB hxj)
            have hunion : (S.filter fun v => v.1 ⊆ healthyNbrs S j) ∪ (S.filter fun v => v.1 ⊆ B) ⊆ S :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hunion)
            omega
          rw [hj_deg] at hj_card
          have : (healthyNbrs S j).card = 4 := by omega
          rw [this] at hj_add
          have : (4 : ℕ).choose 2 = 6 := rfl
          rw [this] at hj_add
          omega
        · -- n = 8, b ≤ 3 => d ≥ 4 => m ≤ 4 => check m = 0..4!
          have hb3 : b ≤ 3 := by omega
          have hd4 : 4 ≤ d := by omega
          have hm4 : m ≤ 4 := by
            by_contra hm5
            have : 5 * 4 ≤ m * d := by nlinarith
            omega
          rcases (show req = 1 ∨ req = 2 by omega) with hreq | hreq <;>
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with hm | hm | hm | hm | hm
          · rw [hm, hreq] at h2S_M; omega
          · rw [hm, hreq] at h2S_M; omega
          · rw [hm, hreq] at h2S_M; omega
          · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
          · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
          · rw [hm, hreq] at h2S_M; omega
          · rw [hm, hreq] at h2S_M; omega
          · rw [hm, hreq] at h2S_M; omega
          · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
          · rw [hm, hreq] at h2S_M; rw [hm] at hmd_M2; omega
      · have hn7 : n = 7 := by omega
        subst hn7
        have hb4_le : b ≤ 4 := by
          by_contra hb5
          have : 5 * 4 ≤ b * (b - 1) := by
            have hb5' : 5 ≤ b := by omega
            have hb4' : 4 ≤ b - 1 := by omega
            exact Nat.mul_le_mul hb5' hb4'
          omega
        by_cases hb4 : b = 4
        · -- b = 4 => d = 2, S.card = 7, req = 2, eB = 5 (all 5 remaining edges lie in B!)
          have hd2 : d = 2 := by omega
          have hS7 : S.card = 7 := by rw [hb4] at hb_quad; omega
          have hreq2 : req = 2 := by omega
          have hBc4 : B.card = 4 := hb4
          obtain ⟨_, _, hsumB_le⟩ := hb4_props (by omega)
          have heB_eq5 : (S.filter fun v => v.1 ⊆ B).card = 5 := by
            have hadd := card_healthyTris_add_faults S i
            rw [show (healthyNbrs S i).card = 4 from hb4] at hadd
            have : (4 : ℕ).choose 2 = 6 := rfl
            rw [this] at hadd
            change (healthyTris S i).card + (S.filter fun v => v.1 ⊆ B).card = 6 at hadd
            omega
          have heBL0 : (S.filter fun v => (v.1 ∩ B).card = 1).card = 0 := by
            have hdisj : Disjoint (S.filter fun v => v.1 ⊆ B) (S.filter fun v => (v.1 ∩ B).card = 1) := by
              rw [Finset.disjoint_left]; intro v h1 h2
              have h2' := (Finset.mem_filter.mp h2).2
              rw [Finset.inter_eq_left.mpr (Finset.mem_filter.mp h1).2, v.2] at h2'; omega
            have hsub : (S.filter fun v => v.1 ⊆ B) ∪ (S.filter fun v => (v.1 ∩ B).card = 1) ⊆
                S.filter fun v => i ∉ v.1 := by
              intro v hv
              have hvS : v ∈ S := by rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1
              refine Finset.mem_filter.mpr ⟨hvS, fun hiv => ?_⟩
              have hvB_empty : v.1 ∩ B = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxv, hxB⟩
                have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1
                apply (Finset.mem_filter.mp hxB).2; refine ⟨hxi.symm, ?_⟩
                have hveq : v.1 = {i, x} := (Finset.eq_of_subset_of_card_le (by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl; exact hiv; exact hxv) (by rw [v.2, Finset.card_pair hxi.symm])).symm
                have hv_sub : (⟨{i, x}, Finset.card_pair hxi.symm⟩ : JV 7 2) = v := Subtype.ext hveq.symm
                exact hv_sub ▸ hvS
              rcases Finset.mem_union.mp hv with h1 | h2
              · have := Finset.inter_eq_left.mpr (Finset.mem_filter.mp h1).2
                rw [hvB_empty] at this; have := congrArg Finset.card this
                rw [Finset.card_empty, v.2] at this; omega
              · have := (Finset.mem_filter.mp h2).2; rw [hvB_empty, Finset.card_empty] at this; omega
            have hc1 := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
            have hcompl := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : JV 7 2 => i ∈ v.1)
            have : (S.filter fun v => i ∈ v.1).card = 2 := hd2
            omega
          have hsumB10 : ∑ v ∈ B, fdeg S v = 10 := by
            rw [sum_fdeg_subset_eq S B, heB_eq5, heBL0]
          have hj_ex : ∃ j ∈ B, fdeg S j = 2 := by
            by_contra hall; push Not at hall
            have hge3 : ∀ v ∈ B, 3 ≤ fdeg S v := fun v hv => by
              have h2 : b - 1 - (healthyTris S i).card ≤ fdeg S v := fdeg_ge_in_healthyNbrs S i v hv
              have hne := hall v hv
              omega
            have h12 : 12 ≤ ∑ v ∈ B, fdeg S v := by
              calc 12 = B.card * 3 := by rw [hBc4]
                _ = ∑ _v ∈ B, 3 := by simp
                _ ≤ ∑ v ∈ B, fdeg S v := Finset.sum_le_sum hge3
            omega
          obtain ⟨j, hjB, hj_deg⟩ := hj_ex
          have hj_tri := hbad_all j (by omega)
          have hj_card := card_healthyNbrs S j
          have hj_add := card_healthyTris_add_faults S j
          have heBj_le : (S.filter fun v => v.1 ⊆ healthyNbrs S j).card ≤ 2 := by
            have hdisj : Disjoint (S.filter fun v => v.1 ⊆ healthyNbrs S j) (S.filter fun v => v.1 ⊆ B) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              have hv_Bj : v.1 ⊆ healthyNbrs S j := (Finset.mem_filter.mp hv1).2
              have hv_B : v.1 ⊆ B := (Finset.mem_filter.mp hv2).2
              have hj_nbr_sub : (Finset.univ.filter fun w => faultAdj S j w) ⊆ B.erase j := by
                intro w hw
                rcases (Finset.mem_filter.mp hw).2 with ⟨hjw, hmem⟩
                refine Finset.mem_erase.mpr ⟨hjw.symm, ?_⟩
                by_contra hwB
                have hc1 : (({j, w} : Finset (Fin 7)) ∩ B).card = 1 := by
                  have : ({j, w} : Finset (Fin 7)) ∩ B = {j} := by
                    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hxB⟩; rfl; exact absurd hxB hwB
                    · rintro rfl; exact ⟨Or.inl rfl, hjB⟩
                  rw [this, Finset.card_singleton]
                have hmem1 : (⟨{j, w}, Finset.card_pair hjw⟩ : JV 7 2) ∈
                    S.filter fun u => (u.1 ∩ B).card = 1 :=
                  Finset.mem_filter.mpr ⟨hmem, hc1⟩
                have : 0 < (S.filter fun u => (u.1 ∩ B).card = 1).card := Finset.card_pos.mpr ⟨_, hmem1⟩
                omega
              have hBj_B : (B ∩ healthyNbrs S j).card ≤ 1 := by
                have hsub : B ∩ healthyNbrs S j ⊆ (B.erase j) \ (Finset.univ.filter fun w => faultAdj S j w) := by
                  intro x hx
                  rcases Finset.mem_inter.mp hx with ⟨hxB, hxBj⟩
                  have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hxBj).1).1
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxj, hxB⟩,
                    fun hf => (Finset.mem_filter.mp hxBj).2 (Finset.mem_filter.mp hf).2⟩
                have hle := Finset.card_le_card hsub
                rw [Finset.card_sdiff_of_subset hj_nbr_sub, Finset.card_erase_of_mem hjB, hBc4,
                  ← fdeg_eq_card_nbrs, hj_deg] at hle
                exact hle
              have hv_in : v.1 ⊆ B ∩ healthyNbrs S j := Finset.subset_inter hv_B hv_Bj
              have := Finset.card_le_card hv_in
              rw [v.2] at this; omega
            have hunion : (S.filter fun v => v.1 ⊆ healthyNbrs S j) ∪ (S.filter fun v => v.1 ⊆ B) ⊆ S :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hunion)
            omega
          rw [hj_deg] at hj_card
          have : (healthyNbrs S j).card = 4 := by omega
          rw [this] at hj_add
          have : (4 : ℕ).choose 2 = 6 := rfl
          rw [this] at hj_add
          omega
        · -- n = 7, b ≤ 3 => d ≥ 3!
          have hb3 : b ≤ 3 := by omega
          have hd3 : 3 ≤ d := by omega
          have hm4 : m ≤ 4 := by
            by_contra hm5
            have : 5 * 3 ≤ m * d := by nlinarith
            omega
          have hm3 : 3 ≤ m := by
            have hm_pos : 0 < m := Finset.card_pos.mpr hM_ne
            by_contra hm2
            rcases (show req = 1 ∨ req = 2 by omega) with hreq | hreq <;>
            rcases (show m = 1 ∨ m = 2 by omega) with hm | hm
            · rw [hm, hreq] at h2S_M; omega
            · rw [hm, hreq] at h2S_M; omega
            · rw [hm, hreq] at h2S_M; omega
            · rw [hm, hreq] at h2S_M; omega
          by_cases hreq1 : req = 1
          · -- S.card = 6, req = 1 => 2*6 ≤ m*(m-1) => m = 4, d = 3, b = 3!
            have hS6 : S.card = 6 := by omega
            have hm4eq : m = 4 := by
              rw [hreq1] at h2S_M
              rcases (show m = 3 ∨ m = 4 by omega) with hm | hm
              · rw [hm] at h2S_M; omega
              · exact hm
            have hd3eq : d = 3 := by rw [hm4eq] at hmd_2S; omega
            have hb3eq : b = 3 := by omega
            have hBc3 : B.card = 3 := hb3eq
            have hMc4 : M.card = 4 := hm4eq
            have hBM : B ⊆ M := fun v hv =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have : b - 1 - (healthyTris S i).card ≤ fdeg S v := fdeg_ge_in_healthyNbrs S i v hv; omega⟩
            have hi_notB : i ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
            have hMeq : insert i B = M :=
              Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hiM, hBM⟩)
                (by rw [Finset.card_insert_of_notMem hi_notB, hBc3, hMc4])
            have hpos : 0 < (Finset.univ.filter fun j => faultAdj S i j).card := by
              rw [← fdeg_eq_card_nbrs]; omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            have hfw : faultAdj S i w := (Finset.mem_filter.mp hw).2
            have hwi : w ≠ i := hfw.1.symm
            have hw_notB : w ∉ B := fun h => (Finset.mem_filter.mp h).2 hfw
            have hw_notM : w ∉ M := by rw [← hMeq]; simp [hwi, hw_notB]
            have hfw0 : fdeg S w = 0 := by
              have : ¬ (1 ≤ fdeg S w) := by
                intro h1; exact hw_notM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              omega
            have hfw_pos : 0 < fdeg S w := by
              rw [fdeg_eq_card_nbrs]
              exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, faultAdj_symm S hfw⟩⟩
            omega
          · -- S.card = 7, req = 2, d = 3, b = 3, m ∈ {3, 4}
            have hreq2 : req = 2 := by omega
            have hS7 : S.card = 7 := by omega
            have hd3eq : d = 3 := by
              rcases (show m = 3 ∨ m = 4 by omega) with hm | hm
              · rw [hm] at hmd_M2; omega
              · rw [hm] at hmd_2S; omega
            have hb3eq : b = 3 := by omega
            let L := Finset.univ.filter fun v : Fin 7 => ¬ (2 ≤ fdeg S v)
            set eM := (S.filter fun v => v.1 ⊆ M).card
            set eML := (S.filter fun v => (v.1 ∩ M).card = 1).card
            set eL := (S.filter fun v => v.1 ⊆ L).card
            have hpartS : eM + eML + eL = 7 := by
              have hML : ∀ x : Fin 7, x ∈ M ↔ x ∉ L := fun x => by
                simp only [M, L, hreq2, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              have hc : ∀ v ∈ S, (v.1 ⊆ M) ∨ ((v.1 ∩ M).card = 1) ∨ (v.1 ⊆ L) := by
                intro v _
                have hle : (v.1 ∩ M).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans v.2.le
                rcases (show (v.1 ∩ M).card = 2 ∨ (v.1 ∩ M).card = 1 ∨ (v.1 ∩ M).card = 0 by omega) with h | h | h
                · left
                  have heq : v.1 ∩ M = v.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [v.2, h])
                  intro x hx; exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
                · exact Or.inr (Or.inl h)
                · right; right
                  intro x hx
                  have : x ∉ M := fun hxM => by
                    have : 0 < (v.1 ∩ M).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxM⟩⟩
                    omega
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)⟩
              have hd12 : Disjoint (S.filter fun v => v.1 ⊆ M) (S.filter fun v => (v.1 ∩ M).card = 1) := by
                rw [Finset.disjoint_left]; intro v h1 h2
                have := (Finset.mem_filter.mp h2).2
                rw [Finset.inter_eq_left.mpr (Finset.mem_filter.mp h1).2, v.2] at this; omega
              have hd13 : Disjoint (S.filter fun v => v.1 ⊆ M) (S.filter fun v => v.1 ⊆ L) := by
                rw [Finset.disjoint_left]; intro v h1 h2
                obtain ⟨x, hxv⟩ := Finset.card_pos.mp (by rw [v.2]; omega : 0 < v.1.card)
                exact (hML x).mp ((Finset.mem_filter.mp h1).2 hxv) ((Finset.mem_filter.mp h2).2 hxv)
              have hd23 : Disjoint (S.filter fun v => (v.1 ∩ M).card = 1) (S.filter fun v => v.1 ⊆ L) := by
                rw [Finset.disjoint_left]; intro v h1 h2
                obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp h1).2]; omega : 0 < (v.1 ∩ M).card)
                exact (hML x).mp (Finset.mem_inter.mp hx).2 ((Finset.mem_filter.mp h2).2 (Finset.mem_inter.mp hx).1)
              have hunion : ((S.filter fun v => v.1 ⊆ M) ∪ (S.filter fun v => (v.1 ∩ M).card = 1)) ∪
                  (S.filter fun v => v.1 ⊆ L) = S := by
                ext v; simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro ((h | h) | h) <;> exact h.1
                · intro hv; rcases hc v hv with h | h | h
                  · exact Or.inl (Or.inl ⟨hv, h⟩)
                  · exact Or.inl (Or.inr ⟨hv, h⟩)
                  · exact Or.inr ⟨hv, h⟩
              have hcard := congrArg Finset.card hunion
              rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
                Finset.card_union_of_disjoint hd12, hS7] at hcard
              exact hcard
            have hsumM_eq : ∑ v ∈ M, fdeg S v = 2 * eM + eML := sum_fdeg_subset_eq S M
            have heM_le : eM ≤ m.choose 2 := card_edges_in_subset_le_choose S M
            have hsumL_le : ∑ v ∈ L, fdeg S v ≤ 7 - m := by
              have hLcard : L.card = 7 - m := by
                have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7))) (p := fun v => 2 ≤ fdeg S v)
                have hMeq : M = Finset.univ.filter fun v => 2 ≤ fdeg S v := by simp [M, hreq2]
                rw [← hMeq, Finset.card_univ, Fintype.card_fin] at this
                change m + L.card = 7 at this
                omega
              calc ∑ v ∈ L, fdeg S v ≤ ∑ _v ∈ L, 1 := Finset.sum_le_sum fun v hv => by
                    have : ¬ (2 ≤ fdeg S v) := (Finset.mem_filter.mp hv).2; omega
                _ = 7 - m := by simp [hLcard]
            have hsumL_eq : ∑ v ∈ L, fdeg S v = 2 * eL + eML := by
              rw [sum_fdeg_subset_eq S L]
              congr 2
              ext v; simp only [Finset.mem_filter]
              refine and_congr_right fun _ => ?_
              have hdisj : Disjoint (v.1 ∩ M) (v.1 ∩ L) := Finset.disjoint_left.mpr fun x h1 h2 =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (by
                  have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2; omega)
              have hunion : (v.1 ∩ M) ∪ (v.1 ∩ L) = v.1 := by
                ext x; simp only [Finset.mem_union, Finset.mem_inter, M, L, Finset.mem_filter,
                  Finset.mem_univ, true_and, hreq2]; tauto
              have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, v.2])
              omega
            have heB_ge2 : 2 ≤ (S.filter fun v => v.1 ⊆ B).card := by
              have hadd := card_healthyTris_add_faults S i
              rw [show (healthyNbrs S i).card = 3 from hb3eq] at hadd
              have : (3 : ℕ).choose 2 = 3 := rfl
              rw [this] at hadd
              change (healthyTris S i).card + (S.filter fun v => v.1 ⊆ B).card = 3 at hadd
              omega
            rcases (show m = 3 ∨ m = 4 by omega) with hm | hm
            · -- m = 3 => eM = 3, eL = 0, eML = 4 => M = K_3 => i adjacent to both others in M => B ⊆ L => eB ≤ eL = 0!
              have hMc : M.card = 3 := hm
              rw [hm] at heM_le hsumL_le
              have : (3 : ℕ).choose 2 = 3 := rfl
              rw [this] at heM_le
              have heM3 : eM = 3 := by omega
              have heL0 : eL = 0 := by omega
              have hBL : B ⊆ L := by
                intro x hxB
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => ?_⟩
                have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1
                have hnotf : ¬ faultAdj S i x := (Finset.mem_filter.mp hxB).2
                have hlt : eM < (M.powersetCard 2).card := by
                  have hsub : (S.filter fun v => v.1 ⊆ M).image Subtype.val ⊆ (M.powersetCard 2).erase {i, x} := by
                    intro u hu
                    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
                    refine Finset.mem_erase.mpr ⟨fun heq => hnotf ⟨hxi.symm, (show (⟨{i, x}, Finset.card_pair hxi.symm⟩ : JV 7 2) = v from Subtype.ext heq.symm) ▸ (Finset.mem_filter.mp hv).1⟩,
                      Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩⟩
                  have h1 : eM = ((S.filter fun v => v.1 ⊆ M).image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  have h2 := Finset.card_le_card hsub
                  have hmem : ({i, x} : Finset (Fin 7)) ∈ M.powersetCard 2 :=
                    Finset.mem_powersetCard.mpr ⟨by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl; exact hiM; exact hxM, Finset.card_pair hxi.symm⟩
                  rw [Finset.card_erase_of_mem hmem] at h2
                  have hpos : 0 < (M.powersetCard 2).card := Finset.card_pos.mpr ⟨_, hmem⟩
                  omega
                rw [Finset.card_powersetCard, hMc] at hlt
                have : (3 : ℕ).choose 2 = 3 := rfl
                rw [this] at hlt; omega
              have heB_le_eL : (S.filter fun v => v.1 ⊆ B).card ≤ eL :=
                Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.trans hBL⟩
              omega
            · -- m = 4 => eM ≥ 5; if eM = 6 then M = K_4 so B ⊆ L and eB ≤ eL ≤ 1 < 2; else eM = 5 so eL = 0!
              have hMc : M.card = 4 := hm
              rw [hm] at heM_le hsumL_le
              rw [hm, hd3eq] at hmd_le_sum
              have : (4 : ℕ).choose 2 = 6 := rfl
              rw [this] at heM_le
              have heM_ge5 : 5 ≤ eM := by omega
              have heL_le1 : eL ≤ 1 := by omega
              have heM_ne6 : eM ≠ 6 := by
                intro heM6
                have hBL : B ⊆ L := by
                  intro x hxB
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => ?_⟩
                  have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                  have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1
                  have hnotf : ¬ faultAdj S i x := (Finset.mem_filter.mp hxB).2
                  have hlt : eM < (M.powersetCard 2).card := by
                    have hsub : (S.filter fun v => v.1 ⊆ M).image Subtype.val ⊆ (M.powersetCard 2).erase {i, x} := by
                      intro u hu
                      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
                      refine Finset.mem_erase.mpr ⟨fun heq => hnotf ⟨hxi.symm, (show (⟨{i, x}, Finset.card_pair hxi.symm⟩ : JV 7 2) = v from Subtype.ext heq.symm) ▸ (Finset.mem_filter.mp hv).1⟩,
                        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩⟩
                    have h1 : eM = ((S.filter fun v => v.1 ⊆ M).image Subtype.val).card :=
                      (Finset.card_image_of_injective _ Subtype.val_injective).symm
                    have h2 := Finset.card_le_card hsub
                    have hmem : ({i, x} : Finset (Fin 7)) ∈ M.powersetCard 2 :=
                      Finset.mem_powersetCard.mpr ⟨by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl; exact hiM; exact hxM, Finset.card_pair hxi.symm⟩
                    rw [Finset.card_erase_of_mem hmem] at h2
                    have hpos : 0 < (M.powersetCard 2).card := Finset.card_pos.mpr ⟨_, hmem⟩
                    omega
                  rw [Finset.card_powersetCard, hMc] at hlt
                  have : (4 : ℕ).choose 2 = 6 := rfl
                  rw [this] at hlt; omega
                have heB_le_eL : (S.filter fun v => v.1 ⊆ B).card ≤ eL :=
                  Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.trans hBL⟩
                omega
              have heL0 : eL = 0 := by omega
              have hBM_le1 : (B ∩ M).card ≤ 1 := by
                by_contra h2
                obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (B ∩ M).card)
                rcases Finset.mem_inter.mp hx with ⟨hxB, hxM⟩
                rcases Finset.mem_inter.mp hy with ⟨hyB, hyM⟩
                have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1
                have hyi : y ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).1
                have hsub : (S.filter fun v => v.1 ⊆ M).image Subtype.val ⊆
                    ((M.powersetCard 2).erase {i, x}).erase {i, y} := by
                  intro u hu
                  rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
                  refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_filter.mp hyB).2 ⟨hyi.symm, (show (⟨{i, y}, Finset.card_pair hyi.symm⟩ : JV 7 2) = v from Subtype.ext heq.symm) ▸ (Finset.mem_filter.mp hv).1⟩,
                    Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_filter.mp hxB).2 ⟨hxi.symm, (show (⟨{i, x}, Finset.card_pair hxi.symm⟩ : JV 7 2) = v from Subtype.ext heq.symm) ▸ (Finset.mem_filter.mp hv).1⟩,
                    Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩⟩⟩
                have h1 : eM = ((S.filter fun v => v.1 ⊆ M).image Subtype.val).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
                have h2' := Finset.card_le_card hsub
                have hmx : ({i, x} : Finset (Fin 7)) ∈ M.powersetCard 2 :=
                  Finset.mem_powersetCard.mpr ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hiM; exact hxM, Finset.card_pair hxi.symm⟩
                have hmy : ({i, y} : Finset (Fin 7)) ∈ (M.powersetCard 2).erase {i, x} := by
                  refine Finset.mem_erase.mpr ⟨fun heq => ?_,
                    Finset.mem_powersetCard.mpr ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hiM; exact hyM, Finset.card_pair hyi.symm⟩⟩
                  have : y ∈ ({i, x} : Finset (Fin 7)) := heq ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  exact this.elim hyi hxy.symm
                rw [Finset.card_erase_of_mem hmy, Finset.card_erase_of_mem hmx, Finset.card_powersetCard, hMc] at h2'
                have : (4 : ℕ).choose 2 = 6 := rfl
                rw [this] at h2'; omega
              by_cases hBM0 : (B ∩ M).card = 0
              · have hBL : B ⊆ L := fun x hxB => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => by
                  have : 0 < (B ∩ M).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩⟩
                  omega⟩
                have heB_le_eL : (S.filter fun v => v.1 ⊆ B).card ≤ eL :=
                  Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.trans hBL⟩
                omega
              · -- (B ∩ M).card = 1: say B ∩ M = {w}. Then {i, w} ∉ S so eM = 5, eML = 2, sum_M = 12,
                obtain ⟨w, hwBM⟩ := Finset.card_pos.mp (by omega : 0 < (B ∩ M).card)
                rcases Finset.mem_inter.mp hwBM with ⟨hwB, hwM⟩
                have hwi : w ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hwB).1).1
                have heM5 : eM = 5 := by
                  have hsub : (S.filter fun v => v.1 ⊆ M).image Subtype.val ⊆ (M.powersetCard 2).erase {i, w} := by
                    intro u hu
                    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
                    refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_filter.mp hwB).2 ⟨hwi.symm, (show (⟨{i, w}, Finset.card_pair hwi.symm⟩ : JV 7 2) = v from Subtype.ext heq.symm) ▸ (Finset.mem_filter.mp hv).1⟩,
                      Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩⟩
                  have h1 : eM = ((S.filter fun v => v.1 ⊆ M).image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  have h2' := Finset.card_le_card hsub
                  have hmw : ({i, w} : Finset (Fin 7)) ∈ M.powersetCard 2 :=
                    Finset.mem_powersetCard.mpr ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hiM; exact hwM, Finset.card_pair hwi.symm⟩
                  rw [Finset.card_erase_of_mem hmw, Finset.card_powersetCard, hMc] at h2'
                  have : (4 : ℕ).choose 2 = 6 := rfl
                  rw [this] at h2'; omega
                have hsumM12 : ∑ v ∈ M, fdeg S v = 12 := by omega
                have hfw3 : fdeg S w = 3 := by
                  have hge := hi_min w hwM
                  by_contra hne
                  have h4 : 4 ≤ fdeg S w := by omega
                  have hsum_er : 9 ≤ ∑ v ∈ M.erase w, fdeg S v := by
                    calc 9 = (M.erase w).card * 3 := by rw [Finset.card_erase_of_mem hwM, hMc]
                      _ = ∑ _v ∈ M.erase w, 3 := by simp
                      _ ≤ ∑ v ∈ M.erase w, fdeg S v := Finset.sum_le_sum fun v hv => by
                          have := hi_min v (Finset.mem_of_mem_erase hv); omega
                  have htot := Finset.add_sum_erase M (fdeg S) hwM
                  omega
                have hw_adj_M : ∀ u ∈ (M.erase i).erase w, faultAdj S w u := by
                  intro u hu
                  have huw : u ≠ w := (Finset.mem_erase.mp hu).1
                  have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
                  have huM : u ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
                  by_contra hnotf
                  have hsub : (S.filter fun v => v.1 ⊆ M).image Subtype.val ⊆
                      ((M.powersetCard 2).erase {i, w}).erase {w, u} := by
                    intro z hz
                    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
                    refine Finset.mem_erase.mpr ⟨fun heq => hnotf ⟨huw.symm, (show (⟨{w, u}, Finset.card_pair huw.symm⟩ : JV 7 2) = v from Subtype.ext heq.symm) ▸ (Finset.mem_filter.mp hv).1⟩,
                      Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_filter.mp hwB).2 ⟨hwi.symm, (show (⟨{i, w}, Finset.card_pair hwi.symm⟩ : JV 7 2) = v from Subtype.ext heq.symm) ▸ (Finset.mem_filter.mp hv).1⟩,
                      Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩⟩⟩
                  have h1 : eM = ((S.filter fun v => v.1 ⊆ M).image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  have h2' := Finset.card_le_card hsub
                  have hmw : ({i, w} : Finset (Fin 7)) ∈ M.powersetCard 2 :=
                    Finset.mem_powersetCard.mpr ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hiM; exact hwM, Finset.card_pair hwi.symm⟩
                  have hwu : ({w, u} : Finset (Fin 7)) ∈ (M.powersetCard 2).erase {i, w} := by
                    refine Finset.mem_erase.mpr ⟨fun heq => ?_,
                      Finset.mem_powersetCard.mpr ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hwM; exact huM, Finset.card_pair huw.symm⟩⟩
                    have : u ∈ ({i, w} : Finset (Fin 7)) := heq ▸ by simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    exact this.elim hui huw
                  rw [Finset.card_erase_of_mem hwu, Finset.card_erase_of_mem hmw, Finset.card_powersetCard, hMc] at h2'
                  have : (4 : ℕ).choose 2 = 6 := rfl
                  rw [this] at h2'; omega
                have heB_le1 : (S.filter fun v => v.1 ⊆ B).card ≤ 1 := by
                  have hsub1 : (S.filter fun v => v.1 ⊆ B) ⊆ (S.filter fun v => w ∈ v.1 ∧ ¬ (v.1 ⊆ M)) := by
                    intro v hv
                    rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
                    refine Finset.mem_filter.mpr ⟨hvS, ?_, ?_⟩
                    · by_contra hwv
                      have hvL : v.1 ⊆ L := by
                        intro x hxv
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => ?_⟩
                        have hxBM : x ∈ B ∩ M := Finset.mem_inter.mpr ⟨hvB hxv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
                        have hEqBM : B ∩ M = {w} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hwBM, fun z hz => by
                          by_contra hzw
                          have : 2 ≤ (B ∩ M).card := by
                            have h2sub : ({w, z} : Finset (Fin 7)) ⊆ B ∩ M := by
                              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                              rcases hy with rfl | rfl; exact hwBM; exact hz
                            calc 2 = ({w, z} : Finset (Fin 7)).card := (Finset.card_pair (Ne.symm hzw)).symm
                              _ ≤ (B ∩ M).card := Finset.card_le_card h2sub
                          omega⟩
                        rw [hEqBM, Finset.mem_singleton] at hxBM
                        exact hwv (hxBM ▸ hxv)
                      have : 0 < eL := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hvL⟩⟩
                      omega
                    · intro hvM
                      have : v.1 ⊆ B ∩ M := Finset.subset_inter hvB hvM
                      have := Finset.card_le_card this
                      rw [v.2] at this; omega
                  have hwM_ge2 : 2 ≤ (S.filter fun v => w ∈ v.1 ∧ v.1 ⊆ M).card := by
                    have hcard2 : ((M.erase i).erase w).card = 2 := by
                      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwi, hwM⟩),
                        Finset.card_erase_of_mem hiM, hMc]
                    calc 2 = ((M.erase i).erase w).card := hcard2.symm
                      _ ≤ (S.filter fun v => w ∈ v.1 ∧ v.1 ⊆ M).card := by
                        refine Finset.card_le_card_of_injOn
                          (fun u => if h : w ≠ u then (⟨{w, u}, Finset.card_pair h⟩ : JV 7 2) else ⟨{w, i}, Finset.card_pair hwi⟩)
                          ?_ ?_
                        · intro u hu
                          rw [Finset.mem_coe] at hu ⊢
                          have huw : w ≠ u := (Finset.mem_erase.mp hu).1.symm
                          have huM : u ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
                          dsimp only
                          rw [dif_pos huw]
                          refine Finset.mem_filter.mpr ⟨(hw_adj_M u hu).2, by simp, ?_⟩
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with rfl | rfl; exact hwM; exact huM
                        · intro u₁ hu₁ u₂ hu₂ heq
                          rw [Finset.mem_coe] at hu₁ hu₂
                          have h1 : w ≠ u₁ := (Finset.mem_erase.mp hu₁).1.symm
                          have h2 : w ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
                          dsimp only at heq
                          rw [dif_pos h1, dif_pos h2] at heq
                          have hs : ({w, u₁} : Finset (Fin 7)) = {w, u₂} := congrArg Subtype.val heq
                          have hm : u₁ ∈ ({w, u₂} : Finset (Fin 7)) := hs ▸ by simp
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                          exact hm.resolve_left h1.symm
                  have hsplit : (S.filter fun v => w ∈ v.1 ∧ v.1 ⊆ M).card +
                      (S.filter fun v => w ∈ v.1 ∧ ¬ (v.1 ⊆ M)).card = fdeg S w := by
                    have h1 : (S.filter fun v => w ∈ v.1).filter (fun v => v.1 ⊆ M) = S.filter fun v => w ∈ v.1 ∧ v.1 ⊆ M := by
                      ext v; simp [and_assoc]
                    have h2 : (S.filter fun v => w ∈ v.1).filter (fun v => ¬ v.1 ⊆ M) = S.filter fun v => w ∈ v.1 ∧ ¬ v.1 ⊆ M := by
                      ext v; simp [and_assoc]
                    rw [← h1, ← h2]
                    exact Finset.card_filter_add_card_filter_not (s := S.filter fun v => w ∈ v.1) (p := fun v => v.1 ⊆ M)
                  have hle := Finset.card_le_card hsub1
                  omega
                omega

end Rank2Complete
section Rank2BaseCases

lemma g42_1_S_card : g42_1_S.card = 1 := by decide
lemma g52_m2_S_card : g52_m2_S.card = 2 := by decide
lemma g52_3a_S_card : g52_3a_S.card = 3 := by decide
lemma g52_3b_S_card : g52_3b_S.card = 3 := by decide
lemma g52_3c_S_card : g52_3c_S.card = 3 := by decide
lemma g52_3d_S_card : g52_3d_S.card = 3 := by decide
lemma g52_4paw_S_card : g52_4paw_S.card = 4 := by decide
lemma g52_4tri_S_card : g52_4tri_S.card = 4 := by decide
lemma g62_b_S_card : g62_b_S.card = 5 := by decide
lemma g62_c_S_card : g62_c_S.card = 5 := by decide
lemma g62_6a_S_card : g62_6a_S.card = 6 := by decide
lemma g62_6b_S_card : g62_6b_S.card = 6 := by decide
lemma g62_7_S_card : g62_7_S.card = 7 := by decide
lemma g63_orb2_S_card : g63_orb2_S.card = 6 := by decide
lemma g63_orb6_S_card : g63_orb6_S.card = 6 := by decide

lemma map_permJV_eq_of_subset {n k : ℕ} (σ : Equiv.Perm (Fin n)) (S T : Finset (JV n k))
    (hcard : S.card = T.card) (hsub : T ⊆ S.map (permJV σ).toEmbedding) :
    S.map (permJV σ).toEmbedding = T :=
  (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hcard])).symm

lemma mem_map_permJV_mkPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (JV n 2))
    {a b c d : Fin n} (hcd : c < d) (hf : faultAdj S a b) (ha : σ a = c) (hb : σ b = d) :
    mkPair c d hcd ∈ S.map (permJV σ).toEmbedding := by
  rcases hf with ⟨hab, hmem⟩
  refine Finset.mem_map.mpr ⟨⟨{a, b}, Finset.card_pair hab⟩, hmem, ?_⟩
  apply Subtype.ext
  change ({a, b} : Finset (Fin n)).map σ.toEmbedding = {c, d}
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact Or.inl ha
    · exact Or.inr hb
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, ha⟩
    · exact ⟨b, Or.inr rfl, hb⟩

lemma exists_perm4 (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 4), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 ∧ σ d = 3 := by
  let f : Fin 4 → Fin 4 := ![a, b, c, d]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  exact ⟨invPermOfInj f hf, invPermOfInj_apply f hf 0, invPermOfInj_apply f hf 1,
    invPermOfInj_apply f hf 2, invPermOfInj_apply f hf 3⟩

lemma exists_perm5 (a b c d e : Fin 5)
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e)
    (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e)
    (h23 : c ≠ d) (h24 : c ≠ e) (h34 : d ≠ e) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 ∧ σ d = 3 ∧ σ e = 4 := by
  let f : Fin 5 → Fin 5 := ![a, b, c, d, e]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  exact ⟨invPermOfInj f hf, invPermOfInj_apply f hf 0, invPermOfInj_apply f hf 1,
    invPermOfInj_apply f hf 2, invPermOfInj_apply f hf 3, invPermOfInj_apply f hf 4⟩

lemma exists_perm6 (a b c d e g : Fin 6)
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e) (h05 : a ≠ g)
    (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e) (h15 : b ≠ g)
    (h23 : c ≠ d) (h24 : c ≠ e) (h25 : c ≠ g)
    (h34 : d ≠ e) (h35 : d ≠ g) (h45 : e ≠ g) :
    ∃ σ : Equiv.Perm (Fin 6), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 ∧ σ d = 3 ∧ σ e = 4 ∧ σ g = 5 := by
  let f : Fin 6 → Fin 6 := ![a, b, c, d, e, g]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  exact ⟨invPermOfInj f hf, invPermOfInj_apply f hf 0, invPermOfInj_apply f hf 1,
    invPermOfInj_apply f hf 2, invPermOfInj_apply f hf 3, invPermOfInj_apply f hf 4,
    invPermOfInj_apply f hf 5⟩

/-- Pick a fresh element outside a given `Finset` when room exists. -/
lemma exists_fresh {n : ℕ} (A : Finset (Fin n)) (h : A.card < n) : ∃ x : Fin n, x ∉ A := by
  have hpos : 0 < (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩

/-- Base case `J(4, 2)` with `|S| ≤ 1`. -/
lemma hamiltonConnected_k2_4 (S : Finset (JV 4 2)) (hS : S.card ≤ 1) :
    HamiltonConnected ((johnson 4 2).induce {v | v ∉ S}) := by
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
  · have hEq : S = g42_0_S := Finset.card_eq_zero.mp h0
    rw [hEq]; exact g42_0_hc
  · obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨a, b, hab, hveq⟩ := Finset.card_eq_two.mp v.2
    have hv_sub : (⟨{a, b}, Finset.card_pair hab⟩ : JV 4 2) = v := Subtype.ext hveq.symm
    have hf : faultAdj S a b := ⟨hab, hv_sub ▸ hvS⟩
    obtain ⟨c, hc⟩ := exists_fresh ({a, b} : Finset (Fin 4)) (by rw [Finset.card_pair hab]; omega)
    have hca : a ≠ c := fun h => hc (by simp [h])
    have hcb : b ≠ c := fun h => hc (by simp [h])
    obtain ⟨d, hd⟩ := exists_fresh ({a, b, c} : Finset (Fin 4)) (by
      rw [Finset.card_insert_of_notMem (by simp [hab, hca]), Finset.card_pair hcb]; omega)
    have hda : a ≠ d := fun h => hd (by simp [h])
    have hdb : b ≠ d := fun h => hd (by simp [h])
    have hdc : c ≠ d := fun h => hd (by simp [h])
    obtain ⟨σ, hσa, hσb, _, _⟩ := exists_perm4 a b c d hab hca hda hcb hdb hdc
    apply hamiltonConnected_of_perm σ S
    have hEq : S.map (permJV σ).toEmbedding = g42_1_S := by
      refine map_permJV_eq_of_subset σ S g42_1_S (by rw [h1, g42_1_S_card]) ?_
      intro x hx
      simp only [g42_1_S, Finset.mem_singleton] at hx
      subst hx
      exact mem_map_permJV_mkPair σ S (by decide) hf hσa hσb
    rw [hEq]; exact g42_1_hc

/-- Base case `J(5, 2)` with `|S| ≤ 3`. -/
lemma hamiltonConnected_k2_5 (S : Finset (JV 5 2)) (hS : S.card ≤ 3) :
    HamiltonConnected ((johnson 5 2).induce {v | v ∉ S}) := by
  classical
  by_cases hgood : ∃ i : Fin 5, S.card - fdeg S i ≤ 1 ∧ 2 ≤ (healthyTris S i).card
  · obtain ⟨i, hdeg, htri⟩ := hgood
    exact hamiltonConnected_k2_of_vertex_two_tris S i htri fun S' hS' =>
      hamiltonConnected_k2_4 S' (by omega)
  push Not at hgood
  have hge2 : 2 ≤ S.card := by
    by_contra hlt
    have h0_ex : ∃ i : Fin 5, fdeg S i = 0 := by
      by_contra hall; push Not at hall
      have h5 : 5 ≤ ∑ i : Fin 5, fdeg S i := by
        calc 5 = ∑ _i : Fin 5, 1 := by simp
          _ ≤ ∑ i : Fin 5, fdeg S i := Finset.sum_le_sum fun i _ => Nat.pos_of_ne_zero (hall i)
      rw [sum_fdeg_eq_two_mul] at h5; omega
    obtain ⟨i, hi0⟩ := h0_ex
    have htri := card_healthyTris_add_faults S i
    have hnb := card_healthyNbrs S i
    have heB_le : (S.filter fun v => v.1 ⊆ healthyNbrs S i).card ≤ S.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hlt2 := hgood i (by omega)
    rw [hi0] at hnb
    have : (healthyNbrs S i).card = 4 := by omega
    rw [this] at htri
    have : (4 : ℕ).choose 2 = 6 := rfl
    rw [this] at htri; omega
  rcases (show S.card = 2 ∨ S.card = 3 by omega) with hS2 | hS3
  · -- S.card = 2: if any vertex has fdeg = 2 (edges {a,b}, {a,c}), then vertex b has fdeg = 1 and 3 healthy tris!
    have hmax1 : ∀ i : Fin 5, fdeg S i ≤ 1 := by
      intro i
      by_contra hge
      have hdeg2 : fdeg S i = 2 := by
        have hle : fdeg S i ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have hpos : 0 < (Finset.univ.filter fun j => faultAdj S i j).card := by
        rw [← fdeg_eq_card_nbrs]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      have hfib : faultAdj S i b := (Finset.mem_filter.mp hb).2
      have hfdeg_b : fdeg S b = 1 := by
        have hsub : (S.filter fun v => b ∈ v.1) ⊆ {⟨{i, b}, Finset.card_pair hfib.1⟩} := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvS, hbv⟩
          have hiv : i ∈ v.1 := by
            have hEq : S.filter (fun u => i ∈ u.1) = S :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hS2]; exact hdeg2.ge)
            have hv' : v ∈ S.filter (fun u => i ∈ u.1) := hEq.symm ▸ hvS
            exact (Finset.mem_filter.mp hv').2
          rw [Finset.mem_singleton]
          apply Subtype.ext
          exact (Finset.eq_of_subset_of_card_le (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hiv; exact hbv) (by rw [v.2, Finset.card_pair hfib.1])).symm
        have hle1 : fdeg S b ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        have hge1 : 1 ≤ fdeg S b := by
          rw [fdeg_eq_card_nbrs]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, faultAdj_symm S hfib⟩⟩
        omega
      have hnb := card_healthyNbrs S b
      have htri := card_healthyTris_add_faults S b
      have heB_le : (S.filter fun v => v.1 ⊆ healthyNbrs S b).card ≤ 1 := by
        have hsub : (S.filter fun v => v.1 ⊆ healthyNbrs S b) ⊆ S.filter fun v => b ∉ v.1 := by
          intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
          exact Finset.mem_filter.mpr ⟨hvS, fun hbv => (Finset.mem_erase.mp (Finset.mem_filter.mp (hvB hbv)).1).1 rfl⟩
        have hcompl := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : JV 5 2 => b ∈ v.1)
        have hle := Finset.card_le_card hsub
        change fdeg S b + _ = S.card at hcompl
        omega
      have hlt2 := hgood b (by omega)
      rw [hfdeg_b] at hnb
      have : (healthyNbrs S b).card = 3 := by omega
      rw [this] at htri
      have : (3 : ℕ).choose 2 = 3 := rfl
      rw [this] at htri; omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨a, b, hab, hv1eq⟩ := Finset.card_eq_two.mp v₁.2
    obtain ⟨c, d, hcd, hv2eq⟩ := Finset.card_eq_two.mp v₂.2
    have hdisj : Disjoint v₁.1 v₂.1 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h2 : 2 ≤ fdeg S x := by
        have hsub : ({v₁, v₂} : Finset (JV 5 2)) ⊆ S.filter fun v => x ∈ v.1 := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hv₁, hx1⟩
          · exact Finset.mem_filter.mpr ⟨hv₂, hx2⟩
        calc 2 = ({v₁, v₂} : Finset (JV 5 2)).card := (Finset.card_pair hvne).symm
          _ ≤ fdeg S x := Finset.card_le_card hsub
      have := hmax1 x; omega
    have hac : a ≠ c := fun h => Finset.disjoint_left.mp hdisj (by rw [hv1eq]; simp : a ∈ v₁.1) (by rw [hv2eq, h]; simp)
    have had : a ≠ d := fun h => Finset.disjoint_left.mp hdisj (by rw [hv1eq]; simp : a ∈ v₁.1) (by rw [hv2eq, h]; simp)
    have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj (by rw [hv1eq]; simp : b ∈ v₁.1) (by rw [hv2eq, h]; simp)
    have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hdisj (by rw [hv1eq]; simp : b ∈ v₁.1) (by rw [hv2eq, h]; simp)
    obtain ⟨e, he⟩ := exists_fresh ({a, b, c, d} : Finset (Fin 5)) (by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]; omega)
    have hae : a ≠ e := fun h => he (by simp [h])
    have hbe : b ≠ e := fun h => he (by simp [h])
    have hce : c ≠ e := fun h => he (by simp [h])
    have hde : d ≠ e := fun h => he (by simp [h])
    obtain ⟨σ, hσa, hσb, hσc, hσd, _⟩ := exists_perm5 a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    apply hamiltonConnected_of_perm σ S
    have hEq : S.map (permJV σ).toEmbedding = g52_m2_S := by
      refine map_permJV_eq_of_subset σ S g52_m2_S (by rw [hS2, g52_m2_S_card]) ?_
      intro x hx; simp only [g52_m2_S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_map_permJV_mkPair σ S (by decide)
          ⟨hab, (show (⟨{a, b}, Finset.card_pair hab⟩ : JV 5 2) = v₁ from Subtype.ext hv1eq.symm) ▸ hv₁⟩ hσa hσb
      · exact mem_map_permJV_mkPair σ S (by decide)
          ⟨hcd, (show (⟨{c, d}, Finset.card_pair hcd⟩ : JV 5 2) = v₂ from Subtype.ext hv2eq.symm) ▸ hv₂⟩ hσc hσd
    rw [hEq]; exact g52_m2_hc
  · -- S.card = 3: sum of fdeg = 6 > 5, so some vertex a has fdeg ≥ 2!
    have hex2 : ∃ a : Fin 5, 2 ≤ fdeg S a := by
      by_contra hall; push Not at hall
      have h5 : ∑ i : Fin 5, fdeg S i ≤ 5 := by
        calc ∑ i : Fin 5, fdeg S i ≤ ∑ _i : Fin 5, 1 := Finset.sum_le_sum fun i _ => by have := hall i; omega
          _ = 5 := by simp
      rw [sum_fdeg_eq_two_mul] at h5; omega
    obtain ⟨a, ha2⟩ := hex2
    have ha_le3 : fdeg S a ≤ 3 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hS3.le
    rcases (show fdeg S a = 3 ∨ fdeg S a = 2 by omega) with ha3 | ha2eq
    · -- Star K_{1,3}: a has 3 distinct neighbors b, c, d -> g52_3c_S!
      have hcard3 : (Finset.univ.filter fun j => faultAdj S a j).card = 3 := by
        rw [← fdeg_eq_card_nbrs]; exact ha3
      obtain ⟨b, c, d, hbc, hbd, hcd, hEq3⟩ := Finset.card_eq_three.mp hcard3
      have hfb : faultAdj S a b := (Finset.mem_filter.mp (by rw [hEq3]; simp)).2
      have hfc : faultAdj S a c := (Finset.mem_filter.mp (by rw [hEq3]; simp)).2
      have hfd : faultAdj S a d := (Finset.mem_filter.mp (by rw [hEq3]; simp)).2
      have hab : a ≠ b := hfb.1
      have hac : a ≠ c := hfc.1
      have had : a ≠ d := hfd.1
      obtain ⟨e, he⟩ := exists_fresh ({a, b, c, d} : Finset (Fin 5)) (by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]; omega)
      have hae : a ≠ e := fun h => he (by simp [h])
      have hbe : b ≠ e := fun h => he (by simp [h])
      have hce : c ≠ e := fun h => he (by simp [h])
      have hde : d ≠ e := fun h => he (by simp [h])
      obtain ⟨σ, hσa, hσb, hσc, hσd, _⟩ := exists_perm5 a b c d e hab hac had hae hbc hbd hbe hcd hce hde
      apply hamiltonConnected_of_perm σ S
      have hEq : S.map (permJV σ).toEmbedding = g52_3c_S := by
        refine map_permJV_eq_of_subset σ S g52_3c_S (by rw [hS3, g52_3c_S_card]) ?_
        intro x hx; simp only [g52_3c_S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_map_permJV_mkPair σ S (by decide) hfb hσa hσb
        · exact mem_map_permJV_mkPair σ S (by decide) hfc hσa hσc
        · exact mem_map_permJV_mkPair σ S (by decide) hfd hσa hσd
      rw [hEq]; exact g52_3c_hc
    · -- fdeg S a = 2: a has 2 neighbors b, c, plus 1 third edge e3 not touching a!
      have hcard2 : (Finset.univ.filter fun j => faultAdj S a j).card = 2 := by
        rw [← fdeg_eq_card_nbrs]; exact ha2eq
      obtain ⟨b, c, hbc, hEq2⟩ := Finset.card_eq_two.mp hcard2
      have hfb : faultAdj S a b := (Finset.mem_filter.mp (by rw [hEq2]; simp)).2
      have hfc : faultAdj S a c := (Finset.mem_filter.mp (by rw [hEq2]; simp)).2
      have hab : a ≠ b := hfb.1
      have hac : a ≠ c := hfc.1
      obtain ⟨d, hd⟩ := exists_fresh ({a, b, c} : Finset (Fin 5)) (by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; omega)
      have had : a ≠ d := fun h => hd (by simp [h])
      have hbd : b ≠ d := fun h => hd (by simp [h])
      have hcd : c ≠ d := fun h => hd (by simp [h])
      obtain ⟨e, he⟩ := exists_fresh ({a, b, c, d} : Finset (Fin 5)) (by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]; omega)
      have hae : a ≠ e := fun h => he (by simp [h])
      have hbe : b ≠ e := fun h => he (by simp [h])
      have hce : c ≠ e := fun h => he (by simp [h])
      have hde : d ≠ e := fun h => he (by simp [h])
      have huniv5 : ∀ z : Fin 5, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
        have hfull : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
            Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]
          simp
        intro z
        have : z ∈ ({a, b, c, d, e} : Finset (Fin 5)) := hfull.symm ▸ Finset.mem_univ z
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      have he3_pos : 0 < (S.filter fun v => a ∉ v.1).card := by
        have hcompl := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : JV 5 2 => a ∈ v.1)
        change fdeg S a + _ = S.card at hcompl
        omega
      obtain ⟨e3, he3⟩ := Finset.card_pos.mp he3_pos
      rcases Finset.mem_filter.mp he3 with ⟨he3S, ha_not_e3⟩
      obtain ⟨x, y, hxy, he3eq⟩ := Finset.card_eq_two.mp e3.2
      have hfxy : faultAdj S x y := ⟨hxy, (show (⟨{x, y}, Finset.card_pair hxy⟩ : JV 5 2) = e3 from Subtype.ext he3eq.symm) ▸ he3S⟩
      have hxa : x ≠ a := fun h => ha_not_e3 (by rw [he3eq, h]; simp)
      have hya : y ≠ a := fun h => ha_not_e3 (by rw [he3eq, h]; simp)
      have hpath : ∀ b' c' d' e' : Fin 5,
          a ≠ b' → a ≠ c' → a ≠ d' → a ≠ e' → b' ≠ c' → b' ≠ d' → b' ≠ e' → c' ≠ d' → c' ≠ e' → d' ≠ e' →
          faultAdj S a b' → faultAdj S a c' → faultAdj S b' d' →
          HamiltonConnected ((johnson 5 2).induce {v | v ∉ S}) := by
        intro b' c' d' e' h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hf1 hf2 hf3
        obtain ⟨σ, hσa, hσb, hσc, hσd, _⟩ := exists_perm5 a b' c' d' e' h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
        apply hamiltonConnected_of_perm σ S
        have hEq : S.map (permJV σ).toEmbedding = g52_3d_S := by
          refine map_permJV_eq_of_subset σ S g52_3d_S (by rw [hS3, g52_3d_S_card]) ?_
          intro z hz; simp only [g52_3d_S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_map_permJV_mkPair σ S (by decide) hf1 hσa hσb
          · exact mem_map_permJV_mkPair σ S (by decide) hf2 hσa hσc
          · exact mem_map_permJV_mkPair σ S (by decide) hf3 hσb hσd
        rw [hEq]; exact g52_3d_hc
      have htri3 : faultAdj S b c → HamiltonConnected ((johnson 5 2).induce {v | v ∉ S}) := by
        intro hfbc
        obtain ⟨σ, hσa, hσb, hσc, _, _⟩ := exists_perm5 a b c d e hab hac had hae hbc hbd hbe hcd hce hde
        apply hamiltonConnected_of_perm σ S
        have hEq : S.map (permJV σ).toEmbedding = g52_3a_S := by
          refine map_permJV_eq_of_subset σ S g52_3a_S (by rw [hS3, g52_3a_S_card]) ?_
          intro z hz; simp only [g52_3a_S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_map_permJV_mkPair σ S (by decide) hfb hσa hσb
          · exact mem_map_permJV_mkPair σ S (by decide) hfc hσa hσc
          · exact mem_map_permJV_mkPair σ S (by decide) hfbc hσb hσc
        rw [hEq]; exact g52_3a_hc
      have hdisj3 : faultAdj S d e → HamiltonConnected ((johnson 5 2).induce {v | v ∉ S}) := by
        intro hfde
        obtain ⟨σ, hσa, hσb, hσc, hσd, hσe⟩ := exists_perm5 a b c d e hab hac had hae hbc hbd hbe hcd hce hde
        apply hamiltonConnected_of_perm σ S
        have hEq : S.map (permJV σ).toEmbedding = g52_3b_S := by
          refine map_permJV_eq_of_subset σ S g52_3b_S (by rw [hS3, g52_3b_S_card]) ?_
          intro z hz; simp only [g52_3b_S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_map_permJV_mkPair σ S (by decide) hfb hσa hσb
          · exact mem_map_permJV_mkPair σ S (by decide) hfc hσa hσc
          · exact mem_map_permJV_mkPair σ S (by decide) hfde hσd hσe
        rw [hEq]; exact g52_3b_hc
      rcases huniv5 x with hx | hx | hx | hx | hx
      · exact absurd hx hxa
      · rcases huniv5 y with hy | hy | hy | hy | hy
        · exact absurd hy hya
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx, hy] at hfxy; exact htri3 hfxy
        · rw [hx, hy] at hfxy; exact hpath b c d e hab hac had hae hbc hbd hbe hcd hce hde hfb hfc hfxy
        · rw [hx, hy] at hfxy; exact hpath b c e d hab hac hae had hbc hbe hbd hce hcd hde.symm hfb hfc hfxy
      · rcases huniv5 y with hy | hy | hy | hy | hy
        · exact absurd hy hya
        · rw [hx, hy] at hfxy; exact htri3 (faultAdj_symm S hfxy)
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx, hy] at hfxy; exact hpath c b d e hac hab had hae hbc.symm hcd hce hbd hbe hde hfc hfb hfxy
        · rw [hx, hy] at hfxy; exact hpath c b e d hac hab hae had hbc.symm hce hcd hbe hbd hde.symm hfc hfb hfxy
      · rcases huniv5 y with hy | hy | hy | hy | hy
        · exact absurd hy hya
        · rw [hx, hy] at hfxy; exact hpath b c d e hab hac had hae hbc hbd hbe hcd hce hde hfb hfc (faultAdj_symm S hfxy)
        · rw [hx, hy] at hfxy; exact hpath c b d e hac hab had hae hbc.symm hcd hce hbd hbe hde hfc hfb (faultAdj_symm S hfxy)
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx, hy] at hfxy; exact hdisj3 hfxy
      · rcases huniv5 y with hy | hy | hy | hy | hy
        · exact absurd hy hya
        · rw [hx, hy] at hfxy; exact hpath b c e d hab hac hae had hbc hbe hbd hce hcd hde.symm hfb hfc (faultAdj_symm S hfxy)
        · rw [hx, hy] at hfxy; exact hpath c b e d hac hab hae had hbc.symm hce hcd hbe hbd hde.symm hfc hfb (faultAdj_symm S hfxy)
        · rw [hx, hy] at hfxy; exact hdisj3 (faultAdj_symm S hfxy)
        · exact absurd (hx.trans hy.symm) hxy

set_option maxHeartbeats 800000 in
/-- Base case `J(6, 2)` with `|S| ≤ 5`. -/
lemma hamiltonConnected_k2_6 (S : Finset (JV 6 2)) (hS : S.card ≤ 5) :
    HamiltonConnected ((johnson 6 2).induce {v | v ∉ S}) := by
  classical
  by_cases hgood : ∃ i : Fin 6, S.card - fdeg S i ≤ 3 ∧ 2 ≤ (healthyTris S i).card
  · obtain ⟨i, hdeg, htri⟩ := hgood
    exact hamiltonConnected_k2_of_vertex_two_tris S i htri fun S' hS' =>
      hamiltonConnected_k2_5 S' (by omega)
  push Not at hgood
  set req := S.card - 3
  have hbad_all : ∀ i : Fin 6, req ≤ fdeg S i → (healthyTris S i).card ≤ 1 := fun i hi => by
    have := hgood i (by omega); omega
  have hS5 : S.card = 5 := by
    by_contra hne5
    rcases (show S.card ≤ 3 ∨ S.card = 4 by omega) with hle3 | h4
    · -- S.card ≤ 3 => req = 0, average fdeg ≤ 1 => some i has fdeg ≤ 1 => b ≥ 4 => tris ≥ 6 - 3 = 3!
      have hex1 : ∃ i : Fin 6, fdeg S i ≤ 1 := by
        by_contra hall; push Not at hall
        have h12 : 12 ≤ ∑ i : Fin 6, fdeg S i := by
          calc 12 = ∑ _i : Fin 6, 2 := by simp
            _ ≤ ∑ i : Fin 6, fdeg S i := Finset.sum_le_sum fun i _ => by have := hall i; omega
        rw [sum_fdeg_eq_two_mul] at h12; omega
      obtain ⟨i, hi1⟩ := hex1
      have hnb := card_healthyNbrs S i
      have htri := card_healthyTris_add_faults S i
      have heB_le : (S.filter fun v => v.1 ⊆ healthyNbrs S i).card ≤ S.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hlt2 := hgood i (by omega)
      have hb4 : 4 ≤ (healthyNbrs S i).card := by omega
      have hch6 : 6 ≤ (healthyNbrs S i).card.choose 2 := by
        rcases (show (healthyNbrs S i).card = 4 ∨ (healthyNbrs S i).card = 5 by omega) with h | h <;> rw [h] <;> decide
      omega
    · -- S.card = 4 => req = 1; M = {v | 1 ≤ fdeg S v} has m ≥ 4 and min deg d ∈ {1, 2}!
      have hreq1 : req = 1 := by omega
      set M := Finset.univ.filter fun v : Fin 6 => 1 ≤ fdeg S v
      set m := M.card
      rcases degree_sum_bounds_M S 1 with ⟨hb1, _, _, hb4⟩
      change ∑ v ∈ M, fdeg S v ≤ 2 * S.card at hb1
      change 2 * S.card ≤ m * (m - 1) + 2 * (6 - m) * (1 - 1) at hb4
      have hm4 : 4 ≤ m := by
        by_contra hlt
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with hm | hm | hm | hm <;>
          (rw [hm] at hb4; omega)
      have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hiM, hi_min⟩ := M.exists_min_image (fdeg S) hM_ne
      set d := fdeg S i
      have hd1 : 1 ≤ d := (Finset.mem_filter.mp hiM).2
      have hmd : m * d ≤ 8 := by
        calc m * d = ∑ _v ∈ M, d := by simp [m]
          _ ≤ ∑ v ∈ M, fdeg S v := Finset.sum_le_sum fun v hv => hi_min v hv
          _ ≤ 2 * S.card := hb1
          _ = 8 := by omega
      have hd_le2 : d ≤ 2 := by
        by_contra h3
        have : 4 * 3 ≤ m * d := by nlinarith
        omega
      have hnb := card_healthyNbrs S i
      have htri := card_healthyTris_add_faults S i
      have hbad_i := hbad_all i (by omega)
      rcases (show d = 1 ∨ d = 2 by omega) with hd | hd
      · -- d = 1 => b = 4, choose 4 2 = 6, eB ≤ 3 => tris ≥ 3!
        have heB : (S.filter fun v => v.1 ⊆ healthyNbrs S i).card ≤ 3 := by
          have hsub : (S.filter fun v => v.1 ⊆ healthyNbrs S i) ⊆ S.filter fun v => i ∉ v.1 := by
            intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
            exact Finset.mem_filter.mpr ⟨hvS, fun hiv => (Finset.mem_erase.mp (Finset.mem_filter.mp (hvB hiv)).1).1 rfl⟩
          have hcompl := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : JV 6 2 => i ∈ v.1)
          have hle := Finset.card_le_card hsub
          have : (S.filter fun v => i ∈ v.1).card = d := rfl
          omega
        have : (healthyNbrs S i).card = 4 := by omega
        rw [this] at htri
        have : (4 : ℕ).choose 2 = 6 := rfl
        rw [this] at htri; omega
      · -- d = 2 => m = 4, b = 3, B ⊆ M (since fdeg ≥ 3 - 1 - 1 = 1), so insert i B = M; i's neighbor w ∉ M has fdeg = 0!
        have hm4eq : m = 4 := by
          by_contra hm5
          have hm5' : 5 ≤ m := by omega
          have : 5 * 2 ≤ m * d := by nlinarith
          omega
        have hMc4 : M.card = 4 := hm4eq
        have hb3 : (healthyNbrs S i).card = 3 := by omega
        have hBM : healthyNbrs S i ⊆ M := fun v hv =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := fdeg_ge_in_healthyNbrs S i v hv; omega⟩
        have hi_notB : i ∉ healthyNbrs S i := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hMeq : insert i (healthyNbrs S i) = M :=
          Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hiM, hBM⟩)
            (by rw [Finset.card_insert_of_notMem hi_notB, hb3, hMc4])
        have hpos : 0 < (Finset.univ.filter fun j => faultAdj S i j).card := by
          rw [← fdeg_eq_card_nbrs]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hfw : faultAdj S i w := (Finset.mem_filter.mp hw).2
        have hw_notM : w ∉ M := by
          rw [← hMeq, Finset.mem_insert, not_or]
          exact ⟨hfw.1.symm, fun h => (Finset.mem_filter.mp h).2 hfw⟩
        have hfw_pos : 1 ≤ fdeg S w := by
          rw [fdeg_eq_card_nbrs]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, faultAdj_symm S hfw⟩⟩
        exact hw_notM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw_pos⟩)
  have hreq2 : req = 2 := by omega
  have hgb : ∀ a b c d e g : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ g →
      b ≠ c → b ≠ d → b ≠ e → b ≠ g →
      c ≠ d → c ≠ e → c ≠ g → d ≠ e → d ≠ g → e ≠ g →
      faultAdj S a b → faultAdj S a c → faultAdj S b c → faultAdj S d e → faultAdj S d g →
      HamiltonConnected ((johnson 6 2).induce {v | v ∉ S}) := by
    intro a b c d e g h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hf1 hf2 hf3 hf4 hf5
    obtain ⟨σ, hσa, hσb, hσc, hσd, hσe, hσg⟩ :=
      exists_perm6 a b c d e g h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    apply hamiltonConnected_of_perm σ S
    have hEq : S.map (permJV σ).toEmbedding = g62_b_S := by
      refine map_permJV_eq_of_subset σ S g62_b_S (by rw [hS5, g62_b_S_card]) ?_
      intro z hz; simp only [g62_b_S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact mem_map_permJV_mkPair σ S (by decide) hf1 hσa hσb
      · exact mem_map_permJV_mkPair σ S (by decide) hf2 hσa hσc
      · exact mem_map_permJV_mkPair σ S (by decide) hf3 hσb hσc
      · exact mem_map_permJV_mkPair σ S (by decide) hf4 hσd hσe
      · exact mem_map_permJV_mkPair σ S (by decide) hf5 hσd hσg
    rw [hEq]; exact g62_b_hc
  have hgc : ∀ a b c d e g : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ g →
      b ≠ c → b ≠ d → b ≠ e → b ≠ g →
      c ≠ d → c ≠ e → c ≠ g → d ≠ e → d ≠ g → e ≠ g →
      faultAdj S a b → faultAdj S a c → faultAdj S a d → faultAdj S b e → faultAdj S b g →
      HamiltonConnected ((johnson 6 2).induce {v | v ∉ S}) := by
    intro a b c d e g h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hf1 hf2 hf3 hf4 hf5
    obtain ⟨σ, hσa, hσb, hσc, hσd, hσe, hσg⟩ :=
      exists_perm6 a b c d e g h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    apply hamiltonConnected_of_perm σ S
    have hEq : S.map (permJV σ).toEmbedding = g62_c_S := by
      refine map_permJV_eq_of_subset σ S g62_c_S (by rw [hS5, g62_c_S_card]) ?_
      intro z hz; simp only [g62_c_S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact mem_map_permJV_mkPair σ S (by decide) hf1 hσa hσb
      · exact mem_map_permJV_mkPair σ S (by decide) hf2 hσa hσc
      · exact mem_map_permJV_mkPair σ S (by decide) hf3 hσa hσd
      · exact mem_map_permJV_mkPair σ S (by decide) hf4 hσb hσe
      · exact mem_map_permJV_mkPair σ S (by decide) hf5 hσb hσg
    rw [hEq]; exact g62_c_hc
  set M := Finset.univ.filter fun v : Fin 6 => 2 ≤ fdeg S v
  set m := M.card
  set L := Finset.univ.filter fun v : Fin 6 => ¬ (2 ≤ fdeg S v)
  have hML : m + L.card = 6 := by
    simpa [m, M, L, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun v => 2 ≤ fdeg S v)
  have hM_ne : M.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum6 : ∑ i : Fin 6, fdeg S i ≤ 6 := by
      calc ∑ i : Fin 6, fdeg S i ≤ ∑ _i : Fin 6, 1 := Finset.sum_le_sum fun i _ => by
            have : i ∉ M := by rw [hne]; simp
            have : ¬ (2 ≤ fdeg S i) := fun h2 => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            omega
        _ = 6 := by simp
    rw [sum_fdeg_eq_two_mul, hS5] at hsum6; omega
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by
    have : 1 ≤ m := Finset.card_pos.mpr hM_ne; omega) with hm1 | hm2 | hm3
  · -- m = 1: unique vertex i with fdeg ≥ 2 must have fdeg S i = 5 (K_{1,5})!
    obtain ⟨i, hiM⟩ := Finset.card_pos.mp (by omega : 0 < m)
    have hMeq : M = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hiM, fun x hx => by
      by_contra hxi
      have : 2 ≤ m := by
        have hsub : ({i, x} : Finset (Fin 6)) ⊆ M := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl; exact hiM; exact hx
        calc 2 = ({i, x} : Finset (Fin 6)).card := (Finset.card_pair (Ne.symm hxi)).symm
          _ ≤ m := Finset.card_le_card hsub
      omega⟩
    have hfdeg5 : fdeg S i = 5 := by
      have hsum_er : ∑ v ∈ Finset.univ.erase i, fdeg S v ≤ 5 := by
        calc ∑ v ∈ Finset.univ.erase i, fdeg S v ≤ ∑ _v ∈ Finset.univ.erase i, 1 :=
              Finset.sum_le_sum fun v hv => by
                have hvM : v ∉ M := by rw [hMeq]; simp [(Finset.mem_erase.mp hv).1]
                have : ¬ (2 ≤ fdeg S v) := fun h2 => hvM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
                omega
          _ = 5 := by simp
      have htot := Finset.add_sum_erase Finset.univ (fdeg S) (Finset.mem_univ i)
      rw [sum_fdeg_eq_two_mul, hS5] at htot
      have hle5 : fdeg S i ≤ 5 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hS5.le
      omega
    let σ : Equiv.Perm (Fin 6) := Equiv.swap i (Fin.last 5)
    let S' : Finset (JV 6 2) := S.map (permJV σ).toEmbedding
    apply hamiltonConnected_of_perm σ S
    have hS'card : S'.card = 5 := by rw [Finset.card_map, hS5]
    have hS'_all_last : ∀ v ∈ S', Fin.last 5 ∈ v.1 := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨u, huS, rfl⟩
      have hiu : i ∈ u.1 := by
        have hEq : S.filter (fun w => i ∈ w.1) = S :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hS5]; exact hfdeg5.ge)
        have hu' : u ∈ S.filter (fun w => i ∈ w.1) := hEq.symm ▸ huS
        exact (Finset.mem_filter.mp hu').2
      exact Finset.mem_map.mpr ⟨i, hiu, by simp [σ]⟩
    have hS1_full : (sliceS1 (by omega : 1 ≤ 2) S').card = 5 := by
      rw [card_sliceS1_eq]
      have : S'.filter (fun v => Fin.last 5 ∈ v.1) = S' :=
        Finset.filter_true_of_mem hS'_all_last
      rw [this, hS'card]
    have hS1_univ : sliceS1 (by omega : 1 ≤ 2) S' = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [hS1_full, Finset.card_univ]
      have : Fintype.card (JV 5 (2 - 1)) = 5 := by decide
      omega
    have hnotlast : ∀ v : JV 6 2, v ∉ S' → Fin.last 5 ∉ v.1 := by
      intro v hv hlast
      obtain ⟨t, ht_eq⟩ := embed1_surj (by omega : 1 ≤ 2) v hlast
      have ht : t ∈ sliceS1 (by omega : 1 ≤ 2) S' := hS1_univ.symm ▸ Finset.mem_univ t
      exact hv (ht_eq ▸ (Finset.mem_filter.mp ht).2)
    have hnotS' : ∀ s : JV 5 2, embed0 s ∉ S' := fun s hs =>
      last_notMem_embed0 s (hS'_all_last _ hs)
    refine hamiltonConnected_of_iso (G := (johnson 5 2).induce {s | s ∉ (∅ : Finset (JV 5 2))}) ?_
      (hamiltonConnected_k2_5 ∅ (by simp))
    exact {
      toFun := fun s => ⟨embed0 s.1, hnotS' s.1⟩
      invFun := fun v => ⟨(embed0_surj v.1 (hnotlast v.1 v.2)).choose, by simp⟩
      left_inv := fun s => Subtype.ext (embed0.injective (embed0_surj (embed0 s.1) (hnotlast _ (hnotS' s.1))).choose_spec)
      right_inv := fun v => Subtype.ext (embed0_surj v.1 (hnotlast v.1 v.2)).choose_spec
      map_rel_iff' := by
        intro s₁ s₂
        exact adj_embed0_iff s₁.1 s₂.1
    }
  · -- m = 2: M = {a, b} => eM = 1, eML = 4, eL = 0 => double star g62_c_S!
    have hMc2 : M.card = 2 := hm2
    obtain ⟨a, b, hab, hMeq⟩ := Finset.card_eq_two.mp hm2
    have haM : a ∈ M := by rw [hMeq]; simp
    have hbM : b ∈ M := by rw [hMeq]; simp
    have hsumL_le : ∑ v ∈ L, fdeg S v ≤ 4 := by
      calc ∑ v ∈ L, fdeg S v ≤ ∑ _v ∈ L, 1 := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega
        _ = L.card := by simp
        _ = 4 := by omega
    have hsum_all : ∑ v ∈ M, fdeg S v + ∑ v ∈ L, fdeg S v = 10 := by
      have hdisj : Disjoint M L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : M ∪ L = Finset.univ := by
        ext x; simp only [Finset.mem_union, M, L, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em _
      rw [← Finset.sum_union hdisj, hunion, sum_fdeg_eq_two_mul, hS5]
    have hsumM_eq : ∑ v ∈ M, fdeg S v = fdeg S a + fdeg S b := by
      rw [hMeq, Finset.sum_pair hab]
    have hsumM_decomp := sum_fdeg_subset_eq S M
    set eM := (S.filter fun v => v.1 ⊆ M).card
    set eML := (S.filter fun v => (v.1 ∩ M).card = 1).card
    have heM_le : eM ≤ 1 := by
      have := card_edges_in_subset_le_choose S M
      rw [hMc2] at this; exact this
    have heML_le : eML ≤ 4 := by
      have hsumL_decomp := sum_fdeg_subset_eq S L
      have heq : (S.filter fun v => (v.1 ∩ M).card = 1) = (S.filter fun v => (v.1 ∩ L).card = 1) := by
        ext v; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
        have hdisj : Disjoint (v.1 ∩ M) (v.1 ∩ L) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have hunion : (v.1 ∩ M) ∪ (v.1 ∩ L) = v.1 := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, M, L, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, v.2])
        omega
      rw [← heq] at hsumL_decomp
      omega
    have heM1 : eM = 1 := by omega
    have heML4 : eML = 4 := by omega
    have hsumL4 : ∑ v ∈ L, fdeg S v = 4 := by omega
    have hsumM6 : fdeg S a + fdeg S b = 6 := by omega
    have heL0 : (S.filter fun v => v.1 ⊆ L).card = 0 := by
      have hsumL_decomp := sum_fdeg_subset_eq S L
      have heq : (S.filter fun v => (v.1 ∩ M).card = 1) = (S.filter fun v => (v.1 ∩ L).card = 1) := by
        ext v; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
        have hdisj : Disjoint (v.1 ∩ M) (v.1 ∩ L) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have hunion : (v.1 ∩ M) ∪ (v.1 ∩ L) = v.1 := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, M, L, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, v.2])
        omega
      rw [← heq] at hsumL_decomp
      omega
    have hfab : faultAdj S a b := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < eM)
      rcases Finset.mem_filter.mp hv with ⟨hvS, hvM⟩
      have hveq : v.1 = {a, b} := Finset.eq_of_subset_of_card_le (by rwa [← hMeq]) (by rw [Finset.card_pair hab, v.2])
      exact ⟨hab, (show (⟨{a, b}, Finset.card_pair hab⟩ : JV 6 2) = v from Subtype.ext hveq.symm) ▸ hvS⟩
    have hfa3 : fdeg S a = 3 := by
      have h2a : 2 ≤ fdeg S a := (Finset.mem_filter.mp haM).2
      have h2b : 2 ≤ fdeg S b := (Finset.mem_filter.mp hbM).2
      have hne2 : ∀ x ∈ M, fdeg S x ≠ 2 := by
        intro x hxM hfx2
        have hxB_sub_L : healthyNbrs S x ⊆ L := by
          intro y hyB
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => ?_⟩
          have hyM : y ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hyx : y ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).1
          rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hxM hyM
          rcases hxM with rfl | rfl <;> rcases hyM with rfl | rfl
          · exact hyx rfl
          · exact (Finset.mem_filter.mp hyB).2 hfab
          · exact (Finset.mem_filter.mp hyB).2 (faultAdj_symm S hfab)
          · exact hyx rfl
        have heB0 : (S.filter fun v => v.1 ⊆ healthyNbrs S x).card = 0 := by
          have hle : (S.filter fun v => v.1 ⊆ healthyNbrs S x).card ≤ (S.filter fun v => v.1 ⊆ L).card :=
            Finset.card_le_card fun v hv => by
              rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
              exact Finset.mem_filter.mpr ⟨hvS, hvB.trans hxB_sub_L⟩
          omega
        have hnb := card_healthyNbrs S x
        have htri := card_healthyTris_add_faults S x
        have hbad := hbad_all x (by omega)
        have : (healthyNbrs S x).card = 3 := by omega
        rw [this, heB0] at htri
        have : (3 : ℕ).choose 2 = 3 := rfl
        rw [this] at htri; omega
      have hne_a := hne2 a haM
      have hne_b := hne2 b hbM
      omega
    have hfb3 : fdeg S b = 3 := by omega
    have hfa_L : ((Finset.univ.filter fun j => faultAdj S a j).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab⟩), ← fdeg_eq_card_nbrs, hfa3]
    obtain ⟨c, d, hcd, hEq_a⟩ := Finset.card_eq_two.mp hfa_L
    have hfb_L : ((Finset.univ.filter fun j => faultAdj S b j).erase a).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, faultAdj_symm S hfab⟩), ← fdeg_eq_card_nbrs, hfb3]
    obtain ⟨e, g, heg, hEq_b⟩ := Finset.card_eq_two.mp hfb_L
    have hfc : faultAdj S a c := (Finset.mem_filter.mp (Finset.mem_erase.mp (by rw [hEq_a]; simp)).2).2
    have hfd : faultAdj S a d := (Finset.mem_filter.mp (Finset.mem_erase.mp (by rw [hEq_a]; simp)).2).2
    have hfe : faultAdj S b e := (Finset.mem_filter.mp (Finset.mem_erase.mp (by rw [hEq_b]; simp)).2).2
    have hfg : faultAdj S b g := (Finset.mem_filter.mp (Finset.mem_erase.mp (by rw [hEq_b]; simp)).2).2
    have hbc : b ≠ c := (Finset.mem_erase.mp (by rw [hEq_a]; simp)).1.symm
    have hbd : b ≠ d := (Finset.mem_erase.mp (by rw [hEq_a]; simp)).1.symm
    have hae : a ≠ e := (Finset.mem_erase.mp (by rw [hEq_b]; simp)).1.symm
    have hag : a ≠ g := (Finset.mem_erase.mp (by rw [hEq_b]; simp)).1.symm
    have hnot_common : ∀ x : Fin 6, faultAdj S a x → faultAdj S b x → False := by
      intro x hax hbx
      have h2 : 2 ≤ fdeg S x := by
        rw [fdeg_eq_card_nbrs]
        have hsub : ({a, b} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j => faultAdj S x j := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, faultAdj_symm S hax⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, faultAdj_symm S hbx⟩
        calc 2 = ({a, b} : Finset (Fin 6)).card := (Finset.card_pair hab).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hxM
      rcases hxM with hxa | hxb
      · rw [hxa] at hax; exact faultAdj_irrefl S a hax
      · rw [hxb] at hbx; exact faultAdj_irrefl S b hbx
    exact hgc a b c d e g hab hfc.1 hfd.1 hae hag hbc hbd hfe.1 hfg.1 hcd
      (fun h => hnot_common c hfc (h ▸ hfe)) (fun h => hnot_common c hfc (h ▸ hfg))
      (fun h => hnot_common d hfd (h ▸ hfe)) (fun h => hnot_common d hfd (h ▸ hfg)) heg
      hfab hfc hfd hfe hfg
  · -- 3 ≤ m: min deg d in M must be 2! (If d ≥ 3, m = 3, ∑_M ≥ 9 => 2*eM + eML ≥ 9 with eM ≤ 3, eM + eML ≤ 5 -> impossible!)
    obtain ⟨i, hiM, hi_min⟩ := M.exists_min_image (fdeg S) hM_ne
    set d := fdeg S i
    have hd_ge2 : 2 ≤ d := (Finset.mem_filter.mp hiM).2
    have hd2 : d = 2 := by
      by_contra hne2
      have hd3 : 3 ≤ d := by omega
      rcases degree_sum_bounds_M S 2 with ⟨hb1, _, hb3, _⟩
      change ∑ v ∈ M, fdeg S v ≤ 2 * S.card at hb1
      change 2 * (∑ v ∈ M, fdeg S v) ≤ m * (m - 1) + 2 * S.card at hb3
      have hmd : m * d ≤ ∑ v ∈ M, fdeg S v := by
        calc m * d = ∑ _v ∈ M, d := by simp [m]
          _ ≤ ∑ v ∈ M, fdeg S v := Finset.sum_le_sum fun v hv => hi_min v hv
      have hm3eq : m = 3 := by
        by_contra hm4
        have hm4' : 4 ≤ m := by omega
        have : 4 * 3 ≤ m * d := by nlinarith
        omega
      rw [hm3eq, hS5] at hb3
      rw [hm3eq] at hmd
      omega
    have hnb_i : (healthyNbrs S i).card = 3 := by
      have := card_healthyNbrs S i; omega
    have hfn_i : (Finset.univ.filter fun j => faultAdj S i j).card = 2 := by
      rw [← fdeg_eq_card_nbrs]; exact hd2
    obtain ⟨u, v, huv, hEq_uv⟩ := Finset.card_eq_two.mp hfn_i
    obtain ⟨x, y, z, hxy, hxz, hyz, hEq_B⟩ := Finset.card_eq_three.mp hnb_i
    have hfiu : faultAdj S i u := (Finset.mem_filter.mp (by rw [hEq_uv]; simp)).2
    have hfiv : faultAdj S i v := (Finset.mem_filter.mp (by rw [hEq_uv]; simp)).2
    have hxB : x ∈ healthyNbrs S i := by rw [hEq_B]; simp
    have hyB : y ∈ healthyNbrs S i := by rw [hEq_B]; simp
    have hzB : z ∈ healthyNbrs S i := by rw [hEq_B]; simp
    have hiu : i ≠ u := hfiu.1
    have hiv : i ≠ v := hfiv.1
    have hix : i ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1.symm
    have hiy : i ≠ y := (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).1.symm
    have hiz : i ≠ z := (Finset.mem_erase.mp (Finset.mem_filter.mp hzB).1).1.symm
    have hux : u ≠ x := fun h => (Finset.mem_filter.mp hxB).2 (h ▸ hfiu)
    have huy : u ≠ y := fun h => (Finset.mem_filter.mp hyB).2 (h ▸ hfiu)
    have huz : u ≠ z := fun h => (Finset.mem_filter.mp hzB).2 (h ▸ hfiu)
    have hvx : v ≠ x := fun h => (Finset.mem_filter.mp hxB).2 (h ▸ hfiv)
    have hvy : v ≠ y := fun h => (Finset.mem_filter.mp hyB).2 (h ▸ hfiv)
    have hvz : v ≠ z := fun h => (Finset.mem_filter.mp hzB).2 (h ▸ hfiv)
    have huniv6 : ∀ w : Fin 6, w = i ∨ w = u ∨ w = v ∨ w = x ∨ w = y ∨ w = z := by
      have hfull : ({i, u, v, x, y, z} : Finset (Fin 6)) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_insert_of_notMem (by simp [hiu, hiv, hix, hiy, hiz]),
          Finset.card_insert_of_notMem (by simp [huv, hux, huy, huz]),
          Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
        simp
      intro w
      have : w ∈ ({i, u, v, x, y, z} : Finset (Fin 6)) := hfull.symm ▸ Finset.mem_univ w
      simpa [Finset.mem_insert, Finset.mem_singleton] using this
    have heB_ge2 : 2 ≤ (S.filter fun e => e.1 ⊆ healthyNbrs S i).card := by
      have htri := card_healthyTris_add_faults S i
      have hbad := hbad_all i (by omega)
      rw [hnb_i] at htri
      have : (3 : ℕ).choose 2 = 3 := rfl
      rw [this] at htri; omega
    have heB_le3 : (S.filter fun e => e.1 ⊆ healthyNbrs S i).card ≤ 3 := by
      have := card_edges_in_subset_le_choose S (healthyNbrs S i)
      rw [hnb_i] at this; exact this
    by_cases hB3 : (S.filter fun e => e.1 ⊆ healthyNbrs S i).card = 3
    · have hB_all : ∀ a' b' : Fin 6, a' ∈ healthyNbrs S i → b' ∈ healthyNbrs S i → a' ≠ b' → faultAdj S a' b' := by
        intro a' b' ha' hb' hab'
        by_contra hnotf
        have htri_mem : (⟨{a', b'}, Finset.card_pair hab'⟩ : JV 6 2) ∈ healthyTris S i := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun hm => hnotf ⟨hab', hm⟩⟩
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact ha'; exact hb'
        have hpos : 0 < (healthyTris S i).card := Finset.card_pos.mpr ⟨_, htri_mem⟩
        have htri := card_healthyTris_add_faults S i
        rw [hnb_i] at htri
        have : (3 : ℕ).choose 2 = 3 := rfl
        rw [this] at htri; omega
      exact hgb x y z i u v hxy hxz hix.symm hux.symm hvx.symm hyz hiy.symm huy.symm hvy.symm
        hiz.symm huz.symm hvz.symm hiu hiv huv
        (hB_all x y hxB hyB hxy) (hB_all x z hxB hzB hxz) (hB_all y z hyB hzB hyz) hfiu hfiv
    · -- eB = 2: so exactly 2 of {xy, xz, yz} are in S! Say center p ∈ B is adj to q, r ∈ B, with ¬ faultAdj S q r!
      have heB2 : (S.filter fun e => e.1 ⊆ healthyNbrs S i).card = 2 := by omega
      have hne_jv : ∀ (a₁ b₁ a₂ b₂ : Fin 6) (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂),
          (a₁ ≠ a₂ ∧ a₁ ≠ b₂) ∨ (b₁ ≠ a₂ ∧ b₁ ≠ b₂) →
          (⟨{a₁, b₁}, Finset.card_pair h1⟩ : JV 6 2) ≠ ⟨{a₂, b₂}, Finset.card_pair h2⟩ := by
        intro a₁ b₁ a₂ b₂ h1 h2 hdiff heq
        have hset : ({a₁, b₁} : Finset (Fin 6)) = {a₂, b₂} := congrArg Subtype.val heq
        rcases hdiff with ⟨h11, h12⟩ | ⟨h21, h22⟩
        · have : a₁ ∈ ({a₂, b₂} : Finset (Fin 6)) := hset ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim h11 h12
        · have : b₁ ∈ ({a₂, b₂} : Finset (Fin 6)) := hset ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim h21 h22
      have hP3 : ∃ p q r : Fin 6,
          ({p, q, r} : Finset (Fin 6)) = healthyNbrs S i ∧
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          faultAdj S p q ∧ faultAdj S p r ∧ ¬ faultAdj S q r := by
        by_cases h1 : faultAdj S x y <;> by_cases h2 : faultAdj S x z <;> by_cases h3 : faultAdj S y z
        · -- All 3 in S -> eB ≥ 3, contradiction!
          exfalso
          have hsub : ({⟨{x, y}, Finset.card_pair hxy⟩, ⟨{x, z}, Finset.card_pair hxz⟩,
              ⟨{y, z}, Finset.card_pair hyz⟩} : Finset (JV 6 2)) ⊆ S.filter fun e => e.1 ⊆ healthyNbrs S i := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨h1.2, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hyB⟩
            · exact Finset.mem_filter.mpr ⟨h2.2, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hzB⟩
            · exact Finset.mem_filter.mpr ⟨h3.2, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hyB; exact hzB⟩
          have hne12 := hne_jv x y x z hxy hxz (Or.inr ⟨hxy.symm, hyz⟩)
          have hne13 := hne_jv x y y z hxy hyz (Or.inl ⟨hxy, hxz⟩)
          have hne23 := hne_jv x z y z hxz hyz (Or.inl ⟨hxy, hxz⟩)
          have h3le := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23] at h3le
          omega
        · exact ⟨x, y, z, hEq_B.symm, hxy, hxz, hyz, h1, h2, h3⟩
        · exact ⟨y, x, z, by rw [hEq_B]; ext w; simp; tauto, hxy.symm, hyz, hxz, faultAdj_symm S h1, h3, h2⟩
        · exfalso
          have hsub : ({⟨{x, z}, Finset.card_pair hxz⟩, ⟨{y, z}, Finset.card_pair hyz⟩} : Finset (JV 6 2)) ⊆ healthyTris S i := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hzB, fun hm => h2 ⟨hxz, hm⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hyB; exact hzB, fun hm => h3 ⟨hyz, hm⟩⟩
          have hne := hne_jv x z y z hxz hyz (Or.inl ⟨hxy, hxz⟩)
          have h2le := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at h2le
          have := hbad_all i (by omega); omega
        · exact ⟨z, x, y, by rw [hEq_B]; ext w; simp; tauto, hxz.symm, hyz.symm, hxy, faultAdj_symm S h2, faultAdj_symm S h3, h1⟩
        · exfalso
          have hsub : ({⟨{x, y}, Finset.card_pair hxy⟩, ⟨{y, z}, Finset.card_pair hyz⟩} : Finset (JV 6 2)) ⊆ healthyTris S i := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hyB, fun hm => h1 ⟨hxy, hm⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hyB; exact hzB, fun hm => h3 ⟨hyz, hm⟩⟩
          have hne := hne_jv x y y z hxy hyz (Or.inl ⟨hxy, hxz⟩)
          have h2le := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at h2le
          have := hbad_all i (by omega); omega
        · exfalso
          have hsub : ({⟨{x, y}, Finset.card_pair hxy⟩, ⟨{x, z}, Finset.card_pair hxz⟩} : Finset (JV 6 2)) ⊆ healthyTris S i := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hyB, fun hm => h1 ⟨hxy, hm⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hzB, fun hm => h2 ⟨hxz, hm⟩⟩
          have hne := hne_jv x y x z hxy hxz (Or.inr ⟨hxy.symm, hyz⟩)
          have h2le := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at h2le
          have := hbad_all i (by omega); omega
        · exfalso
          have hsub : ({⟨{x, y}, Finset.card_pair hxy⟩, ⟨{x, z}, Finset.card_pair hxz⟩} : Finset (JV 6 2)) ⊆ healthyTris S i := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hyB, fun hm => h1 ⟨hxy, hm⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxB; exact hzB, fun hm => h2 ⟨hxz, hm⟩⟩
          have hne := hne_jv x y x z hxy hxz (Or.inr ⟨hxy.symm, hyz⟩)
          have h2le := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at h2le
          have := hbad_all i (by omega); omega
      obtain ⟨p, q, r, hpqr_eq, hpq, hpr, hqr, hfpq, hfpr, hnot_qr⟩ := hP3
      have hpB : p ∈ healthyNbrs S i := hpqr_eq ▸ by simp
      have hqB : q ∈ healthyNbrs S i := hpqr_eq ▸ by simp
      have hrB : r ∈ healthyNbrs S i := hpqr_eq ▸ by simp
      have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hpB).1).1.symm
      have hiq : i ≠ q := (Finset.mem_erase.mp (Finset.mem_filter.mp hqB).1).1.symm
      have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hrB).1).1.symm
      have hup : u ≠ p := fun h => (Finset.mem_filter.mp hpB).2 (h ▸ hfiu)
      have huq : u ≠ q := fun h => (Finset.mem_filter.mp hqB).2 (h ▸ hfiu)
      have hur : u ≠ r := fun h => (Finset.mem_filter.mp hrB).2 (h ▸ hfiu)
      have hvp : v ≠ p := fun h => (Finset.mem_filter.mp hpB).2 (h ▸ hfiv)
      have hvq : v ≠ q := fun h => (Finset.mem_filter.mp hqB).2 (h ▸ hfiv)
      have hvr : v ≠ r := fun h => (Finset.mem_filter.mp hrB).2 (h ▸ hfiv)
      by_cases hfuv : faultAdj S u v
      · exact hgb i u v p q r hiu hiv hip hiq hir huv hup huq hur hvp hvq hvr hpq hpr hqr
          hfiu hfiv hfuv hfpq hfpr
      · -- Otherwise, the 5th edge e5 connects {u, v} to {p, q, r}!
        let e_iu : JV 6 2 := ⟨{i, u}, Finset.card_pair hiu⟩
        let e_iv : JV 6 2 := ⟨{i, v}, Finset.card_pair hiv⟩
        let e_pq : JV 6 2 := ⟨{p, q}, Finset.card_pair hpq⟩
        let e_pr : JV 6 2 := ⟨{p, r}, Finset.card_pair hpr⟩
        let S4 : Finset (JV 6 2) := {e_iu, e_iv, e_pq, e_pr}
        have hS4_sub : S4 ⊆ S := by
          intro e he; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact hfiu.2
          · exact hfiv.2
          · exact hfpq.2
          · exact hfpr.2
        have hS4_card : S4.card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
          · exact hne_jv p q p r hpq hpr (Or.inr ⟨hpq.symm, hqr⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_jv i v p q hiv hpq (Or.inl ⟨hip, hiq⟩), hne_jv i v p r hiv hpr (Or.inl ⟨hip, hir⟩)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_jv i u i v hiu hiv (Or.inr ⟨hiu.symm, huv⟩),
              hne_jv i u p q hiu hpq (Or.inl ⟨hip, hiq⟩), hne_jv i u p r hiu hpr (Or.inl ⟨hip, hir⟩)⟩
        have hdiff_pos : 0 < (S \ S4).card := by
          rw [Finset.card_sdiff_of_subset hS4_sub, hS5, hS4_card]; omega
        obtain ⟨e5, he5⟩ := Finset.card_pos.mp hdiff_pos
        rcases Finset.mem_sdiff.mp he5 with ⟨he5S, he5_notS4⟩
        have hS_eq : S = insert e5 S4 := by
          apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨he5S, hS4_sub⟩) ?_).symm
          rw [Finset.card_insert_of_notMem he5_notS4, hS4_card, hS5]
        have hi_not_e5 : i ∉ e5.1 := by
          intro hie5
          have hsub3 : ({e_iu, e_iv, e5} : Finset (JV 6 2)) ⊆ S.filter fun e => i ∈ e.1 := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hfiu.2, by simp [e_iu]⟩
            · exact Finset.mem_filter.mpr ⟨hfiv.2, by simp [e_iv]⟩
            · exact Finset.mem_filter.mpr ⟨he5S, hie5⟩
          have hne_iu_iv : e_iu ≠ e_iv := hne_jv i u i v hiu hiv (Or.inr ⟨hiu.symm, huv⟩)
          have hne_iu_5 : e_iu ≠ e5 := fun h => he5_notS4 (h ▸ by simp [S4])
          have hne_iv_5 : e_iv ≠ e5 := fun h => he5_notS4 (h ▸ by simp [S4])
          have h3 := Finset.card_le_card hsub3
          rw [Finset.card_insert_of_notMem (by simp [hne_iu_iv, hne_iu_5]), Finset.card_pair hne_iv_5] at h3
          change 3 ≤ fdeg S i at h3; omega
        obtain ⟨a5, b5, hab5, he5eq⟩ := Finset.card_eq_two.mp e5.2
        have hfa5b5 : faultAdj S a5 b5 :=
          ⟨hab5, (show (⟨{a5, b5}, Finset.card_pair hab5⟩ : JV 6 2) = e5 from Subtype.ext he5eq.symm) ▸ he5S⟩
        have hnot_f : ∀ w₁ w₂ : Fin 6, w₁ ≠ w₂ →
            ({w₁, w₂} : Finset (Fin 6)) ≠ {i, u} →
            ({w₁, w₂} : Finset (Fin 6)) ≠ {i, v} →
            ({w₁, w₂} : Finset (Fin 6)) ≠ {p, q} →
            ({w₁, w₂} : Finset (Fin 6)) ≠ {p, r} →
            ({w₁, w₂} : Finset (Fin 6)) ≠ {a5, b5} →
            ¬ faultAdj S w₁ w₂ := by
          intro w₁ w₂ hw12 h1 h2 h3 h4 h5 ⟨_, hm⟩
          rw [hS_eq] at hm
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm | hm | hm
          · exact h5 ((congrArg Subtype.val hm).trans he5eq)
          · exact h1 (congrArg Subtype.val hm)
          · exact h2 (congrArg Subtype.val hm)
          · exact h3 (congrArg Subtype.val hm)
          · exact h4 (congrArg Subtype.val hm)
        have hcontra_tri : ∀ (c t₁ t₂ t₃ : Fin 6),
            2 ≤ fdeg S c →
            c ≠ t₁ → c ≠ t₂ → c ≠ t₃ → t₁ ≠ t₂ → t₂ ≠ t₃ → t₁ ≠ t₃ →
            ¬ faultAdj S c t₁ → ¬ faultAdj S c t₂ → ¬ faultAdj S c t₃ →
            ¬ faultAdj S t₁ t₂ → ¬ faultAdj S t₂ t₃ → False := by
          intro c t₁ t₂ t₃ hfc2 hct1 hct2 hct3 ht12 ht23 ht13 hnt1 hnt2 hnt3 hne12 hne23
          have ht1B : t₁ ∈ healthyNbrs S c := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hct1.symm, Finset.mem_univ _⟩, hnt1⟩
          have ht2B : t₂ ∈ healthyNbrs S c := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hct2.symm, Finset.mem_univ _⟩, hnt2⟩
          have ht3B : t₃ ∈ healthyNbrs S c := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hct3.symm, Finset.mem_univ _⟩, hnt3⟩
          have hsub : ({⟨{t₁, t₂}, Finset.card_pair ht12⟩, ⟨{t₂, t₃}, Finset.card_pair ht23⟩} : Finset (JV 6 2)) ⊆ healthyTris S c := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact ht1B; exact ht2B, fun hm => hne12 ⟨ht12, hm⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact ht2B; exact ht3B, fun hm => hne23 ⟨ht23, hm⟩⟩
          have hne_t := hne_jv t₁ t₂ t₂ t₃ ht12 ht23 (Or.inl ⟨ht12, ht13⟩)
          have h2le := Finset.card_le_card hsub
          rw [Finset.card_pair hne_t] at h2le
          have := hbad_all c (by omega); omega
        have hpair_ne : ∀ w₁ w₂ w₃ w₄ : Fin 6, (w₁ ≠ w₃ ∧ w₁ ≠ w₄) ∨ (w₂ ≠ w₃ ∧ w₂ ≠ w₄) →
            ({w₁, w₂} : Finset (Fin 6)) ≠ {w₃, w₄} := by
          intro w₁ w₂ w₃ w₄ h hEq
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : w₁ ∈ ({w₃, w₄} : Finset (Fin 6)) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim h1 h2
          · have : w₂ ∈ ({w₃, w₄} : Finset (Fin 6)) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim h1 h2
        have hfdeg_ge2 : ∀ c n₁ n₂ : Fin 6, n₁ ≠ n₂ → faultAdj S c n₁ → faultAdj S c n₂ → 2 ≤ fdeg S c := by
          intro c n₁ n₂ hne hf1 hf2
          rw [fdeg_eq_card_nbrs]
          have hsub : ({n₁, n₂} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j => faultAdj S c j := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩
          calc 2 = ({n₁, n₂} : Finset (Fin 6)).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hsub
        have huniv_pqr : ∀ w : Fin 6, w = i ∨ w = u ∨ w = v ∨ w = p ∨ w = q ∨ w = r := by
          intro w
          rcases huniv6 w with hw | hw | hw | hw | hw | hw
          · exact Or.inl hw
          · exact Or.inr (Or.inl hw)
          · exact Or.inr (Or.inr (Or.inl hw))
          · have hmem : w ∈ ({p, q, r} : Finset (Fin 6)) := by rw [hpqr_eq, hw]; exact hxB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · have hmem : w ∈ ({p, q, r} : Finset (Fin 6)) := by rw [hpqr_eq, hw]; exact hyB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · have hmem : w ∈ ({p, q, r} : Finset (Fin 6)) := by rw [hpqr_eq, hw]; exact hzB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        have hcase_up : ∀ u' v' : Fin 6,
            ({u', v'} : Finset (Fin 6)) = {u, v} →
            ({a5, b5} : Finset (Fin 6)) = {u', p} → False := by
          intro u' v' huv' he5'
          have hmem_u' : u' ∈ ({u, v} : Finset (Fin 6)) := huv' ▸ by simp
          have hmem_v' : v' ∈ ({u, v} : Finset (Fin 6)) := huv' ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_u' hmem_v'
          have hu'v' : u' ≠ v' := by
            intro h; subst h
            have hc := congrArg Finset.card huv'
            rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair huv] at hc; omega
          have hiu' : i ≠ u' := by rcases hmem_u' with rfl | rfl; exact hiu; exact hiv
          have hu'p : u' ≠ p := by rcases hmem_u' with rfl | rfl; exact hup; exact hvp
          have hu'q : u' ≠ q := by rcases hmem_u' with rfl | rfl; exact huq; exact hvq
          have hu'r : u' ≠ r := by rcases hmem_u' with rfl | rfl; exact hur; exact hvr
          have hv'p : v' ≠ p := by rcases hmem_v' with rfl | rfl; exact hup; exact hvp
          have hv'q : v' ≠ q := by rcases hmem_v' with rfl | rfl; exact huq; exact hvq
          have hv'r : v' ≠ r := by rcases hmem_v' with rfl | rfl; exact hur; exact hvr
          have hfiu' : faultAdj S u' i := by
            rcases hmem_u' with rfl | rfl; exact faultAdj_symm S hfiu; exact faultAdj_symm S hfiv
          have hfu'p : faultAdj S u' p :=
            ⟨hu'p, (show (⟨{u', p}, Finset.card_pair hu'p⟩ : JV 6 2) = e5 from Subtype.ext (he5'.symm.trans he5eq.symm)) ▸ he5S⟩
          have hnf : ∀ w₁ w₂ : Fin 6, w₁ ≠ w₂ →
              ({w₁, w₂} : Finset (Fin 6)) ≠ {i, u} → ({w₁, w₂} : Finset (Fin 6)) ≠ {i, v} →
              ({w₁, w₂} : Finset (Fin 6)) ≠ {p, q} → ({w₁, w₂} : Finset (Fin 6)) ≠ {p, r} →
              ({w₁, w₂} : Finset (Fin 6)) ≠ {u', p} → ¬ faultAdj S w₁ w₂ :=
            fun w₁ w₂ h12 ha hb hc hd he => hnot_f w₁ w₂ h12 ha hb hc hd (he5'.symm ▸ he)
          exact hcontra_tri u' q r v' (hfdeg_ge2 u' i p hip hfiu' hfu'p)
            hu'q hu'r hu'v' hqr hv'r.symm hv'q.symm
            (hnf u' q hu'q (hpair_ne _ _ _ _ (Or.inr ⟨hiq.symm, huq.symm⟩)) (hpair_ne _ _ _ _ (Or.inr ⟨hiq.symm, hvq.symm⟩))
              (hpair_ne _ _ _ _ (Or.inl ⟨hu'p, hu'q⟩)) (hpair_ne _ _ _ _ (Or.inl ⟨hu'p, hu'r⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hu'q.symm, hpq.symm⟩)))
            (hnf u' r hu'r (hpair_ne _ _ _ _ (Or.inr ⟨hir.symm, hur.symm⟩)) (hpair_ne _ _ _ _ (Or.inr ⟨hir.symm, hvr.symm⟩))
              (hpair_ne _ _ _ _ (Or.inl ⟨hu'p, hu'q⟩)) (hpair_ne _ _ _ _ (Or.inl ⟨hu'p, hu'r⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hu'r.symm, hpr.symm⟩)))
            (hnf u' v' hu'v'
              (by intro hEq; have : i ∈ ({u', v'} : Finset (Fin 6)) := hEq ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with h | h; exact hiu' h; rcases hmem_v' with rfl | rfl; exact hiu h; exact hiv h)
              (by intro hEq; have : i ∈ ({u', v'} : Finset (Fin 6)) := hEq ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with h | h; exact hiu' h; rcases hmem_v' with rfl | rfl; exact hiu h; exact hiv h)
              (hpair_ne _ _ _ _ (Or.inl ⟨hu'p, hu'q⟩)) (hpair_ne _ _ _ _ (Or.inl ⟨hu'p, hu'r⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hu'v'.symm, hv'p⟩)))
            hnot_qr
            (hnf r v' hv'r.symm (hpair_ne _ _ _ _ (Or.inl ⟨hir.symm, hur.symm⟩)) (hpair_ne _ _ _ _ (Or.inl ⟨hir.symm, hvr.symm⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hv'p, hv'q⟩)) (hpair_ne _ _ _ _ (Or.inr ⟨hv'p, hv'r⟩))
              (hpair_ne _ _ _ _ (Or.inl ⟨hu'r.symm, hpr.symm⟩)))
        have hcase_uq : ∀ u' v' q' r' : Fin 6,
            ({u', v'} : Finset (Fin 6)) = {u, v} →
            ({q', r'} : Finset (Fin 6)) = {q, r} →
            ({a5, b5} : Finset (Fin 6)) = {u', q'} → False := by
          intro u' v' q' r' huv' hqr' he5'
          have hmem_u' : u' ∈ ({u, v} : Finset (Fin 6)) := huv' ▸ by simp
          have hmem_v' : v' ∈ ({u, v} : Finset (Fin 6)) := huv' ▸ by simp
          have hmem_q' : q' ∈ ({q, r} : Finset (Fin 6)) := hqr' ▸ by simp
          have hmem_r' : r' ∈ ({q, r} : Finset (Fin 6)) := hqr' ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_u' hmem_v' hmem_q' hmem_r'
          have hu'v' : u' ≠ v' := by
            intro h; subst h; have hc := congrArg Finset.card huv'
            rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair huv] at hc; omega
          have hq'r' : q' ≠ r' := by
            intro h; subst h; have hc := congrArg Finset.card hqr'
            rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hqr] at hc; omega
          have hiq' : i ≠ q' := by rcases hmem_q' with rfl | rfl; exact hiq; exact hir
          have hir' : i ≠ r' := by rcases hmem_r' with rfl | rfl; exact hiq; exact hir
          have hpq' : p ≠ q' := by rcases hmem_q' with rfl | rfl; exact hpq; exact hpr
          have hpr' : p ≠ r' := by rcases hmem_r' with rfl | rfl; exact hpq; exact hpr
          have hu'p : u' ≠ p := by rcases hmem_u' with rfl | rfl; exact hup; exact hvp
          have hv'p : v' ≠ p := by rcases hmem_v' with rfl | rfl; exact hup; exact hvp
          have hu'q' : u' ≠ q' := by rcases hmem_u' with rfl | rfl <;> rcases hmem_q' with rfl | rfl <;> assumption
          have hv'q' : v' ≠ q' := by rcases hmem_v' with rfl | rfl <;> rcases hmem_q' with rfl | rfl <;> assumption
          have hu'r' : u' ≠ r' := by rcases hmem_u' with rfl | rfl <;> rcases hmem_r' with rfl | rfl <;> assumption
          have hv'r' : v' ≠ r' := by rcases hmem_v' with rfl | rfl <;> rcases hmem_r' with rfl | rfl <;> assumption
          have hiv' : i ≠ v' := by rcases hmem_v' with rfl | rfl; exact hiu; exact hiv
          have hfq'p : faultAdj S q' p := by
            rcases hmem_q' with rfl | rfl; exact faultAdj_symm S hfpq; exact faultAdj_symm S hfpr
          have hfq'u' : faultAdj S q' u' :=
            ⟨hu'q'.symm, (show (⟨{q', u'}, Finset.card_pair hu'q'.symm⟩ : JV 6 2) = e5 from
              Subtype.ext ((Finset.pair_comm q' u').trans (he5'.symm.trans he5eq.symm))) ▸ he5S⟩
          have hnf : ∀ w₁ w₂ : Fin 6, w₁ ≠ w₂ →
              ({w₁, w₂} : Finset (Fin 6)) ≠ {i, u} → ({w₁, w₂} : Finset (Fin 6)) ≠ {i, v} →
              ({w₁, w₂} : Finset (Fin 6)) ≠ {p, q} → ({w₁, w₂} : Finset (Fin 6)) ≠ {p, r} →
              ({w₁, w₂} : Finset (Fin 6)) ≠ {u', q'} → ¬ faultAdj S w₁ w₂ :=
            fun w₁ w₂ h12 ha hb hc hd he => hnot_f w₁ w₂ h12 ha hb hc hd (he5'.symm ▸ he)
          have hnot_q'r' : ¬ faultAdj S q' r' := by
            rcases hmem_q' with rfl | rfl <;> rcases hmem_r' with rfl | rfl
            · exact absurd rfl hq'r'
            · exact hnot_qr
            · exact fun h => hnot_qr (faultAdj_symm S h)
            · exact absurd rfl hq'r'
          exact hcontra_tri q' i r' v' (hfdeg_ge2 q' p u' hu'p.symm hfq'p hfq'u')
            hiq'.symm hq'r' hv'q'.symm hir' hv'r'.symm hiv'
            (fun h => (Finset.mem_filter.mp (show q' ∈ healthyNbrs S i from by rcases hmem_q' with rfl | rfl; exact hqB; exact hrB)).2 (faultAdj_symm S h))
            hnot_q'r'
            (hnf q' v' hv'q'.symm
              (hpair_ne _ _ _ _ (Or.inl ⟨hiq'.symm, by rcases hmem_q' with rfl | rfl; exact huq.symm; exact hur.symm⟩))
              (hpair_ne _ _ _ _ (Or.inl ⟨hiq'.symm, by rcases hmem_q' with rfl | rfl; exact hvq.symm; exact hvr.symm⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hv'p, by rcases hmem_v' with rfl | rfl; exact huq; exact hvq⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hv'p, by rcases hmem_v' with rfl | rfl; exact hur; exact hvr⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hu'v'.symm, hv'q'⟩)))
            (fun h => (Finset.mem_filter.mp (show r' ∈ healthyNbrs S i from by rcases hmem_r' with rfl | rfl; exact hqB; exact hrB)).2 h)
            (hnf r' v' hv'r'.symm
              (hpair_ne _ _ _ _ (Or.inl ⟨hir'.symm, by rcases hmem_r' with rfl | rfl; exact huq.symm; exact hur.symm⟩))
              (hpair_ne _ _ _ _ (Or.inl ⟨hir'.symm, by rcases hmem_r' with rfl | rfl; exact hvq.symm; exact hvr.symm⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hv'p, by rcases hmem_v' with rfl | rfl; exact huq; exact hvq⟩))
              (hpair_ne _ _ _ _ (Or.inr ⟨hv'p, by rcases hmem_v' with rfl | rfl; exact hur; exact hvr⟩))
              (hpair_ne _ _ _ _ (Or.inl ⟨hu'r'.symm, hq'r'.symm⟩)))
        have ha5_ne_i : a5 ≠ i := fun h => hi_not_e5 (by rw [he5eq, h]; simp)
        have hb5_ne_i : b5 ≠ i := fun h => hi_not_e5 (by rw [he5eq, h]; simp)
        have hnot_pq_e5 : ({a5, b5} : Finset (Fin 6)) ≠ {p, q} := fun h =>
          he5_notS4 ((show e5 = e_pq from Subtype.ext (he5eq.trans h)) ▸ by simp [S4])
        have hnot_pr_e5 : ({a5, b5} : Finset (Fin 6)) ≠ {p, r} := fun h =>
          he5_notS4 ((show e5 = e_pr from Subtype.ext (he5eq.trans h)) ▸ by simp [S4])
        exfalso
        rcases huniv_pqr a5 with ha5 | ha5 | ha5 | ha5 | ha5 | ha5
        · exact ha5_ne_i ha5
        · rcases huniv_pqr b5 with hb5 | hb5 | hb5 | hb5 | hb5 | hb5
          · exact hb5_ne_i hb5
          · exact hab5 (ha5.trans hb5.symm)
          · rw [ha5, hb5] at hfa5b5; exact hfuv hfa5b5
          · exact hcase_up u v rfl (by rw [ha5, hb5])
          · exact hcase_uq u v q r rfl rfl (by rw [ha5, hb5])
          · exact hcase_uq u v r q rfl (Finset.pair_comm r q) (by rw [ha5, hb5])
        · rcases huniv_pqr b5 with hb5 | hb5 | hb5 | hb5 | hb5 | hb5
          · exact hb5_ne_i hb5
          · rw [ha5, hb5] at hfa5b5; exact hfuv (faultAdj_symm S hfa5b5)
          · exact hab5 (ha5.trans hb5.symm)
          · exact hcase_up v u (Finset.pair_comm v u) (by rw [ha5, hb5])
          · exact hcase_uq v u q r (Finset.pair_comm v u) rfl (by rw [ha5, hb5])
          · exact hcase_uq v u r q (Finset.pair_comm v u) (Finset.pair_comm r q) (by rw [ha5, hb5])
        · rcases huniv_pqr b5 with hb5 | hb5 | hb5 | hb5 | hb5 | hb5
          · exact hb5_ne_i hb5
          · exact hcase_up u v rfl (by rw [ha5, hb5, Finset.pair_comm])
          · exact hcase_up v u (Finset.pair_comm v u) (by rw [ha5, hb5, Finset.pair_comm])
          · exact hab5 (ha5.trans hb5.symm)
          · exact hnot_pq_e5 (by rw [ha5, hb5])
          · exact hnot_pr_e5 (by rw [ha5, hb5])
        · rcases huniv_pqr b5 with hb5 | hb5 | hb5 | hb5 | hb5 | hb5
          · exact hb5_ne_i hb5
          · exact hcase_uq u v q r rfl rfl (by rw [ha5, hb5, Finset.pair_comm])
          · exact hcase_uq v u q r (Finset.pair_comm v u) rfl (by rw [ha5, hb5, Finset.pair_comm])
          · exact hnot_pq_e5 (by rw [ha5, hb5, Finset.pair_comm])
          · exact hab5 (ha5.trans hb5.symm)
          · rw [ha5, hb5] at hfa5b5; exact hnot_qr hfa5b5
        · rcases huniv_pqr b5 with hb5 | hb5 | hb5 | hb5 | hb5 | hb5
          · exact hb5_ne_i hb5
          · exact hcase_uq u v r q rfl (Finset.pair_comm r q) (by rw [ha5, hb5, Finset.pair_comm])
          · exact hcase_uq v u r q (Finset.pair_comm v u) (Finset.pair_comm r q) (by rw [ha5, hb5, Finset.pair_comm])
          · exact hnot_pr_e5 (by rw [ha5, hb5, Finset.pair_comm])
          · rw [ha5, hb5] at hfa5b5; exact hnot_qr (faultAdj_symm S hfa5b5)
          · exact hab5 (ha5.trans hb5.symm)

/-- Complete rank `k = 2` theorem: for all `n ≥ 4` and `|S| < 2 * (n - 2) - 2`,
`J(n, 2) \ S` is Hamilton-connected! -/
lemma hamiltonConnected_k2 : ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (JV n 2),
    S.card < 2 * (n - 2) - 2 →
    HamiltonConnected ((johnson n 2).induce {v | v ∉ S}) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hn S hS
    rcases (show m + 1 = 4 ∨ m + 1 = 5 ∨ m + 1 = 6 ∨ 7 ≤ m + 1 by omega) with h4 | h5 | h6 | h7
    · have hm3 : m = 3 := by omega
      subst hm3; exact hamiltonConnected_k2_4 S (by omega)
    · have hm4 : m = 4 := by omega
      subst hm4; exact hamiltonConnected_k2_5 S (by omega)
    · have hm5 : m = 5 := by omega
      subst hm5; exact hamiltonConnected_k2_6 S (by omega)
    · obtain ⟨i, hdeg, htri⟩ := exists_two_tris_ge_seven h7 S (by omega)
      exact hamiltonConnected_k2_of_vertex_two_tris S i htri fun S' hS' =>
        ih (by omega) S' (by omega)

end Rank2BaseCases
section MiddleRankSplice

/-- Computable crossing degree of `s : JV n k` into `JV n (k - 1) \ S₁`. -/
def cdeg0 {n k : ℕ} (_hk : 1 ≤ k) (S₁ : Finset (JV n (k - 1))) (s : JV n k) : ℕ :=
  (Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ t.1 ⊆ s.1).card

/-- Computable crossing degree of `t : JV n (k - 1)` into `JV n k \ S₀`. -/
def cdeg1 {n k : ℕ} (_hk : 1 ≤ k) (S₀ : Finset (JV n k)) (t : JV n (k - 1)) : ℕ :=
  (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ t.1 ⊆ s.1).card

/-- Weighted bad-vertex count `2 * |B₀| + |B₁|` on the `0`-slice. -/
def bad0 {n k : ℕ} (hk : 1 ≤ k) (S₀ : Finset (JV n k)) (S₁ : Finset (JV n (k - 1))) : ℕ :=
  2 * (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 0).card +
  (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 1).card

/-- Weighted bad-vertex count `2 * |B₀'| + |B₁'|` on the `1`-slice. -/
def bad1 {n k : ℕ} (hk : 1 ≤ k) (S₀ : Finset (JV n k)) (S₁ : Finset (JV n (k - 1))) : ℕ :=
  2 * (Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 0).card +
  (Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 1).card

lemma bad0_le_empty {n k : ℕ} (hk : 1 ≤ k) (S₀ : Finset (JV n k)) (S₁ : Finset (JV n (k - 1))) :
    bad0 hk S₀ S₁ ≤ bad0 hk ∅ S₁ := by
  unfold bad0
  have h0 : (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 0).card ≤
      (Finset.univ.filter fun s : JV n k => s ∉ (∅ : Finset (JV n k)) ∧ cdeg0 hk S₁ s = 0).card :=
    Finset.card_le_card fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _, (Finset.mem_filter.mp hs).2.2⟩
  have h1 : (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 1).card ≤
      (Finset.univ.filter fun s : JV n k => s ∉ (∅ : Finset (JV n k)) ∧ cdeg0 hk S₁ s = 1).card :=
    Finset.card_le_card fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _, (Finset.mem_filter.mp hs).2.2⟩
  omega

/-- Exact computable `bad0` upper bounds for the 5 special certified slices. -/
lemma bad0_empty_g62_6a : bad0 (by omega : 1 ≤ 3) (∅ : Finset (JV 6 3)) g62_6a_S = 9 := by decide
lemma bad0_empty_g62_6b : bad0 (by omega : 1 ≤ 3) (∅ : Finset (JV 6 3)) g62_6b_S = 9 := by decide
lemma bad0_empty_g62_7 : bad0 (by omega : 1 ≤ 3) (∅ : Finset (JV 6 3)) g62_7_S = 12 := by decide
lemma bad0_empty_g52_4paw : bad0 (by omega : 1 ≤ 3) (∅ : Finset (JV 5 3)) g52_4paw_S = 4 := by decide
lemma bad0_empty_g52_4tri : bad0 (by omega : 1 ≤ 3) (∅ : Finset (JV 5 3)) g52_4tri_S = 2 := by decide

/-- Extend a permutation of `Fin n` to a permutation of `Fin (n + 1)` fixing `Fin.last n`. -/
def extendPermLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun x := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc) x
  invFun x := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc) x
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

@[simp] lemma extendPermLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPermLast σ (Fin.last n) = Fin.last n := by
  simp [extendPermLast]

@[simp] lemma extendPermLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermLast σ i.castSucc = (σ i).castSucc := by
  simp [extendPermLast]

lemma permJV_extendPermLast_embed0 {n k : ℕ} (σ : Equiv.Perm (Fin n)) (s : JV n k) :
    permJV (extendPermLast σ) (embed0 s) = embed0 (permJV σ s) := by
  apply Subtype.ext
  change (s.1.map Fin.castSuccEmb).map (extendPermLast σ).toEmbedding =
    (s.1.map σ.toEmbedding).map Fin.castSuccEmb
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨σ i, ⟨i, hi, rfl⟩, by simp⟩
  · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i.castSucc, ⟨i, hi, rfl⟩, by simp⟩

lemma permJV_extendPermLast_embed1 {n k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) (t : JV n (k - 1)) :
    permJV (extendPermLast σ) (embed1 hk t) = embed1 hk (permJV σ t) := by
  apply Subtype.ext
  change (insert (Fin.last n) (t.1.map Fin.castSuccEmb)).map (extendPermLast σ).toEmbedding =
    insert (Fin.last n) ((t.1.map σ.toEmbedding).map Fin.castSuccEmb)
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, rfl | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨σ i, ⟨i, hi, rfl⟩, by simp⟩
  · rintro (rfl | ⟨j, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨Fin.last n, Or.inl rfl, by simp⟩
    · exact ⟨i.castSucc, Or.inr ⟨i, hi, rfl⟩, by simp⟩

lemma sliceS0_extendPermLast {n k : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (JV (n + 1) k)) :
    sliceS0 (S.map (permJV (extendPermLast σ)).toEmbedding) =
      (sliceS0 S).map (permJV σ).toEmbedding := by
  ext s
  simp only [sliceS0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v, hvS, hv_eq⟩
    have hnotlast : Fin.last n ∉ v.1 := by
      intro hl
      have h1 : Fin.last n ∈ (permJV (extendPermLast σ) v).1 :=
        Finset.mem_map.mpr ⟨Fin.last n, hl, by simp⟩
      rw [hv_eq] at h1
      exact last_notMem_embed0 s h1
    obtain ⟨u, rfl⟩ := embed0_surj v hnotlast
    rw [permJV_extendPermLast_embed0] at hv_eq
    exact ⟨u, hvS, embed0.injective hv_eq⟩
  · rintro ⟨u, huS, rfl⟩
    exact ⟨embed0 u, huS, permJV_extendPermLast_embed0 σ u⟩

lemma sliceS1_extendPermLast {n k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) (S : Finset (JV (n + 1) k)) :
    sliceS1 hk (S.map (permJV (extendPermLast σ)).toEmbedding) =
      (sliceS1 hk S).map (permJV σ).toEmbedding := by
  ext t
  simp only [sliceS1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v, hvS, hv_eq⟩
    have hlast : Fin.last n ∈ v.1 := by
      by_contra hnl
      obtain ⟨u, rfl⟩ := embed0_surj v hnl
      rw [permJV_extendPermLast_embed0] at hv_eq
      exact last_notMem_embed0 (permJV σ u) (hv_eq ▸ last_mem_embed1 hk t)
    obtain ⟨u, rfl⟩ := embed1_surj hk v hlast
    rw [permJV_extendPermLast_embed1] at hv_eq
    exact ⟨u, hvS, (embed1 hk).injective hv_eq⟩
  · rintro ⟨u, huS, rfl⟩
    exact ⟨embed1 hk u, huS, permJV_extendPermLast_embed1 hk σ u⟩

lemma card_JV (n k : ℕ) : Fintype.card (JV n k) = n.choose k := by
  rw [← Finset.card_univ]
  have h1 : (Finset.univ : Finset (JV n k)).card = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, v.2⟩
    · intro u hu; rcases Finset.mem_powersetCard.mp hu with ⟨_, hc⟩
      exact ⟨⟨u, hc⟩, Finset.mem_univ _, rfl⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_subtype_notMem {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card ↑{v : α | v ∉ S} = Fintype.card α - S.card := by
  classical
  have h1 := Fintype.card_subtype_compl (p := fun v : α => v ∈ S)
  have h2 : Fintype.card {v : α // v ∈ S} = S.card := Fintype.card_coe S
  have h3 : Fintype.card ↑{v : α | v ∉ S} = Fintype.card {v : α // v ∉ S} := rfl
  omega

/-- Master coordinate-splicing lemma along `Fin.last n`: if both slices `V₀'` and `V₁'` are
Hamilton-connected and satisfy `bad0 + |S₀| + 1 < C(n, k)` and `bad1 + |S₁| + 1 < C(n, k - 1)`,
then `J(n + 1, k) \ S` is Hamilton-connected! -/
lemma hamiltonConnected_of_last_split {n k : ℕ} (hk : 1 ≤ k) (S : Finset (JV (n + 1) k))
    (h0 : HamiltonConnected ((johnson n k).induce {s | s ∉ sliceS0 S}))
    (h1 : HamiltonConnected ((johnson n (k - 1)).induce {t | t ∉ sliceS1 hk S}))
    (hbad0 : bad0 hk (sliceS0 S) (sliceS1 hk S) + (sliceS0 S).card + 1 < n.choose k)
    (hbad1 : bad1 hk (sliceS0 S) (sliceS1 hk S) + (sliceS1 hk S).card + 1 < n.choose (k - 1)) :
    HamiltonConnected ((johnson (n + 1) k).induce {v | v ∉ S}) := by
  classical
  let G := (johnson (n + 1) k).induce {v | v ∉ S}
  let P : {v : JV (n + 1) k // v ∉ S} → Prop := fun x => Fin.last n ∈ x.1.1
  let e0 := induceSlice0Iso S
  let e1 := induceSlice1Iso hk S
  have hP0_hc : HamiltonConnected (G.induce {x | ¬ P x}) := hamiltonConnected_of_iso e0.symm h0
  have hP1_hc : HamiltonConnected (G.induce {x | P x}) := hamiltonConnected_of_iso e1.symm h1
  have hadj_cross : ∀ (x : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x})
      (y : {x : {v : JV (n + 1) k // v ∉ S} // P x}),
      G.Adj x.1 y.1 ↔ (e1 y).1.1 ⊆ (e0 x).1.1 := by
    intro x y
    change (johnson (n + 1) k).Adj x.1.1 y.1.1 ↔ (e1 y).1.1 ⊆ (e0 x).1.1
    have hx : embed0 (e0 x).1 = x.1.1 := (embed0_surj x.1.1 x.2).choose_spec
    have hy : embed1 hk (e1 y).1 = y.1.1 := (embed1_surj hk y.1.1 y.2).choose_spec
    rw [← hx, ← hy, adj_embed0_embed1 hk]
  have hcdeg0_eq : ∀ x : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x},
      (Finset.univ.filter fun y : {x : {v : JV (n + 1) k // v ∉ S} // P x} => G.Adj x.1 y.1).card =
        cdeg0 hk (sliceS1 hk S) (e0 x).1 := by
    intro x
    unfold cdeg0
    refine Finset.card_bij (fun y _ => (e1 y).1) ?_ ?_ ?_
    · intro y hy
      have hadj : G.Adj x.1 y.1 := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e1 y).2, (hadj_cross x y).mp hadj⟩
    · intro y₁ _ y₂ _ heq
      exact e1.injective (Subtype.ext heq)
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨htnot, hsub⟩
      let y := e1.symm ⟨t, htnot⟩
      have hy_val : (e1 y).1 = t := congrArg Subtype.val (e1.apply_symm_apply ⟨t, htnot⟩)
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj_cross x y).mpr (hy_val.symm ▸ hsub)⟩, hy_val⟩
  have hcdeg1_eq : ∀ y : {x : {v : JV (n + 1) k // v ∉ S} // P x},
      (Finset.univ.filter fun x : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} => G.Adj y.1 x.1).card =
        cdeg1 hk (sliceS0 S) (e1 y).1 := by
    intro y
    unfold cdeg1
    refine Finset.card_bij (fun x _ => (e0 x).1) ?_ ?_ ?_
    · intro x hx
      have hadj : G.Adj x.1 y.1 := (Finset.mem_filter.mp hx).2.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e0 x).2, (hadj_cross x y).mp hadj⟩
    · intro x₁ _ x₂ _ heq
      exact e0.injective (Subtype.ext heq)
    · intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨hsnot, hsub⟩
      let x := e0.symm ⟨s, hsnot⟩
      have hx_val : (e0 x).1 = s := congrArg Subtype.val (e0.apply_symm_apply ⟨s, hsnot⟩)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hadj_cross x y).mpr (hx_val.symm ▸ hsub)).symm⟩, hx_val⟩
  have hbad0_eq : ∀ d : ℕ,
      (Finset.univ.filter fun x : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} =>
        (Finset.univ.filter fun y : {x : {v : JV (n + 1) k // v ∉ S} // P x} => G.Adj x.1 y.1).card = d).card =
      (Finset.univ.filter fun s : JV n k => s ∉ sliceS0 S ∧ cdeg0 hk (sliceS1 hk S) s = d).card := by
    intro d
    refine Finset.card_bij (fun x _ => (e0 x).1) ?_ (fun _ _ _ _ h => e0.injective (Subtype.ext h)) ?_
    · intro x hx
      have hd := (Finset.mem_filter.mp hx).2
      rw [hcdeg0_eq x] at hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e0 x).2, hd⟩
    · intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨hsnot, hd⟩
      let x := e0.symm ⟨s, hsnot⟩
      have hx_val : (e0 x).1 = s := congrArg Subtype.val (e0.apply_symm_apply ⟨s, hsnot⟩)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcdeg0_eq x, hx_val]; exact hd⟩, hx_val⟩
  have hbad1_eq : ∀ d : ℕ,
      (Finset.univ.filter fun y : {x : {v : JV (n + 1) k // v ∉ S} // P x} =>
        (Finset.univ.filter fun x : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} => G.Adj y.1 x.1).card = d).card =
      (Finset.univ.filter fun t : JV n (k - 1) => t ∉ sliceS1 hk S ∧ cdeg1 hk (sliceS0 S) t = d).card := by
    intro d
    refine Finset.card_bij (fun y _ => (e1 y).1) ?_ (fun _ _ _ _ h => e1.injective (Subtype.ext h)) ?_
    · intro y hy
      have hd := (Finset.mem_filter.mp hy).2
      rw [hcdeg1_eq y] at hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e1 y).2, hd⟩
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨htnot, hd⟩
      let y := e1.symm ⟨t, htnot⟩
      have hy_val : (e1 y).1 = t := congrArg Subtype.val (e1.apply_symm_apply ⟨t, htnot⟩)
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcdeg1_eq y, hy_val]; exact hd⟩, hy_val⟩
  have hcard0 : Fintype.card {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} = n.choose k - (sliceS0 S).card :=
    (Fintype.card_congr e0.toEquiv).trans (by rw [card_subtype_notMem, card_JV])
  have hcard1 : Fintype.card {x : {v : JV (n + 1) k // v ∉ S} // P x} = n.choose (k - 1) - (sliceS1 hk S).card :=
    (Fintype.card_congr e1.toEquiv).trans (by rw [card_subtype_notMem, card_JV])
  have hcross : ∀ u v : {v : JV (n + 1) k // v ∉ S}, ¬ P u → P v →
      ∃ x y : {v : JV (n + 1) k // v ∉ S}, ¬ P x ∧ P y ∧ x ≠ u ∧ y ≠ v ∧ G.Adj x y := by
    intro u v hu hv
    let R : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} → {x : {v : JV (n + 1) k // v ∉ S} // P x} → Prop :=
      fun x y => G.Adj x.1 y.1
    have h2 : 2 ≤ (Finset.univ.filter fun a : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} =>
        2 ≤ (Finset.univ.filter (R a)).card).card := by
      let B0 := Finset.univ.filter fun a : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} =>
        (Finset.univ.filter (R a)).card = 0
      let B1 := Finset.univ.filter fun a : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} =>
        (Finset.univ.filter (R a)).card = 1
      let G2 := Finset.univ.filter fun a : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x} =>
        2 ≤ (Finset.univ.filter (R a)).card
      have hd01 : Disjoint B0 B1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hd02 : Disjoint B0 G2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega
      have hd12 : Disjoint B1 G2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hunion : (B0 ∪ B1) ∪ G2 = Finset.univ := by
        ext a; simp only [Finset.mem_union, B0, B1, G2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have hsum := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01, Finset.card_univ, hcard0] at hsum
      have hB0 : B0.card = (Finset.univ.filter fun s : JV n k => s ∉ sliceS0 S ∧ cdeg0 hk (sliceS1 hk S) s = 0).card :=
        hbad0_eq 0
      have hB1 : B1.card = (Finset.univ.filter fun s : JV n k => s ∉ sliceS0 S ∧ cdeg0 hk (sliceS1 hk S) s = 1).card :=
        hbad0_eq 1
      change 2 ≤ G2.card
      unfold bad0 at hbad0
      omega
    obtain ⟨x, y, hxu, hyv, hadj⟩ := exists_cross_edge_of_two_deg2 R h2 ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨x.1, y.1, x.2, y.2, fun h => hxu (Subtype.ext h), fun h => hyv (Subtype.ext h), hadj⟩
  refine hamiltonConnected_of_partition P hP0_hc hP1_hc hcross ?_ ?_
  · intro L hnd hmem _ hlen
    have hLlen : L.length = n.choose k - (sliceS0 S).card := by
      have h1 : L.toFinset = Finset.univ := by ext x; simp [hmem x]
      calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ = (Finset.univ : Finset {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x}).card := by rw [h1]
        _ = n.choose k - (sliceS0 S).card := by rw [Finset.card_univ, hcard0]
    obtain ⟨i, hi, y₁, y₂, hne, ha1, ha2⟩ := exists_splice_edge_of_bad_bound
      (R := fun (x : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x})
        (y : {x : {v : JV (n + 1) k // v ∉ S} // P x}) => G.Adj x.1 y.1)
      L hnd hlen (by rw [hbad0_eq 0, hbad0_eq 1, hLlen]; unfold bad0 at hbad0; omega)
    exact ⟨i, hi, y₁, y₂, hne, ha1, ha2.symm⟩
  · intro L hnd hmem _ hlen
    have hLlen : L.length = n.choose (k - 1) - (sliceS1 hk S).card := by
      have h1 : L.toFinset = Finset.univ := by ext x; simp [hmem x]
      calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ = (Finset.univ : Finset {x : {v : JV (n + 1) k // v ∉ S} // P x}).card := by rw [h1]
        _ = n.choose (k - 1) - (sliceS1 hk S).card := by rw [Finset.card_univ, hcard1]
    obtain ⟨i, hi, x₁, x₂, hne, ha1, ha2⟩ := exists_splice_edge_of_bad_bound
      (R := fun (y : {x : {v : JV (n + 1) k // v ∉ S} // P x})
        (x : {x : {v : JV (n + 1) k // v ∉ S} // ¬ P x}) => G.Adj y.1 x.1)
      L hnd hlen (by rw [hbad1_eq 0, hbad1_eq 1, hLlen]; unfold bad1 at hbad1; omega)
    exact ⟨i, hi, x₁, x₂, hne, ha1, ha2.symm⟩

/-- Every `s : JV n k` has exactly `k` subsets `t : JV n (k - 1)` with `t.1 ⊆ s.1`. -/
lemma card_subsets_of_JV {n k : ℕ} (hk : 1 ≤ k) (s : JV n k) :
    (Finset.univ.filter fun t : JV n (k - 1) => t.1 ⊆ s.1).card = k := by
  refine (?_ : (Finset.univ.filter fun t : JV n (k - 1) => t.1 ⊆ s.1).card = s.1.card).trans s.2
  refine Finset.card_bij (fun t ht =>
    (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp ht).2, s.2, t.2]; omega)).choose) ?_ ?_ ?_
  · intro t ht
    set x := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp ht).2, s.2, t.2]; omega)).choose
    have hspec : s.1 \ t.1 = {x} := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp ht).2, s.2, t.2]; omega)).choose_spec
    have hmem : x ∈ s.1 \ t.1 := by rw [hspec]; exact Finset.mem_singleton_self x
    exact (Finset.mem_sdiff.mp hmem).1
  · intro t₁ ht₁ t₂ ht₂ heq
    have hs₁ := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp ht₁).2, s.2, t₁.2]; omega)).choose_spec
    have hs₂ := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp ht₂).2, s.2, t₂.2]; omega)).choose_spec
    have hdiff : s.1 \ t₁.1 = s.1 \ t₂.1 := hs₁.trans ((congrArg (fun x => ({x} : Finset (Fin n))) heq).trans hs₂.symm)
    have hsub₁ := (Finset.mem_filter.mp ht₁).2
    have hsub₂ := (Finset.mem_filter.mp ht₂).2
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hxs : x ∈ s.1 := hsub₁ hx
      by_contra hnot
      have : x ∈ s.1 \ t₁.1 := hdiff.symm ▸ Finset.mem_sdiff.mpr ⟨hxs, hnot⟩
      exact (Finset.mem_sdiff.mp this).2 hx
    · intro hx
      have hxs : x ∈ s.1 := hsub₂ hx
      by_contra hnot
      have : x ∈ s.1 \ t₂.1 := hdiff ▸ Finset.mem_sdiff.mpr ⟨hxs, hnot⟩
      exact (Finset.mem_sdiff.mp this).2 hx
  · intro x hx
    refine ⟨⟨s.1.erase x, by rw [Finset.card_erase_of_mem hx, s.2]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset x s.1⟩, ?_⟩
    have hspec := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.erase_subset x s.1), s.2, Finset.card_erase_of_mem hx, s.2]; omega)).choose_spec
    have hsdiff : s.1 \ s.1.erase x = {x} := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hys, hnot⟩; by_contra hyx; exact hnot ⟨hyx, hys⟩
      · rintro rfl; exact ⟨hx, fun h => h.1 rfl⟩
    exact Finset.singleton_injective (hspec.symm.trans hsdiff)

/-- Every `t : JV n (k - 1)` has exactly `n + 1 - k` supersets `s : JV n k` with `t.1 ⊆ s.1`. -/
lemma card_supersets_of_JV {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : JV n (k - 1)) :
    (Finset.univ.filter fun s : JV n k => t.1 ⊆ s.1).card = n + 1 - k := by
  have hcomp_card : (Finset.univ \ t.1).card = n + 1 - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, t.2]
    omega
  rw [← hcomp_card]
  refine Finset.card_bij (fun s hs =>
    (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hs).2, s.2, t.2]; omega)).choose) ?_ ?_ ?_
  · intro s hs
    set x := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hs).2, s.2, t.2]; omega)).choose
    have hspec : s.1 \ t.1 = {x} := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hs).2, s.2, t.2]; omega)).choose_spec
    have hmem : x ∈ s.1 \ t.1 := by rw [hspec]; exact Finset.mem_singleton_self x
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hmem).2⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hsp₁ := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hs₁).2, s₁.2, t.2]; omega)).choose_spec
    have hsp₂ := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hs₂).2, s₂.2, t.2]; omega)).choose_spec
    have hdiff : s₁.1 \ t.1 = s₂.1 \ t.1 := hsp₁.trans ((congrArg (fun x => ({x} : Finset (Fin n))) heq).trans hsp₂.symm)
    have hsub₁ := (Finset.mem_filter.mp hs₁).2
    have hsub₂ := (Finset.mem_filter.mp hs₂).2
    apply Subtype.ext
    ext x
    by_cases hxt : x ∈ t.1
    · exact ⟨fun _ => hsub₂ hxt, fun _ => hsub₁ hxt⟩
    · constructor
      · intro hx; exact (Finset.mem_sdiff.mp (hdiff ▸ Finset.mem_sdiff.mpr ⟨hx, hxt⟩)).1
      · intro hx; exact (Finset.mem_sdiff.mp (hdiff.symm ▸ Finset.mem_sdiff.mpr ⟨hx, hxt⟩)).1
  · intro x hx
    have hxt : x ∉ t.1 := (Finset.mem_sdiff.mp hx).2
    refine ⟨⟨insert x t.1, by rw [Finset.card_insert_of_notMem hxt, t.2]; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert x t.1⟩, ?_⟩
    have hspec := (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_insert x t.1), Finset.card_insert_of_notMem hxt, t.2]; omega)).choose_spec
    have hsdiff : insert x t.1 \ t.1 = {x} := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hyt, hnot⟩; rfl; exact absurd hyt hnot
      · rintro rfl; exact ⟨Or.inl rfl, hxt⟩
    exact Finset.singleton_injective (hspec.symm.trans hsdiff)

/-- Double-counting bound on `B₀` and `B₁` in the `0`-slice:
`k * |B₀| + (k - 1) * |B₁| ≤ (n + 1 - k) * |S₁|`. -/
lemma bad0_double_count {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (S₀ : Finset (JV n k)) (S₁ : Finset (JV n (k - 1))) :
    k * (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 0).card +
    (k - 1) * (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 1).card ≤
      (n + 1 - k) * S₁.card := by
  let B0 := Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 0
  let B1 := Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 hk S₁ s = 1
  have hdeg_compl : ∀ s : JV n k, cdeg0 hk S₁ s + (S₁.filter fun t => t.1 ⊆ s.1).card = k := by
    intro s
    have htot := card_subsets_of_JV hk s
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun t : JV n (k - 1) => t.1 ⊆ s.1) (p := fun t => t ∈ S₁)
    have h1 : (Finset.univ.filter fun t : JV n (k - 1) => t.1 ⊆ s.1).filter (fun t => t ∈ S₁) =
        S₁.filter fun t => t.1 ⊆ s.1 := by ext t; simp [and_comm]
    have h2 : (Finset.univ.filter fun t : JV n (k - 1) => t.1 ⊆ s.1).filter (fun t => t ∉ S₁) =
        Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ t.1 ⊆ s.1 := by ext t; simp [and_comm]
    rw [h1, h2, htot] at hpart
    unfold cdeg0; omega
  have hdisj : Disjoint B0 B1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  calc k * B0.card + (k - 1) * B1.card
      = ∑ _s ∈ B0, k + ∑ _s ∈ B1, (k - 1) := by simp [mul_comm]
    _ ≤ ∑ s ∈ B0, (S₁.filter fun t => t.1 ⊆ s.1).card +
        ∑ s ∈ B1, (S₁.filter fun t => t.1 ⊆ s.1).card := by
        refine Nat.add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun s hs => ?_
          have h0 := (Finset.mem_filter.mp hs).2.2
          have := hdeg_compl s; omega
        · refine Finset.sum_le_sum fun s hs => ?_
          have h1 := (Finset.mem_filter.mp hs).2.2
          have := hdeg_compl s; omega
    _ = ∑ s ∈ B0 ∪ B1, (S₁.filter fun t => t.1 ⊆ s.1).card := (Finset.sum_union hdisj).symm
    _ ≤ ∑ s : JV n k, (S₁.filter fun t => t.1 ⊆ s.1).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ t ∈ S₁, (Finset.univ.filter fun s : JV n k => t.1 ⊆ s.1).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ = ∑ _t ∈ S₁, (n + 1 - k) := Finset.sum_congr rfl fun t _ => card_supersets_of_JV hk hkn t
    _ = (n + 1 - k) * S₁.card := by simp [mul_comm]

lemma bad0_mul_bound {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (S₀ : Finset (JV n k)) (S₁ : Finset (JV n (k - 1))) :
    k * bad0 (by omega : 1 ≤ k) S₀ S₁ ≤ 2 * (n + 1 - k) * S₁.card := by
  have h := bad0_double_count (by omega : 1 ≤ k) hkn S₀ S₁
  unfold bad0
  set b0 := (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 (by omega : 1 ≤ k) S₁ s = 0).card
  set b1 := (Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ cdeg0 (by omega : 1 ≤ k) S₁ s = 1).card
  have h1 : k * b1 ≤ 2 * ((k - 1) * b1) := by
    have : k ≤ 2 * (k - 1) := by omega
    calc k * b1 ≤ (2 * (k - 1)) * b1 := Nat.mul_le_mul_right b1 this
      _ = 2 * ((k - 1) * b1) := by ring
  have h2 : k * (2 * b0 + b1) = 2 * (k * b0) + k * b1 := by ring
  have h3 : 2 * ((n + 1 - k) * S₁.card) = 2 * (n + 1 - k) * S₁.card := by ring
  omega

/-- Double-counting bound on `B₀'` and `B₁'` in the `1`-slice:
`(n + 1 - k) * |B₀'| + (n - k) * |B₁'| ≤ k * |S₀|`. -/
lemma bad1_double_count {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (S₀ : Finset (JV n k)) (S₁ : Finset (JV n (k - 1))) :
    (n + 1 - k) * (Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 0).card +
    (n - k) * (Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 1).card ≤
      k * S₀.card := by
  let B0 := Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 0
  let B1 := Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 1
  have hdeg_compl : ∀ t : JV n (k - 1), cdeg1 hk S₀ t + (S₀.filter fun s => t.1 ⊆ s.1).card = n + 1 - k := by
    intro t
    have htot := card_supersets_of_JV hk hkn t
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun s : JV n k => t.1 ⊆ s.1) (p := fun s => s ∈ S₀)
    have h1 : (Finset.univ.filter fun s : JV n k => t.1 ⊆ s.1).filter (fun s => s ∈ S₀) =
        S₀.filter fun s => t.1 ⊆ s.1 := by ext s; simp [and_comm]
    have h2 : (Finset.univ.filter fun s : JV n k => t.1 ⊆ s.1).filter (fun s => s ∉ S₀) =
        Finset.univ.filter fun s : JV n k => s ∉ S₀ ∧ t.1 ⊆ s.1 := by ext s; simp [and_comm]
    rw [h1, h2, htot] at hpart
    unfold cdeg1; omega
  have hdisj : Disjoint B0 B1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  calc (n + 1 - k) * B0.card + (n - k) * B1.card
      = ∑ _t ∈ B0, (n + 1 - k) + ∑ _t ∈ B1, (n - k) := by simp [mul_comm]
    _ ≤ ∑ t ∈ B0, (S₀.filter fun s => t.1 ⊆ s.1).card +
        ∑ t ∈ B1, (S₀.filter fun s => t.1 ⊆ s.1).card := by
        refine Nat.add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun t ht => ?_
          have h0 := (Finset.mem_filter.mp ht).2.2
          have := hdeg_compl t; omega
        · refine Finset.sum_le_sum fun t ht => ?_
          have h1 := (Finset.mem_filter.mp ht).2.2
          have := hdeg_compl t; omega
    _ = ∑ t ∈ B0 ∪ B1, (S₀.filter fun s => t.1 ⊆ s.1).card := (Finset.sum_union hdisj).symm
    _ ≤ ∑ t : JV n (k - 1), (S₀.filter fun s => t.1 ⊆ s.1).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ s ∈ S₀, (Finset.univ.filter fun t : JV n (k - 1) => t.1 ⊆ s.1).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ = ∑ _s ∈ S₀, k := Finset.sum_congr rfl fun s _ => card_subsets_of_JV hk s
    _ = k * S₀.card := by simp [mul_comm]

lemma bad1_mul_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (S₀ : Finset (JV n k)) (S₁ : Finset (JV n (k - 1))) :
    (n + 1 - k) * bad1 hk S₀ S₁ ≤ 2 * k * S₀.card := by
  have h := bad1_double_count hk (by omega) S₀ S₁
  unfold bad1
  set b0 := (Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 0).card
  set b1 := (Finset.univ.filter fun t : JV n (k - 1) => t ∉ S₁ ∧ cdeg1 hk S₀ t = 1).card
  have h1 : (n + 1 - k) * b1 ≤ 2 * ((n - k) * b1) := by
    have : n + 1 - k ≤ 2 * (n - k) := by omega
    calc (n + 1 - k) * b1 ≤ (2 * (n - k)) * b1 := Nat.mul_le_mul_right b1 this
      _ = 2 * ((n - k) * b1) := by ring
  have h2 : (n + 1 - k) * (2 * b0 + b1) = 2 * ((n + 1 - k) * b0) + (n + 1 - k) * b1 := by ring
  have h3 : 2 * (k * S₀.card) = 2 * k * S₀.card := by ring
  omega

/-- Binomial monotonicity on the left half `a ≤ b ≤ n / 2`. -/
lemma choose_le_choose_half {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ m ih =>
    by_cases ham : a = m + 1
    · rw [ham]
    · have hle : n.choose a ≤ n.choose m := ih (by omega) (by omega)
      have hstep : n.choose m ≤ n.choose (m + 1) := by
        have hrec := Nat.choose_succ_right_eq n m
        have h1 : (m + 1) * n.choose m ≤ (n - m) * n.choose m := Nat.mul_le_mul_right _ (by omega)
        have h2 : (m + 1) * n.choose m ≤ (m + 1) * n.choose (m + 1) := by linarith only [h1, hrec]
        exact Nat.le_of_mul_le_mul_left h2 (by omega)
      exact hle.trans hstep

/-- Binomial monotonicity on the middle range `a ≤ b ≤ n - a`. -/
lemma choose_le_choose_of_range {n a b : ℕ} (hab : a ≤ b) (hbn : b + a ≤ n) :
    n.choose a ≤ n.choose b := by
  by_cases hmid : 2 * b ≤ n
  · exact choose_le_choose_half hab hmid
  · have hsym : n.choose b = n.choose (n - b) := (Nat.choose_symm (by omega)).symm
    rw [hsym]
    exact choose_le_choose_half (by omega) (by omega)

lemma mul_choose_three (n : ℕ) (_hn : 3 ≤ n) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h3 : Nat.factorial 3 = 6 := rfl
  rw [h3] at h
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
  ring

lemma mul_choose_four (n : ℕ) (_hn : 4 ≤ n) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have h4 : Nat.factorial 4 = 24 := rfl
  rw [h4] at h
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
  ring

/-- Splice margins for ALL `4 ≤ k ≤ l` and ANY split with `|S₀| + |S₁| ≤ k * l - 3`
(covers both balanced splits AND the outer split of `J(8, 4)` unbalanced!). -/
lemma middle_rank_splice_margins_ge4 {k l : ℕ} (hk : 4 ≤ k) (hkl : k ≤ l)
    (S₀ : Finset (JV (k + l - 1) k)) (S₁ : Finset (JV (k + l - 1) (k - 1)))
    (hsum : S₀.card + S₁.card ≤ k * l - 3) :
    bad0 (by omega : 1 ≤ k) S₀ S₁ + S₀.card + 1 < (k + l - 1).choose k ∧
    bad1 (by omega : 1 ≤ k) S₀ S₁ + S₁.card + 1 < (k + l - 1).choose (k - 1) := by
  let n := k + l - 1
  set B0 := bad0 (by omega : 1 ≤ k) S₀ S₁
  set B1 := bad1 (by omega : 1 ≤ k) S₀ S₁
  set s0 := S₀.card
  set s1 := S₁.card
  have hnl : n + 1 - k = l := by omega
  have hb0 : k * B0 ≤ 2 * l * s1 := by
    have := bad0_mul_bound (by omega : 2 ≤ k) (by omega : k ≤ n) S₀ S₁
    rw [hnl] at this; exact this
  have hb1 : l * B1 ≤ 2 * k * s0 := by
    have := bad1_mul_bound (by omega : 1 ≤ k) (by omega : k + 1 ≤ n) S₀ S₁
    rw [hnl] at this; exact this
  set a := k - 4
  set d := l - k
  have hk_eq : k = 4 + a := by omega
  have hl_eq : l = 4 + a + d := by omega
  have hn_eq : n = 7 + 2 * a + d := by omega
  have hc4 : n.choose 4 ≤ n.choose k := by
    by_cases hl4 : l = 4
    · have hk4 : k = 4 := by omega
      rw [hk4]
    · exact choose_le_choose_of_range (by omega) (by omega)
  have hc3 : n.choose 3 ≤ n.choose (k - 1) :=
    choose_le_choose_of_range (by omega) (by omega)
  have h24 := mul_choose_four n (by omega)
  have h6 := mul_choose_three n (by omega)
  constructor
  · change B0 + s0 + 1 < n.choose k
    suffices h : k * (B0 + s0 + 1) < k * n.choose k by
      exact Nat.lt_of_mul_lt_mul_left h
    have hlhs : k * (B0 + s0 + 1) < 2 * k * l * l := by
      have h1 : k * (B0 + s0 + 1) ≤ 2 * l * s1 + k * s0 + k := by
        have : k * (B0 + s0 + 1) = k * B0 + k * s0 + k := by ring
        omega
      have h2 : k * s0 ≤ 2 * l * s0 := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * l * s1 + 2 * l * s0 = 2 * l * (s0 + s1) := by ring
      have h4 : 2 * l * (s0 + s1) ≤ 2 * l * (k * l - 3) := Nat.mul_le_mul_left _ hsum
      have h5 : 2 * l * (k * l - 3) + k < 2 * k * l * l := by
        have hkl3 : 3 ≤ k * l := by nlinarith only [hk, hkl]
        have hkz : (4 : ℤ) ≤ k := by omega
        have hlz : (k : ℤ) ≤ l := by omega
        zify [hkl3]
        nlinarith only [hkz, hlz]
      omega
    have hpoly : 48 * l * l < n * (n - 1) * (n - 2) * (n - 3) := by
      rw [hl_eq, hn_eq]
      have h1 : 7 + 2 * a + d - 1 = 6 + 2 * a + d := by omega
      have h2 : 7 + 2 * a + d - 2 = 5 + 2 * a + d := by omega
      have h3 : 7 + 2 * a + d - 3 = 4 + 2 * a + d := by omega
      rw [h1, h2, h3]
      have hexp : (7 + 2 * a + d) * (6 + 2 * a + d) * (5 + 2 * a + d) * (4 + 2 * a + d) =
          48 * (4 + a + d) * (4 + a + d) +
          (72 + 254 * d + 131 * d ^ 2 + 22 * d ^ 3 + d ^ 4 +
           892 * a + 620 * a * d + 132 * a * d ^ 2 + 8 * a * d ^ 3 +
           668 * a ^ 2 + 264 * a ^ 2 * d + 24 * a ^ 2 * d ^ 2 +
           176 * a ^ 3 + 32 * a ^ 3 * d + 16 * a ^ 4) := by ring
      omega
    have hrhs : 2 * l * l ≤ n.choose k := by
      have : 24 * (2 * l * l) < 24 * n.choose 4 := by
        rw [h24]
        have : 24 * (2 * l * l) = 48 * l * l := by ring
        omega
      have : 2 * l * l < n.choose 4 := by omega
      omega
    calc k * (B0 + s0 + 1)
        < 2 * k * l * l := hlhs
      _ = k * (2 * l * l) := by ring
      _ ≤ k * n.choose k := Nat.mul_le_mul_left k hrhs
  · change B1 + s1 + 1 < n.choose (k - 1)
    suffices h : l * (B1 + s1 + 1) < l * n.choose (k - 1) by
      exact Nat.lt_of_mul_lt_mul_left h
    have hlhs : l * (B1 + s1 + 1) ≤ 2 * l * k * l + l := by
      have h1 : l * (B1 + s1 + 1) ≤ 2 * k * s0 + l * s1 + l := by
        have : l * (B1 + s1 + 1) = l * B1 + l * s1 + l := by ring
        omega
      have h2 : 2 * k * s0 ≤ 2 * l * s0 := Nat.mul_le_mul_right _ (by omega)
      have h3 : l * s1 ≤ 2 * l * s1 := Nat.mul_le_mul_right _ (by omega)
      have h4 : 2 * l * s0 + 2 * l * s1 = 2 * l * (s0 + s1) := by ring
      have h5 : 2 * l * (s0 + s1) ≤ 2 * l * (k * l) := Nat.mul_le_mul_left _ (by omega)
      have h6 : 2 * l * (k * l) = 2 * l * k * l := by ring
      omega
    have hpoly : 12 * k * l + 6 < n * (n - 1) * (n - 2) := by
      rw [hk_eq, hl_eq, hn_eq]
      have h1 : 7 + 2 * a + d - 1 = 6 + 2 * a + d := by omega
      have h2 : 7 + 2 * a + d - 2 = 5 + 2 * a + d := by omega
      rw [h1, h2]
      have hexp : (7 + 2 * a + d) * (6 + 2 * a + d) * (5 + 2 * a + d) =
          12 * (4 + a) * (4 + a + d) + 6 +
          (12 + 59 * d + 18 * d ^ 2 + d ^ 3 +
           118 * a + 60 * a * d + 6 * a * d ^ 2 +
           60 * a ^ 2 + 12 * a ^ 2 * d + 8 * a ^ 3) := by ring
      omega
    have hrhs : 2 * k * l + 1 < n.choose (k - 1) := by
      have : 6 * (2 * k * l + 1) < 6 * n.choose 3 := by
        rw [h6]
        have : 6 * (2 * k * l + 1) = 12 * k * l + 6 := by ring
        omega
      have : 2 * k * l + 1 < n.choose 3 := by omega
      omega
    calc l * (B1 + s1 + 1)
        ≤ 2 * l * k * l + l := hlhs
      _ = l * (2 * k * l + 1) := by ring
      _ < l * n.choose (k - 1) := Nat.mul_lt_mul_of_pos_left hrhs (by omega)

/-- Splice margins for `k = 3, l ≥ 4` on any balanced split (`|S₀| ≤ 3*(l-1) - 3`, `|S₁| ≤ 2*l - 3`,
`|S₀| + |S₁| ≤ 3*l - 3`). -/
lemma middle_rank_splice_margins_k3 {l : ℕ} (hl : 4 ≤ l)
    (S₀ : Finset (JV (3 + l - 1) 3)) (S₁ : Finset (JV (3 + l - 1) (3 - 1)))
    (hsum : S₀.card + S₁.card ≤ 3 * l - 3)
    (h0 : S₀.card ≤ 3 * (l - 1) - 3) (h1 : S₁.card ≤ 2 * l - 3) :
    bad0 (by omega : 1 ≤ 3) S₀ S₁ + S₀.card + 1 < (3 + l - 1).choose 3 ∧
    bad1 (by omega : 1 ≤ 3) S₀ S₁ + S₁.card + 1 < (3 + l - 1).choose (3 - 1) := by
  let n := 3 + l - 1
  set B0 := bad0 (by omega : 1 ≤ 3) S₀ S₁
  set B1 := bad1 (by omega : 1 ≤ 3) S₀ S₁
  set s0 := S₀.card
  set s1 := S₁.card
  have hnl : n + 1 - 3 = l := by omega
  have hb0 : 3 * B0 ≤ 2 * l * s1 := by
    have := bad0_mul_bound (by omega : 2 ≤ 3) (by omega : 3 ≤ n) S₀ S₁
    rw [hnl] at this; exact this
  have hb1 : l * B1 ≤ 6 * s0 := by
    have := bad1_mul_bound (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ n) S₀ S₁
    rw [hnl] at this; exact this
  have h6 := mul_choose_three n (by omega)
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  set d := l - 4
  have hl_eq : l = 4 + d := by omega
  have hn_eq : n = 6 + d := by omega
  constructor
  · change B0 + s0 + 1 < n.choose 3
    suffices h : 6 * (B0 + s0 + 1) < 6 * n.choose 3 by
      exact Nat.lt_of_mul_lt_mul_left h
    rw [h6]
    have hlhs : 3 * (B0 + s0 + 1) ≤ (2 * l - 3) * s1 + 3 * (s0 + s1) + 3 := by
      have : 3 * (B0 + s0 + 1) = 3 * B0 + 3 * s0 + 3 := by ring
      have : (2 * l - 3) * s1 + 3 * (s0 + s1) = 2 * l * s1 + 3 * s0 := by
        zify [show 3 ≤ 2 * l by omega]; ring
      omega
    have hlhs2 : (2 * l - 3) * s1 ≤ (2 * l - 3) * (2 * l - 3) := Nat.mul_le_mul_left _ h1
    have hpoly : 2 * ((2 * l - 3) * (2 * l - 3) + 3 * (3 * l - 3) + 3) < n * (n - 1) * (n - 2) := by
      rw [hl_eq, hn_eq]
      have h2l : 2 * (4 + d) - 3 = 5 + 2 * d := by omega
      have h3l : 3 * (4 + d) - 3 = 9 + 3 * d := by omega
      have hn1 : 6 + d - 1 = 5 + d := by omega
      have hn2 : 6 + d - 2 = 4 + d := by omega
      rw [h2l, h3l, hn1, hn2]
      have hexp : (6 + d) * (5 + d) * (4 + d) =
          2 * ((5 + 2 * d) * (5 + 2 * d) + 3 * (9 + 3 * d) + 3) + (10 + 16 * d + 7 * d ^ 2 + d ^ 3) := by ring
      omega
    omega
  · change B1 + s1 + 1 < n.choose 2
    suffices h : 2 * l * (B1 + s1 + 1) < 2 * l * n.choose 2 by
      exact Nat.lt_of_mul_lt_mul_left h
    have hrhs : 2 * l * n.choose 2 = l * (n * (n - 1)) := by
      calc 2 * l * n.choose 2 = l * (2 * n.choose 2) := by ring
        _ = l * (n * (n - 1)) := by rw [h2]
    rw [hrhs]
    have hlhs : l * (B1 + s1 + 1) ≤ 6 * s0 + l * s1 + l := by
      have : l * (B1 + s1 + 1) = l * B1 + l * s1 + l := by ring
      omega
    have hbound : 2 * (6 * s0 + l * s1 + l) < l * (n * (n - 1)) := by
      by_cases hl6 : l ≤ 6
      · rcases (show l = 4 ∨ l = 5 ∨ l = 6 by omega) with hl' | hl' | hl' <;>
          (subst hl'; dsimp only [n] at *; omega)
      · have hl7 : 7 ≤ l := by omega
        have h6l : 6 * s0 ≤ l * s0 := Nat.mul_le_mul_right _ (by omega)
        have hsum_l : l * s0 + l * s1 = l * (s0 + s1) := by ring
        have hmul : l * (s0 + s1) ≤ l * (3 * l - 3) := Nat.mul_le_mul_left _ hsum
        have hpoly : 2 * (3 * l - 3 + 1) < n * (n - 1) := by
          rw [hl_eq, hn_eq]
          have hn1 : 6 + d - 1 = 5 + d := by omega
          have h3l : 3 * (4 + d) - 3 = 9 + 3 * d := by omega
          rw [hn1, h3l]
          have hexp : (6 + d) * (5 + d) = 2 * (9 + 3 * d + 1) + (10 + 5 * d + d ^ 2) := by ring
          omega
        have hmul2 : l * (2 * (3 * l - 3 + 1)) < l * (n * (n - 1)) := Nat.mul_lt_mul_of_pos_left hpoly (by omega)
        have hring : 2 * (l * (3 * l - 3) + l) = l * (2 * (3 * l - 3 + 1)) := by ring
        omega
    have : 2 * l * (B1 + s1 + 1) = 2 * (l * (B1 + s1 + 1)) := by ring
    omega

open Classical in
set_option maxHeartbeats 400000 in
/-- Balanced-Coordinate Theorem for `3 ≤ k ≤ l` and `|S| ≤ k * l - 3`:
either there exists a balanced coordinate `i : Fin (k + l)`, OR `(k, l) ∈ {(3, 3), (3, 4), (4, 4)}`
with `|S| = k * l - 3` (and for `(3, 4), (4, 4)` the exact heavy-set structure `|H| = k`). -/
lemma balanced_coord_or_exceptional {k l : ℕ} (hk : 3 ≤ k) (hkl : k ≤ l)
    (S : Finset (JV (k + l) k)) (hS : S.card ≤ k * l - 3) :
    (∃ i : Fin (k + l),
      (S.filter fun v => i ∉ v.1).card ≤ k * (l - 1) - 3 ∧
      (S.filter fun v => i ∈ v.1).card ≤ (k - 1) * l - 3) ∨
    (k = 3 ∧ l = 3 ∧ S.card = 6) ∨
    (S.card = k * l - 3 ∧ ((k = 3 ∧ l = 4) ∨ (k = 4 ∧ l = 4)) ∧
      ∃ H : Finset (Fin (k + l)), H.card = k ∧
        (∀ i ∈ H, (S.filter fun v => i ∉ v.1).card ≤ l - 1) ∧
        (∀ j ∉ H, (S.filter fun v => j ∈ v.1).card ≤ k - 1)) := by
  by_cases hbal : ∃ i : Fin (k + l),
      (S.filter fun v => i ∉ v.1).card ≤ k * (l - 1) - 3 ∧
      (S.filter fun v => i ∈ v.1).card ≤ (k - 1) * l - 3
  · exact Or.inl hbal
  push Not at hbal
  let c1 : Fin (k + l) → ℕ := fun i => (S.filter fun v => i ∈ v.1).card
  let c0 : Fin (k + l) → ℕ := fun i => (S.filter fun v => i ∉ v.1).card
  have hc01 : ∀ i : Fin (k + l), c1 i + c0 i = S.card := fun i =>
    Finset.card_filter_add_card_filter_not (s := S) (p := fun v => i ∈ v.1)
  let H : Finset (Fin (k + l)) := Finset.univ.filter fun i => (k - 1) * l - 2 ≤ c1 i
  let L : Finset (Fin (k + l)) := Finset.univ.filter fun i => ¬ ((k - 1) * l - 2 ≤ c1 i)
  set a := H.card
  have hHL_card : a + L.card = k + l := by
    simpa [a, H, L, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + l))))
        (p := fun i => (k - 1) * l - 2 ≤ c1 i)
  have hkl3 : 3 ≤ k * l := by nlinarith only [hk, hkl]
  have hkm1_l : 3 ≤ (k - 1) * l := by
    have hk1 : 2 ≤ k - 1 := by omega
    nlinarith only [hk, hk1, hkl]
  have hk_lm1 : 3 ≤ k * (l - 1) := by
    have hl1 : 2 ≤ l - 1 := by omega
    nlinarith only [hk, hl1]
  have hkz : (3 : ℤ) ≤ k := by omega
  have hlz : (k : ℤ) ≤ l := by omega
  have hSz : (S.card : ℤ) ≤ (k : ℤ) * l - 3 := by
    zify [hkl3] at hS; exact hS
  have hH_c1 : ∀ i ∈ H, (k - 1) * l - 2 ≤ c1 i := fun i hi => (Finset.mem_filter.mp hi).2
  have hL_c0 : ∀ j ∈ L, k * (l - 1) - 2 ≤ c0 j := by
    intro j hj
    have hlt : c1 j ≤ (k - 1) * l - 3 := by
      have := (Finset.mem_filter.mp hj).2; omega
    by_contra hlt0
    have h0le : c0 j ≤ k * (l - 1) - 3 := by omega
    have := hbal j h0le
    change (k - 1) * l - 3 < c1 j at this
    omega
  have hH_c0_le : ∀ i ∈ H, c0 i ≤ S.card - ((k - 1) * l - 2) := fun i hi => by
    have := hc01 i; have := hH_c1 i hi; omega
  have hL_c1_le : ∀ j ∈ L, c1 j ≤ S.card - (k * (l - 1) - 2) := fun j hj => by
    have := hc01 j; have := hL_c0 j hj; omega
  have hsumL_eq : ∑ j ∈ L, c1 j = ∑ v ∈ S, (v.1 ∩ L).card := by
    simp only [c1, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
  have hsumH_eq : ∑ i ∈ H, c0 i = ∑ v ∈ S, (H \ v.1).card := by
    simp only [c0, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_sdiff]
  have hubL : ∑ j ∈ L, c1 j ≤ (k + l - a) * (S.card - (k * (l - 1) - 2)) := by
    calc ∑ j ∈ L, c1 j ≤ ∑ _j ∈ L, (S.card - (k * (l - 1) - 2)) := Finset.sum_le_sum hL_c1_le
      _ = L.card * (S.card - (k * (l - 1) - 2)) := by simp
      _ = (k + l - a) * (S.card - (k * (l - 1) - 2)) := by rw [show L.card = k + l - a by omega]
  have hubH : ∑ i ∈ H, c0 i ≤ a * (S.card - ((k - 1) * l - 2)) := by
    calc ∑ i ∈ H, c0 i ≤ ∑ _i ∈ H, (S.card - ((k - 1) * l - 2)) := Finset.sum_le_sum hH_c0_le
      _ = a * (S.card - ((k - 1) * l - 2)) := by simp [a]
  have hv_split : ∀ v : JV (k + l) k, (v.1 ∩ H).card + (v.1 ∩ L).card = k := by
    intro v
    have hdisj : Disjoint (v.1 ∩ H) (v.1 ∩ L) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have hunion : (v.1 ∩ H) ∪ (v.1 ∩ L) = v.1 := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, H, L, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, v.2]
  have hv_sdiff : ∀ v : JV (k + l) k, (H \ v.1).card + (v.1 ∩ H).card = a := by
    intro v
    have hdisj : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hunion : (H \ v.1) ∪ (v.1 ∩ H) = H := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS_ge_L : a < k + l → k * (l - 1) - 2 ≤ S.card := by
    intro hlt
    obtain ⟨j, hjL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    have := hL_c0 j hjL; have := hc01 j; omega
  have hS_ge_H : 0 < a → (k - 1) * l - 2 ≤ S.card := by
    intro hpos
    obtain ⟨i, hiH⟩ := Finset.card_pos.mp hpos
    have := hH_c1 i hiH; have := hc01 i; omega
  rcases (show a + 2 ≤ k ∨ a + 1 = k ∨ a = k ∨ a = k + 1 ∨ k + 2 ≤ a by omega) with
      ha_lt | ha_km1 | ha_eq | ha_kp1 | ha_gt
  · -- Case 1: a ≤ k - 2
    exfalso
    have hSge := hS_ge_L (by omega)
    have hlb : (k - a) * S.card ≤ ∑ j ∈ L, c1 j := by
      rw [hsumL_eq]
      calc (k - a) * S.card = ∑ _v ∈ S, (k - a) := by simp [mul_comm]
        _ ≤ ∑ v ∈ S, (v.1 ∩ L).card := Finset.sum_le_sum fun v _ => by
            have := hv_split v
            have : (v.1 ∩ H).card ≤ a := Finset.card_le_card Finset.inter_subset_right
            omega
    have hcomb : (k - a) * S.card ≤ (k + l - a) * (S.card - (k * (l - 1) - 2)) := hlb.trans hubL
    have haz : (a : ℤ) + 2 ≤ k := by omega
    have hcombz : ((k : ℤ) - a) * S.card ≤ (k + l - a) * (S.card - (k * (l - 1) - 2)) := by
      have h1 : 1 ≤ l := by omega
      have h2 : a ≤ k := by omega
      have h3 : a ≤ k + l := by omega
      have hkl_ge : 2 ≤ k * (l - 1) := by omega
      zify [h1, h2, h3, hkl_ge, hSge] at hcomb
      exact hcomb
    have h1 : ((k : ℤ) + l - a) * (k * (l - 1) - 2) ≤ (l : ℤ) * S.card := by linarith only [hcombz]
    have h2 : (l : ℤ) * S.card ≤ (l : ℤ) * (k * l - 3) := by nlinarith only [hlz, hSz]
    have h3 : ((l : ℤ) + 2) * (k * (l - 1) - 2) ≤ ((k : ℤ) + l - a) * (k * (l - 1) - 2) := by
      have hpos : (0 : ℤ) ≤ (k : ℤ) * (l - 1) - 2 := by nlinarith only [hkz, hlz]
      nlinarith only [haz, hpos]
    nlinarith only [hkz, hlz, h1, h2, h3]
  · -- Case 2: a = k - 1 -> only (k, l) = (3, 3), S.card = 6 survives!
    have hSge := hS_ge_L (by omega)
    let S1 := S.filter fun v => (v.1 ∩ L).card = 1
    have hS1_le : S1.card ≤ l + 1 := by
      have hLcard : L.card = l + 1 := by omega
      rw [← hLcard]
      refine Finset.card_le_card_of_injOn (fun v =>
        if h : (v.1 ∩ L).card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, by omega⟩) ?_ ?_
      · intro v hv
        rw [Finset.mem_coe] at hv ⊢
        have hc1 : (v.1 ∩ L).card = 1 := (Finset.mem_filter.mp hv).2
        dsimp only; rw [dif_pos hc1]
        set x := (Finset.card_eq_one.mp hc1).choose
        have hspec : v.1 ∩ L = {x} := (Finset.card_eq_one.mp hc1).choose_spec
        have hmem : x ∈ v.1 ∩ L := by
          rw [hspec]; exact Finset.mem_singleton_self x
        exact (Finset.mem_inter.mp hmem).2
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe] at hv₁ hv₂
        have hc1 : (v₁.1 ∩ L).card = 1 := (Finset.mem_filter.mp hv₁).2
        have hc2 : (v₂.1 ∩ L).card = 1 := (Finset.mem_filter.mp hv₂).2
        dsimp only at heq; rw [dif_pos hc1, dif_pos hc2] at heq
        have hL1 : v₁.1 ∩ L = v₂.1 ∩ L :=
          (Finset.card_eq_one.mp hc1).choose_spec.trans
            ((congrArg (fun x => ({x} : Finset (Fin (k + l)))) heq).trans (Finset.card_eq_one.mp hc2).choose_spec.symm)
        have hH1 : v₁.1 ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hv_split v₁; omega)
        have hH2 : v₂.1 ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hv_split v₂; omega)
        have hunion : ∀ v : JV (k + l) k, (v.1 ∩ H) ∪ (v.1 ∩ L) = v.1 := fun v => by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, H, L, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        apply Subtype.ext
        rw [← hunion v₁, ← hunion v₂, hH1, hH2, hL1]
    have hlb : 2 * S.card ≤ ∑ j ∈ L, c1 j + (l + 1) := by
      rw [hsumL_eq]
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => (v.1 ∩ L).card = 1)
      have hge1 : ∀ v ∈ S, 1 ≤ (v.1 ∩ L).card := fun v _ => by
        have := hv_split v; have : (v.1 ∩ H).card ≤ a := Finset.card_le_card Finset.inter_subset_right; omega
      have hsum_split : ∑ v ∈ S, (v.1 ∩ L).card =
          ∑ v ∈ S1, (v.1 ∩ L).card + ∑ v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 1), (v.1 ∩ L).card := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext v; simp; tauto
      have h1 : S1.card ≤ ∑ v ∈ S1, (v.1 ∩ L).card := by
        calc S1.card = ∑ _v ∈ S1, 1 := by simp
          _ ≤ ∑ v ∈ S1, (v.1 ∩ L).card := Finset.sum_le_sum fun v hv => hge1 v (Finset.mem_filter.mp hv).1
      have h2 : 2 * (S.filter fun v => ¬ (v.1 ∩ L).card = 1).card ≤
          ∑ v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 1), (v.1 ∩ L).card := by
        calc 2 * (S.filter fun v => ¬ (v.1 ∩ L).card = 1).card =
              ∑ _v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 1), 2 := by simp [mul_comm]
          _ ≤ ∑ v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 1), (v.1 ∩ L).card := Finset.sum_le_sum fun v hv => by
              have := hge1 v (Finset.mem_filter.mp hv).1
              have hne := (Finset.mem_filter.mp hv).2; omega
      change S1.card + (S.filter fun v => ¬ (v.1 ∩ L).card = 1).card = S.card at hpart
      omega
    have hcomb : 2 * S.card ≤ (l + 1) * (S.card - (k * (l - 1) - 2)) + (l + 1) := by
      have : k + l - a = l + 1 := by omega
      rw [this] at hubL; omega
    have hcombz : 2 * (S.card : ℤ) ≤ ((l : ℤ) + 1) * (S.card - (k * (l - 1) - 2)) + (l + 1) := by
      have h1 : 1 ≤ l := by omega
      have hkl_ge : 2 ≤ k * (l - 1) := by omega
      zify [h1, hkl_ge, hSge] at hcomb
      exact hcomb
    have h1 : ((l : ℤ) + 1) * (k * (l - 1) - 3) ≤ ((l : ℤ) - 1) * S.card := by linarith only [hcombz]
    have h2 : ((l : ℤ) - 1) * S.card ≤ ((l : ℤ) - 1) * (k * l - 3) := by nlinarith only [hlz, hSz]
    have hkl_le6 : (k : ℤ) * (l - 1) ≤ 6 := by nlinarith only [h1, h2]
    have hk3z : (k : ℤ) = 3 := by nlinarith only [hkz, hlz, hkl_le6]
    have hl3z : (l : ℤ) = 3 := by nlinarith only [hkz, hlz, hkl_le6]
    have hk3 : k = 3 := by omega
    have hl3 : l = 3 := by omega
    have hS6 : S.card = 6 := by subst hk3 hl3; omega
    exact Or.inr (Or.inl ⟨hk3, hl3, hS6⟩)
  · -- Case 3: a = k -> l ≤ 4, giving (3,3), (3,4), or (4,4)!
    have hSge := hS_ge_L (by omega)
    have hSgeH := hS_ge_H (by omega)
    have hlb : S.card ≤ ∑ j ∈ L, c1 j + 1 := by
      rw [hsumL_eq]
      let S0 := S.filter fun v => (v.1 ∩ L).card = 0
      have hS0_le1 : S0.card ≤ 1 := by
        by_contra h2
        obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S0.card)
        have hEqH : ∀ v ∈ S0, v.1 = H := fun v hv => by
          have hc0 : (v.1 ∩ L).card = 0 := (Finset.mem_filter.mp hv).2
          have hH : (v.1 ∩ H).card = k := by have := hv_split v; omega
          have h1 : v.1 ∩ H = v.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hH, v.2])
          have h2 : v.1 ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hH, show H.card = k from ha_eq])
          exact h1.symm.trans h2
        exact hne (Subtype.ext ((hEqH v₁ hv₁).trans (hEqH v₂ hv₂).symm))
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => (v.1 ∩ L).card = 0)
      have hsum_ge : (S.filter fun v => ¬ (v.1 ∩ L).card = 0).card ≤ ∑ v ∈ S, (v.1 ∩ L).card := by
        calc (S.filter fun v => ¬ (v.1 ∩ L).card = 0).card
            = ∑ _v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 0), 1 := by simp
          _ ≤ ∑ v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 0), (v.1 ∩ L).card :=
              Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
          _ ≤ ∑ v ∈ S, (v.1 ∩ L).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      change S0.card + (S.filter fun v => ¬ (v.1 ∩ L).card = 0).card = S.card at hpart
      omega
    have hcomb : S.card ≤ l * (S.card - (k * (l - 1) - 2)) + 1 := by
      have : k + l - a = l := by omega
      rw [this] at hubL; omega
    have hcombz : (S.card : ℤ) ≤ (l : ℤ) * (S.card - (k * (l - 1) - 2)) + 1 := by
      have h1 : 1 ≤ l := by omega
      have hkl_ge : 2 ≤ k * (l - 1) := by omega
      zify [h1, hkl_ge, hSge] at hcomb
      exact hcomb
    have h1 : (l : ℤ) * (k * (l - 1) - 2) - 1 ≤ ((l : ℤ) - 1) * S.card := by linarith only [hcombz]
    have h2 : ((l : ℤ) - 1) * S.card ≤ ((l : ℤ) - 1) * (k * l - 3) := by nlinarith only [hlz, hSz]
    have hl_le4 : l ≤ 4 := by
      have : (l : ℤ) ≤ 4 := by nlinarith only [h1, h2]
      omega
    rcases (show (k = 3 ∧ l = 3) ∨ (k = 3 ∧ l = 4) ∨ (k = 4 ∧ l = 4) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hS6 : S.card = 6 := by omega
      exact Or.inr (Or.inl ⟨rfl, rfl, hS6⟩)
    · have hS9 : S.card = 9 := by omega
      refine Or.inr (Or.inr ⟨hS9, Or.inl ⟨rfl, rfl⟩, H, ha_eq, ?_, ?_⟩)
      · intro i hi; have := hH_c0_le i hi; change (S.filter fun v => i ∉ v.1).card ≤ _ at this; omega
      · intro j hj
        have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        have := hL_c1_le j hjL; change (S.filter fun v => j ∈ v.1).card ≤ _ at this; omega
    · have hS13 : S.card = 13 := by omega
      refine Or.inr (Or.inr ⟨hS13, Or.inr ⟨rfl, rfl⟩, H, ha_eq, ?_, ?_⟩)
      · intro i hi; have := hH_c0_le i hi; change (S.filter fun v => i ∉ v.1).card ≤ _ at this; omega
      · intro j hj
        have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        have := hL_c1_le j hjL; change (S.filter fun v => j ∈ v.1).card ≤ _ at this; omega
  · -- Case 4: a = k + 1 -> only (k, l) = (3, 3), S.card = 6 survives!
    have hSge := hS_ge_H (by omega)
    let S1 := S.filter fun v => (H \ v.1).card = 1
    have hS1_le : S1.card ≤ k + 1 := by
      rw [← ha_kp1]
      refine Finset.card_le_card_of_injOn (fun v =>
        if h : (H \ v.1).card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, by omega⟩) ?_ ?_
      · intro v hv
        rw [Finset.mem_coe] at hv ⊢
        have hc1 : (H \ v.1).card = 1 := (Finset.mem_filter.mp hv).2
        dsimp only; rw [dif_pos hc1]
        set x := (Finset.card_eq_one.mp hc1).choose
        have hspec : H \ v.1 = {x} := (Finset.card_eq_one.mp hc1).choose_spec
        have hmem : x ∈ H \ v.1 := by
          rw [hspec]; exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hmem).1
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe] at hv₁ hv₂
        have hc1 : (H \ v₁.1).card = 1 := (Finset.mem_filter.mp hv₁).2
        have hc2 : (H \ v₂.1).card = 1 := (Finset.mem_filter.mp hv₂).2
        dsimp only at heq; rw [dif_pos hc1, dif_pos hc2] at heq
        have hD : H \ v₁.1 = H \ v₂.1 :=
          (Finset.card_eq_one.mp hc1).choose_spec.trans
            ((congrArg (fun x => ({x} : Finset (Fin (k + l)))) heq).trans (Finset.card_eq_one.mp hc2).choose_spec.symm)
        have hsub1 : v₁.1 ⊆ H := by
          have := hv_sdiff v₁
          have heq1 : v₁.1 ∩ H = v₁.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [v₁.2]; omega)
          intro x hx; exact (Finset.mem_inter.mp (heq1.symm ▸ hx)).2
        have hsub2 : v₂.1 ⊆ H := by
          have := hv_sdiff v₂
          have heq2 : v₂.1 ∩ H = v₂.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [v₂.2]; omega)
          intro x hx; exact (Finset.mem_inter.mp (heq2.symm ▸ hx)).2
        apply Subtype.ext; ext x
        constructor
        · intro hx; by_contra hnot
          exact (Finset.mem_sdiff.mp (hD.symm ▸ Finset.mem_sdiff.mpr ⟨hsub1 hx, hnot⟩)).2 hx
        · intro hx; by_contra hnot
          exact (Finset.mem_sdiff.mp (hD ▸ Finset.mem_sdiff.mpr ⟨hsub2 hx, hnot⟩)).2 hx
    have hlb : 2 * S.card ≤ ∑ i ∈ H, c0 i + (k + 1) := by
      rw [hsumH_eq]
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => (H \ v.1).card = 1)
      have hge1 : ∀ v ∈ S, 1 ≤ (H \ v.1).card := fun v _ => by
        have := hv_sdiff v; have : (v.1 ∩ H).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans v.2.le; omega
      have hsum_split : ∑ v ∈ S, (H \ v.1).card =
          ∑ v ∈ S1, (H \ v.1).card + ∑ v ∈ S.filter (fun v => ¬ (H \ v.1).card = 1), (H \ v.1).card := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext v; simp; tauto
      have h1 : S1.card ≤ ∑ v ∈ S1, (H \ v.1).card := by
        calc S1.card = ∑ _v ∈ S1, 1 := by simp
          _ ≤ ∑ v ∈ S1, (H \ v.1).card := Finset.sum_le_sum fun v hv => hge1 v (Finset.mem_filter.mp hv).1
      have h2 : 2 * (S.filter fun v => ¬ (H \ v.1).card = 1).card ≤
          ∑ v ∈ S.filter (fun v => ¬ (H \ v.1).card = 1), (H \ v.1).card := by
        calc 2 * (S.filter fun v => ¬ (H \ v.1).card = 1).card =
              ∑ _v ∈ S.filter (fun v => ¬ (H \ v.1).card = 1), 2 := by simp [mul_comm]
          _ ≤ ∑ v ∈ S.filter (fun v => ¬ (H \ v.1).card = 1), (H \ v.1).card := Finset.sum_le_sum fun v hv => by
              have := hge1 v (Finset.mem_filter.mp hv).1
              have hne := (Finset.mem_filter.mp hv).2; omega
      change S1.card + (S.filter fun v => ¬ (H \ v.1).card = 1).card = S.card at hpart
      omega
    have hcomb : 2 * S.card ≤ (k + 1) * (S.card - ((k - 1) * l - 2)) + (k + 1) := by
      rw [ha_kp1] at hubH; omega
    have hcombz : 2 * (S.card : ℤ) ≤ ((k : ℤ) + 1) * (S.card - ((k - 1) * l - 2)) + (k + 1) := by
      have h1 : 1 ≤ k := by omega
      have hkl_ge : 2 ≤ (k - 1) * l := by omega
      zify [h1, hkl_ge, hSge] at hcomb
      exact hcomb
    have h1 : ((k : ℤ) + 1) * ((k - 1) * l - 3) ≤ ((k : ℤ) - 1) * S.card := by linarith only [hcombz]
    have h2 : ((k : ℤ) - 1) * S.card ≤ ((k : ℤ) - 1) * (k * l - 3) := by nlinarith only [hkz, hSz]
    have hkl_le6 : ((k : ℤ) - 1) * l ≤ 6 := by nlinarith only [h1, h2]
    have hk3z : (k : ℤ) = 3 := by nlinarith only [hkz, hlz, hkl_le6]
    have hl3z : (l : ℤ) = 3 := by nlinarith only [hkz, hlz, hkl_le6]
    have hk3 : k = 3 := by omega
    have hl3 : l = 3 := by omega
    have hS6 : S.card = 6 := by subst hk3 hl3; omega
    exact Or.inr (Or.inl ⟨hk3, hl3, hS6⟩)
  · -- Case 5: a ≥ k + 2
    exfalso
    have hSge := hS_ge_H (by omega)
    have hlb : (a - k) * S.card ≤ ∑ i ∈ H, c0 i := by
      rw [hsumH_eq]
      calc (a - k) * S.card = ∑ _v ∈ S, (a - k) := by simp [mul_comm]
        _ ≤ ∑ v ∈ S, (H \ v.1).card := Finset.sum_le_sum fun v _ => by
            have := hv_sdiff v
            have : (v.1 ∩ H).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans v.2.le
            omega
    have hcomb : (a - k) * S.card ≤ a * (S.card - ((k - 1) * l - 2)) := hlb.trans hubH
    have haz : (k : ℤ) + 2 ≤ a := by omega
    have hcombz : ((a : ℤ) - k) * S.card ≤ a * (S.card - ((k - 1) * l - 2)) := by
      have h1 : 1 ≤ k := by omega
      have h2 : k ≤ a := by omega
      have hkl_ge : 2 ≤ (k - 1) * l := by omega
      zify [h1, h2, hkl_ge, hSge] at hcomb
      exact hcomb
    have h1 : (a : ℤ) * (((k : ℤ) - 1) * l - 2) ≤ (k : ℤ) * S.card := by
      have hexp : ((a : ℤ) - k) * S.card - (a : ℤ) * (S.card - (((k : ℤ) - 1) * l - 2)) =
          (a : ℤ) * (((k : ℤ) - 1) * l - 2) - (k : ℤ) * S.card := by ring
      linarith only [hcombz, hexp]
    have h2 : (k : ℤ) * S.card ≤ (k : ℤ) * (k * l - 3) := by nlinarith only [hkz, hSz]
    have h3 : ((k : ℤ) + 2) * ((k - 1) * l - 2) ≤ (a : ℤ) * ((k - 1) * l - 2) := by
      have hpos : (0 : ℤ) ≤ ((k : ℤ) - 1) * l - 2 := by nlinarith only [hkz, hlz]
      nlinarith only [haz, hpos]
    nlinarith only [hkz, hlz, h1, h2, h3]

end MiddleRankSplice
section MiddleRankSpecial

open Classical in
/-- Exact structure of an unbalanced heavy set `H` of size `k` in `JV (k + l) k` when
`S.card = l * (k - 1) + 1` and every `j ∉ H` has `c₁(j) ≤ k - 1`. -/
lemma exact_heavy_structure {k l : ℕ} (hk : 2 ≤ k)
    (S : Finset (JV (k + l) k)) (H : Finset (Fin (k + l)))
    (hH : H.card = k) (hS : S.card = l * (k - 1) + 1)
    (hL_ub : ∀ j ∉ H, (S.filter fun v => j ∈ v.1).card ≤ k - 1) :
    (⟨H, hH⟩ : JV (k + l) k) ∈ S ∧
    (∀ v ∈ S, v = ⟨H, hH⟩ ∨ ((v.1 ∩ (Finset.univ \ H)).card = 1 ∧ (v.1 ∩ H).card = k - 1)) ∧
    (∀ j ∉ H, (S.filter fun v => j ∈ v.1).card = k - 1) ∧
    (∑ i ∈ H, (S.filter fun v => i ∉ v.1).card = S.card - 1) := by
  let L : Finset (Fin (k + l)) := Finset.univ \ H
  have hL_card : L.card = l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, Fintype.card_fin, hH]
    omega
  have hv_split : ∀ v : JV (k + l) k, (v.1 ∩ H).card + (v.1 ∩ L).card = k := by
    intro v
    have hdisj : Disjoint (v.1 ∩ H) (v.1 ∩ L) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hunion : (v.1 ∩ H) ∪ (v.1 ∩ L) = v.1 := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, L, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, v.2]
  have hv_zero_iff : ∀ v : JV (k + l) k, (v.1 ∩ L).card = 0 ↔ v = ⟨H, hH⟩ := by
    intro v
    constructor
    · intro hc0
      have hH_card : (v.1 ∩ H).card = k := by have := hv_split v; omega
      have h1 : v.1 ∩ H = v.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hH_card, v.2])
      have h2 : v.1 ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hH_card, hH])
      exact Subtype.ext (h1.symm.trans h2)
    · rintro rfl
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (Finset.mem_inter.mp hx).1
  have hsumL_eq : ∑ j ∈ L, (S.filter fun v => j ∈ v.1).card = ∑ v ∈ S, (v.1 ∩ L).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
  have hsumL_le : ∑ j ∈ L, (S.filter fun v => j ∈ v.1).card ≤ l * (k - 1) := by
    calc ∑ j ∈ L, (S.filter fun v => j ∈ v.1).card
        ≤ ∑ _j ∈ L, (k - 1) := Finset.sum_le_sum fun j hj => hL_ub j (Finset.mem_sdiff.mp hj).2
      _ = l * (k - 1) := by simp [hL_card]
  have hH_mem : (⟨H, hH⟩ : JV (k + l) k) ∈ S := by
    by_contra hnot
    have hge : S.card ≤ ∑ v ∈ S, (v.1 ∩ L).card := by
      calc S.card = ∑ _v ∈ S, 1 := by simp
        _ ≤ ∑ v ∈ S, (v.1 ∩ L).card := Finset.sum_le_sum fun v hv => by
            have hne : v ≠ ⟨H, hH⟩ := fun h => hnot (h ▸ hv)
            have : (v.1 ∩ L).card ≠ 0 := fun hc0 => hne ((hv_zero_iff v).mp hc0)
            omega
    omega
  have hsum_er_ge : S.card - 1 ≤ ∑ v ∈ S.erase ⟨H, hH⟩, (v.1 ∩ L).card := by
    calc S.card - 1 = (S.erase ⟨H, hH⟩).card := (Finset.card_erase_of_mem hH_mem).symm
      _ = ∑ _v ∈ S.erase ⟨H, hH⟩, 1 := by simp
      _ ≤ ∑ v ∈ S.erase ⟨H, hH⟩, (v.1 ∩ L).card := Finset.sum_le_sum fun v hv => by
          have hne : v ≠ ⟨H, hH⟩ := (Finset.mem_erase.mp hv).1
          have : (v.1 ∩ L).card ≠ 0 := fun hc0 => hne ((hv_zero_iff v).mp hc0)
          omega
  have hsum_split : ∑ v ∈ S, (v.1 ∩ L).card = ∑ v ∈ S.erase ⟨H, hH⟩, (v.1 ∩ L).card := by
    have htot := Finset.add_sum_erase S (fun v => (v.1 ∩ L).card) hH_mem
    have h0 : ((⟨H, hH⟩ : JV (k + l) k).1 ∩ L).card = 0 := (hv_zero_iff ⟨H, hH⟩).mpr rfl
    omega
  have hsum_er_eq : ∑ v ∈ S.erase ⟨H, hH⟩, (v.1 ∩ L).card = S.card - 1 := by omega
  have hstruct : ∀ v ∈ S, v = ⟨H, hH⟩ ∨ ((v.1 ∩ L).card = 1 ∧ (v.1 ∩ H).card = k - 1) := by
    intro v hv
    by_cases hvH : v = ⟨H, hH⟩
    · exact Or.inl hvH
    · right
      have hv_er : v ∈ S.erase ⟨H, hH⟩ := Finset.mem_erase.mpr ⟨hvH, hv⟩
      have hge1 : 1 ≤ (v.1 ∩ L).card := by
        have : (v.1 ∩ L).card ≠ 0 := fun hc0 => hvH ((hv_zero_iff v).mp hc0)
        omega
      have hc1 : (v.1 ∩ L).card = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ (v.1 ∩ L).card := by omega
        have htot := Finset.add_sum_erase (S.erase ⟨H, hH⟩) (fun u => (u.1 ∩ L).card) hv_er
        have hrest : (S.erase ⟨H, hH⟩).card - 1 ≤ ∑ u ∈ (S.erase ⟨H, hH⟩).erase v, (u.1 ∩ L).card := by
          calc (S.erase ⟨H, hH⟩).card - 1 = ((S.erase ⟨H, hH⟩).erase v).card := (Finset.card_erase_of_mem hv_er).symm
            _ = ∑ _u ∈ (S.erase ⟨H, hH⟩).erase v, 1 := by simp
            _ ≤ ∑ u ∈ (S.erase ⟨H, hH⟩).erase v, (u.1 ∩ L).card := Finset.sum_le_sum fun u hu => by
                have hne : u ≠ ⟨H, hH⟩ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
                have : (u.1 ∩ L).card ≠ 0 := fun hc0 => hne ((hv_zero_iff u).mp hc0)
                omega
        have her_card : (S.erase ⟨H, hH⟩).card = S.card - 1 := Finset.card_erase_of_mem hH_mem
        omega
      have := hv_split v
      exact ⟨hc1, by omega⟩
  have hL_eq : ∀ j ∉ H, (S.filter fun v => j ∈ v.1).card = k - 1 := by
    intro j hj
    have hjL : j ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
    have hle := hL_ub j hj
    by_contra hne
    have hlt : (S.filter fun v => j ∈ v.1).card < k - 1 := by omega
    have htot := Finset.add_sum_erase L (fun x => (S.filter fun v => x ∈ v.1).card) hjL
    have hrest : ∑ x ∈ L.erase j, (S.filter fun v => x ∈ v.1).card ≤ (l - 1) * (k - 1) := by
      calc ∑ x ∈ L.erase j, (S.filter fun v => x ∈ v.1).card
          ≤ ∑ _x ∈ L.erase j, (k - 1) := Finset.sum_le_sum fun x hx =>
              hL_ub x (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2
        _ = (L.erase j).card * (k - 1) := by simp
        _ = (l - 1) * (k - 1) := by rw [Finset.card_erase_of_mem hjL, hL_card]
    have hmul : (l - 1) * (k - 1) + (k - 1) = l * (k - 1) := by
      have hlpos : 1 ≤ l := by
        have : 0 < L.card := Finset.card_pos.mpr ⟨j, hjL⟩
        omega
      zify [hlpos, show 1 ≤ k by omega]; ring
    omega
  have hsumH : ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card = S.card - 1 := by
    have hdouble : ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card = ∑ v ∈ S, (H \ v.1).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_sdiff]
    rw [hdouble]
    have htot := Finset.add_sum_erase S (fun v => (H \ v.1).card) hH_mem
    have h0 : (H \ (⟨H, hH⟩ : JV (k + l) k).1).card = 0 := by simp
    have h1 : ∀ v ∈ S.erase ⟨H, hH⟩, (H \ v.1).card = 1 := by
      intro v hv
      have hne : v ≠ ⟨H, hH⟩ := (Finset.mem_erase.mp hv).1
      have hvS : v ∈ S := Finset.mem_of_mem_erase hv
      have hcap : (v.1 ∩ H).card = k - 1 := (hstruct v hvS).resolve_left hne |>.2
      have hdisj : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hunion : (H \ v.1) ∪ (v.1 ∩ H) = H := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, hH])
      omega
    rw [← htot, h0, zero_add, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hH_mem]
  exact ⟨hH_mem, hstruct, hL_eq, hsumH⟩

open Classical in
/-- Helper: swapping `a : Fin (n + 1)` to `Fin.last n` makes `sliceS0` have size `(S.filter (a ∉ ·.1)).card`. -/
lemma card_sliceS0_swap {n k : ℕ} (S : Finset (JV (n + 1) k)) (a : Fin (n + 1)) :
    (sliceS0 (S.map (permJV (Equiv.swap a (Fin.last n))).toEmbedding)).card =
      (S.filter fun v => a ∉ v.1).card := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap a (Fin.last n)
  rw [card_sliceS0_eq]
  refine Finset.card_bij (fun v _ => (permJV σ).symm v) ?_ (fun _ _ _ _ h => (permJV σ).symm.injective h) ?_
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS', hnotlast⟩
    rcases Finset.mem_map.mp hvS' with ⟨u, huS, rfl⟩
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hnotlast ⊢
    refine Finset.mem_filter.mpr ⟨huS, fun hau => hnotlast ?_⟩
    exact Finset.mem_map.mpr ⟨a, hau, by simp [σ]⟩
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, ha_not⟩
    refine ⟨permJV σ u, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨u, huS, rfl⟩, fun hlast => ?_⟩,
      (permJV σ).symm_apply_apply u⟩
    rcases Finset.mem_map.mp hlast with ⟨x, hxu, hxσ⟩
    have hxa : x = a := σ.injective (by simpa [σ] using hxσ)
    exact ha_not (hxa ▸ hxu)

open Classical in
/-- Unbalanced `J(7, 3)` with `|S| = 9`, `|H| = 3`: splits along a heavy coord `a ∈ H` with
`c₀(a) = 3` into `J(6, 3) \ 3` (by `h63`) and `g62_6a` or `g62_6b` (certified HC!). -/
lemma hamiltonConnected_73_unbal (S : Finset (JV 7 3)) (hS : S.card = 9)
    (h63 : ∀ S' : Finset (JV 6 3), S'.card ≤ 6 → HamiltonConnected ((johnson 6 3).induce {v | v ∉ S'}))
    (H : Finset (Fin 7)) (hH : H.card = 3)
    (hH_ub : ∀ i ∈ H, (S.filter fun v => i ∉ v.1).card ≤ 3)
    (hL_ub : ∀ j ∉ H, (S.filter fun v => j ∈ v.1).card ≤ 2) :
    HamiltonConnected ((johnson 7 3).induce {v | v ∉ S}) := by
  obtain ⟨hH_mem, hstruct, _, hsumH⟩ :=
    exact_heavy_structure (k := 3) (l := 4) (by omega) S H hH (by omega) hL_ub
  obtain ⟨p, q, r, hpq, hpr, hqr, hHeq⟩ := Finset.card_eq_three.mp hH
  have hpH : p ∈ H := by rw [hHeq]; simp
  have hqH : q ∈ H := by rw [hHeq]; simp
  have hrH : r ∈ H := by rw [hHeq]; simp
  have hsum3 : (S.filter fun v => p ∉ v.1).card + (S.filter fun v => q ∉ v.1).card +
      (S.filter fun v => r ∉ v.1).card = 8 := by
    have hsumH' : ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card = 8 := by
      have h1 : ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card = S.card - 1 := by convert hsumH
      omega
    rw [hHeq, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at hsumH'
    omega
  have hp_le := hH_ub p hpH
  have hq_le := hH_ub q hqH
  have hr_le := hH_ub r hrH
  have hord : ∃ a b c : Fin 7, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H = {a, b, c} ∧
      (S.filter fun v => a ∉ v.1).card = 3 ∧
      (S.filter fun v => b ∉ v.1).card = 2 ∧
      (S.filter fun v => c ∉ v.1).card = 3 := by
    by_cases hq2 : (S.filter fun v => q ∉ v.1).card = 2
    · exact ⟨p, q, r, hpq, hpr, hqr, hHeq, by omega, hq2, by omega⟩
    · by_cases hp2 : (S.filter fun v => p ∉ v.1).card = 2
      · exact ⟨q, p, r, hpq.symm, hqr, hpr, by rw [hHeq]; ext x; simp; tauto, by omega, hp2, by omega⟩
      · exact ⟨p, r, q, hpr, hpq, hqr.symm, by rw [hHeq]; ext x; simp; tauto, by omega, by omega, by omega⟩
  obtain ⟨a, b, c, hab, hac, hbc, hHabc, hca3, hcb2, hcc3⟩ := hord
  let σ₀ : Equiv.Perm (Fin 7) := Equiv.swap a (Fin.last 6)
  let S' : Finset (JV 7 3) := S.map (permJV σ₀).toEmbedding
  apply hamiltonConnected_of_perm σ₀ S
  have hS'card : S'.card = 9 := by rw [Finset.card_map, hS]
  have hS0card : (sliceS0 S').card = 3 := by rw [card_sliceS0_swap, hca3]
  have hS1card : (sliceS1 (by omega : 1 ≤ 3) S').card = 6 := by
    have := card_sliceS0_add_card_sliceS1 (by omega : 1 ≤ 3) S'; omega
  set S₁ : Finset (JV 6 2) := sliceS1 (by omega : 1 ≤ 3) S'
  have hb_ne : σ₀ b ≠ Fin.last 6 := fun h => hab (σ₀.injective (by simpa [σ₀] using h)).symm
  have hc_ne : σ₀ c ≠ Fin.last 6 := fun h => hac (σ₀.injective (by simpa [σ₀] using h)).symm
  obtain ⟨b', hb'⟩ := Fin.exists_castSucc_eq.mpr hb_ne
  obtain ⟨c', hc'⟩ := Fin.exists_castSucc_eq.mpr hc_ne
  have hb'c' : b' ≠ c' := fun h => hbc (σ₀.injective (hb'.symm.trans ((congrArg Fin.castSucc h).trans hc')))
  have hf_bc : faultAdj S₁ b' c' := by
    refine ⟨hb'c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨⟨H, hH⟩, hH_mem, ?_⟩⟩⟩
    apply Subtype.ext
    change H.map σ₀.toEmbedding = insert (Fin.last 6) (({b', c'} : Finset (Fin 6)).map Fin.castSuccEmb)
    rw [hHabc]
    ext x
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply,
      Fin.coe_castSuccEmb]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (by simp [σ₀])
      · exact Or.inr ⟨b', Or.inl rfl, hb'⟩
      · exact Or.inr ⟨c', Or.inr rfl, hc'⟩
    · rintro (rfl | ⟨y, rfl | rfl, rfl⟩)
      · exact ⟨a, Or.inl rfl, by simp [σ₀]⟩
      · exact ⟨b, Or.inr (Or.inl rfl), hb'.symm⟩
      · exact ⟨c, Or.inr (Or.inr rfl), hc'.symm⟩
  let L' : Finset (Fin 6) := (Finset.univ.erase b').erase c'
  have hL'_card : L'.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb'c'.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hnbr_count : ∀ (u w : Fin 7) (u' : Fin 6),
      u ≠ a → w ≠ a → u ≠ w → H = {a, u, w} → u'.castSucc = σ₀ u →
      (L'.filter fun x => faultAdj S₁ u' x).card = (S.filter fun v => w ∉ v.1).card := by
    intro u w u' hua hwa huw hHuw hu'
    have hu'L : u' ∉ L' := by
      intro hu'in
      have huH : u ∈ H := by rw [hHuw]; simp
      rw [hHabc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huH
      rcases huH with rfl | rfl | rfl
      · exact hua rfl
      · have : u' = b' := Fin.castSucc_injective 6 (hu'.trans hb'.symm)
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu'in).2).1 this
      · have : u' = c' := Fin.castSucc_injective 6 (hu'.trans hc'.symm)
        exact (Finset.mem_erase.mp hu'in).1 this
    refine Finset.card_bij (fun x hx =>
      have hux : u' ≠ x := fun h => hu'L (h ▸ (Finset.mem_filter.mp hx).1)
      (permJV σ₀).symm (embed1 (by omega : 1 ≤ 3) ⟨{u', x}, Finset.card_pair hux⟩)) ?_ ?_ ?_
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      have hfx := (Finset.mem_filter.mp hx).2
      have hux : u' ≠ x := hfx.1
      have hmemS' : embed1 (by omega : 1 ≤ 3) ⟨{u', x}, Finset.card_pair hux⟩ ∈ S' :=
        (Finset.mem_filter.mp hfx.2).2
      rcases Finset.mem_map.mp hmemS' with ⟨v, hvS, hv_eq⟩
      simp only [Equiv.toEmbedding_apply] at hv_eq
      have hsymm : (permJV σ₀).symm (embed1 (by omega : 1 ≤ 3) ⟨{u', x}, Finset.card_pair hux⟩) = v := by
        rw [← hv_eq, (permJV σ₀).symm_apply_apply v]
      rw [hsymm]
      refine Finset.mem_filter.mpr ⟨hvS, fun hwv => ?_⟩
      have hσw : σ₀ w ∈ (embed1 (by omega : 1 ≤ 3) ⟨{u', x}, Finset.card_pair hux⟩).1 := by
        rw [← hv_eq]; exact Finset.mem_map.mpr ⟨w, hwv, rfl⟩
      simp only [embed1_val, Finset.mem_insert, Finset.mem_map, Finset.mem_singleton, Fin.coe_castSuccEmb] at hσw
      rcases hσw with hlast | ⟨y, hy_eq | hy_eq, hy⟩
      · exact hwa (σ₀.injective (by simpa [σ₀] using hlast))
      · rw [hy_eq] at hy
        exact huw (σ₀.injective (hu'.symm.trans hy))
      · rw [hy_eq] at hy
        have hwH : w ∈ H := by rw [hHuw]; simp
        rw [hHabc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwH
        rcases hwH with rfl | rfl | rfl
        · exact hwa rfl
        · have : x = b' := Fin.castSucc_injective 6 (hy.trans hb'.symm)
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxL).2).1 this
        · have : x = c' := Fin.castSucc_injective 6 (hy.trans hc'.symm)
          exact (Finset.mem_erase.mp hxL).1 this
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : u' ≠ x₁ := fun h => hu'L (h ▸ (Finset.mem_filter.mp hx₁).1)
      have h2 : u' ≠ x₂ := fun h => hu'L (h ▸ (Finset.mem_filter.mp hx₂).1)
      have hsub := (embed1 (by omega : 1 ≤ 3)).injective ((permJV σ₀).symm.injective heq)
      have hset : ({u', x₁} : Finset (Fin 6)) = {u', x₂} := congrArg Subtype.val hsub
      have hm : x₁ ∈ ({u', x₂} : Finset (Fin 6)) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left h1.symm
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hw_not⟩
      have hv_ne_H : v ≠ ⟨H, hH⟩ := fun h => hw_not (by rw [h]; change w ∈ H; rw [hHuw]; simp)
      rcases (hstruct v hvS).resolve_left hv_ne_H with ⟨hvL1, hvH2⟩
      have hvH_eq : v.1 ∩ H = {a, u} := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hvH2, Finset.card_pair hua.symm])
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzv, hzH⟩
        rw [hHuw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hzv hw_not
      have hav : a ∈ v.1 := (Finset.mem_inter.mp (by rw [hvH_eq]; simp : a ∈ v.1 ∩ H)).1
      have huv : u ∈ v.1 := (Finset.mem_inter.mp (by rw [hvH_eq]; simp : u ∈ v.1 ∩ H)).1
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hvL1
      have hy_mem : y ∈ v.1 ∩ (Finset.univ \ H) := by rw [hy_eq]; exact Finset.mem_singleton_self y
      have hyv : y ∈ v.1 := (Finset.mem_inter.mp hy_mem).1
      have hy_notH : y ∉ H := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy_mem).2).2
      have hya : y ≠ a := fun h => hy_notH (h ▸ by rw [hHuw]; simp)
      have hy_last : σ₀ y ≠ Fin.last 6 := fun h => hya (σ₀.injective (by simpa [σ₀] using h))
      obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr hy_last
      have hxL' : x ∈ L' := by
        refine Finset.mem_erase.mpr ⟨fun hxc => hy_notH ?_, Finset.mem_erase.mpr ⟨fun hxb => hy_notH ?_, Finset.mem_univ _⟩⟩
        · have : y = c := σ₀.injective (hx.symm.trans ((congrArg Fin.castSucc hxc).trans hc'))
          rw [this, hHabc]; simp
        · have : y = b := σ₀.injective (hx.symm.trans ((congrArg Fin.castSucc hxb).trans hb'))
          rw [this, hHabc]; simp
      have hux : u' ≠ x := fun h => hu'L (h ▸ hxL')
      have hv_eq_3 : v.1 = {a, u, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by
          rw [v.2, Finset.card_insert_of_notMem (by simp [hua.symm, hya.symm]),
            Finset.card_pair (fun h => hy_notH (by rw [← h, hHuw]; simp))])).symm
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exact hav; exact huv; exact hyv
      have hemb_eq : embed1 (by omega : 1 ≤ 3) ⟨{u', x}, Finset.card_pair hux⟩ = permJV σ₀ v := by
        apply Subtype.ext
        change insert (Fin.last 6) (({u', x} : Finset (Fin 6)).map Fin.castSuccEmb) = v.1.map σ₀.toEmbedding
        rw [hv_eq_3]
        ext z
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_singleton, Fin.coe_castSuccEmb,
          Equiv.toEmbedding_apply]
        constructor
        · rintro (rfl | ⟨t, rfl | rfl, rfl⟩)
          · exact ⟨a, Or.inl rfl, by simp [σ₀]⟩
          · exact ⟨u, Or.inr (Or.inl rfl), hu'.symm⟩
          · exact ⟨y, Or.inr (Or.inr rfl), hx.symm⟩
        · rintro ⟨t, rfl | rfl | rfl, rfl⟩
          · exact Or.inl (by simp [σ₀])
          · exact Or.inr ⟨u', Or.inl rfl, hu'⟩
          · exact Or.inr ⟨x, Or.inr rfl, hx⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨hxL', hux, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hemb_eq ▸ Finset.mem_map.mpr ⟨v, hvS, rfl⟩⟩⟩, ?_⟩
      exact (congrArg (permJV σ₀).symm hemb_eq).trans ((permJV σ₀).symm_apply_apply v)
  let Nb : Finset (Fin 6) := L'.filter fun x => faultAdj S₁ b' x
  let Nc : Finset (Fin 6) := L'.filter fun x => faultAdj S₁ c' x
  have hNb3 : Nb.card = 3 := (hnbr_count b c b' hab.symm hac.symm hbc hHabc hb').trans hcc3
  have hNc2 : Nc.card = 2 := (hnbr_count c b c' hac.symm hab.symm hbc.symm (by rw [hHabc]; ext x; simp; tauto) hc').trans hcb2
  have hinter_ge1 : 1 ≤ (Nb ∩ Nc).card := by
    have hu := Finset.card_union_add_card_inter Nb Nc
    have hle4 : (Nb ∪ Nc).card ≤ 4 := (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans hL'_card.le
    omega
  have hinter_le2 : (Nb ∩ Nc).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hNc2.le
  have hfinish : ∀ (σ₁ : Equiv.Perm (Fin 6)) (T : Finset (JV 6 2)),
      S₁.map (permJV σ₁).toEmbedding = T →
      HamiltonConnected ((johnson 6 2).induce {t | t ∉ T}) →
      bad0 (by omega : 1 ≤ 3) (∅ : Finset (JV 6 3)) T = 9 →
      HamiltonConnected ((johnson 7 3).induce {v | v ∉ S'}) := by
    intro σ₁ T hT hThc hbadT
    apply hamiltonConnected_of_perm (extendPermLast σ₁) S'
    let S'' := S'.map (permJV (extendPermLast σ₁)).toEmbedding
    have hS0'' : (sliceS0 S'').card = 3 := by
      rw [sliceS0_extendPermLast, Finset.card_map, hS0card]
    have hS1'' : sliceS1 (by omega : 1 ≤ 3) S'' = T := by
      rw [sliceS1_extendPermLast, hT]
    have hS1''_card : (sliceS1 (by omega : 1 ≤ 3) S'').card = 6 := by
      rw [sliceS1_extendPermLast, Finset.card_map, hS1card]
    refine hamiltonConnected_of_last_split (by omega : 1 ≤ 3) S'' (h63 _ (by omega)) (by rw [hS1'']; exact hThc) ?_ ?_
    · have hb0 : bad0 (by omega : 1 ≤ 3) (sliceS0 S'') (sliceS1 (by omega : 1 ≤ 3) S'') ≤ 9 := by
        calc bad0 (by omega : 1 ≤ 3) (sliceS0 S'') (sliceS1 (by omega : 1 ≤ 3) S'')
            ≤ bad0 (by omega : 1 ≤ 3) ∅ (sliceS1 (by omega : 1 ≤ 3) S'') := bad0_le_empty _ _ _
          _ = 9 := by rw [hS1'', hbadT]
      have hch : (6 : ℕ).choose 3 = 20 := rfl
      omega
    · have hb1 := bad1_mul_bound (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ 6) (sliceS0 S'') (sliceS1 (by omega : 1 ≤ 3) S'')
      have hch : (6 : ℕ).choose (3 - 1) = 15 := rfl
      omega
  rcases (show (Nb ∩ Nc).card = 2 ∨ (Nb ∩ Nc).card = 1 by omega) with hi2 | hi1
  · -- Overlap 2: Nc ⊆ Nb -> g62_6a_S!
    have hNc_sub_Nb : Nc ⊆ Nb := by
      have : Nb ∩ Nc = Nc := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro x hx; exact (Finset.mem_inter.mp (this.symm ▸ hx)).1
    obtain ⟨z₁, z₂, hz12, hNc_eq⟩ := Finset.card_eq_two.mp hNc2
    have hNb_sdiff : (Nb \ Nc).card = 1 := by
      rw [Finset.card_sdiff_of_subset hNc_sub_Nb, hNb3, hNc2]
    obtain ⟨z₃, hz3_eq⟩ := Finset.card_eq_one.mp hNb_sdiff
    have hL_sdiff : (L' \ Nb).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL'_card, hNb3]
    obtain ⟨z₄, hz4_eq⟩ := Finset.card_eq_one.mp hL_sdiff
    have hz1_Nc : z₁ ∈ Nc := by rw [hNc_eq]; simp
    have hz2_Nc : z₂ ∈ Nc := by rw [hNc_eq]; simp
    have hz1_Nb : z₁ ∈ Nb := hNc_sub_Nb hz1_Nc
    have hz2_Nb : z₂ ∈ Nb := hNc_sub_Nb hz2_Nc
    have hz3_mem : z₃ ∈ Nb \ Nc := by rw [hz3_eq]; exact Finset.mem_singleton_self z₃
    have hz4_mem : z₄ ∈ L' \ Nb := by rw [hz4_eq]; exact Finset.mem_singleton_self z₄
    have hz3_Nb : z₃ ∈ Nb := (Finset.mem_sdiff.mp hz3_mem).1
    have hz3_notNc : z₃ ∉ Nc := (Finset.mem_sdiff.mp hz3_mem).2
    have hz4_L' : z₄ ∈ L' := (Finset.mem_sdiff.mp hz4_mem).1
    have hz4_notNb : z₄ ∉ Nb := (Finset.mem_sdiff.mp hz4_mem).2
    have hb'_notL' : ∀ z ∈ L', b' ≠ z := fun z hz h => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 h.symm
    have hc'_notL' : ∀ z ∈ L', c' ≠ z := fun z hz h => (Finset.mem_erase.mp hz).1 h.symm
    obtain ⟨σ₁, h0, h1, h2, h3, h4, _⟩ := exists_perm6 b' c' z₁ z₂ z₃ z₄ hb'c'
      (hb'_notL' z₁ (Finset.mem_filter.mp hz1_Nb).1) (hb'_notL' z₂ (Finset.mem_filter.mp hz2_Nb).1)
      (hb'_notL' z₃ (Finset.mem_filter.mp hz3_Nb).1) (hb'_notL' z₄ hz4_L')
      (hc'_notL' z₁ (Finset.mem_filter.mp hz1_Nb).1) (hc'_notL' z₂ (Finset.mem_filter.mp hz2_Nb).1)
      (hc'_notL' z₃ (Finset.mem_filter.mp hz3_Nb).1) (hc'_notL' z₄ hz4_L')
      hz12 (fun h => hz3_notNc (h ▸ hz1_Nc)) (fun h => hz4_notNb (h ▸ hz1_Nb))
      (fun h => hz3_notNc (h ▸ hz2_Nc)) (fun h => hz4_notNb (h ▸ hz2_Nb))
      (fun h => hz4_notNb (h ▸ hz3_Nb))
    refine hfinish σ₁ g62_6a_S ?_ g62_6a_hc bad0_empty_g62_6a
    refine map_permJV_eq_of_subset σ₁ S₁ g62_6a_S (by rw [hS1card, g62_6a_S_card]) ?_
    intro e he; simp only [g62_6a_S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hf_bc h0 h1
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz1_Nb).2 h0 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz2_Nb).2 h0 h3
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz3_Nb).2 h0 h4
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz1_Nc).2 h1 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz2_Nc).2 h1 h3
  · -- Overlap 1 -> g62_6b_S!
    obtain ⟨z₁, hz1_eq⟩ := Finset.card_eq_one.mp hi1
    have hNb_sdiff : (Nb \ Nc).card = 2 := by
      have := Finset.card_sdiff_add_card_inter Nb Nc; omega
    obtain ⟨z₂, z₃, hz23, hz23_eq⟩ := Finset.card_eq_two.mp hNb_sdiff
    have hNc_sdiff : (Nc \ Nb).card = 1 := by
      have := Finset.card_sdiff_add_card_inter Nc Nb
      rw [Finset.inter_comm] at this; omega
    obtain ⟨z₄, hz4_eq⟩ := Finset.card_eq_one.mp hNc_sdiff
    have hz1_inter : z₁ ∈ Nb ∩ Nc := by rw [hz1_eq]; exact Finset.mem_singleton_self z₁
    have hz1_Nb : z₁ ∈ Nb := (Finset.mem_inter.mp hz1_inter).1
    have hz1_Nc : z₁ ∈ Nc := (Finset.mem_inter.mp hz1_inter).2
    have hz2_mem : z₂ ∈ Nb \ Nc := by rw [hz23_eq]; simp
    have hz3_mem : z₃ ∈ Nb \ Nc := by rw [hz23_eq]; simp
    have hz4_mem : z₄ ∈ Nc \ Nb := by rw [hz4_eq]; exact Finset.mem_singleton_self z₄
    have hz2_Nb : z₂ ∈ Nb := (Finset.mem_sdiff.mp hz2_mem).1
    have hz2_notNc : z₂ ∉ Nc := (Finset.mem_sdiff.mp hz2_mem).2
    have hz3_Nb : z₃ ∈ Nb := (Finset.mem_sdiff.mp hz3_mem).1
    have hz3_notNc : z₃ ∉ Nc := (Finset.mem_sdiff.mp hz3_mem).2
    have hz4_Nc : z₄ ∈ Nc := (Finset.mem_sdiff.mp hz4_mem).1
    have hz4_notNb : z₄ ∉ Nb := (Finset.mem_sdiff.mp hz4_mem).2
    have hb'_notL' : ∀ z ∈ L', b' ≠ z := fun z hz h => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 h.symm
    have hc'_notL' : ∀ z ∈ L', c' ≠ z := fun z hz h => (Finset.mem_erase.mp hz).1 h.symm
    obtain ⟨σ₁, h0, h1, h2, h3, h4, h5⟩ := exists_perm6 b' c' z₁ z₂ z₃ z₄ hb'c'
      (hb'_notL' z₁ (Finset.mem_filter.mp hz1_Nb).1) (hb'_notL' z₂ (Finset.mem_filter.mp hz2_Nb).1)
      (hb'_notL' z₃ (Finset.mem_filter.mp hz3_Nb).1) (hb'_notL' z₄ (Finset.mem_filter.mp hz4_Nc).1)
      (hc'_notL' z₁ (Finset.mem_filter.mp hz1_Nb).1) (hc'_notL' z₂ (Finset.mem_filter.mp hz2_Nb).1)
      (hc'_notL' z₃ (Finset.mem_filter.mp hz3_Nb).1) (hc'_notL' z₄ (Finset.mem_filter.mp hz4_Nc).1)
      (fun h => hz2_notNc (h ▸ hz1_Nc)) (fun h => hz3_notNc (h ▸ hz1_Nc)) (fun h => hz4_notNb (h ▸ hz1_Nb))
      hz23 (fun h => hz4_notNb (h ▸ hz2_Nb)) (fun h => hz4_notNb (h ▸ hz3_Nb))
    refine hfinish σ₁ g62_6b_S ?_ g62_6b_hc bad0_empty_g62_6b
    refine map_permJV_eq_of_subset σ₁ S₁ g62_6b_S (by rw [hS1card, g62_6b_S_card]) ?_
    intro e he; simp only [g62_6b_S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hf_bc h0 h1
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz1_Nb).2 h0 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz2_Nb).2 h0 h3
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz3_Nb).2 h0 h4
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz1_Nc).2 h1 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) (Finset.mem_filter.mp hz4_Nc).2 h1 h5

open Classical in
set_option maxHeartbeats 800000 in
/-- Unbalanced `J(8, 4)` with `|S| = 13`, `|H| = 4`: outer split on `h₀ ∈ H` into `J(7, 4) \ 3`
and `J(7, 3) \ 10`; inner split of `J(7, 3) \ 10` on `h₁' ∈ H'` into `J(6, 3) \ 3` and `g62_7`! -/
lemma hamiltonConnected_84_unbal (S : Finset (JV 8 4)) (hS : S.card = 13)
    (h74 : ∀ S' : Finset (JV 7 4), S'.card ≤ 9 → HamiltonConnected ((johnson 7 4).induce {v | v ∉ S'}))
    (h63 : ∀ S' : Finset (JV 6 3), S'.card ≤ 6 → HamiltonConnected ((johnson 6 3).induce {v | v ∉ S'}))
    (H : Finset (Fin 8)) (hH : H.card = 4)
    (hH_ub : ∀ i ∈ H, (S.filter fun v => i ∉ v.1).card ≤ 3)
    (hL_ub : ∀ j ∉ H, (S.filter fun v => j ∈ v.1).card ≤ 3) :
    HamiltonConnected ((johnson 8 4).induce {v | v ∉ S}) := by
  obtain ⟨hH_mem, hstruct, hL_eq3, hsumH⟩ :=
    exact_heavy_structure (k := 4) (l := 4) (by omega) S H hH (by omega) hL_ub
  have hH_eq3 : ∀ i ∈ H, (S.filter fun v => i ∉ v.1).card = 3 := by
    intro i hi
    have hle := hH_ub i hi
    by_contra hne
    have hlt : (S.filter fun v => i ∉ v.1).card < 3 := by omega
    have htot := Finset.add_sum_erase H (fun x => (S.filter fun v => x ∉ v.1).card) hi
    have hrest : ∑ x ∈ H.erase i, (S.filter fun v => x ∉ v.1).card ≤ 9 := by
      calc ∑ x ∈ H.erase i, (S.filter fun v => x ∉ v.1).card
          ≤ ∑ _x ∈ H.erase i, 3 := Finset.sum_le_sum fun x hx => hH_ub x (Finset.mem_of_mem_erase hx)
        _ = (H.erase i).card * 3 := by simp
        _ = 9 := by rw [Finset.card_erase_of_mem hi, hH]
    have hsumH' : ∑ x ∈ H, (S.filter fun v => x ∉ v.1).card = 12 := by
      have h1 : ∑ x ∈ H, (S.filter fun v => x ∉ v.1).card = S.card - 1 := by convert hsumH
      omega
    omega
  obtain ⟨h0, hh0⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hHer3 : (H.erase h0).card = 3 := by rw [Finset.card_erase_of_mem hh0, hH]
  obtain ⟨h1, h2, h3, h12, h13, h23, hHer_eq⟩ := Finset.card_eq_three.mp hHer3
  have hh1 : h1 ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
  have hh2 : h2 ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
  have hh3 : h3 ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
  have h01 : h0 ≠ h1 := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
  have h02 : h0 ≠ h2 := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
  have h03 : h0 ≠ h3 := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
  have hH_eq : H = {h0, h1, h2, h3} := by
    rw [← Finset.insert_erase hh0, hHer_eq]
  let σ₀ : Equiv.Perm (Fin 8) := Equiv.swap h0 (Fin.last 7)
  let S' : Finset (JV 8 4) := S.map (permJV σ₀).toEmbedding
  apply hamiltonConnected_of_perm σ₀ S
  have hS'card : S'.card = 13 := by rw [Finset.card_map, hS]
  have hS0card : (sliceS0 S').card = 3 := by rw [card_sliceS0_swap, hH_eq3 h0 hh0]
  have hS1card : (sliceS1 (by omega : 1 ≤ 4) S').card = 10 := by
    have := card_sliceS0_add_card_sliceS1 (by omega : 1 ≤ 4) S'; omega
  have hmargins := middle_rank_splice_margins_ge4 (k := 4) (l := 4) (by omega) (by omega)
    (sliceS0 S') (sliceS1 (by omega : 1 ≤ 4) S') (by omega)
  refine hamiltonConnected_of_last_split (by omega : 1 ≤ 4) S' (h74 _ (by omega)) ?_ hmargins.1 hmargins.2
  set T : Finset (JV 7 3) := sliceS1 (by omega : 1 ≤ 4) S'
  have hh1_ne : σ₀ h1 ≠ Fin.last 7 := fun h => h01 (σ₀.injective (by simpa [σ₀] using h)).symm
  have hh2_ne : σ₀ h2 ≠ Fin.last 7 := fun h => h02 (σ₀.injective (by simpa [σ₀] using h)).symm
  have hh3_ne : σ₀ h3 ≠ Fin.last 7 := fun h => h03 (σ₀.injective (by simpa [σ₀] using h)).symm
  obtain ⟨h1', hh1'⟩ := Fin.exists_castSucc_eq.mpr hh1_ne
  obtain ⟨h2', hh2'⟩ := Fin.exists_castSucc_eq.mpr hh2_ne
  obtain ⟨h3', hh3'⟩ := Fin.exists_castSucc_eq.mpr hh3_ne
  have h1'2' : h1' ≠ h2' := fun h => h12 (σ₀.injective (hh1'.symm.trans ((congrArg Fin.castSucc h).trans hh2')))
  have h1'3' : h1' ≠ h3' := fun h => h13 (σ₀.injective (hh1'.symm.trans ((congrArg Fin.castSucc h).trans hh3')))
  have h2'3' : h2' ≠ h3' := fun h => h23 (σ₀.injective (hh2'.symm.trans ((congrArg Fin.castSucc h).trans hh3')))
  let σ₁ : Equiv.Perm (Fin 7) := Equiv.swap h1' (Fin.last 6)
  let T' : Finset (JV 7 3) := T.map (permJV σ₁).toEmbedding
  apply hamiltonConnected_of_perm σ₁ T
  have hT'card : T'.card = 10 := by rw [Finset.card_map, hS1card]
  have hT_iff : ∀ t : JV 7 3, t ∈ T ↔ (permJV σ₀).symm (embed1 (by omega : 1 ≤ 4) t) ∈ S := by
    intro t
    simp only [T, sliceS1, Finset.mem_filter, Finset.mem_univ, true_and, S', Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, hvS, hv_eq⟩; rw [← hv_eq, (permJV σ₀).symm_apply_apply v]; exact hvS
    · intro hm; exact ⟨_, hm, (permJV σ₀).apply_symm_apply _⟩
  have hT0card : (sliceS0 T').card = 3 := by
    have hT0_swap : (sliceS0 T').card = (T.filter fun t => h1' ∉ t.1).card := card_sliceS0_swap T h1'
    rw [hT0_swap]
    trans (S.filter fun v => h1 ∉ v.1).card
    swap
    · exact hH_eq3 h1 hh1
    refine Finset.card_bij (fun t _ => (permJV σ₀).symm (embed1 (by omega : 1 ≤ 4) t)) ?_
      (fun _ _ _ _ h => (embed1 (by omega : 1 ≤ 4)).injective ((permJV σ₀).symm.injective h)) ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, hh1'_not⟩
      refine Finset.mem_filter.mpr ⟨(hT_iff t).mp htT, fun hh1_in => hh1'_not ?_⟩
      have hσ1 : σ₀ h1 ∈ (embed1 (by omega : 1 ≤ 4) t).1 := by
        have h2 : σ₀ h1 ∈ (permJV σ₀ ((permJV σ₀).symm (embed1 (by omega : 1 ≤ 4) t))).1 :=
          Finset.mem_map.mpr ⟨h1, hh1_in, rfl⟩
        rw [(permJV σ₀).apply_symm_apply] at h2
        exact h2
      rw [← hh1'] at hσ1
      simp only [embed1_val, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb] at hσ1
      rcases hσ1 with hlast | ⟨x, hxt, hx⟩
      · exact absurd hlast (Fin.castSucc_ne_last h1')
      · exact Fin.castSucc_injective 7 hx ▸ hxt
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hh1_not⟩
      have hv_ne_H : v ≠ ⟨H, hH⟩ := fun h => hh1_not (by rw [h]; exact hh1)
      have hvH3 : (v.1 ∩ H).card = 3 := (hstruct v hvS).resolve_left hv_ne_H |>.2
      have hvH_eq : v.1 ∩ H = {h0, h2, h3} := by
        refine Finset.eq_of_subset_of_card_le ?_ (by
          rw [hvH3, Finset.card_insert_of_notMem (by simp [h02, h03]), Finset.card_pair h23])
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzv, hzH⟩
        rw [hH_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with rfl | rfl | rfl | rfl
        · simp
        · exact absurd hzv hh1_not
        · simp
        · simp
      have hh0_in : h0 ∈ v.1 := (Finset.mem_inter.mp (by rw [hvH_eq]; simp : h0 ∈ v.1 ∩ H)).1
      have hlast : Fin.last 7 ∈ (permJV σ₀ v).1 := Finset.mem_map.mpr ⟨h0, hh0_in, by simp [σ₀]⟩
      obtain ⟨t, ht_eq⟩ := embed1_surj (by omega : 1 ≤ 4) (permJV σ₀ v) hlast
      refine ⟨t, Finset.mem_filter.mpr ⟨(hT_iff t).mpr (by rw [ht_eq, (permJV σ₀).symm_apply_apply v]; exact hvS),
        fun hh1'_in => hh1_not ?_⟩, by rw [ht_eq, (permJV σ₀).symm_apply_apply v]⟩
      have hσ : σ₀ h1 ∈ (permJV σ₀ v).1 := by
        rw [← ht_eq, ← hh1']; simp [Finset.mem_map, hh1'_in]
      rcases Finset.mem_map.mp hσ with ⟨x, hxv, hxσ⟩
      exact σ₀.injective hxσ ▸ hxv
  have hT1card : (sliceS1 (by omega : 1 ≤ 3) T').card = 7 := by
    have := card_sliceS0_add_card_sliceS1 (by omega : 1 ≤ 3) T'; omega
  set T₁ : Finset (JV 6 2) := sliceS1 (by omega : 1 ≤ 3) T'
  have hh2'_ne : σ₁ h2' ≠ Fin.last 6 := fun h => h1'2' (σ₁.injective (by simpa [σ₁] using h)).symm
  have hh3'_ne : σ₁ h3' ≠ Fin.last 6 := fun h => h1'3' (σ₁.injective (by simpa [σ₁] using h)).symm
  obtain ⟨h2'', hh2''⟩ := Fin.exists_castSucc_eq.mpr hh2'_ne
  obtain ⟨h3'', hh3''⟩ := Fin.exists_castSucc_eq.mpr hh3'_ne
  have h2''3'' : h2'' ≠ h3'' := fun h => h2'3' (σ₁.injective (hh2''.symm.trans ((congrArg Fin.castSucc h).trans hh3'')))
  let lift : JV 6 2 → JV 8 4 := fun e =>
    (permJV σ₀).symm (embed1 (by omega : 1 ≤ 4) ((permJV σ₁).symm (embed1 (by omega : 1 ≤ 3) e)))
  have hlift_inj : Function.Injective lift := fun _ _ h =>
    (embed1 (by omega : 1 ≤ 3)).injective ((permJV σ₁).symm.injective
      ((embed1 (by omega : 1 ≤ 4)).injective ((permJV σ₀).symm.injective h)))
  have hT1_iff : ∀ e : JV 6 2, e ∈ T₁ ↔ lift e ∈ S := by
    intro e
    simp only [T₁, sliceS1, Finset.mem_filter, Finset.mem_univ, true_and, T', Finset.mem_map,
      Equiv.toEmbedding_apply, lift]
    constructor
    · rintro ⟨t, htT, ht_eq⟩
      rw [← ht_eq, (permJV σ₁).symm_apply_apply t]
      exact (hT_iff t).mp htT
    · intro hSmem
      refine ⟨(permJV σ₁).symm (embed1 (by omega : 1 ≤ 3) e), (hT_iff _).mpr hSmem,
        (permJV σ₁).apply_symm_apply _⟩
  let back : Fin 6 → Fin 8 := fun x => σ₀.symm (σ₁.symm x.castSucc).castSucc
  have hback_inj : Function.Injective back := fun _ _ h =>
    Fin.castSucc_injective 6 (σ₁.symm.injective (Fin.castSucc_injective 7 (σ₀.symm.injective h)))
  have hback_h2 : back h2'' = h2 := by
    simp only [back, hh2'', Equiv.symm_apply_apply, hh2']
  have hback_h3 : back h3'' = h3 := by
    simp only [back, hh3'', Equiv.symm_apply_apply, hh3']
  have hback_ne_h0 : ∀ x : Fin 6, back x ≠ h0 := fun x h => by
    have : (σ₁.symm x.castSucc).castSucc = Fin.last 7 := by
      have := congrArg σ₀ h; simpa [back, σ₀] using this
    exact Fin.castSucc_ne_last _ this
  have hback_ne_h1 : ∀ x : Fin 6, back x ≠ h1 := fun x h => by
    have h1 : (σ₁.symm x.castSucc).castSucc = h1'.castSucc := by
      have := congrArg σ₀ h; simpa [back, hh1'] using this
    have h2 : σ₁.symm x.castSucc = h1' := Fin.castSucc_injective 7 h1
    have h3 : x.castSucc = Fin.last 6 := by
      have := congrArg σ₁ h2; simpa [σ₁] using this
    exact Fin.castSucc_ne_last _ h3
  have hlift_val : ∀ (a' b' : Fin 6) (hab' : a' ≠ b'),
      (lift ⟨{a', b'}, Finset.card_pair hab'⟩).1 = {h0, h1, back a', back b'} := by
    intro a' b' hab'
    ext z
    simp only [lift, permJV, Equiv.coe_fn_symm_mk, embed1_val, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton, Equiv.toEmbedding_apply, Fin.coe_castSuccEmb]
    constructor
    · rintro ⟨w, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · left; simp [σ₀]
      · rcases hu with ⟨w', rfl | ⟨x, rfl | rfl, rfl⟩, rfl⟩
        · right; left
          have : σ₁.symm (Fin.last 6) = h1' := by simp [σ₁]
          rw [this, hh1', Equiv.symm_apply_apply]
        · right; right; left; rfl
        · right; right; right; rfl
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Fin.last 7, Or.inl rfl, by simp [σ₀]⟩
      · refine ⟨h1'.castSucc, Or.inr ⟨h1', ⟨Fin.last 6, Or.inl rfl, by simp [σ₁]⟩, rfl⟩, ?_⟩
        rw [hh1', Equiv.symm_apply_apply]
      · exact ⟨(σ₁.symm a'.castSucc).castSucc,
          Or.inr ⟨σ₁.symm a'.castSucc, ⟨a'.castSucc, Or.inr ⟨a', Or.inl rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨(σ₁.symm b'.castSucc).castSucc,
          Or.inr ⟨σ₁.symm b'.castSucc, ⟨b'.castSucc, Or.inr ⟨b', Or.inr rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hf_23 : faultAdj T₁ h2'' h3'' := by
    refine ⟨h2''3'', (hT1_iff _).mpr ?_⟩
    have hv : (lift ⟨{h2'', h3''}, Finset.card_pair h2''3''⟩).1 = H := by
      rw [hlift_val h2'' h3'' h2''3'', hback_h2, hback_h3, ← hH_eq]
    have heq : lift ⟨{h2'', h3''}, Finset.card_pair h2''3''⟩ = (⟨H, hH⟩ : JV 8 4) := Subtype.ext hv
    rw [heq]; exact hH_mem
  let L'' : Finset (Fin 6) := (Finset.univ.erase h2'').erase h3''
  have hL''_card : L''.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h2''3''.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hback_notH : ∀ x ∈ L'', back x ∉ H := by
    intro x hx hmem
    rw [hH_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hback_ne_h0 x h
    · exact hback_ne_h1 x h
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (hback_inj (h.trans hback_h2.symm))
    · exact (Finset.mem_erase.mp hx).1 (hback_inj (h.trans hback_h3.symm))
  have hnbr3 : ∀ (u'' : Fin 6) (u w : Fin 8),
      u'' ∈ ({h2'', h3''} : Finset (Fin 6)) → back u'' = u → w ∈ H →
      w ≠ h0 → w ≠ h1 → w ≠ u → H = {h0, h1, u, w} →
      (L''.filter fun x => faultAdj T₁ u'' x).card = 3 := by
    intro u'' u w hu''_in hbu hwH hw0 hw1 hwu hHuw
    rw [← hH_eq3 w hwH]
    have hu''_notL : u'' ∉ L'' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu''_in
      rcases hu''_in with rfl | rfl
      · intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      · intro h; exact (Finset.mem_erase.mp h).1 rfl
    refine Finset.card_bij (fun x hx =>
      have hux : u'' ≠ x := fun h => hu''_notL (h ▸ (Finset.mem_filter.mp hx).1)
      lift ⟨{u'', x}, Finset.card_pair hux⟩) ?_ ?_ ?_
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      have hfx := (Finset.mem_filter.mp hx).2
      have hux : u'' ≠ x := hfx.1
      refine Finset.mem_filter.mpr ⟨(hT1_iff _).mp hfx.2, fun hw_in => ?_⟩
      rw [hlift_val u'' x hux, hbu, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl | hwb
      · exact hw0 rfl
      · exact hw1 rfl
      · exact hwu rfl
      · exact hback_notH x hxL (hwb ▸ hwH)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : u'' ≠ x₁ := fun h => hu''_notL (h ▸ (Finset.mem_filter.mp hx₁).1)
      have h2 : u'' ≠ x₂ := fun h => hu''_notL (h ▸ (Finset.mem_filter.mp hx₂).1)
      have hset : ({u'', x₁} : Finset (Fin 6)) = {u'', x₂} := congrArg Subtype.val (hlift_inj heq)
      have hm : x₁ ∈ ({u'', x₂} : Finset (Fin 6)) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left h1.symm
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hw_not⟩
      have hv_ne_H : v ≠ ⟨H, hH⟩ := fun h => hw_not (by rw [h]; exact hwH)
      rcases (hstruct v hvS).resolve_left hv_ne_H with ⟨hvL1, hvH3⟩
      have hvH_eq : v.1 ∩ H = {h0, h1, u} := by
        have hu0 : h0 ≠ u := fun h => hback_ne_h0 u'' (hbu.trans h.symm)
        have hu1 : h1 ≠ u := fun h => hback_ne_h1 u'' (hbu.trans h.symm)
        refine Finset.eq_of_subset_of_card_le ?_ (by
          rw [hvH3, Finset.card_insert_of_notMem (by simp [h01, hu0]), Finset.card_pair hu1])
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzv, hzH⟩
        rw [hHuw, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd hzv hw_not
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hvL1
      have hy_mem : y ∈ v.1 ∩ (Finset.univ \ H) := by rw [hy_eq]; exact Finset.mem_singleton_self y
      have hyv : y ∈ v.1 := (Finset.mem_inter.mp hy_mem).1
      have hy_notH : y ∉ H := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy_mem).2).2
      have hy0 : y ≠ h0 := fun h => hy_notH (h ▸ hh0)
      have hy1 : y ≠ h1 := fun h => hy_notH (h ▸ hh1)
      obtain ⟨y', hy'⟩ := Fin.exists_castSucc_eq.mpr (show σ₀ y ≠ Fin.last 7 from fun h => hy0 (σ₀.injective (by simpa [σ₀] using h)))
      have hy'1 : y' ≠ h1' := fun h => hy1 (σ₀.injective (hy'.symm.trans ((congrArg Fin.castSucc h).trans hh1')))
      obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr (show σ₁ y' ≠ Fin.last 6 from fun h => hy'1 (σ₁.injective (by simpa [σ₁] using h)))
      have hbx : back x = y := by
        simp only [back, hx, Equiv.symm_apply_apply, hy']
      have hxL : x ∈ L'' := by
        refine Finset.mem_erase.mpr ⟨fun h => hy_notH (hbx ▸ h ▸ hback_h3.symm ▸ hh3),
          Finset.mem_erase.mpr ⟨fun h => hy_notH (hbx ▸ h ▸ hback_h2.symm ▸ hh2), Finset.mem_univ _⟩⟩
      have hux : u'' ≠ x := fun h => hu''_notL (h ▸ hxL)
      have hv_eq : lift ⟨{u'', x}, Finset.card_pair hux⟩ = v := by
        apply Subtype.ext
        rw [hlift_val u'' x hux, hbu, hbx]
        refine Finset.eq_of_subset_of_card_le ?_ (by
          have hu0 : h0 ≠ u := fun h => hback_ne_h0 u'' (hbu.trans h.symm)
          have hu1 : h1 ≠ u := fun h => hback_ne_h1 u'' (hbu.trans h.symm)
          have huy : u ≠ y := fun h => hy_notH (by rw [← h, hHuw]; simp)
          rw [v.2, Finset.card_insert_of_notMem (by simp [h01, hu0, hy0.symm]),
            Finset.card_insert_of_notMem (by simp [hu1, hy1.symm]), Finset.card_pair huy])
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz | hz
        · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : h0 ∈ v.1 ∩ H)).1
        · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : h1 ∈ v.1 ∩ H)).1
        · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : u ∈ v.1 ∩ H)).1
        · rw [hz]; exact hyv
      exact ⟨x, Finset.mem_filter.mpr ⟨hxL, hux, (hT1_iff _).mpr (hv_eq ▸ hvS)⟩, hv_eq⟩
  let N2 : Finset (Fin 6) := L''.filter fun x => faultAdj T₁ h2'' x
  let N3 : Finset (Fin 6) := L''.filter fun x => faultAdj T₁ h3'' x
  have hN2_3 : N2.card = 3 := hnbr3 h2'' h2 h3 (by simp) hback_h2 hh3 h03.symm h13.symm h23.symm hH_eq
  have hN3_3 : N3.card = 3 := hnbr3 h3'' h3 h2 (by simp) hback_h3 hh2 h02.symm h12.symm h23 (by rw [hH_eq]; ext x; simp; tauto)
  have hmiss2 : (L'' \ N2).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL''_card, hN2_3]
  have hmiss3 : (L'' \ N3).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL''_card, hN3_3]
  obtain ⟨ym, hym_eq⟩ := Finset.card_eq_one.mp hmiss2
  obtain ⟨xm, hxm_eq⟩ := Finset.card_eq_one.mp hmiss3
  have hym_mem : ym ∈ L'' \ N2 := by rw [hym_eq]; exact Finset.mem_singleton_self ym
  have hxm_mem : xm ∈ L'' \ N3 := by rw [hxm_eq]; exact Finset.mem_singleton_self xm
  have hym_L : ym ∈ L'' := (Finset.mem_sdiff.mp hym_mem).1
  have hym_notN2 : ym ∉ N2 := (Finset.mem_sdiff.mp hym_mem).2
  have hxm_L : xm ∈ L'' := (Finset.mem_sdiff.mp hxm_mem).1
  have hxm_notN3 : xm ∉ N3 := (Finset.mem_sdiff.mp hxm_mem).2
  have hxm_ne_ym : xm ≠ ym := by
    intro hEq
    subst hEq
    set z := back xm
    have hz_notH : z ∉ H := hback_notH xm hxm_L
    have hz_c1 : (S.filter fun v => z ∈ v.1).card = 3 := hL_eq3 z hz_notH
    have hle2 : (S.filter fun v => z ∈ v.1).card ≤ 2 := by
      have hcard01 : ({h0, h1} : Finset (Fin 8)).card = 2 := Finset.card_pair h01
      calc (S.filter fun v => z ∈ v.1).card
          ≤ ({h0, h1} : Finset (Fin 8)).card := by
            refine Finset.card_le_card_of_injOn (fun v =>
              if h : (H \ v.1).card = 1 then (Finset.card_eq_one.mp h).choose else h0) ?_ ?_
            · intro v hv
              rw [Finset.mem_coe] at hv ⊢
              rcases Finset.mem_filter.mp hv with ⟨hvS, hzv⟩
              have hv_ne_H : v ≠ ⟨H, hH⟩ := fun h => hz_notH (by rw [h] at hzv; exact hzv)
              rcases (hstruct v hvS).resolve_left hv_ne_H with ⟨hvL1, hvH3⟩
              have hHsdiff : (H \ v.1).card = 1 := by
                have hdisj : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 =>
                  (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
                have hunion : (H \ v.1) ∪ (v.1 ∩ H) = H := by
                  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
                have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, hH]); omega
              dsimp only; rw [dif_pos hHsdiff]
              set w := (Finset.card_eq_one.mp hHsdiff).choose
              have hw_spec : H \ v.1 = {w} := (Finset.card_eq_one.mp hHsdiff).choose_spec
              have hw_mem : w ∈ H \ v.1 := by rw [hw_spec]; exact Finset.mem_singleton_self w
              have hwH : w ∈ H := (Finset.mem_sdiff.mp hw_mem).1
              have hw_notv : w ∉ v.1 := (Finset.mem_sdiff.mp hw_mem).2
              have hv_eq_ins : v.1 = insert z (H.erase w) := by
                have hsub : insert z (H.erase w) ⊆ v.1 := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx_er
                  · exact hzv
                  · by_contra hnot
                    have hx_in : x ∈ H \ v.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx_er, hnot⟩
                    rw [hw_spec, Finset.mem_singleton] at hx_in
                    exact (Finset.mem_erase.mp hx_er).1 hx_in
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [Finset.card_insert_of_notMem (fun h => hz_notH (Finset.mem_of_mem_erase h)),
                    Finset.card_erase_of_mem hwH, hH, v.2])).symm
              rw [hH_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwH
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hwH with hw | hw | hw | hw
              · exact Or.inl hw
              · exact Or.inr hw
              · -- w = h2 => v = {h0, h1, h3, z} = lift {h3'', xm} => xm ∈ N3, contradiction!
                exfalso
                rw [hw] at hv_eq_ins
                have h3x : h3'' ≠ xm := (Finset.mem_erase.mp hxm_L).1.symm
                have hveq : lift ⟨{h3'', xm}, Finset.card_pair h3x⟩ = v := by
                  apply Subtype.ext
                  rw [hlift_val h3'' xm h3x, hback_h3, hv_eq_ins, hH_eq]
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
                  constructor
                  · rintro (rfl | rfl | rfl | rfl)
                    · exact Or.inr ⟨h02, Or.inl rfl⟩
                    · exact Or.inr ⟨h12, Or.inr (Or.inl rfl)⟩
                    · exact Or.inr ⟨h23.symm, Or.inr (Or.inr (Or.inr rfl))⟩
                    · exact Or.inl rfl
                  · rintro (rfl | ⟨hne, rfl | rfl | rfl | rfl⟩)
                    · exact Or.inr (Or.inr (Or.inr rfl))
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact absurd rfl hne
                    · exact Or.inr (Or.inr (Or.inl rfl))
                exact hxm_notN3 (Finset.mem_filter.mpr ⟨hxm_L, h3x, (hT1_iff _).mpr (hveq ▸ hvS)⟩)
              · -- w = h3 => v = {h0, h1, h2, z} = lift {h2'', xm} => xm ∈ N2, contradiction!
                exfalso
                rw [hw] at hv_eq_ins
                have h2x : h2'' ≠ xm := (Finset.mem_erase.mp (Finset.mem_erase.mp hxm_L).2).1.symm
                have hveq : lift ⟨{h2'', xm}, Finset.card_pair h2x⟩ = v := by
                  apply Subtype.ext
                  rw [hlift_val h2'' xm h2x, hback_h2, hv_eq_ins, hH_eq]
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
                  constructor
                  · rintro (rfl | rfl | rfl | rfl)
                    · exact Or.inr ⟨h03, Or.inl rfl⟩
                    · exact Or.inr ⟨h13, Or.inr (Or.inl rfl)⟩
                    · exact Or.inr ⟨h23, Or.inr (Or.inr (Or.inl rfl))⟩
                    · exact Or.inl rfl
                  · rintro (rfl | ⟨hne, rfl | rfl | rfl | rfl⟩)
                    · exact Or.inr (Or.inr (Or.inr rfl))
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact absurd rfl hne
                exact hym_notN2 (Finset.mem_filter.mpr ⟨hxm_L, h2x, (hT1_iff _).mpr (hveq ▸ hvS)⟩)
            · intro v₁ hv₁ v₂ hv₂ heq
              rw [Finset.mem_coe] at hv₁ hv₂
              rcases Finset.mem_filter.mp hv₁ with ⟨hv1S, hzv1⟩
              rcases Finset.mem_filter.mp hv₂ with ⟨hv2S, hzv2⟩
              have hne1 : v₁ ≠ ⟨H, hH⟩ := fun h => hz_notH (by rw [h] at hzv1; exact hzv1)
              have hne2 : v₂ ≠ ⟨H, hH⟩ := fun h => hz_notH (by rw [h] at hzv2; exact hzv2)
              have hs1 : (H \ v₁.1).card = 1 := by
                have h3 := (hstruct v₁ hv1S).resolve_left hne1 |>.2
                have hdisj : Disjoint (H \ v₁.1) (v₁.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
                have hunion : (H \ v₁.1) ∪ (v₁.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
                have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, hH]); omega
              have hs2 : (H \ v₂.1).card = 1 := by
                have h3 := (hstruct v₂ hv2S).resolve_left hne2 |>.2
                have hdisj : Disjoint (H \ v₂.1) (v₂.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
                have hunion : (H \ v₂.1) ∪ (v₂.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
                have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, hH]); omega
              dsimp only at heq; rw [dif_pos hs1, dif_pos hs2] at heq
              have hD : H \ v₁.1 = H \ v₂.1 :=
                (Finset.card_eq_one.mp hs1).choose_spec.trans
                  ((congrArg (fun x => ({x} : Finset (Fin 8))) heq).trans (Finset.card_eq_one.mp hs2).choose_spec.symm)
              have hvL_eq : ∀ v ∈ S, z ∈ v.1 → v.1 ∩ (Finset.univ \ H) = {z} := fun v hvS hzv => by
                have h1 := (hstruct v hvS).resolve_left (fun h => hz_notH (by rw [h] at hzv; exact hzv)) |>.1
                exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨hzv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_notH⟩⟩,
                  fun x hx => by
                    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
                    have h1' : x = y := by rw [hy, Finset.mem_singleton] at hx; exact hx
                    have h2' : z = y := by
                      have : z ∈ v.1 ∩ (Finset.univ \ H) := Finset.mem_inter.mpr ⟨hzv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_notH⟩⟩
                      rw [hy, Finset.mem_singleton] at this; exact this
                    exact h1'.trans h2'.symm⟩)
              apply Subtype.ext; ext x
              by_cases hxH : x ∈ H
              · constructor
                · intro hx1; by_contra hx2
                  exact (Finset.mem_sdiff.mp (hD.symm ▸ Finset.mem_sdiff.mpr ⟨hxH, hx2⟩)).2 hx1
                · intro hx2; by_contra hx1
                  exact (Finset.mem_sdiff.mp (hD ▸ Finset.mem_sdiff.mpr ⟨hxH, hx1⟩)).2 hx2
              · have hmemL : x ∈ (Finset.univ \ H : Finset (Fin 8)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxH⟩
                have h1' : x ∈ v₁.1 ↔ x ∈ v₁.1 ∩ (Finset.univ \ H) := by simp [hmemL]
                have h2' : x ∈ v₂.1 ↔ x ∈ v₂.1 ∩ (Finset.univ \ H) := by simp [hmemL]
                rw [h1', h2', hvL_eq v₁ hv1S hzv1, hvL_eq v₂ hv2S hzv2]
        _ = 2 := hcard01
    omega
  have hxm_N2 : xm ∈ N2 := by
    by_contra hnot
    have : xm ∈ L'' \ N2 := Finset.mem_sdiff.mpr ⟨hxm_L, hnot⟩
    rw [hym_eq, Finset.mem_singleton] at this
    exact hxm_ne_ym this
  have hym_N3 : ym ∈ N3 := by
    by_contra hnot
    have : ym ∈ L'' \ N3 := Finset.mem_sdiff.mpr ⟨hym_L, hnot⟩
    rw [hxm_eq, Finset.mem_singleton] at this
    exact hxm_ne_ym this.symm
  have hinter2 : (N2 ∩ N3).card = 2 := by
    have hsub : N2 ∪ N3 = L'' := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have : insert ym N2 ⊆ N2 ∪ N3 := Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hym_N3, Finset.subset_union_left⟩
      calc L''.card = 4 := hL''_card
        _ = (insert ym N2).card := by rw [Finset.card_insert_of_notMem hym_notN2, hN2_3]
        _ ≤ (N2 ∪ N3).card := Finset.card_le_card this
    have := Finset.card_union_add_card_inter N2 N3
    rw [hsub, hL''_card, hN2_3, hN3_3] at this; omega
  obtain ⟨z₁, z₂, hz12, hinter_eq⟩ := Finset.card_eq_two.mp hinter2
  have hz1_N2 : z₁ ∈ N2 := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).1
  have hz1_N3 : z₁ ∈ N3 := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
  have hz2_N2 : z₂ ∈ N2 := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).1
  have hz2_N3 : z₂ ∈ N3 := (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
  have hh2_notL : ∀ z ∈ L'', h2'' ≠ z := fun z hz h => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 h.symm
  have hh3_notL : ∀ z ∈ L'', h3'' ≠ z := fun z hz h => (Finset.mem_erase.mp hz).1 h.symm
  obtain ⟨σ₂, h0, h1, h2, h3, h4, h5⟩ := exists_perm6 h2'' h3'' z₁ z₂ xm ym h2''3''
    (hh2_notL z₁ (Finset.mem_filter.mp hz1_N2).1) (hh2_notL z₂ (Finset.mem_filter.mp hz2_N2).1)
    (hh2_notL xm hxm_L) (hh2_notL ym hym_L)
    (hh3_notL z₁ (Finset.mem_filter.mp hz1_N2).1) (hh3_notL z₂ (Finset.mem_filter.mp hz2_N2).1)
    (hh3_notL xm hxm_L) (hh3_notL ym hym_L)
    hz12 (fun h => hxm_notN3 (h ▸ hz1_N3)) (fun h => hym_notN2 (h ▸ hz1_N2))
    (fun h => hxm_notN3 (h ▸ hz2_N3)) (fun h => hym_notN2 (h ▸ hz2_N2)) hxm_ne_ym
  have hT1_eq : T₁.map (permJV σ₂).toEmbedding = g62_7_S := by
    refine map_permJV_eq_of_subset σ₂ T₁ g62_7_S (by rw [hT1card, g62_7_S_card]) ?_
    intro e he; simp only [g62_7_S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_map_permJV_mkPair σ₂ T₁ (by decide) hf_23 h0 h1
    · exact mem_map_permJV_mkPair σ₂ T₁ (by decide) (Finset.mem_filter.mp hz1_N2).2 h0 h2
    · exact mem_map_permJV_mkPair σ₂ T₁ (by decide) (Finset.mem_filter.mp hz2_N2).2 h0 h3
    · exact mem_map_permJV_mkPair σ₂ T₁ (by decide) (Finset.mem_filter.mp hxm_N2).2 h0 h4
    · exact mem_map_permJV_mkPair σ₂ T₁ (by decide) (Finset.mem_filter.mp hz1_N3).2 h1 h2
    · exact mem_map_permJV_mkPair σ₂ T₁ (by decide) (Finset.mem_filter.mp hz2_N3).2 h1 h3
    · exact mem_map_permJV_mkPair σ₂ T₁ (by decide) (Finset.mem_filter.mp hym_N3).2 h1 h5
  apply hamiltonConnected_of_perm (extendPermLast σ₂) T'
  let T'' := T'.map (permJV (extendPermLast σ₂)).toEmbedding
  have hT0'' : (sliceS0 T'').card = 3 := by rw [sliceS0_extendPermLast, Finset.card_map, hT0card]
  have hT1'' : sliceS1 (by omega : 1 ≤ 3) T'' = g62_7_S := by rw [sliceS1_extendPermLast, hT1_eq]
  have hT1''_card : (sliceS1 (by omega : 1 ≤ 3) T'').card = 7 := by rw [sliceS1_extendPermLast, Finset.card_map, hT1card]
  refine hamiltonConnected_of_last_split (by omega : 1 ≤ 3) T'' (h63 _ (by omega)) (by rw [hT1'']; exact g62_7_hc) ?_ ?_
  · have hb0 : bad0 (by omega : 1 ≤ 3) (sliceS0 T'') (sliceS1 (by omega : 1 ≤ 3) T'') ≤ 12 := by
      calc bad0 (by omega : 1 ≤ 3) (sliceS0 T'') (sliceS1 (by omega : 1 ≤ 3) T'')
          ≤ bad0 (by omega : 1 ≤ 3) ∅ (sliceS1 (by omega : 1 ≤ 3) T'') := bad0_le_empty _ _ _
        _ = 12 := by rw [hT1'', bad0_empty_g62_7]
    have hch : (6 : ℕ).choose 3 = 20 := rfl
    omega
  · have hb1 := bad1_mul_bound (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ 6) (sliceS0 T'') (sliceS1 (by omega : 1 ≤ 3) T'')
    have hch : (6 : ℕ).choose (3 - 1) = 15 := rfl
    omega

end MiddleRankSpecial
section J63AndMain

lemma mem_map_permJV_mkTriple {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (JV n 3))
    {a b c d e f : Fin n} (hde : d < e) (hef : e < f)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmem : (⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩ : JV n 3) ∈ S)
    (ha : σ a = d) (hb : σ b = e) (hc : σ c = f) :
    mkTriple d e f hde hef ∈ S.map (permJV σ).toEmbedding := by
  refine Finset.mem_map.mpr ⟨⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩, hmem, ?_⟩
  apply Subtype.ext
  change ({a, b, c} : Finset (Fin n)).map σ.toEmbedding = {d, e, f}
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, ha⟩
    · exact ⟨b, Or.inr (Or.inl rfl), hb⟩
    · exact ⟨c, Or.inr (Or.inr rfl), hc⟩

/-- Complementation helper for `J(5, 3) \ S` with `|S| ≤ 3`. -/
lemma hamiltonConnected_53 (S : Finset (JV 5 3)) (hS : S.card ≤ 3) :
    HamiltonConnected ((johnson 5 3).induce {v | v ∉ S}) := by
  apply hamiltonConnected_of_comp (by omega : 3 ≤ 5) S
  exact hamiltonConnected_k2_5 _ (by rw [Finset.card_map]; exact hS)

open Classical in
/-- Helper: `J(6, 3) \ S` with `|S| ≤ 6` when some coordinate `i` gives a balanced split
`c₀(i) ≤ 3` and `c₁(i) ≤ 3`. -/
lemma hamiltonConnected_63_balanced (S : Finset (JV 6 3)) (i : Fin 6)
    (hc0 : (S.filter fun v => i ∉ v.1).card ≤ 3)
    (hc1 : (S.filter fun v => i ∈ v.1).card ≤ 3) :
    HamiltonConnected ((johnson 6 3).induce {v | v ∉ S}) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap i (Fin.last 5)
  let S' : Finset (JV 6 3) := S.map (permJV σ).toEmbedding
  apply hamiltonConnected_of_perm σ S
  have hS0_le : (sliceS0 S').card ≤ 3 := by rw [card_sliceS0_swap]; exact hc0
  have hS1_le : (sliceS1 (by omega : 1 ≤ 3) S').card ≤ 3 := by
    have h1 := card_sliceS0_add_card_sliceS1 (by omega : 1 ≤ 3) S'
    have h2 := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => i ∈ v.1)
    have h3 : S'.card = S.card := Finset.card_map _
    have h4 : (sliceS0 S').card = (S.filter fun v => i ∉ v.1).card := card_sliceS0_swap S i
    omega
  set S₀ := sliceS0 S'
  set S₁ := sliceS1 (by omega : 1 ≤ 3) S'
  refine hamiltonConnected_of_last_split (by omega : 1 ≤ 3) S'
    (hamiltonConnected_53 S₀ hS0_le) (hamiltonConnected_k2_5 S₁ hS1_le) ?_ ?_
  · -- Prove bad0 ≤ 5 using bad0_double_count + |B₀| ≤ 1!
    have hdc := bad0_double_count (by omega : 1 ≤ 3) (by omega : 3 ≤ 5) S₀ S₁
    let B0 := Finset.univ.filter fun s : JV 5 3 => s ∉ S₀ ∧ cdeg0 (by omega : 1 ≤ 3) S₁ s = 0
    let B1 := Finset.univ.filter fun s : JV 5 3 => s ∉ S₀ ∧ cdeg0 (by omega : 1 ≤ 3) S₁ s = 1
    have hB0_le1 : B0.card ≤ 1 := by
      by_contra hgt
      obtain ⟨s₁, hs₁, s₂, hs₂, hsne⟩ := Finset.one_lt_card.mp (by omega : 1 < B0.card)
      have hall : ∀ s ∈ B0, ∀ t : JV 5 2, t.1 ⊆ s.1 → t ∈ S₁ := by
        intro s hs t hsub
        by_contra hnot
        have hpos : 0 < cdeg0 (by omega : 1 ≤ 3) S₁ s :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hsub⟩⟩
        have h0 := (Finset.mem_filter.mp hs).2.2
        omega
      let P1 := Finset.univ.filter fun t : JV 5 2 => t.1 ⊆ s₁.1
      let P2 := Finset.univ.filter fun t : JV 5 2 => t.1 ⊆ s₂.1
      have hP1 : P1.card = 3 := card_subsets_of_JV (by omega : 1 ≤ 3) s₁
      have hP2 : P2.card = 3 := card_subsets_of_JV (by omega : 1 ≤ 3) s₂
      have hsubU : P1 ∪ P2 ⊆ S₁ := by
        intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · exact hall s₁ hs₁ t (Finset.mem_filter.mp h1).2
        · exact hall s₂ hs₂ t (Finset.mem_filter.mp h2).2
      have hinter_le1 : (P1 ∩ P2).card ≤ 1 := by
        by_contra h2
        obtain ⟨t₁, ht₁, t₂, ht₂, htne⟩ := Finset.one_lt_card.mp (by omega : 1 < (P1 ∩ P2).card)
        have ht1_1 : t₁.1 ⊆ s₁.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht₁).1).2
        have ht1_2 : t₁.1 ⊆ s₂.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht₁).2).2
        have ht2_1 : t₂.1 ⊆ s₁.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht₂).1).2
        have ht2_2 : t₂.1 ⊆ s₂.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht₂).2).2
        have hu_sub1 : t₁.1 ∪ t₂.1 ⊆ s₁.1 := Finset.union_subset ht1_1 ht2_1
        have hu_sub2 : t₁.1 ∪ t₂.1 ⊆ s₂.1 := Finset.union_subset ht1_2 ht2_2
        have hu_ge3 : 3 ≤ (t₁.1 ∪ t₂.1).card := by
          have hne_set : t₁.1 ≠ t₂.1 := fun h => htne (Subtype.ext h)
          by_contra hle2
          have h1 : t₁.1 = t₁.1 ∪ t₂.1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [t₁.2]; omega)
          have h2 : t₂.1 = t₁.1 ∪ t₂.1 := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [t₂.2]; omega)
          exact hne_set (h1.trans h2.symm)
        have h1 : t₁.1 ∪ t₂.1 = s₁.1 := Finset.eq_of_subset_of_card_le hu_sub1 (by rw [s₁.2]; omega)
        have h2 : t₁.1 ∪ t₂.1 = s₂.1 := Finset.eq_of_subset_of_card_le hu_sub2 (by rw [s₂.2]; omega)
        exact hsne (Subtype.ext (h1.symm.trans h2))
      have hu_card := Finset.card_union_add_card_inter P1 P2
      have hleS1 := Finset.card_le_card hsubU
      omega
    have hch : (5 : ℕ).choose 3 = 10 := rfl
    change 2 * B0.card + B1.card + S₀.card + 1 < (5 : ℕ).choose 3
    change 3 * B0.card + (3 - 1) * B1.card ≤ (5 + 1 - 3) * S₁.card at hdc
    omega
  · -- Prove bad1 ≤ 5 using bad1_double_count + |B₀'| ≤ 1!
    have hdc := bad1_double_count (by omega : 1 ≤ 3) (by omega : 3 ≤ 5) S₀ S₁
    let B0 := Finset.univ.filter fun t : JV 5 2 => t ∉ S₁ ∧ cdeg1 (by omega : 1 ≤ 3) S₀ t = 0
    let B1 := Finset.univ.filter fun t : JV 5 2 => t ∉ S₁ ∧ cdeg1 (by omega : 1 ≤ 3) S₀ t = 1
    have hB0_le1 : B0.card ≤ 1 := by
      by_contra hgt
      obtain ⟨t₁, ht₁, t₂, ht₂, htne⟩ := Finset.one_lt_card.mp (by omega : 1 < B0.card)
      have hall : ∀ t ∈ B0, ∀ s : JV 5 3, t.1 ⊆ s.1 → s ∈ S₀ := by
        intro t ht s hsub
        by_contra hnot
        have hpos : 0 < cdeg1 (by omega : 1 ≤ 3) S₀ t :=
          Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hsub⟩⟩
        have h0 := (Finset.mem_filter.mp ht).2.2
        omega
      let Q1 := Finset.univ.filter fun s : JV 5 3 => t₁.1 ⊆ s.1
      let Q2 := Finset.univ.filter fun s : JV 5 3 => t₂.1 ⊆ s.1
      have hQ1 : Q1.card = 3 := card_supersets_of_JV (by omega : 1 ≤ 3) (by omega : 3 ≤ 5) t₁
      have hQ2 : Q2.card = 3 := card_supersets_of_JV (by omega : 1 ≤ 3) (by omega : 3 ≤ 5) t₂
      have hsubU : Q1 ∪ Q2 ⊆ S₀ := by
        intro s hs
        rcases Finset.mem_union.mp hs with h1 | h2
        · exact hall t₁ ht₁ s (Finset.mem_filter.mp h1).2
        · exact hall t₂ ht₂ s (Finset.mem_filter.mp h2).2
      have hinter_le1 : (Q1 ∩ Q2).card ≤ 1 := by
        by_contra h2
        obtain ⟨s₁, hs₁, s₂, hs₂, hsne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q1 ∩ Q2).card)
        have hu_sub1 : t₁.1 ∪ t₂.1 ⊆ s₁.1 := Finset.union_subset
          (Finset.mem_filter.mp (Finset.mem_inter.mp hs₁).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hs₁).2).2
        have hu_sub2 : t₁.1 ∪ t₂.1 ⊆ s₂.1 := Finset.union_subset
          (Finset.mem_filter.mp (Finset.mem_inter.mp hs₂).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hs₂).2).2
        have hu_ge3 : 3 ≤ (t₁.1 ∪ t₂.1).card := by
          have hne_set : t₁.1 ≠ t₂.1 := fun h => htne (Subtype.ext h)
          by_contra hle2
          have h1 : t₁.1 = t₁.1 ∪ t₂.1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [t₁.2]; omega)
          have h2 : t₂.1 = t₁.1 ∪ t₂.1 := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [t₂.2]; omega)
          exact hne_set (h1.trans h2.symm)
        have h1 : t₁.1 ∪ t₂.1 = s₁.1 := Finset.eq_of_subset_of_card_le hu_sub1 (by rw [s₁.2]; omega)
        have h2 : t₁.1 ∪ t₂.1 = s₂.1 := Finset.eq_of_subset_of_card_le hu_sub2 (by rw [s₂.2]; omega)
        exact hsne (Subtype.ext (h1.symm.trans h2))
      have hu_card := Finset.card_union_add_card_inter Q1 Q2
      have hleS0 := Finset.card_le_card hsubU
      omega
    have hch : (5 : ℕ).choose (3 - 1) = 10 := rfl
    change 2 * B0.card + B1.card + S₁.card + 1 < (5 : ℕ).choose (3 - 1)
    change (5 + 1 - 3) * B0.card + (5 - 3) * B1.card ≤ 3 * S₀.card at hdc
    omega

open Classical in
/-- Helper: `J(6, 3) \ S` (`|S| = 6`) when some coordinate `i` has `c₀(i) = 2` (so `c₁(i) = 4`)
AND three of the 4 triples containing `i` form a `K₃` (`{i, a, b}, {i, a, c}, {i, b, c} ∈ S`)! -/
lemma hamiltonConnected_63_of_24_tri (S : Finset (JV 6 3)) (hS : S.card = 6)
    (i a b c : Fin 6) (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc0 : (S.filter fun v => i ∉ v.1).card = 2)
    (ht1 : (⟨{i, a, b}, by rw [Finset.card_insert_of_notMem (by simp [hia, hib]), Finset.card_pair hab]⟩ : JV 6 3) ∈ S)
    (ht2 : (⟨{i, a, c}, by rw [Finset.card_insert_of_notMem (by simp [hia, hic]), Finset.card_pair hac]⟩ : JV 6 3) ∈ S)
    (ht3 : (⟨{i, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hib, hic]), Finset.card_pair hbc]⟩ : JV 6 3) ∈ S) :
    HamiltonConnected ((johnson 6 3).induce {v | v ∉ S}) := by
  let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap i (Fin.last 5)
  let S' : Finset (JV 6 3) := S.map (permJV σ₀).toEmbedding
  apply hamiltonConnected_of_perm σ₀ S
  have hS'card : S'.card = 6 := by rw [Finset.card_map, hS]
  have hS0card : (sliceS0 S').card = 2 := by rw [card_sliceS0_swap, hc0]
  have hS1card : (sliceS1 (by omega : 1 ≤ 3) S').card = 4 := by
    have := card_sliceS0_add_card_sliceS1 (by omega : 1 ≤ 3) S'; omega
  set S₁ : Finset (JV 5 2) := sliceS1 (by omega : 1 ≤ 3) S'
  obtain ⟨a', ha'⟩ := Fin.exists_castSucc_eq.mpr (show σ₀ a ≠ Fin.last 5 from fun h => hia (σ₀.injective (by simpa [σ₀] using h)).symm)
  obtain ⟨b', hb'⟩ := Fin.exists_castSucc_eq.mpr (show σ₀ b ≠ Fin.last 5 from fun h => hib (σ₀.injective (by simpa [σ₀] using h)).symm)
  obtain ⟨c', hc'⟩ := Fin.exists_castSucc_eq.mpr (show σ₀ c ≠ Fin.last 5 from fun h => hic (σ₀.injective (by simpa [σ₀] using h)).symm)
  have ha'b' : a' ≠ b' := fun h => hab (σ₀.injective (ha'.symm.trans ((congrArg Fin.castSucc h).trans hb')))
  have ha'c' : a' ≠ c' := fun h => hac (σ₀.injective (ha'.symm.trans ((congrArg Fin.castSucc h).trans hc')))
  have hb'c' : b' ≠ c' := fun h => hbc (σ₀.injective (hb'.symm.trans ((congrArg Fin.castSucc h).trans hc')))
  have hlift_pair : ∀ (x y : Fin 6) (x' y' : Fin 5) (hix : i ≠ x) (hiy : i ≠ y) (hxy : x ≠ y) (hxy' : x' ≠ y'),
      x'.castSucc = σ₀ x → y'.castSucc = σ₀ y →
      (⟨{i, x, y}, by rw [Finset.card_insert_of_notMem (by simp [hix, hiy]), Finset.card_pair hxy]⟩ : JV 6 3) ∈ S →
      faultAdj S₁ x' y' := by
    intro x y x' y' hix hiy hxy hxy' hx' hy' hmem
    refine ⟨hxy', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨_, hmem, ?_⟩⟩⟩
    apply Subtype.ext
    change ({i, x, y} : Finset (Fin 6)).map σ₀.toEmbedding =
      insert (Fin.last 5) (({x', y'} : Finset (Fin 5)).map Fin.castSuccEmb)
    ext z
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply, Fin.coe_castSuccEmb]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (by simp [σ₀])
      · exact Or.inr ⟨x', Or.inl rfl, hx'⟩
      · exact Or.inr ⟨y', Or.inr rfl, hy'⟩
    · rintro (rfl | ⟨w, rfl | rfl, rfl⟩)
      · exact ⟨i, Or.inl rfl, by simp [σ₀]⟩
      · exact ⟨x, Or.inr (Or.inl rfl), hx'.symm⟩
      · exact ⟨y, Or.inr (Or.inr rfl), hy'.symm⟩
  have hfab : faultAdj S₁ a' b' := hlift_pair a b a' b' hia hib hab ha'b' ha' hb' ht1
  have hfac : faultAdj S₁ a' c' := hlift_pair a c a' c' hia hic hac ha'c' ha' hc' ht2
  have hfbc : faultAdj S₁ b' c' := hlift_pair b c b' c' hib hic hbc hb'c' hb' hc' ht3
  obtain ⟨d', hd'⟩ := exists_fresh ({a', b', c'} : Finset (Fin 5)) (by
    rw [Finset.card_insert_of_notMem (by simp [ha'b', ha'c']), Finset.card_pair hb'c']; omega)
  have ha'd' : a' ≠ d' := fun h => hd' (by simp [h])
  have hb'd' : b' ≠ d' := fun h => hd' (by simp [h])
  have hc'd' : c' ≠ d' := fun h => hd' (by simp [h])
  obtain ⟨e', he'⟩ := exists_fresh ({a', b', c', d'} : Finset (Fin 5)) (by
    rw [Finset.card_insert_of_notMem (by simp [ha'b', ha'c', ha'd']),
      Finset.card_insert_of_notMem (by simp [hb'c', hb'd']), Finset.card_pair hc'd']; omega)
  have ha'e' : a' ≠ e' := fun h => he' (by simp [h])
  have hb'e' : b' ≠ e' := fun h => he' (by simp [h])
  have hc'e' : c' ≠ e' := fun h => he' (by simp [h])
  have hd'e' : d' ≠ e' := fun h => he' (by simp [h])
  have huniv5 : ∀ z : Fin 5, z = a' ∨ z = b' ∨ z = c' ∨ z = d' ∨ z = e' := by
    have hfull : ({a', b', c', d', e'} : Finset (Fin 5)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [ha'b', ha'c', ha'd', ha'e']),
        Finset.card_insert_of_notMem (by simp [hb'c', hb'd', hb'e']),
        Finset.card_insert_of_notMem (by simp [hc'd', hc'e']), Finset.card_pair hd'e']
      simp
    intro z
    have : z ∈ ({a', b', c', d', e'} : Finset (Fin 5)) := hfull.symm ▸ Finset.mem_univ z
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  let e_ab : JV 5 2 := ⟨{a', b'}, Finset.card_pair ha'b'⟩
  let e_ac : JV 5 2 := ⟨{a', c'}, Finset.card_pair ha'c'⟩
  let e_bc : JV 5 2 := ⟨{b', c'}, Finset.card_pair hb'c'⟩
  let T3 : Finset (JV 5 2) := {e_ab, e_ac, e_bc}
  have hT3_sub : T3 ⊆ S₁ := by
    intro e he; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl; exact hfab.2; exact hfac.2; exact hfbc.2
  have hT3_card : T3.card = 3 := by
    have hne1 : e_ab ≠ e_ac := fun h => by
      have hs : ({a', b'} : Finset (Fin 5)) = {a', c'} := congrArg Subtype.val h
      have : b' ∈ ({a', c'} : Finset (Fin 5)) := hs ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim ha'b'.symm hb'c'
    have hne2 : e_ab ≠ e_bc := fun h => by
      have hs : ({a', b'} : Finset (Fin 5)) = {b', c'} := congrArg Subtype.val h
      have : a' ∈ ({b', c'} : Finset (Fin 5)) := hs ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim ha'b' ha'c'
    have hne3 : e_ac ≠ e_bc := fun h => by
      have hs : ({a', c'} : Finset (Fin 5)) = {b', c'} := congrArg Subtype.val h
      have : a' ∈ ({b', c'} : Finset (Fin 5)) := hs ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim ha'b' ha'c'
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  have hdiff_pos : 0 < (S₁ \ T3).card := by
    rw [Finset.card_sdiff_of_subset hT3_sub, hS1card, hT3_card]; omega
  obtain ⟨e4, he4⟩ := Finset.card_pos.mp hdiff_pos
  rcases Finset.mem_sdiff.mp he4 with ⟨he4S, he4_notT3⟩
  obtain ⟨x, y, hxy, he4eq⟩ := Finset.card_eq_two.mp e4.2
  have hfxy : faultAdj S₁ x y :=
    ⟨hxy, (show (⟨{x, y}, Finset.card_pair hxy⟩ : JV 5 2) = e4 from Subtype.ext he4eq.symm) ▸ he4S⟩
  have hfinish : ∀ (σ₁ : Equiv.Perm (Fin 5)) (T : Finset (JV 5 2)),
      S₁.map (permJV σ₁).toEmbedding = T →
      HamiltonConnected ((johnson 5 2).induce {t | t ∉ T}) →
      bad0 (by omega : 1 ≤ 3) (∅ : Finset (JV 5 3)) T ≤ 4 →
      HamiltonConnected ((johnson 6 3).induce {v | v ∉ S'}) := by
    intro σ₁ T hT hThc hbadT
    apply hamiltonConnected_of_perm (extendPermLast σ₁) S'
    let S'' := S'.map (permJV (extendPermLast σ₁)).toEmbedding
    have hS0'' : (sliceS0 S'').card = 2 := by rw [sliceS0_extendPermLast, Finset.card_map, hS0card]
    have hS1'' : sliceS1 (by omega : 1 ≤ 3) S'' = T := by rw [sliceS1_extendPermLast, hT]
    have hS1''_card : (sliceS1 (by omega : 1 ≤ 3) S'').card = 4 := by rw [sliceS1_extendPermLast, Finset.card_map, hS1card]
    refine hamiltonConnected_of_last_split (by omega : 1 ≤ 3) S''
      (hamiltonConnected_53 _ (by omega)) (by rw [hS1'']; exact hThc) ?_ ?_
    · have hb0 : bad0 (by omega : 1 ≤ 3) (sliceS0 S'') (sliceS1 (by omega : 1 ≤ 3) S'') ≤ 4 :=
        (bad0_le_empty _ _ _).trans (by rw [hS1'']; exact hbadT)
      have hch : (5 : ℕ).choose 3 = 10 := rfl
      omega
    · have hb1 := bad1_mul_bound (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ 5) (sliceS0 S'') (sliceS1 (by omega : 1 ≤ 3) S'')
      have hch : (5 : ℕ).choose (3 - 1) = 10 := rfl
      omega
  have hpaw : ∀ u v w p q : Fin 5,
      u ≠ v → u ≠ w → u ≠ p → u ≠ q → v ≠ w → v ≠ p → v ≠ q → w ≠ p → w ≠ q → p ≠ q →
      faultAdj S₁ u v → faultAdj S₁ u w → faultAdj S₁ v w → faultAdj S₁ u p →
      HamiltonConnected ((johnson 6 3).induce {v | v ∉ S'}) := by
    intro u v w p q h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hf1 hf2 hf3 hf4
    obtain ⟨σ₁, h0, h1, h2, h3, _⟩ := exists_perm5 u v w p q h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    refine hfinish σ₁ g52_4paw_S ?_ g52_4paw_hc (by rw [bad0_empty_g52_4paw])
    refine map_permJV_eq_of_subset σ₁ S₁ g52_4paw_S (by rw [hS1card, g52_4paw_S_card]) ?_
    intro z hz; simp only [g52_4paw_S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hf1 h0 h1
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hf2 h0 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hf3 h1 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hf4 h0 h3
  have htri4 : faultAdj S₁ d' e' → HamiltonConnected ((johnson 6 3).induce {v | v ∉ S'}) := by
    intro hfde
    obtain ⟨σ₁, h0, h1, h2, h3, h4⟩ := exists_perm5 a' b' c' d' e' ha'b' ha'c' ha'd' ha'e' hb'c' hb'd' hb'e' hc'd' hc'e' hd'e'
    refine hfinish σ₁ g52_4tri_S ?_ g52_4tri_hc (by rw [bad0_empty_g52_4tri]; omega)
    refine map_permJV_eq_of_subset σ₁ S₁ g52_4tri_S (by rw [hS1card, g52_4tri_S_card]) ?_
    intro z hz; simp only [g52_4tri_S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hfab h0 h1
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hfac h0 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hfbc h1 h2
    · exact mem_map_permJV_mkPair σ₁ S₁ (by decide) hfde h3 h4
  have hnot_ab : ({x, y} : Finset (Fin 5)) ≠ {a', b'} := fun h => he4_notT3 ((show e4 = e_ab from Subtype.ext (he4eq.trans h)) ▸ by simp [T3])
  have hnot_ac : ({x, y} : Finset (Fin 5)) ≠ {a', c'} := fun h => he4_notT3 ((show e4 = e_ac from Subtype.ext (he4eq.trans h)) ▸ by simp [T3])
  have hnot_bc : ({x, y} : Finset (Fin 5)) ≠ {b', c'} := fun h => he4_notT3 ((show e4 = e_bc from Subtype.ext (he4eq.trans h)) ▸ by simp [T3])
  rcases huniv5 x with hx | hx | hx | hx | hx
  · rcases huniv5 y with hy | hy | hy | hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · exact absurd (by rw [hx, hy]) hnot_ab
    · exact absurd (by rw [hx, hy]) hnot_ac
    · rw [hx, hy] at hfxy; exact hpaw a' b' c' d' e' ha'b' ha'c' ha'd' ha'e' hb'c' hb'd' hb'e' hc'd' hc'e' hd'e' hfab hfac hfbc hfxy
    · rw [hx, hy] at hfxy; exact hpaw a' b' c' e' d' ha'b' ha'c' ha'e' ha'd' hb'c' hb'e' hb'd' hc'e' hc'd' hd'e'.symm hfab hfac hfbc hfxy
  · rcases huniv5 y with hy | hy | hy | hy | hy
    · exact absurd (by rw [hx, hy, Finset.pair_comm]) hnot_ab
    · exact absurd (hx.trans hy.symm) hxy
    · exact absurd (by rw [hx, hy]) hnot_bc
    · rw [hx, hy] at hfxy; exact hpaw b' a' c' d' e' ha'b'.symm hb'c' hb'd' hb'e' ha'c' ha'd' ha'e' hc'd' hc'e' hd'e' (faultAdj_symm S₁ hfab) hfbc hfac hfxy
    · rw [hx, hy] at hfxy; exact hpaw b' a' c' e' d' ha'b'.symm hb'c' hb'e' hb'd' ha'c' ha'e' ha'd' hc'e' hc'd' hd'e'.symm (faultAdj_symm S₁ hfab) hfbc hfac hfxy
  · rcases huniv5 y with hy | hy | hy | hy | hy
    · exact absurd (by rw [hx, hy, Finset.pair_comm]) hnot_ac
    · exact absurd (by rw [hx, hy, Finset.pair_comm]) hnot_bc
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy] at hfxy; exact hpaw c' a' b' d' e' ha'c'.symm hb'c'.symm hc'd' hc'e' ha'b' ha'd' ha'e' hb'd' hb'e' hd'e' (faultAdj_symm S₁ hfac) (faultAdj_symm S₁ hfbc) hfab hfxy
    · rw [hx, hy] at hfxy; exact hpaw c' a' b' e' d' ha'c'.symm hb'c'.symm hc'e' hc'd' ha'b' ha'e' ha'd' hb'e' hb'd' hd'e'.symm (faultAdj_symm S₁ hfac) (faultAdj_symm S₁ hfbc) hfab hfxy
  · rcases huniv5 y with hy | hy | hy | hy | hy
    · rw [hx, hy] at hfxy; exact hpaw a' b' c' d' e' ha'b' ha'c' ha'd' ha'e' hb'c' hb'd' hb'e' hc'd' hc'e' hd'e' hfab hfac hfbc (faultAdj_symm S₁ hfxy)
    · rw [hx, hy] at hfxy; exact hpaw b' a' c' d' e' ha'b'.symm hb'c' hb'd' hb'e' ha'c' ha'd' ha'e' hc'd' hc'e' hd'e' (faultAdj_symm S₁ hfab) hfbc hfac (faultAdj_symm S₁ hfxy)
    · rw [hx, hy] at hfxy; exact hpaw c' a' b' d' e' ha'c'.symm hb'c'.symm hc'd' hc'e' ha'b' ha'd' ha'e' hb'd' hb'e' hd'e' (faultAdj_symm S₁ hfac) (faultAdj_symm S₁ hfbc) hfab (faultAdj_symm S₁ hfxy)
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy] at hfxy; exact htri4 hfxy
  · rcases huniv5 y with hy | hy | hy | hy | hy
    · rw [hx, hy] at hfxy; exact hpaw a' b' c' e' d' ha'b' ha'c' ha'e' ha'd' hb'c' hb'e' hb'd' hc'e' hc'd' hd'e'.symm hfab hfac hfbc (faultAdj_symm S₁ hfxy)
    · rw [hx, hy] at hfxy; exact hpaw b' a' c' e' d' ha'b'.symm hb'c' hb'e' hb'd' ha'c' ha'e' ha'd' hc'e' hc'd' hd'e'.symm (faultAdj_symm S₁ hfab) hfbc hfac (faultAdj_symm S₁ hfxy)
    · rw [hx, hy] at hfxy; exact hpaw c' a' b' e' d' ha'c'.symm hb'c'.symm hc'e' hc'd' ha'b' ha'e' ha'd' hb'e' hb'd' hd'e'.symm (faultAdj_symm S₁ hfac) (faultAdj_symm S₁ hfbc) hfab (faultAdj_symm S₁ hfxy)
    · rw [hx, hy] at hfxy; exact htri4 (faultAdj_symm S₁ hfxy)
    · exact absurd (hx.trans hy.symm) hxy

open Classical in
/-- Helper for `J(6, 3)` when `|H| = 4` (every `i ∈ H` has `c₁(i) ≥ 4`, `|S| = 6`):
all four 3-subsets of `H` lie in `S` and every `i ∈ H` has `c₀(i) = 2`, giving an immediate 2-4 triangle split! -/
lemma hamiltonConnected_63_a4 (S : Finset (JV 6 3)) (hS : S.card = 6)
    (H : Finset (Fin 6)) (hH4 : H.card = 4)
    (hH_c0 : ∀ i ∈ H, (S.filter fun v => i ∉ v.1).card ≤ 2) :
    HamiltonConnected ((johnson 6 3).induce {v | v ∉ S}) := by
  let S_in := S.filter fun v => v.1 ⊆ H
  have hSin_le4 : S_in.card ≤ 4 := by
    have hsub : S_in.image Subtype.val ⊆ H.powersetCard 3 := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩
    have h1 := (Finset.card_image_of_injective S_in Subtype.val_injective).symm.trans_le (Finset.card_le_card hsub)
    rw [Finset.card_powersetCard, hH4] at h1
    have : (4 : ℕ).choose 3 = 4 := rfl
    omega
  have hsum_eq : ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card = ∑ v ∈ S, (H \ v.1).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_sdiff]
  have hsum_le8 : ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card ≤ 8 := by
    calc ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card ≤ ∑ _i ∈ H, 2 := Finset.sum_le_sum hH_c0
      _ = 8 := by simp [hH4]
  have hsum_ge : 12 - S_in.card ≤ ∑ v ∈ S, (H \ v.1).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => v.1 ⊆ H)
    have hsplit : ∑ v ∈ S, (H \ v.1).card =
        ∑ v ∈ S_in, (H \ v.1).card + ∑ v ∈ S.filter (fun v => ¬ v.1 ⊆ H), (H \ v.1).card := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext v; simp; tauto
    have hv_sdiff : ∀ v : JV 6 3, (H \ v.1).card + (v.1 ∩ H).card = 4 := fun v => by
      have hdisj : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hunion : (H \ v.1) ∪ (v.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hH4]
    have h1 : S_in.card ≤ ∑ v ∈ S_in, (H \ v.1).card := by
      calc S_in.card = ∑ _v ∈ S_in, 1 := by simp
        _ ≤ ∑ v ∈ S_in, (H \ v.1).card := Finset.sum_le_sum fun v hv => by
            have := hv_sdiff v; have : (v.1 ∩ H).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans v.2.le; omega
    have h2 : 2 * (S.filter fun v => ¬ v.1 ⊆ H).card ≤ ∑ v ∈ S.filter (fun v => ¬ v.1 ⊆ H), (H \ v.1).card := by
      calc 2 * (S.filter fun v => ¬ v.1 ⊆ H).card = ∑ _v ∈ S.filter (fun v => ¬ v.1 ⊆ H), 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ S.filter (fun v => ¬ v.1 ⊆ H), (H \ v.1).card := Finset.sum_le_sum fun v hv => by
            have hnot : ¬ v.1 ⊆ H := (Finset.mem_filter.mp hv).2
            have hlt3 : (v.1 ∩ H).card < 3 := by
              by_contra hge
              have h3 : (v.1 ∩ H).card = 3 := by have : (v.1 ∩ H).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans v.2.le; omega
              have heq : v.1 ∩ H = v.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [v.2, h3])
              exact hnot fun x hx => (Finset.mem_inter.mp (heq.symm ▸ hx)).2
            have := hv_sdiff v; omega
    change S_in.card + (S.filter fun v => ¬ v.1 ⊆ H).card = S.card at hpart
    omega
  have hSin4 : S_in.card = 4 := by omega
  have hsum8 : ∑ i ∈ H, (S.filter fun v => i ∉ v.1).card = 8 := by omega
  have hall_in : ∀ u : JV 6 3, u.1 ⊆ H → u ∈ S := by
    have himg : S_in.image Subtype.val = H.powersetCard 3 := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hSin4, Finset.card_powersetCard, hH4]
        decide
    intro u hu
    have hmem : u.1 ∈ S_in.image Subtype.val := himg.symm ▸ Finset.mem_powersetCard.mpr ⟨hu, u.2⟩
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
    exact Subtype.ext hvu ▸ (Finset.mem_filter.mp hv).1
  obtain ⟨i, hiH⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have hHer3 : (H.erase i).card = 3 := by rw [Finset.card_erase_of_mem hiH, hH4]
  obtain ⟨a, b, c, hab, hac, hbc, hHer_eq⟩ := Finset.card_eq_three.mp hHer3
  have hia : i ≠ a := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
  have hib : i ≠ b := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
  have hic : i ≠ c := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
  have haH : a ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
  have hbH : b ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
  have hcH : c ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
  have hi_c0 : (S.filter fun v => i ∉ v.1).card = 2 := by
    have hle := hH_c0 i hiH
    by_contra hne
    have hlt : (S.filter fun v => i ∉ v.1).card < 2 := by omega
    have htot := Finset.add_sum_erase H (fun x => (S.filter fun v => x ∉ v.1).card) hiH
    have hrest : ∑ x ∈ H.erase i, (S.filter fun v => x ∉ v.1).card ≤ 6 := by
      calc ∑ x ∈ H.erase i, (S.filter fun v => x ∉ v.1).card
          ≤ ∑ _x ∈ H.erase i, 2 := Finset.sum_le_sum fun x hx => hH_c0 x (Finset.mem_of_mem_erase hx)
        _ = 6 := by simp [hHer3]
    omega
  refine hamiltonConnected_63_of_24_tri S hS i a b c hia hib hic hab hac hbc hi_c0 ?_ ?_ ?_
  · exact hall_in _ (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hiH; exact haH; exact hbH)
  · exact hall_in _ (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hiH; exact haH; exact hcH)
  · exact hall_in _ (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hiH; exact hbH; exact hcH)

open Classical in
set_option maxHeartbeats 2000000 in
/-- Complete `J(6, 3)` theorem for all `|S| ≤ 6`! -/
lemma hamiltonConnected_63 (S : Finset (JV 6 3)) (hS : S.card ≤ 6) :
    HamiltonConnected ((johnson 6 3).induce {v | v ∉ S}) := by
  by_cases hbal : ∃ i : Fin 6, (S.filter fun v => i ∉ v.1).card ≤ 3 ∧ (S.filter fun v => i ∈ v.1).card ≤ 3
  · obtain ⟨i, hc0, hc1⟩ := hbal
    exact hamiltonConnected_63_balanced S i hc0 hc1
  push Not at hbal
  let c1 : Fin 6 → ℕ := fun i => (S.filter fun v => i ∈ v.1).card
  let c0 : Fin 6 → ℕ := fun i => (S.filter fun v => i ∉ v.1).card
  have hbal' : ∀ i : Fin 6, c0 i ≤ 3 → 3 < c1 i := hbal
  have hc01 : ∀ i : Fin 6, c1 i + c0 i = S.card := fun i =>
    Finset.card_filter_add_card_filter_not (s := S) (p := fun v => i ∈ v.1)
  have hsum_all : ∑ i : Fin 6, c1 i = 3 * S.card := by
    simp only [c1, Finset.card_filter]; rw [Finset.sum_comm]
    have h3 : ∀ v ∈ S, ∑ i : Fin 6, (if i ∈ v.1 then (1 : ℕ) else 0) = 3 := fun v _ => by
      rw [← Finset.card_filter]; have : (Finset.univ.filter fun i : Fin 6 => i ∈ v.1) = v.1 := by ext x; simp
      rw [this, v.2]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS6 : S.card = 6 := by
    by_contra hlt
    have hle5 : S.card ≤ 5 := by omega
    have hno23 : ∀ i : Fin 6, c1 i ≤ 1 ∨ 4 ≤ c1 i := fun i => by
      have := hc01 i
      by_cases h : c0 i ≤ 3
      · have := hbal' i h; omega
      · omega
    let H := Finset.univ.filter fun i : Fin 6 => 4 ≤ c1 i
    let L := Finset.univ.filter fun i : Fin 6 => ¬ (4 ≤ c1 i)
    have hHL : H.card + L.card = 6 := by
      simpa [H, L, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun i => 4 ≤ c1 i)
    have hsum_split : ∑ i ∈ H, c1 i + ∑ i ∈ L, c1 i = 3 * S.card := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      have : H ∪ L = Finset.univ := by ext x; simp only [Finset.mem_union, H, L, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Classical.em _
      rw [this, hsum_all]
    have hlbH : 4 * H.card ≤ ∑ i ∈ H, c1 i := by
      calc 4 * H.card = ∑ _i ∈ H, 4 := by simp [mul_comm]
        _ ≤ ∑ i ∈ H, c1 i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have hubH : ∑ i ∈ H, c1 i ≤ H.card * S.card := by
      calc ∑ i ∈ H, c1 i ≤ ∑ _i ∈ H, S.card := Finset.sum_le_sum fun i _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = H.card * S.card := by simp
    have hubL : ∑ i ∈ L, c1 i ≤ L.card := by
      calc ∑ i ∈ L, c1 i ≤ ∑ _i ∈ L, 1 := Finset.sum_le_sum fun i hi => by
            have := hno23 i; have := (Finset.mem_filter.mp hi).2; omega
        _ = L.card := by simp
    have hHle3 : H.card ≤ 3 := by omega
    rcases (show H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 by omega) with h0 | h1 | h2 | h3
    · rw [h0] at hubH hHL; have hS2 : S.card ≤ 2 := by omega
      have : ∃ i : Fin 6, c0 i ≤ 3 ∧ c1 i ≤ 3 := ⟨0, by have := hc01 0; omega, by have := hc01 0; omega⟩
      obtain ⟨i, hi1, hi2⟩ := this; have := hbal' i hi1; omega
    · rw [h1] at hubH hHL; have hS2 : S.card ≤ 2 := by omega
      have : c0 0 ≤ 3 ∧ c1 0 ≤ 3 := by have := hc01 0; omega
      have := hbal' 0 this.1; omega
    · rw [h2] at hubH hlbH hHL; have hS4 : S.card ≤ 4 := by omega
      have hexj : ∃ j ∈ L, 1 ≤ c1 j := by
        by_contra hall; push Not at hall
        have h0 : ∑ j ∈ L, c1 j = 0 := Finset.sum_eq_zero fun j hj => by have := hall j hj; omega
        omega
      obtain ⟨j, hjL, hj_ge1⟩ := hexj
      have hj1 : c1 j = 1 := by have := hno23 j; have := (Finset.mem_filter.mp hjL).2; omega
      have hj0 : c0 j ≤ 3 := by have := hc01 j; omega
      have := hbal' j hj0; omega
    · rw [h3] at hlbH hHL
      have hS_ge4 : 4 ≤ S.card := by omega
      have hsumL_ge : S.card - 1 ≤ ∑ j ∈ L, c1 j := by
        have hdouble : ∑ j ∈ L, c1 j = ∑ v ∈ S, (v.1 ∩ L).card := by
          simp only [c1, Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
        rw [hdouble]
        let S0 := S.filter fun v => (v.1 ∩ L).card = 0
        have hS0_le1 : S0.card ≤ 1 := by
          by_contra hgt
          obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S0.card)
          have hEqH : ∀ v ∈ S0, v.1 = H := fun v hv => by
            have hc0_v : (v.1 ∩ L).card = 0 := (Finset.mem_filter.mp hv).2
            have hdisj : Disjoint (v.1 ∩ H) (v.1 ∩ L) := Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
            have hunion : (v.1 ∩ H) ∪ (v.1 ∩ L) = v.1 := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, H, L, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            have hcap : (v.1 ∩ H).card = 3 := by have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, v.2]); omega
            have h1 : v.1 ∩ H = v.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcap, v.2])
            have h2 : v.1 ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcap, h3])
            exact h1.symm.trans h2
          exact hne (Subtype.ext ((hEqH v₁ hv₁).trans (hEqH v₂ hv₂).symm))
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => (v.1 ∩ L).card = 0)
        have hge : (S.filter fun v => ¬ (v.1 ∩ L).card = 0).card ≤ ∑ v ∈ S, (v.1 ∩ L).card := by
          calc (S.filter fun v => ¬ (v.1 ∩ L).card = 0).card
              = ∑ _v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 0), 1 := by simp
            _ ≤ ∑ v ∈ S.filter (fun v => ¬ (v.1 ∩ L).card = 0), (v.1 ∩ L).card :=
                Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
            _ ≤ ∑ v ∈ S, (v.1 ∩ L).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        change S0.card + _ = S.card at hpart
        omega
      rcases (show S.card = 4 ∨ S.card = 5 by omega) with hS4 | hS5
      · have : ∃ j ∈ L, c1 j = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∑ j ∈ L, c1 j = 0 := Finset.sum_eq_zero fun j hj => by
            have := hno23 j; have := (Finset.mem_filter.mp hj).2; have := hall j hj; omega
          omega
        obtain ⟨j, _, hj1⟩ := this
        have hj0 : c0 j ≤ 3 := by have := hc01 j; omega
        have := hbal' j hj0; omega
      · omega
  have hne3 : ∀ i : Fin 6, c1 i ≤ 2 ∨ 4 ≤ c1 i := fun i => by
    have := hc01 i
    by_cases h : c0 i ≤ 3
    · have := hbal' i h; omega
    · omega
  let H := Finset.univ.filter fun i : Fin 6 => 4 ≤ c1 i
  let L := Finset.univ.filter fun i : Fin 6 => ¬ (4 ≤ c1 i)
  have hHL : H.card + L.card = 6 := by
    simpa [H, L, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun i => 4 ≤ c1 i)
  have hsum_split : ∑ i ∈ H, c1 i + ∑ i ∈ L, c1 i = 18 := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have : H ∪ L = Finset.univ := by ext x; simp only [Finset.mem_union, H, L, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Classical.em _
    rw [this, hsum_all, hS6]
  have hlbH : 4 * H.card ≤ ∑ i ∈ H, c1 i := by
    calc 4 * H.card = ∑ _i ∈ H, 4 := by simp [mul_comm]
      _ ≤ ∑ i ∈ H, c1 i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
  have hubH : ∑ i ∈ H, c1 i ≤ 6 * H.card := by
    calc ∑ i ∈ H, c1 i ≤ ∑ _i ∈ H, 6 := Finset.sum_le_sum fun i _ => by have := hc01 i; omega
      _ = 6 * H.card := by simp [mul_comm]
  have hubL : ∑ i ∈ L, c1 i ≤ 2 * L.card := by
    calc ∑ i ∈ L, c1 i ≤ ∑ _i ∈ L, 2 := Finset.sum_le_sum fun i hi => by
          have := hne3 i; have := (Finset.mem_filter.mp hi).2; omega
      _ = 2 * L.card := by simp [mul_comm]
  rcases (show H.card = 2 ∨ H.card = 3 ∨ H.card = 4 by omega) with hH2 | hH3 | hH4
  · -- |H| = 2 => complement S ↦ S^c has |L| = 4 heavy coords!
    apply hamiltonConnected_of_comp (by omega : 3 ≤ 6) S
    let Sc := S.map (compJV (by omega : 3 ≤ 6)).toEmbedding
    refine hamiltonConnected_63_a4 Sc (by rw [Finset.card_map, hS6]) L (by omega) fun j hjL => ?_
    have hj_le2 : c1 j ≤ 2 := by have := hne3 j; have := (Finset.mem_filter.mp hjL).2; omega
    have hcomp_c0 : (Sc.filter fun v => j ∉ v.1).card = c1 j := by
      refine Finset.card_bij (fun v _ => (compJV (by omega : 3 ≤ 6)).symm v) ?_
        (fun _ _ _ _ h => (compJV (by omega : 3 ≤ 6)).symm.injective h) ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvSc, hjnot⟩
        rcases Finset.mem_map.mp hvSc with ⟨u, huS, rfl⟩
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        refine Finset.mem_filter.mpr ⟨huS, ?_⟩
        by_contra hjnotu
        exact hjnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjnotu⟩)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hju⟩
        refine ⟨compJV (by omega : 3 ≤ 6) u, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨u, huS, rfl⟩,
          fun hmem => (Finset.mem_sdiff.mp hmem).2 hju⟩, (compJV (by omega : 3 ≤ 6)).symm_apply_apply u⟩
    change (Sc.filter fun v => j ∉ v.1).card ≤ 2
    omega
  · -- |H| = 3, |L| = 3!
    have hL3 : L.card = 3 := by omega
    have hH_c0_le2 : ∀ i ∈ H, c0 i ≤ 2 := fun i hi => by have := (Finset.mem_filter.mp hi).2; have := hc01 i; omega
    have hL_c1_le2 : ∀ j ∈ L, c1 j ≤ 2 := fun j hj => by have := hne3 j; have := (Finset.mem_filter.mp hj).2; omega
    have hsumL_eq : ∑ j ∈ L, c1 j = ∑ v ∈ S, (v.1 ∩ L).card := by
      simp only [c1, Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
    have hsumH_eq : ∑ i ∈ H, c0 i = ∑ v ∈ S, (H \ v.1).card := by
      simp only [c0, Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_sdiff]
    have hv_eq_diff : ∀ v : JV 6 3, (H \ v.1).card = (v.1 ∩ L).card := fun v => by
      have hd1 : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hu1 : (H \ v.1) ∪ (v.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hd2 : Disjoint (v.1 ∩ H) (v.1 ∩ L) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have hu2 : (v.1 ∩ H) ∪ (v.1 ∩ L) = v.1 := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, H, L, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have h1 := (Finset.card_union_of_disjoint hd1).symm.trans (by rw [hu1, hH3])
      have h2 := (Finset.card_union_of_disjoint hd2).symm.trans (by rw [hu2, v.2])
      omega
    have hv_zero_iff : ∀ v : JV 6 3, (v.1 ∩ L).card = 0 ↔ v = ⟨H, hH3⟩ := fun v => by
      constructor
      · intro hc0_v
        have h0 : (H \ v.1).card = 0 := (hv_eq_diff v).trans hc0_v
        have hsub : H ⊆ v.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [v.2, hH3])).symm
      · rintro rfl
        rw [← hv_eq_diff ⟨H, hH3⟩]; simp
    have hsumHL : ∑ i ∈ H, c0 i = ∑ j ∈ L, c1 j := by
      rw [hsumH_eq, hsumL_eq]; exact Finset.sum_congr rfl fun v _ => hv_eq_diff v
    have hcomp_tri : ∀ (j a b c : Fin 6) (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        c1 j = 2 →
        (∃ v₁ ∈ S, v₁.1 = Finset.univ \ {j, a, b}) →
        (∃ v₂ ∈ S, v₂.1 = Finset.univ \ {j, a, c}) →
        (∃ v₃ ∈ S, v₃.1 = Finset.univ \ {j, b, c}) →
        HamiltonConnected ((johnson 6 3).induce {v | v ∉ S}) := by
      intro j a b c hja hjb hjc hab hac hbc hj2 ⟨v₁, hv1S, hv1⟩ ⟨v₂, hv2S, hv2⟩ ⟨v₃, hv3S, hv3⟩
      apply hamiltonConnected_of_comp (by omega : 3 ≤ 6) S
      let Sc := S.map (compJV (by omega : 3 ≤ 6)).toEmbedding
      have hSc_c0 : (Sc.filter fun v => j ∉ v.1).card = 2 := by
        rw [← hj2]
        refine Finset.card_bij (fun v _ => (compJV (by omega : 3 ≤ 6)).symm v) ?_
          (fun _ _ _ _ h => (compJV (by omega : 3 ≤ 6)).symm.injective h) ?_
        · intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvSc, hjnot⟩
          rcases Finset.mem_map.mp hvSc with ⟨u, huS, rfl⟩
          simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
          refine Finset.mem_filter.mpr ⟨huS, by by_contra h; exact hjnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)⟩
        · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, hju⟩
          refine ⟨compJV (by omega : 3 ≤ 6) u, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨u, huS, rfl⟩,
            fun hm => (Finset.mem_sdiff.mp hm).2 hju⟩, (compJV (by omega : 3 ≤ 6)).symm_apply_apply u⟩
      have hmem_comp : ∀ (v : JV 6 3) (x y : Fin 6) (hjx : j ≠ x) (hjy : j ≠ y) (hxy : x ≠ y),
          v ∈ S → v.1 = Finset.univ \ {j, x, y} →
          (⟨{j, x, y}, by rw [Finset.card_insert_of_notMem (by simp [hjx, hjy]), Finset.card_pair hxy]⟩ : JV 6 3) ∈ Sc := by
        intro v x y hjx hjy hxy hvS hveq
        refine Finset.mem_map.mpr ⟨v, hvS, Subtype.ext ?_⟩
        change Finset.univ \ v.1 = {j, x, y}
        rw [hveq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
      exact hamiltonConnected_63_of_24_tri Sc (by rw [Finset.card_map, hS6]) j a b c hja hjb hjc hab hac hbc hSc_c0
        (hmem_comp v₁ a b hja hjb hab hv1S hv1) (hmem_comp v₂ a c hja hjc hac hv2S hv2) (hmem_comp v₃ b c hjb hjc hbc hv3S hv3)
    by_cases hH_in : (⟨H, hH3⟩ : JV 6 3) ∈ S
    · -- H ∈ S! Then ∑_{v ∈ S.erase H} (v.1 ∩ L).card = ∑_{j ∈ L} c1 j ∈ {5, 6}!
      have hsum_er : ∑ v ∈ S.erase ⟨H, hH3⟩, (v.1 ∩ L).card = ∑ j ∈ L, c1 j := by
        have htot := Finset.add_sum_erase S (fun v => (v.1 ∩ L).card) hH_in
        have h0 : ((⟨H, hH3⟩ : JV 6 3).1 ∩ L).card = 0 := (hv_zero_iff ⟨H, hH3⟩).mpr rfl
        omega
      have hge1 : ∀ v ∈ S.erase ⟨H, hH3⟩, 1 ≤ (v.1 ∩ L).card := fun v hv => by
        have hne : v ≠ ⟨H, hH3⟩ := (Finset.mem_erase.mp hv).1
        have : (v.1 ∩ L).card ≠ 0 := fun h0 => hne ((hv_zero_iff v).mp h0)
        omega
      have hsum_ge5 : 5 ≤ ∑ j ∈ L, c1 j := by
        rw [← hsum_er]
        calc 5 = (S.erase ⟨H, hH3⟩).card := by rw [Finset.card_erase_of_mem hH_in, hS6]
          _ = ∑ _v ∈ S.erase ⟨H, hH3⟩, 1 := by simp
          _ ≤ ∑ v ∈ S.erase ⟨H, hH3⟩, (v.1 ∩ L).card := Finset.sum_le_sum hge1
      have hsum_le6 : ∑ j ∈ L, c1 j ≤ 6 := by omega
      rcases (show ∑ j ∈ L, c1 j = 5 ∨ ∑ j ∈ L, c1 j = 6 by omega) with hsum5 | hsum6
      · -- ∑_L c1 = 5: all 5 sets in S.erase H have |v ∩ L| = 1, |v ∩ H| = 2; c0 on H is (1, 2, 2)!
        have hall1 : ∀ v ∈ S.erase ⟨H, hH3⟩, (v.1 ∩ L).card = 1 ∧ (v.1 ∩ H).card = 2 := by
          intro v hv
          have h1 : (v.1 ∩ L).card = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ (v.1 ∩ L).card := by have := hge1 v hv; omega
            have htot := Finset.add_sum_erase (S.erase ⟨H, hH3⟩) (fun u => (u.1 ∩ L).card) hv
            have hrest : 4 ≤ ∑ u ∈ (S.erase ⟨H, hH3⟩).erase v, (u.1 ∩ L).card := by
              calc 4 = ((S.erase ⟨H, hH3⟩).erase v).card := by
                    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hH_in, hS6]
                _ = ∑ _u ∈ (S.erase ⟨H, hH3⟩).erase v, 1 := by simp
                _ ≤ ∑ u ∈ (S.erase ⟨H, hH3⟩).erase v, (u.1 ∩ L).card :=
                    Finset.sum_le_sum fun u hu => hge1 u (Finset.mem_of_mem_erase hu)
            omega
          have h2 : (v.1 ∩ H).card = 2 := by
            have := hv_eq_diff v
            have hd : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
            have hu : (H \ v.1) ∪ (v.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
            have := (Finset.card_union_of_disjoint hd).symm.trans (by rw [hu, hH3]); omega
          exact ⟨h1, h2⟩
        obtain ⟨p, q, r, hpq, hpr, hqr, hHeq⟩ := Finset.card_eq_three.mp hH3
        have hsumH5 : c0 p + c0 q + c0 r = 5 := by
          rw [hHeq, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at hsumHL; omega
        have hp_le := hH_c0_le2 p (by rw [hHeq]; simp)
        have hq_le := hH_c0_le2 q (by rw [hHeq]; simp)
        have hr_le := hH_c0_le2 r (by rw [hHeq]; simp)
        have hord : ∃ h0 h1 h2 : Fin 6, h0 ≠ h1 ∧ h0 ≠ h2 ∧ h1 ≠ h2 ∧ H = {h0, h1, h2} ∧
            c0 h0 = 1 ∧ c0 h1 = 2 ∧ c0 h2 = 2 := by
          by_cases hp1 : c0 p = 1
          · exact ⟨p, q, r, hpq, hpr, hqr, hHeq, hp1, by omega, by omega⟩
          · by_cases hq1 : c0 q = 1
            · exact ⟨q, p, r, hpq.symm, hqr, hpr, by rw [hHeq]; ext x; simp; tauto, hq1, by omega, by omega⟩
            · exact ⟨r, p, q, hpr.symm, hqr.symm, hpq, by rw [hHeq]; ext x; simp; tauto, by omega, by omega, by omega⟩
        obtain ⟨h0, h1, h2, h01, h02, h12, hH012, hc0_h0, hc0_h1, hc0_h2⟩ := hord
        let P_miss : Fin 6 → Fin 6 → Finset (Fin 6) := fun u w =>
          L.filter fun x => ∃ v ∈ S, v.1 = {u, w, x}
        have hP_card : ∀ (u w m : Fin 6), u ≠ w → u ≠ m → w ≠ m → H = {u, w, m} →
            (P_miss u w).card = c0 m := by
          intro u w m huw hum hwm hHuw
          have hL_notH : ∀ x ∈ L, x ∉ H := fun x hx hxH => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxH).2
          refine Finset.card_bij (fun x hx =>
            have hxu : u ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hxw : w ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            (⟨{u, w, x}, by rw [Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw]⟩ : JV 6 3))
            ?_ ?_ ?_
          · intro x hx
            obtain ⟨v, hvS, hveq⟩ := (Finset.mem_filter.mp hx).2
            have hxu : u ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hxw : w ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hxm : m ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hv_eq : (⟨{u, w, x}, by rw [Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw]⟩ : JV 6 3) = v :=
              Subtype.ext hveq.symm
            exact Finset.mem_filter.mpr ⟨hv_eq ▸ hvS, by simp [hum.symm, hwm.symm, hxm]⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 : u ≠ x₁ := fun h => hL_notH x₁ (Finset.mem_filter.mp hx₁).1 (h ▸ by rw [hHuw]; simp)
            have h2 : w ≠ x₁ := fun h => hL_notH x₁ (Finset.mem_filter.mp hx₁).1 (h ▸ by rw [hHuw]; simp)
            have hs : ({u, w, x₁} : Finset (Fin 6)) = {u, w, x₂} := congrArg Subtype.val heq
            have hm : x₁ ∈ ({u, w, x₂} : Finset (Fin 6)) := hs ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact absurd rfl h1
            · exact absurd rfl h2
            · rfl
          · intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvS, hm_not⟩
            have hv_ne : v ≠ ⟨H, hH3⟩ := fun h => hm_not (by rw [h]; change m ∈ H; rw [hHuw]; simp)
            rcases hall1 v (Finset.mem_erase.mpr ⟨hv_ne, hvS⟩) with ⟨hvL1, hvH2⟩
            have hvH_eq : v.1 ∩ H = {u, w} := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [hvH2, Finset.card_pair huw])
              intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzv, hzH⟩
              rw [hHuw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
              rcases hzH with rfl | rfl | rfl; simp; simp; exact absurd hzv hm_not
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hvL1
            have hx_mem : x ∈ v.1 ∩ L := by rw [hx_eq]; exact Finset.mem_singleton_self x
            have hxv : x ∈ v.1 := (Finset.mem_inter.mp hx_mem).1
            have hxL : x ∈ L := (Finset.mem_inter.mp hx_mem).2
            have hxu : u ≠ x := fun h => hL_notH x hxL (h ▸ by rw [hHuw]; simp)
            have hxw : w ≠ x := fun h => hL_notH x hxL (h ▸ by rw [hHuw]; simp)
            have hveq : v.1 = {u, w, x} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [v.2, Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw])).symm
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz
              · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : u ∈ v.1 ∩ H)).1
              · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : w ∈ v.1 ∩ H)).1
              · rw [hz]; exact hxv
            exact ⟨x, Finset.mem_filter.mpr ⟨hxL, v, hvS, hveq⟩, Subtype.ext hveq.symm⟩
        have hP12 : (P_miss h1 h2).card = 1 := (hP_card h1 h2 h0 h12 h01.symm h02.symm (by rw [hH012]; ext z; simp; tauto)).trans hc0_h0
        have hP02 : (P_miss h0 h2).card = 2 := (hP_card h0 h2 h1 h02 h01 h12.symm (by rw [hH012]; ext z; simp; tauto)).trans hc0_h1
        have hP01 : (P_miss h0 h1).card = 2 := (hP_card h0 h1 h2 h01 h02 h12 hH012).trans hc0_h2
        obtain ⟨l2, hl2_eq⟩ := Finset.card_eq_one.mp hP12
        have hl2_P12 : l2 ∈ P_miss h1 h2 := by rw [hl2_eq]; exact Finset.mem_singleton_self l2
        have hl2_L : l2 ∈ L := (Finset.mem_filter.mp hl2_P12).1
        have hL_notH : ∀ x ∈ L, x ∉ H := fun x hx hxH => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxH).2
        have hl2_ne0 : h0 ≠ l2 := fun h => hL_notH l2 hl2_L (h ▸ by rw [hH012]; simp)
        have hl2_ne1 : h1 ≠ l2 := fun h => hL_notH l2 hl2_L (h ▸ by rw [hH012]; simp)
        have hl2_ne2 : h2 ≠ l2 := fun h => hL_notH l2 hl2_L (h ▸ by rw [hH012]; simp)
        have hmem_of_ex : ∀ (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
            (∃ v ∈ S, v.1 = {a, b, c}) →
            (⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩ : JV 6 3) ∈ S := by
          rintro a b c hab hac hbc ⟨v, hvS, hv⟩
          exact (show (⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩ : JV 6 3) = v from Subtype.ext hv.symm) ▸ hvS
        by_cases hl2_in01 : l2 ∈ P_miss h0 h1
        · exact hamiltonConnected_63_of_24_tri S hS6 h1 h0 h2 l2 h01.symm h12 hl2_ne1 h02 hl2_ne0 hl2_ne2 hc0_h1
            (hmem_of_ex h1 h0 h2 h01.symm h12 h02 ⟨⟨H, hH3⟩, hH_in, show H = {h1, h0, h2} from by rw [hH012]; ext z; simp; tauto⟩)
            (hmem_of_ex h1 h0 l2 h01.symm hl2_ne1 hl2_ne0 (by
              obtain ⟨v, hvS, hv⟩ := (Finset.mem_filter.mp hl2_in01).2
              exact ⟨v, hvS, hv.trans (by ext z; simp; tauto)⟩))
            (hmem_of_ex h1 h2 l2 h12 hl2_ne1 hl2_ne2 (Finset.mem_filter.mp hl2_P12).2)
        · by_cases hl2_in02 : l2 ∈ P_miss h0 h2
          · exact hamiltonConnected_63_of_24_tri S hS6 h2 h0 h1 l2 h02.symm h12.symm hl2_ne2 h01 hl2_ne0 hl2_ne1 hc0_h2
              (hmem_of_ex h2 h0 h1 h02.symm h12.symm h01 ⟨⟨H, hH3⟩, hH_in, show H = {h2, h0, h1} from by rw [hH012]; ext z; simp; tauto⟩)
              (hmem_of_ex h2 h0 l2 h02.symm hl2_ne2 hl2_ne0 (by
                obtain ⟨v, hvS, hv⟩ := (Finset.mem_filter.mp hl2_in02).2
                exact ⟨v, hvS, hv.trans (by ext z; simp; tauto)⟩))
              (hmem_of_ex h2 h1 l2 h12.symm hl2_ne2 hl2_ne1 (by
                obtain ⟨v, hvS, hv⟩ := (Finset.mem_filter.mp hl2_P12).2
                exact ⟨v, hvS, hv.trans (by ext z; simp; tauto)⟩))
          · -- Neither -> P_miss h0 h1 = L.erase l2 = P_miss h0 h2 -> g63_orb2_S!
            have hLer2 : (L.erase l2).card = 2 := by rw [Finset.card_erase_of_mem hl2_L, hL3]
            have hEq01 : P_miss h0 h1 = L.erase l2 := Finset.eq_of_subset_of_card_le
              (fun z hz => Finset.mem_erase.mpr ⟨fun h => hl2_in01 (h ▸ hz), (Finset.mem_filter.mp hz).1⟩) (by omega)
            have hEq02 : P_miss h0 h2 = L.erase l2 := Finset.eq_of_subset_of_card_le
              (fun z hz => Finset.mem_erase.mpr ⟨fun h => hl2_in02 (h ▸ hz), (Finset.mem_filter.mp hz).1⟩) (by omega)
            obtain ⟨l0, l1, hl01, hLer_eq⟩ := Finset.card_eq_two.mp hLer2
            have hl0_L : l0 ∈ L := Finset.mem_of_mem_erase (by rw [hLer_eq]; simp)
            have hl1_L : l1 ∈ L := Finset.mem_of_mem_erase (by rw [hLer_eq]; simp)
            have hl0_ne2 : l0 ≠ l2 := (Finset.mem_erase.mp (by rw [hLer_eq]; simp)).1
            have hl1_ne2 : l1 ≠ l2 := (Finset.mem_erase.mp (by rw [hLer_eq]; simp)).1
            have hne_HL : ∀ h ∈ H, ∀ l ∈ L, h ≠ l := fun h hh l hl heq => hL_notH l hl (heq ▸ hh)
            have hh0H : h0 ∈ H := by rw [hH012]; simp
            have hh1H : h1 ∈ H := by rw [hH012]; simp
            have hh2H : h2 ∈ H := by rw [hH012]; simp
            obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ := exists_perm6 h0 h1 h2 l0 l1 l2
              h01 h02 (hne_HL h0 hh0H l0 hl0_L) (hne_HL h0 hh0H l1 hl1_L) hl2_ne0
              h12 (hne_HL h1 hh1H l0 hl0_L) (hne_HL h1 hh1H l1 hl1_L) hl2_ne1
              (hne_HL h2 hh2H l0 hl0_L) (hne_HL h2 hh2H l1 hl1_L) hl2_ne2 hl01 hl0_ne2 hl1_ne2
            apply hamiltonConnected_of_perm σ S
            have hEq : S.map (permJV σ).toEmbedding = g63_orb2_S := by
              refine map_permJV_eq_of_subset σ S g63_orb2_S (by rw [hS6, g63_orb2_S_card]) ?_
              intro z hz; simp only [g63_orb2_S, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
              · exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h01 h02 h12
                  (hmem_of_ex h0 h1 h2 h01 h02 h12 ⟨⟨H, hH3⟩, hH_in, hH012⟩) hσ0 hσ1 hσ2
              · exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h01 (hne_HL h0 hh0H l0 hl0_L) (hne_HL h1 hh1H l0 hl0_L)
                  (hmem_of_ex h0 h1 l0 h01 (hne_HL h0 hh0H l0 hl0_L) (hne_HL h1 hh1H l0 hl0_L)
                    (Finset.mem_filter.mp (show l0 ∈ P_miss h0 h1 by rw [hEq01, hLer_eq]; simp)).2) hσ0 hσ1 hσ3
              · exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h01 (hne_HL h0 hh0H l1 hl1_L) (hne_HL h1 hh1H l1 hl1_L)
                  (hmem_of_ex h0 h1 l1 h01 (hne_HL h0 hh0H l1 hl1_L) (hne_HL h1 hh1H l1 hl1_L)
                    (Finset.mem_filter.mp (show l1 ∈ P_miss h0 h1 by rw [hEq01, hLer_eq]; simp)).2) hσ0 hσ1 hσ4
              · exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h02 (hne_HL h0 hh0H l0 hl0_L) (hne_HL h2 hh2H l0 hl0_L)
                  (hmem_of_ex h0 h2 l0 h02 (hne_HL h0 hh0H l0 hl0_L) (hne_HL h2 hh2H l0 hl0_L)
                    (Finset.mem_filter.mp (show l0 ∈ P_miss h0 h2 by rw [hEq02, hLer_eq]; simp)).2) hσ0 hσ2 hσ3
              · exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h02 (hne_HL h0 hh0H l1 hl1_L) (hne_HL h2 hh2H l1 hl1_L)
                  (hmem_of_ex h0 h2 l1 h02 (hne_HL h0 hh0H l1 hl1_L) (hne_HL h2 hh2H l1 hl1_L)
                    (Finset.mem_filter.mp (show l1 ∈ P_miss h0 h2 by rw [hEq02, hLer_eq]; simp)).2) hσ0 hσ2 hσ4
              · exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h12 hl2_ne1 hl2_ne2
                  (hmem_of_ex h1 h2 l2 h12 hl2_ne1 hl2_ne2 (Finset.mem_filter.mp hl2_P12).2) hσ1 hσ2 hσ5
            rw [hEq]; exact g63_orb2_hc
      · -- ∑_L c1 = 6 with H ∈ S: every i ∈ H has c0 = 2, every j ∈ L has c1 = 2, and unique v0 ∈ S.erase H has |v0 ∩ L| = 2!
        have hH_eq2 : ∀ i ∈ H, c0 i = 2 := fun i hi => by
          have hle := hH_c0_le2 i hi; by_contra hne
          have htot := Finset.add_sum_erase H c0 hi
          have hrest : ∑ x ∈ H.erase i, c0 x ≤ 4 := by
            calc ∑ x ∈ H.erase i, c0 x ≤ ∑ _x ∈ H.erase i, 2 := Finset.sum_le_sum fun x hx => hH_c0_le2 x (Finset.mem_of_mem_erase hx)
              _ = 4 := by simp [Finset.card_erase_of_mem hi, hH3]
          omega
        have hL_eq2 : ∀ j ∈ L, c1 j = 2 := fun j hj => by
          have hle := hL_c1_le2 j hj; by_contra hne
          have htot := Finset.add_sum_erase L c1 hj
          have hrest : ∑ x ∈ L.erase j, c1 x ≤ 4 := by
            calc ∑ x ∈ L.erase j, c1 x ≤ ∑ _x ∈ L.erase j, 2 := Finset.sum_le_sum fun x hx => hL_c1_le2 x (Finset.mem_of_mem_erase hx)
              _ = 4 := by simp [Finset.card_erase_of_mem hj, hL3]
          omega
        have hv0_ex : ∃ v0 ∈ S.erase ⟨H, hH3⟩, (v0.1 ∩ L).card = 2 := by
          have hge2 : ∃ v0 ∈ S.erase ⟨H, hH3⟩, 2 ≤ (v0.1 ∩ L).card := by
            by_contra hall; push Not at hall
            have hle5 : ∑ v ∈ S.erase ⟨H, hH3⟩, (v.1 ∩ L).card ≤ 5 := by
              calc ∑ v ∈ S.erase ⟨H, hH3⟩, (v.1 ∩ L).card ≤ ∑ _v ∈ S.erase ⟨H, hH3⟩, 1 := Finset.sum_le_sum fun v hv => by have := hall v hv; omega
                _ = 5 := by simp [Finset.card_erase_of_mem hH_in, hS6]
            omega
          obtain ⟨v0, hv0, hv0_ge2⟩ := hge2
          have htot := Finset.add_sum_erase (S.erase ⟨H, hH3⟩) (fun u => (u.1 ∩ L).card) hv0
          have hrest : 4 ≤ ∑ u ∈ (S.erase ⟨H, hH3⟩).erase v0, (u.1 ∩ L).card := by
            calc 4 = ((S.erase ⟨H, hH3⟩).erase v0).card := by rw [Finset.card_erase_of_mem hv0, Finset.card_erase_of_mem hH_in, hS6]
              _ = ∑ _u ∈ (S.erase ⟨H, hH3⟩).erase v0, 1 := by simp
              _ ≤ ∑ u ∈ (S.erase ⟨H, hH3⟩).erase v0, (u.1 ∩ L).card := Finset.sum_le_sum fun u hu => hge1 u (Finset.mem_of_mem_erase hu)
          exact ⟨v0, hv0, by omega⟩
        obtain ⟨v0, hv0_er, hv0_L2⟩ := hv0_ex
        have hv0_S : v0 ∈ S := Finset.mem_of_mem_erase hv0_er
        have hv0_H1 : (v0.1 ∩ H).card = 1 := by
          have := hv_eq_diff v0
          have hd : Disjoint (H \ v0.1) (v0.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
          have hu : (H \ v0.1) ∪ (v0.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
          have := (Finset.card_union_of_disjoint hd).symm.trans (by rw [hu, hH3]); omega
        have hall_rest1 : ∀ u ∈ (S.erase ⟨H, hH3⟩).erase v0, (u.1 ∩ L).card = 1 ∧ (u.1 ∩ H).card = 2 := by
          intro u hu
          have htot := Finset.add_sum_erase (S.erase ⟨H, hH3⟩) (fun w => (w.1 ∩ L).card) hv0_er
          have htot2 := Finset.add_sum_erase ((S.erase ⟨H, hH3⟩).erase v0) (fun w => (w.1 ∩ L).card) hu
          have hrest3 : 3 ≤ ∑ w ∈ ((S.erase ⟨H, hH3⟩).erase v0).erase u, (w.1 ∩ L).card := by
            calc 3 = (((S.erase ⟨H, hH3⟩).erase v0).erase u).card := by
                  rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv0_er, Finset.card_erase_of_mem hH_in, hS6]
              _ = ∑ _w ∈ ((S.erase ⟨H, hH3⟩).erase v0).erase u, 1 := by simp
              _ ≤ ∑ w ∈ ((S.erase ⟨H, hH3⟩).erase v0).erase u, (w.1 ∩ L).card :=
                  Finset.sum_le_sum fun w hw => hge1 w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
          have h1 : (u.1 ∩ L).card = 1 := by have := hge1 u (Finset.mem_of_mem_erase hu); omega
          have h2 : (u.1 ∩ H).card = 2 := by
            have := hv_eq_diff u
            have hd : Disjoint (H \ u.1) (u.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
            have hu' : (H \ u.1) ∪ (u.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
            have := (Finset.card_union_of_disjoint hd).symm.trans (by rw [hu', hH3]); omega
          exact ⟨h1, h2⟩
        obtain ⟨h0, hh0_eq⟩ := Finset.card_eq_one.mp hv0_H1
        have hh0_inter : h0 ∈ v0.1 ∩ H := by rw [hh0_eq]; exact Finset.mem_singleton_self h0
        have hh0_v0 : h0 ∈ v0.1 := (Finset.mem_inter.mp hh0_inter).1
        have hh0_H : h0 ∈ H := (Finset.mem_inter.mp hh0_inter).2
        have hHer2 : (H.erase h0).card = 2 := by rw [Finset.card_erase_of_mem hh0_H, hH3]
        obtain ⟨h1, h2, h12, hHer_eq⟩ := Finset.card_eq_two.mp hHer2
        have hh1_H : h1 ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
        have hh2_H : h2 ∈ H := Finset.mem_of_mem_erase (by rw [hHer_eq]; simp)
        have h01 : h0 ≠ h1 := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
        have h02 : h0 ≠ h2 := (Finset.mem_erase.mp (by rw [hHer_eq]; simp)).1.symm
        have hH012 : H = {h0, h1, h2} := by rw [← Finset.insert_erase hh0_H, hHer_eq]
        have hh1_not_v0 : h1 ∉ v0.1 := fun hm => by
          have : h1 ∈ v0.1 ∩ H := Finset.mem_inter.mpr ⟨hm, hh1_H⟩
          rw [hh0_eq, Finset.mem_singleton] at this; exact h01 this.symm
        have hh2_not_v0 : h2 ∉ v0.1 := fun hm => by
          have : h2 ∈ v0.1 ∩ H := Finset.mem_inter.mpr ⟨hm, hh2_H⟩
          rw [hh0_eq, Finset.mem_singleton] at this; exact h02 this.symm
        let S4 := (S.erase ⟨H, hH3⟩).erase v0
        have hS4_miss : ∀ (u w m : Fin 6), u ≠ w → u ≠ m → w ≠ m → H = {u, w, m} →
            (L.filter fun x => ∃ v ∈ S4, v.1 = {u, w, x}).card = (S4.filter fun v => m ∉ v.1).card := by
          intro u w m huw hum hwm hHuw
          have hL_notH : ∀ x ∈ L, x ∉ H := fun x hx hxH => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxH).2
          refine Finset.card_bij (fun x hx =>
            have hxu : u ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hxw : w ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            (⟨{u, w, x}, by rw [Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw]⟩ : JV 6 3))
            ?_ ?_ ?_
          · intro x hx
            obtain ⟨v, hvS4, hveq⟩ := (Finset.mem_filter.mp hx).2
            have hxu : u ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hxw : w ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hxm : m ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
            have hv_eq : (⟨{u, w, x}, by rw [Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw]⟩ : JV 6 3) = v :=
              Subtype.ext hveq.symm
            exact Finset.mem_filter.mpr ⟨hv_eq ▸ hvS4, by simp [hum.symm, hwm.symm, hxm]⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 : u ≠ x₁ := fun h => hL_notH x₁ (Finset.mem_filter.mp hx₁).1 (h ▸ by rw [hHuw]; simp)
            have h2 : w ≠ x₁ := fun h => hL_notH x₁ (Finset.mem_filter.mp hx₁).1 (h ▸ by rw [hHuw]; simp)
            have hs : ({u, w, x₁} : Finset (Fin 6)) = {u, w, x₂} := congrArg Subtype.val heq
            have hm : x₁ ∈ ({u, w, x₂} : Finset (Fin 6)) := hs ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl; exact absurd rfl h1; exact absurd rfl h2; rfl
          · intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvS4, hm_not⟩
            rcases hall_rest1 v hvS4 with ⟨hvL1, hvH2⟩
            have hvH_eq : v.1 ∩ H = {u, w} := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [hvH2, Finset.card_pair huw])
              intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzv, hzH⟩
              rw [hHuw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
              rcases hzH with rfl | rfl | rfl; simp; simp; exact absurd hzv hm_not
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hvL1
            have hx_mem : x ∈ v.1 ∩ L := by rw [hx_eq]; exact Finset.mem_singleton_self x
            have hxv : x ∈ v.1 := (Finset.mem_inter.mp hx_mem).1
            have hxL : x ∈ L := (Finset.mem_inter.mp hx_mem).2
            have hxu : u ≠ x := fun h => hL_notH x hxL (h ▸ by rw [hHuw]; simp)
            have hxw : w ≠ x := fun h => hL_notH x hxL (h ▸ by rw [hHuw]; simp)
            have hveq : v.1 = {u, w, x} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [v.2, Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw])).symm
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz
              · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : u ∈ v.1 ∩ H)).1
              · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : w ∈ v.1 ∩ H)).1
              · rw [hz]; exact hxv
            exact ⟨x, Finset.mem_filter.mpr ⟨hxL, v, hvS4, hveq⟩, Subtype.ext hveq.symm⟩
        have hS4_m0 : (S4.filter fun v => h0 ∉ v.1).card = 2 := by
          have heq : S4.filter (fun v => h0 ∉ v.1) = S.filter (fun v => h0 ∉ v.1) := by
            ext v; simp only [S4, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, _, hvS⟩, h⟩; exact ⟨hvS, h⟩
            · rintro ⟨hvS, h⟩; exact ⟨⟨fun h1 => h (h1 ▸ hh0_v0), fun h2 => h (h2 ▸ hh0_H), hvS⟩, h⟩
          rw [heq]; exact hH_eq2 h0 hh0_H
        have hS4_m1 : (S4.filter fun v => h1 ∉ v.1).card = 1 := by
          have heq : insert v0 (S4.filter fun v => h1 ∉ v.1) = S.filter (fun v => h1 ∉ v.1) := by
            ext v; simp only [S4, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨⟨_, _, hvS⟩, h⟩); exact ⟨hv0_S, hh1_not_v0⟩; exact ⟨hvS, h⟩
            · rintro ⟨hvS, h⟩
              by_cases hv : v = v0; exact Or.inl hv
              exact Or.inr ⟨⟨hv, fun h2 => h (h2 ▸ hh1_H), hvS⟩, h⟩
          have hnot : v0 ∉ S4.filter (fun v => h1 ∉ v.1) := by simp [S4]
          have := congrArg Finset.card heq
          rw [Finset.card_insert_of_notMem hnot] at this
          have := hH_eq2 h1 hh1_H; change (S.filter fun v => h1 ∉ v.1).card = 2 at this; omega
        have hS4_m2 : (S4.filter fun v => h2 ∉ v.1).card = 1 := by
          have heq : insert v0 (S4.filter fun v => h2 ∉ v.1) = S.filter (fun v => h2 ∉ v.1) := by
            ext v; simp only [S4, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨⟨_, _, hvS⟩, h⟩); exact ⟨hv0_S, hh2_not_v0⟩; exact ⟨hvS, h⟩
            · rintro ⟨hvS, h⟩
              by_cases hv : v = v0; exact Or.inl hv
              exact Or.inr ⟨⟨hv, fun h2 => h (h2 ▸ hh2_H), hvS⟩, h⟩
          have hnot : v0 ∉ S4.filter (fun v => h2 ∉ v.1) := by simp [S4]
          have := congrArg Finset.card heq
          rw [Finset.card_insert_of_notMem hnot] at this
          have := hH_eq2 h2 hh2_H; change (S.filter fun v => h2 ∉ v.1).card = 2 at this; omega
        let X := L.filter fun x => ∃ v ∈ S4, v.1 = {h1, h2, x}
        let Y := L.filter fun x => ∃ v ∈ S4, v.1 = {h0, h1, x}
        let Z := L.filter fun x => ∃ v ∈ S4, v.1 = {h0, h2, x}
        have hX2 : X.card = 2 := (hS4_miss h1 h2 h0 h12 h01.symm h02.symm (by rw [hH012]; ext a; simp; tauto)).trans hS4_m0
        have hY1 : Y.card = 1 := (hS4_miss h0 h1 h2 h01 h02 h12 hH012).trans hS4_m2
        have hZ1 : Z.card = 1 := (hS4_miss h0 h2 h1 h02 h01 h12.symm (by rw [hH012]; ext a; simp; tauto)).trans hS4_m1
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hY1
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hZ1
        have hy_Y : y ∈ Y := by rw [hy_eq]; exact Finset.mem_singleton_self y
        have hz_Z : z ∈ Z := by rw [hz_eq]; exact Finset.mem_singleton_self z
        have hy_L : y ∈ L := (Finset.mem_filter.mp hy_Y).1
        have hz_L : z ∈ L := (Finset.mem_filter.mp hz_Z).1
        have hL_notH : ∀ x ∈ L, x ∉ H := fun x hx hxH => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxH).2
        have hne_HL : ∀ h ∈ H, ∀ l ∈ L, h ≠ l := fun h hh l hl heq => hL_notH l hl (heq ▸ hh)
        have hmem_of_ex : ∀ (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
            (∃ v ∈ S, v.1 = {a, b, c}) →
            (⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩ : JV 6 3) ∈ S := by
          rintro a b c hab hac hbc ⟨v, hvS, hv⟩
          exact (show (⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩ : JV 6 3) = v from Subtype.ext hv.symm) ▸ hvS
        by_cases hyX : y ∈ X
        · -- Triangle {h0, h2, y} in S₁(h1)!
          obtain ⟨v1, hv1S4, hv1⟩ := (Finset.mem_filter.mp hy_Y).2
          obtain ⟨v2, hv2S4, hv2⟩ := (Finset.mem_filter.mp hyX).2
          exact hamiltonConnected_63_of_24_tri S hS6 h1 h0 h2 y h01.symm h12 (hne_HL h1 hh1_H y hy_L) h02 (hne_HL h0 hh0_H y hy_L) (hne_HL h2 hh2_H y hy_L) (hH_eq2 h1 hh1_H)
            (hmem_of_ex h1 h0 h2 h01.symm h12 h02 ⟨⟨H, hH3⟩, hH_in, show H = {h1, h0, h2} from by rw [hH012]; ext a; simp; tauto⟩)
            (hmem_of_ex h1 h0 y h01.symm (hne_HL h1 hh1_H y hy_L) (hne_HL h0 hh0_H y hy_L) ⟨v1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv1S4), hv1.trans (by ext a; simp; tauto)⟩)
            (hmem_of_ex h1 h2 y h12 (hne_HL h1 hh1_H y hy_L) (hne_HL h2 hh2_H y hy_L) ⟨v2, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv2S4), hv2⟩)
        · by_cases hzX : z ∈ X
          · -- Triangle {h0, h1, z} in S₁(h2)!
            obtain ⟨v1, hv1S4, hv1⟩ := (Finset.mem_filter.mp hz_Z).2
            obtain ⟨v2, hv2S4, hv2⟩ := (Finset.mem_filter.mp hzX).2
            exact hamiltonConnected_63_of_24_tri S hS6 h2 h0 h1 z h02.symm h12.symm (hne_HL h2 hh2_H z hz_L) h01 (hne_HL h0 hh0_H z hz_L) (hne_HL h1 hh1_H z hz_L) (hH_eq2 h2 hh2_H)
              (hmem_of_ex h2 h0 h1 h02.symm h12.symm h01 ⟨⟨H, hH3⟩, hH_in, show H = {h2, h0, h1} from by rw [hH012]; ext a; simp; tauto⟩)
              (hmem_of_ex h2 h0 z h02.symm (hne_HL h2 hh2_H z hz_L) (hne_HL h0 hh0_H z hz_L) ⟨v1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv1S4), hv1.trans (by ext a; simp; tauto)⟩)
              (hmem_of_ex h2 h1 z h12.symm (hne_HL h2 hh2_H z hz_L) (hne_HL h1 hh1_H z hz_L) ⟨v2, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv2S4), hv2.trans (by ext a; simp; tauto)⟩)
          · -- Neither y nor z is in X! Since |L| = 3 and |X| = 2, L \ X = {y} = {z}, so y = z!
            have hLX1 : (L \ X).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL3, hX2]
            have hLX_eq : L \ X = {y} := Finset.eq_singleton_iff_unique_mem.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hy_L, hyX⟩, fun w hw => by
                obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hLX1
                have h1 : w = u := by rw [hu, Finset.mem_singleton] at hw; exact hw
                have h2 : y = u := by
                  have : y ∈ L \ X := Finset.mem_sdiff.mpr ⟨hy_L, hyX⟩
                  rw [hu, Finset.mem_singleton] at this; exact this
                exact h1.trans h2.symm⟩
            have hyz : z = y := by
              have : z ∈ L \ X := Finset.mem_sdiff.mpr ⟨hz_L, hzX⟩
              rw [hLX_eq, Finset.mem_singleton] at this; exact this
            obtain ⟨x1, x2, hx12, hX_eq⟩ := Finset.card_eq_two.mp hX2
            have hx1_X : x1 ∈ X := by rw [hX_eq]; simp
            have hx2_X : x2 ∈ X := by rw [hX_eq]; simp
            have hx1_L : x1 ∈ L := (Finset.mem_filter.mp hx1_X).1
            have hx2_L : x2 ∈ L := (Finset.mem_filter.mp hx2_X).1
            have hx1_ney : x1 ≠ y := fun h => hyX (h ▸ hx1_X)
            have hx2_ney : x2 ≠ y := fun h => hyX (h ▸ hx2_X)
            have hL_eq : L = {x1, x2, y} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [hL3, Finset.card_insert_of_notMem (by simp [hx12, hx1_ney]), Finset.card_pair hx2_ney])).symm
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl; exact hx1_L; exact hx2_L; exact hy_L
            have huniv_all : ∀ w : Fin 6, w = h0 ∨ w = h1 ∨ w = h2 ∨ w = x1 ∨ w = x2 ∨ w = y := by
              intro w
              by_cases hwH : w ∈ H
              · rw [hH012, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwH
                rcases hwH with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
              · have hwL : w ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h4 => hwH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)⟩
                rw [hL_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwL
                rcases hwL with h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            obtain ⟨vx1, hvx1_S4, hvx1_eq⟩ := (Finset.mem_filter.mp hx1_X).2
            obtain ⟨vx2, hvx2_S4, hvx2_eq⟩ := (Finset.mem_filter.mp hx2_X).2
            refine hcomp_tri y h0 x1 x2 (hne_HL h0 hh0_H y hy_L).symm hx1_ney.symm hx2_ney.symm
              (hne_HL h0 hh0_H x1 hx1_L) (hne_HL h0 hh0_H x2 hx2_L) hx12 (hL_eq2 y hy_L) ?_ ?_ ?_
            · refine ⟨vx2, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvx2_S4), ?_⟩
              rw [hvx2_eq]; ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
              rcases huniv_all w with hw | hw | hw | hw | hw | hw <;> rw [hw] <;>
                simp [h01, h02, h12, hx12, hx1_ney, hx2_ney,
                  hne_HL h0 hh0_H x1 hx1_L, hne_HL h0 hh0_H x2 hx2_L, hne_HL h0 hh0_H y hy_L,
                  hne_HL h1 hh1_H x1 hx1_L, hne_HL h1 hh1_H x2 hx2_L, hne_HL h1 hh1_H y hy_L,
                  hne_HL h2 hh2_H x1 hx1_L, hne_HL h2 hh2_H x2 hx2_L, hne_HL h2 hh2_H y hy_L,
                  (hne_HL h0 hh0_H x1 hx1_L).symm, (hne_HL h0 hh0_H x2 hx2_L).symm, (hne_HL h0 hh0_H y hy_L).symm,
                  (hne_HL h1 hh1_H x1 hx1_L).symm, (hne_HL h1 hh1_H x2 hx2_L).symm, (hne_HL h1 hh1_H y hy_L).symm,
                  (hne_HL h2 hh2_H x1 hx1_L).symm, (hne_HL h2 hh2_H x2 hx2_L).symm, (hne_HL h2 hh2_H y hy_L).symm,
                  h01.symm, h02.symm, h12.symm, hx12.symm, hx1_ney.symm, hx2_ney.symm]
            · refine ⟨vx1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvx1_S4), ?_⟩
              rw [hvx1_eq]; ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
              rcases huniv_all w with hw | hw | hw | hw | hw | hw <;> rw [hw] <;>
                simp [h01, h02, h12, hx12, hx1_ney, hx2_ney,
                  hne_HL h0 hh0_H x1 hx1_L, hne_HL h0 hh0_H x2 hx2_L, hne_HL h0 hh0_H y hy_L,
                  hne_HL h1 hh1_H x1 hx1_L, hne_HL h1 hh1_H x2 hx2_L, hne_HL h1 hh1_H y hy_L,
                  hne_HL h2 hh2_H x1 hx1_L, hne_HL h2 hh2_H x2 hx2_L, hne_HL h2 hh2_H y hy_L,
                  (hne_HL h0 hh0_H x1 hx1_L).symm, (hne_HL h0 hh0_H x2 hx2_L).symm, (hne_HL h0 hh0_H y hy_L).symm,
                  (hne_HL h1 hh1_H x1 hx1_L).symm, (hne_HL h1 hh1_H x2 hx2_L).symm, (hne_HL h1 hh1_H y hy_L).symm,
                  (hne_HL h2 hh2_H x1 hx1_L).symm, (hne_HL h2 hh2_H x2 hx2_L).symm, (hne_HL h2 hh2_H y hy_L).symm,
                  h01.symm, h02.symm, h12.symm, hx12.symm, hx1_ney.symm, hx2_ney.symm]
            · refine ⟨⟨H, hH3⟩, hH_in, ?_⟩
              change H = _
              rw [hH012]; ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
              rcases huniv_all w with hw | hw | hw | hw | hw | hw <;> rw [hw] <;>
                simp [h01, h02, h12, hx12, hx1_ney, hx2_ney,
                  hne_HL h0 hh0_H x1 hx1_L, hne_HL h0 hh0_H x2 hx2_L, hne_HL h0 hh0_H y hy_L,
                  hne_HL h1 hh1_H x1 hx1_L, hne_HL h1 hh1_H x2 hx2_L, hne_HL h1 hh1_H y hy_L,
                  hne_HL h2 hh2_H x1 hx1_L, hne_HL h2 hh2_H x2 hx2_L, hne_HL h2 hh2_H y hy_L,
                  (hne_HL h0 hh0_H x1 hx1_L).symm, (hne_HL h0 hh0_H x2 hx2_L).symm, (hne_HL h0 hh0_H y hy_L).symm,
                  (hne_HL h1 hh1_H x1 hx1_L).symm, (hne_HL h1 hh1_H x2 hx2_L).symm, (hne_HL h1 hh1_H y hy_L).symm,
                  (hne_HL h2 hh2_H x1 hx1_L).symm, (hne_HL h2 hh2_H x2 hx2_L).symm, (hne_HL h2 hh2_H y hy_L).symm,
                  h01.symm, h02.symm, h12.symm, hx12.symm, hx1_ney.symm, hx2_ney.symm]
    · -- H ∉ S! Every v ∈ S has |v ∩ L| ≥ 1, and sum = 6, so all 6 sets have |v ∩ L| = 1, |v ∩ H| = 2 -> g63_orb6_S!
      have hge1 : ∀ v ∈ S, 1 ≤ (v.1 ∩ L).card := fun v hv => by
        have hne : v ≠ ⟨H, hH3⟩ := fun h => hH_in (h ▸ hv)
        have : (v.1 ∩ L).card ≠ 0 := fun h0 => hne ((hv_zero_iff v).mp h0)
        omega
      have hsum6 : ∑ j ∈ L, c1 j = 6 := by
        have hge6 : 6 ≤ ∑ v ∈ S, (v.1 ∩ L).card := by
          calc 6 = ∑ _v ∈ S, 1 := by simp [hS6]
            _ ≤ ∑ v ∈ S, (v.1 ∩ L).card := Finset.sum_le_sum hge1
        omega
      have hall1 : ∀ v ∈ S, (v.1 ∩ L).card = 1 ∧ (v.1 ∩ H).card = 2 := by
        intro v hv
        have h1 : (v.1 ∩ L).card = 1 := by
          by_contra hne1
          have htot := Finset.add_sum_erase S (fun u => (u.1 ∩ L).card) hv
          have hrest : 5 ≤ ∑ u ∈ S.erase v, (u.1 ∩ L).card := by
            calc 5 = (S.erase v).card := by rw [Finset.card_erase_of_mem hv, hS6]
              _ = ∑ _u ∈ S.erase v, 1 := by simp
              _ ≤ ∑ u ∈ S.erase v, (u.1 ∩ L).card := Finset.sum_le_sum fun u hu => hge1 u (Finset.mem_of_mem_erase hu)
          have := hge1 v hv; omega
        have h2 : (v.1 ∩ H).card = 2 := by
          have := hv_eq_diff v
          have hd : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
          have hu : (H \ v.1) ∪ (v.1 ∩ H) = H := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
          have := (Finset.card_union_of_disjoint hd).symm.trans (by rw [hu, hH3]); omega
        exact ⟨h1, h2⟩
      have hH_eq2 : ∀ i ∈ H, c0 i = 2 := fun i hi => by
        have hle := hH_c0_le2 i hi; by_contra hne
        have htot := Finset.add_sum_erase H c0 hi
        have hrest : ∑ x ∈ H.erase i, c0 x ≤ 4 := by
          calc ∑ x ∈ H.erase i, c0 x ≤ ∑ _x ∈ H.erase i, 2 := Finset.sum_le_sum fun x hx => hH_c0_le2 x (Finset.mem_of_mem_erase hx)
            _ = 4 := by simp [Finset.card_erase_of_mem hi, hH3]
        omega
      have hL_eq2 : ∀ j ∈ L, c1 j = 2 := fun j hj => by
        have hle := hL_c1_le2 j hj; by_contra hne
        have htot := Finset.add_sum_erase L c1 hj
        have hrest : ∑ x ∈ L.erase j, c1 x ≤ 4 := by
          calc ∑ x ∈ L.erase j, c1 x ≤ ∑ _x ∈ L.erase j, 2 := Finset.sum_le_sum fun x hx => hL_c1_le2 x (Finset.mem_of_mem_erase hx)
            _ = 4 := by simp [Finset.card_erase_of_mem hj, hL3]
        omega
      obtain ⟨h0, h1, h2, h01, h02, h12, hH012⟩ := Finset.card_eq_three.mp hH3
      have hh0_H : h0 ∈ H := by rw [hH012]; simp
      have hh1_H : h1 ∈ H := by rw [hH012]; simp
      have hh2_H : h2 ∈ H := by rw [hH012]; simp
      have hL_notH : ∀ x ∈ L, x ∉ H := fun x hx hxH => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxH).2
      have hne_HL : ∀ h ∈ H, ∀ l ∈ L, h ≠ l := fun h hh l hl heq => hL_notH l hl (heq ▸ hh)
      let P_miss : Fin 6 → Fin 6 → Finset (Fin 6) := fun u w => L.filter fun x => ∃ v ∈ S, v.1 = {u, w, x}
      have hP_card : ∀ (u w m : Fin 6), u ≠ w → u ≠ m → w ≠ m → H = {u, w, m} →
          (P_miss u w).card = 2 := by
        intro u w m huw hum hwm hHuw
        have hmH : m ∈ H := by rw [hHuw]; simp
        rw [← hH_eq2 m hmH]
        refine Finset.card_bij (fun x hx =>
          have hxu : u ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
          have hxw : w ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
          (⟨{u, w, x}, by rw [Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw]⟩ : JV 6 3))
          ?_ ?_ ?_
        · intro x hx
          obtain ⟨v, hvS, hveq⟩ := (Finset.mem_filter.mp hx).2
          have hxu : u ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
          have hxw : w ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
          have hxm : m ≠ x := fun h => hL_notH x (Finset.mem_filter.mp hx).1 (h ▸ by rw [hHuw]; simp)
          have hv_eq : (⟨{u, w, x}, by rw [Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw]⟩ : JV 6 3) = v :=
            Subtype.ext hveq.symm
          exact Finset.mem_filter.mpr ⟨hv_eq ▸ hvS, by simp [hum.symm, hwm.symm, hxm]⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : u ≠ x₁ := fun h => hL_notH x₁ (Finset.mem_filter.mp hx₁).1 (h ▸ by rw [hHuw]; simp)
          have h2 : w ≠ x₁ := fun h => hL_notH x₁ (Finset.mem_filter.mp hx₁).1 (h ▸ by rw [hHuw]; simp)
          have hs : ({u, w, x₁} : Finset (Fin 6)) = {u, w, x₂} := congrArg Subtype.val heq
          have hm : x₁ ∈ ({u, w, x₂} : Finset (Fin 6)) := hs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl; exact absurd rfl h1; exact absurd rfl h2; rfl
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvS, hm_not⟩
          rcases hall1 v hvS with ⟨hvL1, hvH2⟩
          have hvH_eq : v.1 ∩ H = {u, w} := by
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [hvH2, Finset.card_pair huw])
            intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzv, hzH⟩
            rw [hHuw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
            rcases hzH with rfl | rfl | rfl; simp; simp; exact absurd hzv hm_not
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hvL1
          have hx_mem : x ∈ v.1 ∩ L := by rw [hx_eq]; exact Finset.mem_singleton_self x
          have hxv : x ∈ v.1 := (Finset.mem_inter.mp hx_mem).1
          have hxL : x ∈ L := (Finset.mem_inter.mp hx_mem).2
          have hxu : u ≠ x := fun h => hL_notH x hxL (h ▸ by rw [hHuw]; simp)
          have hxw : w ≠ x := fun h => hL_notH x hxL (h ▸ by rw [hHuw]; simp)
          have hveq : v.1 = {u, w, x} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by
              rw [v.2, Finset.card_insert_of_notMem (by simp [huw, hxu]), Finset.card_pair hxw])).symm
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz | hz
            · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : u ∈ v.1 ∩ H)).1
            · rw [hz]; exact (Finset.mem_inter.mp (by rw [hvH_eq]; simp : w ∈ v.1 ∩ H)).1
            · rw [hz]; exact hxv
          exact ⟨x, Finset.mem_filter.mpr ⟨hxL, v, hvS, hveq⟩, Subtype.ext hveq.symm⟩
      have hP01 : (P_miss h0 h1).card = 2 := hP_card h0 h1 h2 h01 h02 h12 hH012
      have hP02 : (P_miss h0 h2).card = 2 := hP_card h0 h2 h1 h02 h01 h12.symm (by rw [hH012]; ext z; simp; tauto)
      have hP12 : (P_miss h1 h2).card = 2 := hP_card h1 h2 h0 h12 h01.symm h02.symm (by rw [hH012]; ext z; simp; tauto)
      have hmiss01 : (L \ P_miss h0 h1).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL3, hP01]
      have hmiss02 : (L \ P_miss h0 h2).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL3, hP02]
      have hmiss12 : (L \ P_miss h1 h2).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hL3, hP12]
      obtain ⟨l2, hl2_eq⟩ := Finset.card_eq_one.mp hmiss01
      obtain ⟨l1, hl1_eq⟩ := Finset.card_eq_one.mp hmiss02
      obtain ⟨l0, hl0_eq⟩ := Finset.card_eq_one.mp hmiss12
      have hl2_m : l2 ∈ L \ P_miss h0 h1 := by rw [hl2_eq]; exact Finset.mem_singleton_self l2
      have hl1_m : l1 ∈ L \ P_miss h0 h2 := by rw [hl1_eq]; exact Finset.mem_singleton_self l1
      have hl0_m : l0 ∈ L \ P_miss h1 h2 := by rw [hl0_eq]; exact Finset.mem_singleton_self l0
      have hl2_L : l2 ∈ L := (Finset.mem_sdiff.mp hl2_m).1
      have hl1_L : l1 ∈ L := (Finset.mem_sdiff.mp hl1_m).1
      have hl0_L : l0 ∈ L := (Finset.mem_sdiff.mp hl0_m).1
      have hc1_le_miss : ∀ x ∈ L, x ∉ P_miss h0 h1 → x ∉ P_miss h0 h2 → False := by
        intro x hxL hn1 hn2
        have hsub : (S.filter fun v => x ∈ v.1).card ≤ 1 := by
          have h1 : (S.filter fun v => x ∈ v.1) ⊆ {⟨{h1, h2, x}, by
              rw [Finset.card_insert_of_notMem (by simp [h12, hne_HL h1 hh1_H x hxL]), Finset.card_pair (hne_HL h2 hh2_H x hxL)]⟩} := by
            intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvS, hxv⟩
            rcases hall1 v hvS with ⟨hvL1, hvH2⟩
            have hdisj : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
            have hunion : (H \ v.1) ∪ (v.1 ∩ H) = H := by ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
            have hD1 : (H \ v.1).card = 1 := by have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, hH3]); omega
            obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hD1
            have hm_mem : m ∈ H \ v.1 := by rw [hm_eq]; exact Finset.mem_singleton_self m
            have hmH : m ∈ H := (Finset.mem_sdiff.mp hm_mem).1
            have hm_not : m ∉ v.1 := (Finset.mem_sdiff.mp hm_mem).2
            rw [hH012, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmH
            have hv_of : ∀ (u w : Fin 6), u ≠ w → u ∈ H → w ∈ H → u ∈ v.1 → w ∈ v.1 → v.1 = {u, w, x} := by
              intro u w huw huH hwH huv hwv
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [v.2, Finset.card_insert_of_notMem (by simp [huw, hne_HL u huH x hxL]), Finset.card_pair (hne_HL w hwH x hxL)])).symm
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact huv; exact hwv; exact hxv
            have hin : ∀ z ∈ H, z ≠ m → z ∈ v.1 := fun z hz hzm => by
              by_contra hnot; have : z ∈ H \ v.1 := Finset.mem_sdiff.mpr ⟨hz, hnot⟩
              rw [hm_eq, Finset.mem_singleton] at this; exact hzm this
            rcases hmH with rfl | rfl | rfl
            · rw [Finset.mem_singleton]; exact Subtype.ext (hv_of h1 h2 h12 hh1_H hh2_H (hin h1 hh1_H h01.symm) (hin h2 hh2_H h02.symm))
            · exfalso; exact hn2 (Finset.mem_filter.mpr ⟨hxL, v, hvS, hv_of h0 h2 h02 hh0_H hh2_H (hin h0 hh0_H h01) (hin h2 hh2_H h12.symm)⟩)
            · exfalso; exact hn1 (Finset.mem_filter.mpr ⟨hxL, v, hvS, hv_of h0 h1 h01 hh0_H hh1_H (hin h0 hh0_H h02) (hin h1 hh1_H h12)⟩)
          exact (Finset.card_le_card h1).trans (by simp)
        have := hL_eq2 x hxL; change (S.filter fun v => x ∈ v.1).card = 2 at this; omega
      have hc1_le_miss2 : ∀ x ∈ L, x ∉ P_miss h0 h1 → x ∉ P_miss h1 h2 → False := by
        intro x hxL hn1 hn3
        have hsub : (S.filter fun v => x ∈ v.1).card ≤ 1 := by
          have h1 : (S.filter fun v => x ∈ v.1) ⊆ {⟨{h0, h2, x}, by
              rw [Finset.card_insert_of_notMem (by simp [h02, hne_HL h0 hh0_H x hxL]), Finset.card_pair (hne_HL h2 hh2_H x hxL)]⟩} := by
            intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvS, hxv⟩
            rcases hall1 v hvS with ⟨hvL1, hvH2⟩
            have hdisj : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
            have hunion : (H \ v.1) ∪ (v.1 ∩ H) = H := by ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
            have hD1 : (H \ v.1).card = 1 := by have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, hH3]); omega
            obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hD1
            have hm_mem : m ∈ H \ v.1 := by rw [hm_eq]; exact Finset.mem_singleton_self m
            have hmH : m ∈ H := (Finset.mem_sdiff.mp hm_mem).1
            rw [hH012, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmH
            have hv_of : ∀ (u w : Fin 6), u ≠ w → u ∈ H → w ∈ H → u ∈ v.1 → w ∈ v.1 → v.1 = {u, w, x} := by
              intro u w huw huH hwH huv hwv
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [v.2, Finset.card_insert_of_notMem (by simp [huw, hne_HL u huH x hxL]), Finset.card_pair (hne_HL w hwH x hxL)])).symm
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact huv; exact hwv; exact hxv
            have hin : ∀ z ∈ H, z ≠ m → z ∈ v.1 := fun z hz hzm => by
              by_contra hnot; have : z ∈ H \ v.1 := Finset.mem_sdiff.mpr ⟨hz, hnot⟩
              rw [hm_eq, Finset.mem_singleton] at this; exact hzm this
            rcases hmH with rfl | rfl | rfl
            · exfalso; exact hn3 (Finset.mem_filter.mpr ⟨hxL, v, hvS, hv_of h1 h2 h12 hh1_H hh2_H (hin h1 hh1_H h01.symm) (hin h2 hh2_H h02.symm)⟩)
            · rw [Finset.mem_singleton]; exact Subtype.ext (hv_of h0 h2 h02 hh0_H hh2_H (hin h0 hh0_H h01) (hin h2 hh2_H h12.symm))
            · exfalso; exact hn1 (Finset.mem_filter.mpr ⟨hxL, v, hvS, hv_of h0 h1 h01 hh0_H hh1_H (hin h0 hh0_H h02) (hin h1 hh1_H h12)⟩)
          exact (Finset.card_le_card h1).trans (by simp)
        have := hL_eq2 x hxL; change (S.filter fun v => x ∈ v.1).card = 2 at this; omega
      have hc1_le_miss3 : ∀ x ∈ L, x ∉ P_miss h0 h2 → x ∉ P_miss h1 h2 → False := by
        intro x hxL hn2 hn3
        have hsub : (S.filter fun v => x ∈ v.1).card ≤ 1 := by
          have h1 : (S.filter fun v => x ∈ v.1) ⊆ {⟨{h0, h1, x}, by
              rw [Finset.card_insert_of_notMem (by simp [h01, hne_HL h0 hh0_H x hxL]), Finset.card_pair (hne_HL h1 hh1_H x hxL)]⟩} := by
            intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvS, hxv⟩
            rcases hall1 v hvS with ⟨hvL1, hvH2⟩
            have hdisj : Disjoint (H \ v.1) (v.1 ∩ H) := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
            have hunion : (H \ v.1) ∪ (v.1 ∩ H) = H := by ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
            have hD1 : (H \ v.1).card = 1 := by have := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, hH3]); omega
            obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hD1
            have hm_mem : m ∈ H \ v.1 := by rw [hm_eq]; exact Finset.mem_singleton_self m
            have hmH : m ∈ H := (Finset.mem_sdiff.mp hm_mem).1
            rw [hH012, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmH
            have hv_of : ∀ (u w : Fin 6), u ≠ w → u ∈ H → w ∈ H → u ∈ v.1 → w ∈ v.1 → v.1 = {u, w, x} := by
              intro u w huw huH hwH huv hwv
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [v.2, Finset.card_insert_of_notMem (by simp [huw, hne_HL u huH x hxL]), Finset.card_pair (hne_HL w hwH x hxL)])).symm
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact huv; exact hwv; exact hxv
            have hin : ∀ z ∈ H, z ≠ m → z ∈ v.1 := fun z hz hzm => by
              by_contra hnot; have : z ∈ H \ v.1 := Finset.mem_sdiff.mpr ⟨hz, hnot⟩
              rw [hm_eq, Finset.mem_singleton] at this; exact hzm this
            rcases hmH with rfl | rfl | rfl
            · exfalso; exact hn3 (Finset.mem_filter.mpr ⟨hxL, v, hvS, hv_of h1 h2 h12 hh1_H hh2_H (hin h1 hh1_H h01.symm) (hin h2 hh2_H h02.symm)⟩)
            · exfalso; exact hn2 (Finset.mem_filter.mpr ⟨hxL, v, hvS, hv_of h0 h2 h02 hh0_H hh2_H (hin h0 hh0_H h01) (hin h2 hh2_H h12.symm)⟩)
            · rw [Finset.mem_singleton]; exact Subtype.ext (hv_of h0 h1 h01 hh0_H hh1_H (hin h0 hh0_H h02) (hin h1 hh1_H h12))
          exact (Finset.card_le_card h1).trans (by simp)
        have := hL_eq2 x hxL; change (S.filter fun v => x ∈ v.1).card = 2 at this; omega
      have hl12 : l1 ≠ l2 := fun h => hc1_le_miss l1 hl1_L (h ▸ (Finset.mem_sdiff.mp hl2_m).2) (Finset.mem_sdiff.mp hl1_m).2
      have hl02 : l0 ≠ l2 := fun h => hc1_le_miss2 l0 hl0_L (h ▸ (Finset.mem_sdiff.mp hl2_m).2) (Finset.mem_sdiff.mp hl0_m).2
      have hl01 : l0 ≠ l1 := fun h => hc1_le_miss3 l0 hl0_L (h ▸ (Finset.mem_sdiff.mp hl1_m).2) (Finset.mem_sdiff.mp hl0_m).2
      have hl0_01 : l0 ∈ P_miss h0 h1 := by
        by_contra hn; have : l0 ∈ L \ P_miss h0 h1 := Finset.mem_sdiff.mpr ⟨hl0_L, hn⟩
        rw [hl2_eq, Finset.mem_singleton] at this; exact hl02 this
      have hl1_01 : l1 ∈ P_miss h0 h1 := by
        by_contra hn; have : l1 ∈ L \ P_miss h0 h1 := Finset.mem_sdiff.mpr ⟨hl1_L, hn⟩
        rw [hl2_eq, Finset.mem_singleton] at this; exact hl12 this
      have hl0_02 : l0 ∈ P_miss h0 h2 := by
        by_contra hn; have : l0 ∈ L \ P_miss h0 h2 := Finset.mem_sdiff.mpr ⟨hl0_L, hn⟩
        rw [hl1_eq, Finset.mem_singleton] at this; exact hl01 this
      have hl2_02 : l2 ∈ P_miss h0 h2 := by
        by_contra hn; have : l2 ∈ L \ P_miss h0 h2 := Finset.mem_sdiff.mpr ⟨hl2_L, hn⟩
        rw [hl1_eq, Finset.mem_singleton] at this; exact hl12 this.symm
      have hl1_12 : l1 ∈ P_miss h1 h2 := by
        by_contra hn; have : l1 ∈ L \ P_miss h1 h2 := Finset.mem_sdiff.mpr ⟨hl1_L, hn⟩
        rw [hl0_eq, Finset.mem_singleton] at this; exact hl01 this.symm
      have hl2_12 : l2 ∈ P_miss h1 h2 := by
        by_contra hn; have : l2 ∈ L \ P_miss h1 h2 := Finset.mem_sdiff.mpr ⟨hl2_L, hn⟩
        rw [hl0_eq, Finset.mem_singleton] at this; exact hl02 this.symm
      have hmem_of_ex : ∀ (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
          (∃ v ∈ S, v.1 = {a, b, c}) →
          (⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩ : JV 6 3) ∈ S := by
        rintro a b c hab hac hbc ⟨v, hvS, hv⟩
        exact (show (⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩ : JV 6 3) = v from Subtype.ext hv.symm) ▸ hvS
      obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ := exists_perm6 h0 l0 h1 h2 l1 l2
        (hne_HL h0 hh0_H l0 hl0_L) h01 h02 (hne_HL h0 hh0_H l1 hl1_L) (hne_HL h0 hh0_H l2 hl2_L)
        (hne_HL h1 hh1_H l0 hl0_L).symm (hne_HL h2 hh2_H l0 hl0_L).symm hl01 hl02
        h12 (hne_HL h1 hh1_H l1 hl1_L) (hne_HL h1 hh1_H l2 hl2_L)
        (hne_HL h2 hh2_H l1 hl1_L) (hne_HL h2 hh2_H l2 hl2_L) hl12
      apply hamiltonConnected_of_perm σ S
      have hEq : S.map (permJV σ).toEmbedding = g63_orb6_S := by
        refine map_permJV_eq_of_subset σ S g63_orb6_S (by rw [hS6, g63_orb6_S_card]) ?_
        intro z hz; simp only [g63_orb6_S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · -- 012 = {h0, l0, h1}
          obtain ⟨v, hvS, hv⟩ := (Finset.mem_filter.mp hl0_01).2
          exact mem_map_permJV_mkTriple σ S (by decide) (by decide) (hne_HL h0 hh0_H l0 hl0_L) h01 (hne_HL h1 hh1_H l0 hl0_L).symm
            (hmem_of_ex h0 l0 h1 (hne_HL h0 hh0_H l0 hl0_L) h01 (hne_HL h1 hh1_H l0 hl0_L).symm ⟨v, hvS, hv.trans (by ext a; simp; tauto)⟩) hσ0 hσ1 hσ2
        · -- 013 = {h0, l0, h2}
          obtain ⟨v, hvS, hv⟩ := (Finset.mem_filter.mp hl0_02).2
          exact mem_map_permJV_mkTriple σ S (by decide) (by decide) (hne_HL h0 hh0_H l0 hl0_L) h02 (hne_HL h2 hh2_H l0 hl0_L).symm
            (hmem_of_ex h0 l0 h2 (hne_HL h0 hh0_H l0 hl0_L) h02 (hne_HL h2 hh2_H l0 hl0_L).symm ⟨v, hvS, hv.trans (by ext a; simp; tauto)⟩) hσ0 hσ1 hσ3
        · -- 024 = {h0, h1, l1}
          exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h01 (hne_HL h0 hh0_H l1 hl1_L) (hne_HL h1 hh1_H l1 hl1_L)
            (hmem_of_ex h0 h1 l1 h01 (hne_HL h0 hh0_H l1 hl1_L) (hne_HL h1 hh1_H l1 hl1_L) (Finset.mem_filter.mp hl1_01).2) hσ0 hσ2 hσ4
        · -- 035 = {h0, h2, l2}
          exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h02 (hne_HL h0 hh0_H l2 hl2_L) (hne_HL h2 hh2_H l2 hl2_L)
            (hmem_of_ex h0 h2 l2 h02 (hne_HL h0 hh0_H l2 hl2_L) (hne_HL h2 hh2_H l2 hl2_L) (Finset.mem_filter.mp hl2_02).2) hσ0 hσ3 hσ5
        · -- 234 = {h1, h2, l1}
          exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h12 (hne_HL h1 hh1_H l1 hl1_L) (hne_HL h2 hh2_H l1 hl1_L)
            (hmem_of_ex h1 h2 l1 h12 (hne_HL h1 hh1_H l1 hl1_L) (hne_HL h2 hh2_H l1 hl1_L) (Finset.mem_filter.mp hl1_12).2) hσ2 hσ3 hσ4
        · -- 235 = {h1, h2, l2}
          exact mem_map_permJV_mkTriple σ S (by decide) (by decide) h12 (hne_HL h1 hh1_H l2 hl2_L) (hne_HL h2 hh2_H l2 hl2_L)
            (hmem_of_ex h1 h2 l2 h12 (hne_HL h1 hh1_H l2 hl2_L) (hne_HL h2 hh2_H l2 hl2_L) (Finset.mem_filter.mp hl2_12).2) hσ2 hσ3 hσ5
      rw [hEq]; exact g63_orb6_hc
  · -- |H| = 4!
    exact hamiltonConnected_63_a4 S hS6 H hH4 fun i hi => by
      have := (Finset.mem_filter.mp hi).2; have := hc01 i; change c0 i ≤ 2; omega

/-- Middle-rank induction step for `3 ≤ k ≤ l`. -/
lemma hamiltonConnected_mid (k l : ℕ) (hk : 3 ≤ k) (hkl : k ≤ l)
    (ih : ∀ m < k + l, ∀ k' : ℕ, ∀ S' : Finset (JV m k'),
      S'.card < k' * (m - k') - 2 → HamiltonConnected ((johnson m k').induce {v | v ∉ S'}))
    (S : Finset (JV (k + l) k)) (hS : S.card ≤ k * l - 3) :
    HamiltonConnected ((johnson (k + l) k).induce {v | v ∉ S}) := by
  classical
  rcases balanced_coord_or_exceptional hk hkl S hS with
      ⟨i, hc0, hc1⟩ | ⟨rfl, rfl, _⟩ | ⟨hSeq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, H, hH, hH_ub, hL_ub⟩
  · by_cases h33 : k = 3 ∧ l = 3
    · rcases h33 with ⟨rfl, rfl⟩
      exact hamiltonConnected_63 S (by omega)
    · -- Write l = l' + 1 so k + l = (k + l') + 1 definitionally!
      obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [Nat.succ_eq_add_one] at hl'
      subst hl'
      let σ : Equiv.Perm (Fin ((k + l') + 1)) := Equiv.swap i (Fin.last (k + l'))
      let S' : Finset (JV ((k + l') + 1) k) := S.map (permJV σ).toEmbedding
      apply hamiltonConnected_of_perm σ S
      have hS'card : S'.card = S.card := Finset.card_map _
      have hsum_sl := card_sliceS0_add_card_sliceS1 (by omega : 1 ≤ k) S'
      have hS0card : (sliceS0 S').card = (S.filter fun v => i ∉ v.1).card := card_sliceS0_swap S i
      have hS1card : (sliceS1 (by omega : 1 ≤ k) S').card = (S.filter fun v => i ∈ v.1).card := by
        have h2 := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => i ∈ v.1)
        omega
      have hl'sub : l' + 1 - 1 = l' := by omega
      rw [hl'sub] at hc0
      have h0_hc : HamiltonConnected ((johnson (k + l') k).induce {s | s ∉ sliceS0 S'}) := by
        refine ih (k + l') (by omega) k (sliceS0 S') ?_
        have hsub : k + l' - k = l' := by omega
        have hpos : 3 ≤ k * l' := by
          have hl'2 : 2 ≤ l' := by omega
          nlinarith only [hk, hl'2]
        rw [hsub]; omega
      have h1_hc : HamiltonConnected ((johnson (k + l') (k - 1)).induce {t | t ∉ sliceS1 (by omega : 1 ≤ k) S'}) := by
        refine ih (k + l') (by omega) (k - 1) (sliceS1 (by omega : 1 ≤ k) S') ?_
        have hsub : k + l' - (k - 1) = l' + 1 := by omega
        have hpos : 3 ≤ (k - 1) * (l' + 1) := by
          have hk1 : 2 ≤ k - 1 := by omega
          nlinarith only [hk, hk1, hkl]
        rw [hsub]; omega
      have hmargins : bad0 (by omega : 1 ≤ k) (sliceS0 S') (sliceS1 (by omega : 1 ≤ k) S') + (sliceS0 S').card + 1 < (k + l').choose k ∧
          bad1 (by omega : 1 ≤ k) (sliceS0 S') (sliceS1 (by omega : 1 ≤ k) S') + (sliceS1 (by omega : 1 ≤ k) S').card + 1 < (k + l').choose (k - 1) := by
        by_cases hk3 : k = 3
        · subst hk3
          have hl4 : 4 ≤ l' + 1 := by omega
          exact middle_rank_splice_margins_k3 (l := l' + 1) hl4 (sliceS0 S') (sliceS1 (by omega : 1 ≤ 3) S')
            (by omega) (by omega) (by omega)
        · exact middle_rank_splice_margins_ge4 (k := k) (l := l' + 1) (by omega) hkl (sliceS0 S')
            (sliceS1 (by omega : 1 ≤ k) S') (by omega)
      exact hamiltonConnected_of_last_split (by omega : 1 ≤ k) S' h0_hc h1_hc hmargins.1 hmargins.2
  · exact hamiltonConnected_63 S (by omega)
  · exact hamiltonConnected_73_unbal S hSeq (fun S' hS' => hamiltonConnected_63 S' hS') H hH hH_ub hL_ub
  · exact hamiltonConnected_84_unbal S hSeq
      (fun S' hS' => ih 7 (by omega) 4 S' (by omega))
      (fun S' hS' => hamiltonConnected_63 S' hS') H hH hH_ub hL_ub

/-- Main theorem: every Johnson graph `J(n, k)` with `< k * (n - k) - 2` vertex faults is
Hamilton-connected! -/
theorem hamiltonConnected_johnson :
    ∀ (n k : ℕ) (S : Finset (JV n k)), S.card < k * (n - k) - 2 →
      HamiltonConnected ((johnson n k).induce {v | v ∉ S}) := by
  intro n
  refine Nat.strong_induction_on n fun n ih => ?_
  have hle : ∀ (k : ℕ), k ≤ n - k → ∀ (S : Finset (JV n k)), S.card < k * (n - k) - 2 →
      HamiltonConnected ((johnson n k).induce {v | v ∉ S}) := by
    intro k hkl S hS
    have hprod : 3 ≤ k * (n - k) := by
      by_contra hlt; have : k * (n - k) - 2 = 0 := by omega
      omega
    have hk_pos : 1 ≤ k := by
      by_contra hk0; have : k = 0 := by omega
      rw [this] at hprod; omega
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · exact hamiltonConnected_k1 n S
    · have hn4 : 4 ≤ n := by omega
      exact hamiltonConnected_k2 n hn4 S hS
    · obtain ⟨l, hl⟩ : ∃ l, n = k + l := ⟨n - k, by omega⟩
      subst hl
      have hsub : k + l - k = l := by omega
      rw [hsub] at hS
      exact hamiltonConnected_mid k l hk3 (by omega) ih S (by omega)
  intro k S hS
  have hprod : 3 ≤ k * (n - k) := by
    by_contra hlt; have : k * (n - k) - 2 = 0 := by omega
    omega
  have hkn : k ≤ n := by
    by_contra hgt; have : n - k = 0 := by omega
    rw [this] at hprod; omega
  by_cases hkl : k ≤ n - k
  · exact hle k hkl S hS
  · apply hamiltonConnected_of_comp hkn S
    refine hle (n - k) (by omega) _ ?_
    rw [Finset.card_map]
    have hsub : n - (n - k) = k := by omega
    rw [hsub, mul_comm]
    exact hS

end J63AndMain

end JohnsonHC

theorem OMA.solution : type_of% @OMA.S_mo_158635.main := JohnsonHC.hamiltonConnected_johnson
