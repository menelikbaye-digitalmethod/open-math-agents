import OMAStatements.S_mo_194201
import Mathlib.Combinatorics.Hall.Finite

namespace OMA.S_mo_194201

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma path_length_eq_dist (hT : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist u v
  have heq := hT.isAcyclic.subsingleton_path u v |>.elim ⟨p, hp⟩ ⟨q, hq⟩
  exact (congrArg (fun t : G.Path u v => t.val.length) heq).trans hlen

private lemma append_path_of_meet_at_end {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append'.2 ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx hxt
  have hxq := List.mem_of_mem_tail hxt
  have hxv := h x hx hxq
  subst x
  have hn := hq.support_nodup
  rw [← q.cons_tail_support] at hn
  exact (List.nodup_cons.mp hn).1 hxt

private lemma dist_getVert_le {u v : V} (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  have hend : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [p.drop_getVert, Nat.add_sub_of_le hij]
  rw [← hend]
  exact (dist_le ((p.drop i).take (j - i))).trans (by simp [Walk.take_length])

/-- A midpoint of a longest tree path, with two endpoints when the length is odd. -/
private lemma tree_center [Finite V] (hT : G.IsTree) : CenterBound G G.diam := by
  classical
  have hnonempty := hT.connected.nonempty
  obtain ⟨u, w, huw⟩ := exists_dist_eq_diam (G := G)
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist u w
  have hdiam : p.length = G.diam := hplen.trans huw
  have htop := (connected_iff_ediam_ne_top (G := G)).mp hT.connected
  let m := p.length / 2
  let n := (p.length + 1) / 2
  have hm : m ≤ p.length := by dsimp [m]; omega
  have hn : n ≤ p.length := by dsimp [n]; omega
  have hmn : m = n ∨ n = m + 1 := by dsimp [m, n]; omega
  have hadj : p.getVert m = p.getVert n ∨ G.Adj (p.getVert m) (p.getVert n) := by
    rcases hmn with heq | hsucc
    · exact Or.inl (congrArg p.getVert heq)
    · exact Or.inr (hsucc.symm ▸ p.adj_getVert_succ (show m < p.length by omega))
  refine ⟨p.getVert m, p.getVert n, hadj, ?_⟩
  intro v
  obtain ⟨r, hr, _⟩ := hT.connected.exists_path_of_dist v u
  have hex : ∃ i, r.getVert i ∈ p.support := ⟨r.length, by simp⟩
  let i := Nat.find hex
  let q := r.take i
  have hq := hr.take i
  have hqend : r.getVert i ∈ p.support := Nat.find_spec hex
  obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hqend
  have hmeet : ∀ x ∈ q.support, x ∈ p.support → x = r.getVert i := by
    intro x hx hx'
    obtain ⟨t, ht, htle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    change (r.take i).getVert t = x at ht
    rw [r.take_getVert] at ht
    by_cases hit : i ≤ t
    · simpa [min_eq_left hit] using ht.symm
    · rw [min_eq_right (by omega : t ≤ i)] at ht
      exact (Nat.find_min hex (show t < i by omega) (ht.symm ▸ hx')).elim
  let q' := q.copy rfl hj.symm
  have hq' : q'.IsPath := by simpa [q'] using hq
  have hleft : (q'.append (p.take j).reverse).IsPath := by
    apply append_path_of_meet_at_end hq' (hp.take j).reverse
    intro x hx hx'
    apply Eq.trans _ hj.symm
    apply hmeet x (by simpa [q'] using hx)
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_take] at hx'
    exact List.mem_of_mem_take hx'
  have hright : (q'.append (p.drop j)).IsPath := by
    apply append_path_of_meet_at_end hq' (hp.drop j)
    intro x hx hx'
    apply Eq.trans _ hj.symm
    apply hmeet x (by simpa [q'] using hx)
    rw [Walk.drop_support_eq_support_drop_min] at hx'
    exact List.mem_of_mem_drop hx'
  have hdistleft : q'.length + j ≤ p.length := by
    have hd := path_length_eq_dist hT hleft
    rw [Walk.length_append, Walk.length_reverse, Walk.take_length, min_eq_left hjle] at hd
    exact hd.trans_le (hdiam.symm ▸ dist_le_diam htop)
  have hdistright : q'.length + (p.length - j) ≤ p.length := by
    have hd := path_length_eq_dist hT hright
    rw [Walk.length_append, Walk.drop_length] at hd
    exact hd.trans_le (hdiam.symm ▸ dist_le_diam htop)
  have hnear : min (G.dist v (p.getVert m)) (G.dist v (p.getVert n)) ≤ m := by
    have hqle := dist_le q'
    by_cases hjm : j ≤ m
    · have hseg := dist_getVert_le p hjm
      have htri := hT.connected.dist_triangle (u := v) (v := p.getVert j) (w := p.getVert m)
      exact (min_le_left ..).trans (show G.dist v (p.getVert m) ≤ m by omega)
    · have hnj : n ≤ j := by omega
      have hseg := dist_getVert_le p hnj
      have htri := hT.connected.dist_triangle (u := v) (v := p.getVert j) (w := p.getVert n)
      rw [dist_comm (G := G) (u := p.getVert j) (v := p.getVert n)] at htri
      have hmnl : m + n = p.length := by dsimp [m, n]; omega
      exact (min_le_right ..).trans (show G.dist v (p.getVert n) ≤ m by omega)
  rw [← hdiam]
  rcases hmn with heq | hsucc
  · have hcharge : centerCharge (p.getVert m) (p.getVert n) = 0 := by
      simp [heq, centerCharge]
    have hevenBound : 2 * m ≤ p.length := by dsimp [m]; omega
    omega
  · have hcharge : centerCharge (p.getVert m) (p.getVert n) ≤ 1 := by
      unfold centerCharge
      split <;> omega
    have hodd : 2 * m + 1 = p.length := by dsimp [m, n] at hsucc ⊢; omega
    omega

private lemma allowed_at_distance (hG : G.Connected) {a b v : V}
    (hab : a = b ∨ G.Adj a b) (hva : v ≠ a) :
    ∃ w, Allowed G a b (fun x => min (G.dist x a) (G.dist x b)) v w := by
  by_cases hvb : v = b
  · subst v
    have hba : G.Adj b a := (hab.resolve_left (Ne.symm hva)).symm
    exact ⟨a, hba, fun _ => rfl, fun hn => (hn rfl).elim⟩
  · have step (c : V) (hvc : v ≠ c) (hcenter : c = a ∨ c = b)
        (hc : G.dist v c = min (G.dist v a) (G.dist v b)) :
        ∃ w, Allowed G a b (fun x => min (G.dist x a) (G.dist x b)) v w := by
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v c
      cases p with
      | nil => exact (hvc rfl).elim
      | @cons _ y _ hxy p =>
        have hyc := dist_le p
        have hxy' := dist_eq_one_iff_adj.mpr hxy
        have ha := hG.dist_triangle (u := v) (v := y) (w := a)
        have hb := hG.dist_triangle (u := v) (v := y) (w := b)
        have hz : G.dist y c + 1 = G.dist v c := by
          have ht := hG.dist_triangle (u := v) (v := y) (w := c)
          simp only [Walk.length_cons] at hp
          omega
        have hzmin : min (G.dist y a) (G.dist y b) ≤ G.dist y c := by
          rcases hcenter with h | h
          · rw [h]; exact min_le_left ..
          · rw [h]; exact min_le_right ..
        refine ⟨y, hxy, fun h => (hvb h).elim, fun _ => ?_⟩
        dsimp
        omega
    by_cases h : G.dist v a ≤ G.dist v b
    · exact step a hva (Or.inl rfl) (min_eq_left h).symm
    · exact step b hvb (Or.inr rfl) (min_eq_right (le_of_not_ge h)).symm

private lemma fromParents [Finite V] {a b : V} {d : ℕ} {level : V → ℕ}
    (hl : CenterLevels a b d level) (parent : {v // v ≠ a} → V)
    (hp : ∀ v : {v // v ≠ a}, Allowed G a b level v.val (parent v)) :
    let E := Set.range (fun v : {v // v ≠ a} => s(v.val, parent v))
    let H := SimpleGraph.fromEdgeSet E
    H ≤ G ∧ H.IsTree ∧ H.diam ≤ d := by
  classical
  dsimp only
  let E := Set.range (fun v : {v // v ≠ a} => s(v.val, parent v))
  let H := SimpleGraph.fromEdgeSet E
  change H ≤ G ∧ H.IsTree ∧ H.diam ≤ d
  have hle : H ≤ G := by
    intro x y hxy
    obtain ⟨⟨v, hv⟩, he⟩ := ((fromEdgeSet_adj E).mp hxy).1
    change s(v, parent ⟨v, hv⟩) = s(x, y) at he
    rw [← mem_edgeSet, ← he]
    exact (hp ⟨v, hv⟩).1
  have hadj (v : {v // v ≠ a}) : H.Adj v.val (parent v) :=
    (fromEdgeSet_adj E).mpr ⟨⟨v, rfl⟩, (hp v).1.ne⟩
  have hcenter (hne : a ≠ b) : H.Adj a b := by
    have h := hadj ⟨b, hne.symm⟩
    rw [(hp ⟨b, hne.symm⟩).2.1 rfl] at h
    exact h.symm
  have walkToCenter : ∀ n v, level v = n →
      ∃ c, (c = a ∨ c = b) ∧ ∃ p : H.Walk v c, p.length ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hc : v = a ∨ v = b
      · exact ⟨v, hc, .nil, Nat.zero_le n⟩
      · have hva : v ≠ a := fun h => hc (Or.inl h)
        have hvb : v ≠ b := fun h => hc (Or.inr h)
        let x : {v // v ≠ a} := ⟨v, hva⟩
        have hstep := (hp x).2.2 hvb
        change level (parent x) + 1 = level v at hstep
        obtain ⟨c, hc', p, hp'⟩ := ih (level (parent x)) (by omega) (parent x) rfl
        exact ⟨c, hc', .cons (hadj x) p, by simp only [Walk.length_cons]; omega⟩
  have walkBetweenCenters (c e : V) (hc : c = a ∨ c = b) (he : e = a ∨ e = b) :
      ∃ p : H.Walk c e, p.length ≤ centerCharge a b := by
    by_cases h : a = b
    · simp only [← h, or_self] at hc he
      subst c e
      exact ⟨.nil, Nat.zero_le _⟩
    · rcases hc with rfl | rfl <;> rcases he with rfl | rfl
      · exact ⟨.nil, Nat.zero_le _⟩
      · exact ⟨(hcenter h).toWalk, by simp [centerCharge, h]⟩
      · exact ⟨(hcenter h).symm.toWalk, by simp [centerCharge, h]⟩
      · exact ⟨.nil, Nat.zero_le _⟩
  have allWalks (v w : V) : ∃ p : H.Walk v w, p.length ≤ d := by
    obtain ⟨c, hc, p, hp'⟩ := walkToCenter (level v) v rfl
    obtain ⟨e, he, q, hq⟩ := walkToCenter (level w) w rfl
    obtain ⟨r, hr⟩ := walkBetweenCenters c e hc he
    refine ⟨p.append (r.append q.reverse), ?_⟩
    simp only [Walk.length_append, Walk.length_reverse]
    have hv := hl.2 v
    have hw := hl.2 w
    omega
  have hnonempty : Nonempty V := ⟨a⟩
  have hconn : H.Connected :=
    (connected_iff_exists_forall_reachable H).mpr ⟨a, fun w => ⟨(allWalks a w).choose⟩⟩
  refine ⟨hle, (isTree_iff_connected_and_card (G := H)).mpr ⟨hconn, ?_⟩, ?_⟩
  · let vertexFintype := Fintype.ofFinite V
    let rangeFintype := Fintype.ofFinite E
    let edgeFintype := Fintype.ofFinite H.edgeSet
    have hsub : H.edgeSet ⊆ E := by
      change (fromEdgeSet E).edgeSet ⊆ E
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have h₁ : Fintype.card H.edgeSet ≤ Fintype.card E :=
      Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have h₂ : Fintype.card E ≤ Fintype.card {v // v ≠ a} := Fintype.card_range_le _
    let centerUnique : Unique {v // v = a} :=
      ⟨⟨⟨a, rfl⟩⟩, fun v => Subtype.ext v.property⟩
    have h₃ : Fintype.card {v // v ≠ a} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl (fun v : V => v = a),
        Fintype.card_unique (α := {v : V // v = a})]
    have h₄ := hconn.card_vert_le_card_edgeSet_add_one
    simp only [Nat.card_eq_fintype_card] at h₄ ⊢
    have hpos := Fintype.card_pos (α := V)
    omega
  · obtain ⟨x, y, hxy⟩ := exists_dist_eq_diam (G := H)
    obtain ⟨p, hp'⟩ := allWalks x y
    exact hxy ▸ (dist_le p).trans hp'

private lemma distance_levels {a b : V} {d : ℕ} (hG : G.Connected)
    (hbound : ∀ v, 2 * min (G.dist v a) (G.dist v b) + centerCharge a b ≤ d) :
    CenterLevels a b d (fun v => min (G.dist v a) (G.dist v b)) := by
  refine ⟨fun v => ?_, hbound⟩
  simp [hG.dist_eq_zero_iff]

private lemma centerBound_iff [Finite V] {d : ℕ} (hG : G.Connected) :
    CenterBound G d ↔ ∃ T ≤ G, T.IsTree ∧ T.diam ≤ d := by
  classical
  constructor
  · rintro ⟨a, b, hab, hb⟩
    let parent (v : {v // v ≠ a}) := (allowed_at_distance hG hab v.property).choose
    exact ⟨_, fromParents (distance_levels hG hb) parent
      (fun v => (allowed_at_distance hG hab v.property).choose_spec)⟩
  · rintro ⟨T, hle, hT, hd⟩
    obtain ⟨a, b, hab, hb⟩ := tree_center hT
    refine ⟨a, b, hab.imp_right (fun h => hle h), fun v => ?_⟩
    have ha := (hT.connected v a).dist_anti hle
    have hb' := (hT.connected v b).dist_anti hle
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (min_le_min ha hb')) _).trans
      ((hb v).trans hd)

private lemma same_start_of_edge_eq {a b v v' w w' : V} {level : V → ℕ}
    (hv : v ≠ a) (hv' : v' ≠ a)
    (hp : Allowed G a b level v w) (hq : Allowed G a b level v' w')
    (he : s(v, w) = s(v', w')) : v = v' := by
  rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, h'⟩
  · exact h
  · subst w' w
    have h₁ : v ≠ b := fun h => hv' (hp.2.1 h)
    have h₂ : v' ≠ b := fun h => hv (hq.2.1 h)
    have hl := hp.2.2 h₁
    have hl' := hq.2.2 h₂
    omega

private lemma mem_edgeChoices [Finite V] {k : ℕ} {a b : Fin k → V}
    {level : Fin k → V → ℕ} {p : Request a} {e : Sym2 V} :
    e ∈ edgeChoices G a b level p ↔
      ∃ w, e = s(p.val.2, w) ∧ Allowed G (a p.val.1) (b p.val.1) (level p.val.1) p.val.2 w := by
  classical
  simp [edgeChoices]

private instance requestFinite [Finite V] {k : ℕ} (a : Fin k → V) : Finite (Request a) := by
  unfold Request
  infer_instance

private lemma boundedPacking_iff [Finite V] {k d : ℕ} :
    (∃ T : Fin k → SimpleGraph V,
      (∀ i, T i ≤ G ∧ (T i).IsTree ∧ (T i).diam ≤ d) ∧
      Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet)) ↔ HallPacking G k d := by
  classical
  constructor
  · rintro ⟨T, hT, hdisj⟩
    have hC (i : Fin k) : CenterBound (T i) d := by
      obtain ⟨a, b, hab, hb⟩ := tree_center (hT i).2.1
      exact ⟨a, b, hab, fun v => (hb v).trans (hT i).2.2⟩
    choose a b hab hb using hC
    let level (i : Fin k) (v : V) := min ((T i).dist v (a i)) ((T i).dist v (b i))
    refine ⟨a, b, level, fun i => distance_levels (hT i).2.1.connected (hb i), ?_⟩
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mpr
    have hparent (p : Request a) :
        ∃ w, Allowed (T p.val.1) (a p.val.1) (b p.val.1) (level p.val.1) p.val.2 w :=
      allowed_at_distance (hT p.val.1).2.1.connected (hab p.val.1) p.property
    choose parent hp using hparent
    refine ⟨fun p => s(p.val.2, parent p), ?_, ?_⟩
    · intro p q he
      change s(p.val.2, parent p) = s(q.val.2, parent q) at he
      have hi : p.val.1 = q.val.1 := by
        by_contra hne
        have hpe : s(p.val.2, parent p) ∈ (T p.val.1).edgeSet := (hp p).1
        have hqe : s(q.val.2, parent q) ∈ (T q.val.1).edgeSet := (hp q).1
        exact (Set.disjoint_left.mp (hdisj hne)) hpe (he.symm ▸ hqe)
      apply Subtype.ext
      apply Prod.ext hi
      exact same_start_of_edge_eq p.property (by simpa [hi] using q.property) (hp p)
        (by simpa [hi] using hp q) he
    · intro p
      exact mem_edgeChoices.mpr ⟨parent p, rfl, (hT p.val.1).1 (hp p).1, (hp p).2⟩
  · rintro ⟨a, b, level, hl, hh⟩
    obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hh
    choose target ht using fun p => mem_edgeChoices.mp (hmem p)
    let req (i : Fin k) (v : {v // v ≠ a i}) : Request a := ⟨(i, v.val), v.property⟩
    let parent (i : Fin k) (v : {v // v ≠ a i}) := target (req i v)
    let E (i : Fin k) := Set.range (fun v : {v // v ≠ a i} => s(v.val, parent i v))
    let T (i : Fin k) := SimpleGraph.fromEdgeSet (E i)
    refine ⟨T, fun i => fromParents (hl i) (parent i) (fun v => (ht (req i v)).2), ?_⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e hei hej
    change e ∈ (fromEdgeSet (E i)).edgeSet at hei
    change e ∈ (fromEdgeSet (E j)).edgeSet at hej
    rw [edgeSet_fromEdgeSet] at hei hej
    obtain ⟨v, hv⟩ := hei.1
    obtain ⟨w, hw⟩ := hej.1
    have hfv : f (req i v) = e := (ht (req i v)).1.trans hv
    have hfw : f (req j w) = e := (ht (req j w)).1.trans hw
    exact hij (congrArg (fun p : Request a => p.val.1) (hf (hfv.trans hfw.symm)))

end OMA.S_mo_194201

open OMA.S_mo_194201 in
theorem OMA.solution : type_of% @OMA.S_mo_194201.main := by
  intro V _ G k
  classical
  by_cases hk : k = 0
  · subst k
    exact iff_of_true ⟨Fin.elim0, (fun i => i.elim0), by intro i; exact i.elim0⟩ (Or.inl rfl)
  have i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  constructor
  · rintro ⟨T, hT, hdisj⟩
    have hG := (hT i₀).2.1.connected.mono (hT i₀).1
    let d := (T i₀).diam
    have hmin : IsLeast {d | CenterBound G d} d := by
      refine ⟨(centerBound_iff hG).mpr ⟨T i₀, (hT i₀).1, (hT i₀).2.1, le_rfl⟩, ?_⟩
      intro e he
      obtain ⟨U, hUG, hU, hUd⟩ := (centerBound_iff hG).mp he
      exact ((hT i₀).2.2 _ hUG hU).trans hUd
    have hpack : HallPacking G k d := boundedPacking_iff.mp
      ⟨T, fun i => ⟨(hT i).1, (hT i).2.1, (hT i).2.2 _ (hT i₀).1 (hT i₀).2.1⟩, hdisj⟩
    exact Or.inr ⟨hG, d, hmin, hpack⟩
  · intro h
    obtain ⟨hG, d, hmin, hpack⟩ := h.resolve_left hk
    obtain ⟨T, hT, hdisj⟩ := boundedPacking_iff.mpr hpack
    refine ⟨T, fun i => ⟨(hT i).1, (hT i).2.1, ?_⟩, hdisj⟩
    intro U hUG hU
    exact (hT i).2.2.trans
      (hmin.2 ((centerBound_iff hG).mpr ⟨U, hUG, hU, le_rfl⟩))
