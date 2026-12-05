import OMAStatements.S_mo_226341

open scoped BigOperators

namespace WeightedTreeSeparator

open SimpleGraph

private noncomputable def treePath {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (a b : ι) : T.Walk a b :=
  (hT.existsUnique_path a b).exists.choose

private theorem treePath_isPath {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (a b : ι) : (treePath hT a b).IsPath :=
  (hT.existsUnique_path a b).exists.choose_spec

private theorem eq_treePath {ι : Type} {T : SimpleGraph ι} (hT : T.IsTree)
    {a b : ι} {w : T.Walk a b} (hw : w.IsPath) : w = treePath hT a b :=
  (hT.existsUnique_path a b).unique hw (treePath_isPath hT a b)

private noncomputable def depth {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root a : ι) : ℕ :=
  (treePath hT a root).length

private theorem depth_lt_of_mem {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a b : ι} (h : a ∈ (treePath hT b root).support)
    (hab : a ≠ b) : depth hT root a < depth hT root b := by
  classical
  have he := eq_treePath hT ((treePath_isPath hT b root).dropUntil h)
  unfold depth
  rw [← he]
  exact Walk.length_dropUntil_lt_length h hab

/-- A deeper endpoint's path to the root starts with the edge to its shallower neighbor. -/
private theorem path_cons_of_le {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a b : ι} (hab : T.Adj a b)
    (hle : depth hT root a ≤ depth hT root b) :
    treePath hT b root = (treePath hT a root).cons hab.symm := by
  symm
  apply eq_treePath hT
  refine (Walk.cons_isPath_iff _ _).2 ⟨treePath_isPath hT a root, ?_⟩
  intro hb
  exact (not_lt_of_ge hle) (depth_lt_of_mem hT hb hab.ne.symm)

private theorem ancestor_step {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a x y : ι} (hxy : T.Adj x y)
    (hay : depth hT root a ≤ depth hT root y)
    (hax : a ∈ (treePath hT x root).support) :
    a ∈ (treePath hT y root).support := by
  by_cases h : depth hT root x ≤ depth hT root y
  · rw [path_cons_of_le hT hxy h, Walk.support_cons]
    exact List.mem_cons_of_mem _ hax
  · rw [path_cons_of_le hT hxy.symm (le_of_not_ge h), Walk.support_cons] at hax
    rcases List.mem_cons.mp hax with rfl | hax
    · exact (h hay).elim
    · exact hax

private theorem ancestor_walk {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a x y : ι} (w : T.Walk x y) :
    (∀ u ∈ w.support, depth hT root a ≤ depth hT root u) →
    a ∈ (treePath hT x root).support → a ∈ (treePath hT y root).support := by
  induction w with
  | nil => exact fun _ ha => ha
  | @cons x y z h w ih =>
    intro hdepth ha
    apply ih
    · exact fun u hu => hdepth u (List.mem_cons_of_mem _ hu)
    · exact ancestor_step hT h (hdepth y (List.mem_cons_of_mem _ w.start_mem_support)) ha

private def TreeConvex {ι : Type} (T : SimpleGraph ι) (S : Set ι) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ w : T.Walk s t, w.IsPath → ∀ x ∈ w.support, x ∈ S

/-- The shallowest vertex of a nonempty path-convex set is an ancestor of the whole set. -/
private theorem exists_apex {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root : ι) {S : Set ι} (hne : S.Nonempty)
    (hc : TreeConvex T S) :
    ∃ a ∈ S, ∀ t ∈ S, a ∈ (treePath hT t root).support := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ S, depth hT root a = n := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨depth hT root a, a, ha, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec hex
  refine ⟨a, ha, ?_⟩
  intro t ht
  apply ancestor_walk hT (treePath hT a t) _ (Walk.start_mem_support _)
  intro x hx
  rw [he]
  exact Nat.find_min' hex ⟨x, hc a ha t ht _ (treePath_isPath hT a t) x hx, rfl⟩

/-- Two ancestors of t occur in depth order on the path from t to the root. -/
private theorem ancestor_between {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root t a b : ι}
    (ha : a ∈ (treePath hT t root).support)
    (hb : b ∈ (treePath hT t root).support)
    (hab : depth hT root a ≤ depth hT root b) :
    b ∈ (treePath hT t a).support := by
  classical
  by_cases he : b = a
  · subst b
    exact Walk.end_mem_support _
  let w := treePath hT t root
  change a ∈ w.support at ha
  change b ∈ w.support at hb
  have hp : w.takeUntil a ha = treePath hT t a :=
    eq_treePath hT ((treePath_isPath hT t root).takeUntil ha)
  have hs := eq_treePath hT ((treePath_isPath hT t root).dropUntil ha)
  rw [← w.take_spec ha, Walk.support_append] at hb
  rcases List.mem_append.mp hb with hb | hb
  · rw [← hp]
    exact hb
  · have hb' : b ∈ (treePath hT a root).support :=
      hs ▸ List.mem_of_mem_tail hb
    exact ((not_lt_of_ge hab) (depth_lt_of_mem hT hb' he)).elim

private def bagUnion {ι V : Type} (B : ι → Set V) (C : Finset V) : Set ι :=
  {t | ∃ v ∈ C, v ∈ B t}

/-- A deepest apex meets every convex bag union intersecting its own union. -/
private theorem pack_and_hit {ι V : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root : ι) (B : ι → Set V)
    (hcover : ∀ v, ∃ t, v ∈ B t) (F : Finset (Finset V)) :
    (∀ C ∈ F, C.Nonempty ∧ TreeConvex T (bagUnion B C)) →
    ∃ S : Finset ι, ∃ P : Finset (Finset V),
      S.card ≤ P.card ∧ P ⊆ F ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ C ∈ F, ∃ s ∈ S, s ∈ bagUnion B C := by
  classical
  refine F.strongInductionOn ?_
  intro F ih hF
  by_cases hne : F.Nonempty
  · have hapex : ∀ C : F, ∃ a ∈ bagUnion B C.val,
        ∀ t ∈ bagUnion B C.val, a ∈ (treePath hT t root).support := by
      intro C
      obtain ⟨v, hv⟩ := (hF C C.property).1
      obtain ⟨t, ht⟩ := hcover v
      exact exists_apex hT root ⟨t, v, hv, ht⟩ (hF C C.property).2
    choose apex hm ha using hapex
    let score (C : Finset V) := if h : C ∈ F then depth hT root (apex ⟨C, h⟩) else 0
    obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image F score hne
    let s := apex ⟨C, hC⟩
    have hs : s ∈ bagUnion B C := hm ⟨C, hC⟩
    let F' := F.filter fun D => s ∉ bagUnion B D
    have hsub : F' ⊆ F := Finset.filter_subset _ _
    have hnot : C ∉ F' := fun h => (Finset.mem_filter.mp h).2 hs
    have hsmall : F' ⊂ F := by
      apply lt_of_le_of_ne hsub
      intro he
      exact hnot (he.symm ▸ hC)
    obtain ⟨S, P, hcard, hP, hpairs, hhit⟩ :=
      ih F' hsmall (fun D hD => hF D (hsub hD))
    have hdis (D : Finset V) (hD : D ∈ P) : Disjoint C D := by
      apply Finset.disjoint_left.mpr
      intro v hvC hvD
      obtain ⟨t, ht⟩ := hcover v
      have hD' := hP hD
      have hDF := hsub hD'
      let d := apex ⟨D, hDF⟩
      have htC : t ∈ bagUnion B C := ⟨v, hvC, ht⟩
      have htD : t ∈ bagUnion B D := ⟨v, hvD, ht⟩
      have hle : depth hT root d ≤ depth hT root s := by
        simpa only [score, dif_pos hC, dif_pos hDF, s, d] using hmax D hDF
      apply (Finset.mem_filter.mp hD').2
      exact (hF D hDF).2 t htD d (hm ⟨D, hDF⟩) _ (treePath_isPath hT t d) s
        (ancestor_between hT (ha ⟨D, hDF⟩ t htD) (ha ⟨C, hC⟩ t htC) hle)
    refine ⟨insert s S, insert C P, ?_, ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by
        rw [Finset.card_insert_of_notMem (fun h => hnot (hP h))]
        omega)
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hC
      · exact hsub (hP hD)
    · rw [Finset.coe_insert]
      exact hpairs.insert fun D hD _ => hdis D hD
    · intro D hD
      by_cases hsD : s ∈ bagUnion B D
      · exact ⟨s, Finset.mem_insert_self _ _, hsD⟩
      · obtain ⟨t, ht, htD⟩ := hhit D (Finset.mem_filter.mpr ⟨hD, hsD⟩)
        exact ⟨t, Finset.mem_insert_of_mem ht, htD⟩
  · have hE : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩

private theorem bag_walk {ι V W : Type} {T : SimpleGraph ι} {G : SimpleGraph V}
    (hT : T.IsTree) (B : ι → Set V)
    (hEdge : ∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t)
    (hConv : ∀ v, TreeConvex T {t | v ∈ B t})
    {H : SimpleGraph W} (f : W → V) (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (C : Finset V) {u v : W} (w : H.Walk u v) :
    (∀ z ∈ w.support, f z ∈ C) →
    ∀ s, f u ∈ B s → ∀ t, f v ∈ B t →
    ∃ q : T.Walk s t, ∀ x ∈ q.support, x ∈ bagUnion B C := by
  induction w with
  | @nil u =>
    intro hw s hs t ht
    refine ⟨treePath hT s t, fun x hx => ⟨f u, ?_, ?_⟩⟩
    · exact hw u (Walk.start_mem_support (Walk.nil : H.Walk u u))
    · exact hConv (f u) s hs t ht _ (treePath_isPath hT s t) x hx
  | @cons u v z e rest ih =>
    intro hw s hs t ht
    obtain ⟨b, hub, hvb⟩ := hEdge (f u) (f v) (hf u v e)
    obtain ⟨q, hq⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) b hvb t ht
    refine ⟨(treePath hT s b).append q, ?_⟩
    intro x hx
    rw [Walk.support_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨f u, hw u (Walk.start_mem_support (rest.cons e)),
        hConv (f u) s hs b hub _ (treePath_isPath hT s b) x hx⟩
    · exact hq x (List.mem_of_mem_tail hx)

private theorem treePath_support_subset {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {a b : ι} (w p : T.Walk a b) (hp : p.IsPath) :
    p.support ⊆ w.support := by
  classical
  have he : p = (w.toPath : T.Walk a b) :=
    (hT.existsUnique_path a b).unique hp w.toPath.isPath
  exact he ▸ w.support_toPath_subset_support

theorem separator {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hG : OMA.S_mo_226341.HasTreeWidthLE G k)
    (r m : ℕ) (hm : 1 ≤ m) (p : V → ℕ) (hTotal : (∑ v, p v) ≤ r * m) :
    ∃ X : Finset V, X.card ≤ (k + 1) * (m - 1) ∧
      ∀ (v : V) (hv : v ∉ X),
        (∑ᶠ w ∈ {w : {w : V // w ∉ X} |
            (G.induce {x : V | x ∉ X}).Reachable ⟨v, hv⟩ ⟨w.1, w.2⟩}, p w.1) ≤ r := by
  classical
  obtain ⟨ι, T, B, hT, hcover, hEdge, hConv, hSize⟩ := hG
  let root : ι := hT.connected.nonempty.some
  let F := (Finset.univ : Finset (Finset V)).filter fun C =>
    r < (∑ v ∈ C, p v) ∧ TreeConvex T (bagUnion B C)
  have hF : ∀ C ∈ F, C.Nonempty ∧ TreeConvex T (bagUnion B C) := by
    intro C hC
    have hc := (Finset.mem_filter.mp hC).2
    refine ⟨?_, hc.2⟩
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [he] using hc.1
  obtain ⟨S, P, hSP, hPF, hDisjoint, hHit⟩ := pack_and_hit hT root B hcover F hF
  have hSum : (∑ C ∈ P, ∑ w ∈ C, p w) ≤ r * m := by
    calc
      (∑ C ∈ P, ∑ w ∈ C, p w) = ∑ w ∈ P.biUnion id, p w :=
        (Finset.sum_biUnion (f := p) hDisjoint).symm
      _ ≤ ∑ v, p v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ r * m := hTotal
  have hLower : P.card * (r + 1) ≤ ∑ C ∈ P, ∑ w ∈ C, p w := by
    calc
      P.card * (r + 1) = ∑ _C ∈ P, (r + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun C hC =>
        Nat.succ_le_of_lt (Finset.mem_filter.mp (hPF hC)).2.1
  have hCount : S.card ≤ m - 1 := by
    apply hSP.trans
    by_contra h
    have hl : m ≤ P.card := by omega
    have hu := (Nat.mul_le_mul_right (r + 1) hl).trans (hLower.trans hSum)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m r] at hu
    omega
  let bagFin (s : ι) := (Set.toFinite (B s)).toFinset
  let X := S.biUnion bagFin
  refine ⟨X, ?_, ?_⟩
  · calc
      X.card ≤ S.card * (k + 1) := Finset.card_biUnion_le_card_mul S bagFin _ (by
        intro s _
        simpa only [bagFin, ← Set.ncard_eq_toFinset_card] using hSize s)
      _ ≤ (k + 1) * (m - 1) := by
        rw [Nat.mul_comm S.card]
        exact Nat.mul_le_mul_left _ hCount
  · intro v hv
    let R := {w : V // w ∉ X}
    let H := G.induce {w : V | w ∉ X}
    let V₀ : R := ⟨v, hv⟩
    let K : Set R := {w | H.Reachable V₀ w}
    let Kf := (Set.toFinite K).toFinset
    let emb : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let C := Kf.map emb
    change (∑ᶠ w ∈ K, p w.val) ≤ r
    rw [finsum_mem_eq_finite_toFinset_sum (fun w : R => p w.val) (Set.toFinite K)]
    have hsumC : (∑ x ∈ C, p x) = ∑ w ∈ Kf, p w.val := Finset.sum_map _ _ _
    by_contra h
    have hOver : r < ∑ u ∈ C, p u := hsumC.symm ▸ lt_of_not_ge h
    have hMem (u : R) (hu : H.Reachable V₀ u) : u.val ∈ C :=
      Finset.mem_map.mpr ⟨u, (Set.toFinite K).mem_toFinset.mpr hu, rfl⟩
    have hC : TreeConvex T (bagUnion B C) := by
      intro s hs t ht z hz x hx
      obtain ⟨u, hu, hus⟩ := hs
      obtain ⟨w, hw, hwt⟩ := ht
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
      have huR : H.Reachable V₀ u' := (Set.toFinite K).mem_toFinset.mp hu'
      have hwR : H.Reachable V₀ w' := (Set.toFinite K).mem_toFinset.mp hw'
      obtain ⟨q⟩ := huR.symm.trans hwR
      have hq : ∀ y ∈ q.support, (y : R).val ∈ C := by
        intro y hy
        exact hMem y (huR.trans ((q.takeUntil y hy).reachable))
      obtain ⟨path, hp⟩ := bag_walk hT B hEdge (fun v s hs t ht => hConv v s t hs ht) Subtype.val
        (fun _ _ he => he) C q hq s hus t hwt
      exact hp x (treePath_support_subset hT path z hz hx)
    have hCF : C ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOver, hC⟩
    obtain ⟨s, hs, u, hu, hub⟩ := hHit C hCF
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hu
    exact w.property (Finset.mem_biUnion.mpr ⟨s, hs, (Set.toFinite (B s)).mem_toFinset.mpr hub⟩)

end WeightedTreeSeparator

theorem OMA.solution : type_of% @OMA.S_mo_226341.main :=
  @WeightedTreeSeparator.separator
