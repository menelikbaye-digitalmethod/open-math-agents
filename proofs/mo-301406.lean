import OMAStatements.S_mo_301406

open Finset OMA.S_mo_301406

private lemma pattern_iff {n k a : ℕ} (ha : 0 < a) (G : Graph n) :
    (∃ W ∈ patterns n k a, W ⊆ G) ↔ a ≤ coreSize G k := by
  classical
  rw [coreSize, Finset.le_sup_iff ha]
  constructor
  · rintro ⟨W, hW, hWG⟩
    obtain ⟨S, hS, hw⟩ := mem_biUnion.mp hW
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hw
    refine ⟨S, mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem_filter.mp hS).2⟩
    intro v hv
    have hvf := Fintype.mem_piFinset.mp hf v
    simp only [if_pos hv, mem_powersetCard] at hvf
    rw [← hvf.2]
    exact card_le_card (subset_inter (fun e he => hWG (mem_biUnion.mpr ⟨v,hv,he⟩)) hvf.1)
  · rintro ⟨S, hS, haS⟩
    have opts (v : Fin n) : ∃ R : Graph n,
        R ∈ (if v ∈ S then (star S v).powersetCard k else {∅}) ∧ R ⊆ G := by
      split_ifs with hv
      · obtain ⟨R,hR,hc⟩ := exists_subset_card_eq ((mem_filter.mp hS).2 v hv)
        exact ⟨R,mem_powersetCard.mpr ⟨hR.trans inter_subset_right,hc⟩,hR.trans inter_subset_left⟩
      · exact ⟨∅, by simp, empty_subset _⟩
    choose f hf hG using opts
    exact ⟨S.biUnion f, mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,haS⟩,
        mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr hf,rfl⟩⟩, biUnion_subset.mpr (fun v _ => hG v)⟩

private lemma moment {n : ℕ} (p : ℝ) (F : Graph n) :
    (∑ G : Graph n, if F ⊆ G then weight p G else 0) = p^F.card := by
  classical
  rw [← sum_filter]
  have hset : (univ.filter (fun G : Graph n => F ⊆ G)) = Icc F univ := by ext; simp
  rw [hset, Icc_eq_image_powerset (subset_univ F)]
  let U : Graph n := univ \ F
  have hd (T : Graph n) (h : T ∈ U.powerset) : Disjoint F T :=
    (show Disjoint F (univ \ F) by exact disjoint_sdiff_self_right).mono_right (mem_powerset.mp h)
  rw [sum_image (by
    intro T hT R hR he
    ext e
    have heq := Finset.ext_iff.mp he e
    simp only [mem_union] at heq
    by_cases hf : e ∈ F
    · simp [disjoint_left.mp (hd T hT) hf, disjoint_left.mp (hd R hR) hf]
    · simpa [hf] using heq)]
  calc
    _ = ∑ T ∈ U.powerset, p^F.card * (p^T.card * (1-p)^(U.card-T.card)) := by
      apply sum_congr rfl
      intro T hT
      have hu : U.card = Fintype.card (Edge n) - F.card := by simp [U, card_sdiff_of_subset]
      rw [weight, card_union_of_disjoint (hd T hT), pow_add, hu, Nat.sub_sub]
      ring
    _ = _ := by rw [← mul_sum, sum_pow_mul_eq_add_pow]; simp

open Classical in
private def skips {n : ℕ} (G : Graph n) (ws : List (Graph n)) : Prop := ∀ W ∈ ws, ¬ W ⊆ G

open Classical in
private lemma avoidance {n : ℕ} (p : ℝ) (ws : List (Graph n)) (F : Graph n) :
    avoid p F ws = ∑ G : Graph n, if F ⊆ G ∧ skips G ws then weight p G else 0 := by
  classical
  induction ws generalizing F with
  | nil => simpa [avoid, skips] using (moment p F).symm
  | cons W ws ih =>
    rw [avoid, ih, ih, ← sum_sub_distrib]
    apply sum_congr rfl
    intro G _
    have hcons : skips G (W :: ws) ↔ ¬ W ⊆ G ∧ skips G ws := by simp [skips]
    by_cases hF : F ⊆ G <;> by_cases hW : W ⊆ G <;> by_cases hs : skips G ws <;>
      simp [hF, hW, hs, hcons, union_subset_iff]

private lemma misses {n k a : ℕ} (ha : 0 < a) (G : Graph n) :
    skips G (patterns n k a).toList ↔ coreSize G k < a := by
  classical
  simpa [skips, not_exists, not_and, not_le] using not_congr (pattern_iff (k := k) ha G)

private lemma level {n k m : ℕ} (hm : 0 < m) (p : ℝ) :
    levelMass n p k m = ∑ G : Graph n,
      if coreSize G k = m ∧ coreSize G (k+1) = 0 then weight p G else 0 := by
  classical
  rw [levelMass, avoidance, avoidance, ← sum_sub_distrib]
  apply sum_congr rfl
  intro G _
  have hunion {s t : Finset (Graph n)} :
      skips G (s ∪ t).toList ↔ skips G s.toList ∧ skips G t.toList := by
    simp [skips, or_imp, forall_and]
  have happ {s t : List (Graph n)} :
      skips G (s ++ t) ↔ skips G s ∧ skips G t := by simp [skips, or_imp, forall_and]
  simp only [empty_subset, true_and, happ, hunion, misses (Nat.zero_lt_succ m),
    misses (by decide : 0 < 1), misses hm]
  by_cases z : coreSize G (k+1) = 0
  · have hz : coreSize G (k+1) < 1 := by omega
    simp only [hz, z, and_true]
    rcases lt_trichotomy (coreSize G k) m with lt | eq | gt
    · simp [lt,lt.trans (Nat.lt_succ_self m),lt.ne]
    · simp [eq]
    · simp [not_lt.mpr (show m+1 ≤ coreSize G k by omega),gt.ne',not_lt.mpr gt.le]
  · have hz : ¬ coreSize G (k+1) < 1 := by omega
    simp [z,hz]

private lemma monoSize {n : ℕ} (G : Graph n) {j k : ℕ} (hj : j ≤ k) :
    coreSize G k ≤ coreSize G j := by
  apply Finset.sup_le
  intro S hS
  apply Finset.le_sup (f := card)
  exact mem_filter.mpr ⟨mem_univ _,fun v hv => hj.trans ((mem_filter.mp hS).2 v hv)⟩

private lemma within {n k : ℕ} (G : Graph n) (h : 0 < coreSize G k) :
    k ≤ Fintype.card (Edge n) := by
  obtain ⟨S,hS,hp⟩ := (Finset.lt_sup_iff.mp h)
  obtain ⟨v,hv⟩ := card_pos.mp hp
  exact ((mem_filter.mp hS).2 v hv).trans (card_le_univ _)

private lemma order_iff {n k : ℕ} (G : Graph n) (hk : 0 < coreSize G k) :
    lastOrder G = k ↔ coreSize G (k+1) = 0 := by
  constructor
  · intro he
    by_contra hn
    have hp : 0 < coreSize G (k+1) := Nat.pos_of_ne_zero hn
    have hm : k+1 ∈ (range (Fintype.card (Edge n)+1)).filter (fun j => 0 < coreSize G j) :=
      mem_filter.mpr ⟨mem_range.mpr (by have := within G hp; omega),hp⟩
    have hl : k+1 ≤ lastOrder G := Finset.le_sup (f := id) hm
    omega
  · intro he
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      have hp := (mem_filter.mp hj).2
      by_contra! hj'
      have hc := monoSize G (show k+1 ≤ j by simpa using hj')
      omega
    · apply Finset.le_sup (f := id)
      exact mem_filter.mpr ⟨mem_range.mpr (by have := within G hk; omega),hk⟩

theorem OMA.solution : type_of% @OMA.S_mo_301406.main := by
  intro n p _ _ m hm
  classical
  simp_rw [level hm p]
  rw [sum_comm]
  apply sum_congr rfl
  intro G _
  have hmem : lastOrder G ∈ range (Fintype.card (Edge n)+1) := by
    apply mem_range.mpr
    suffices lastOrder G ≤ Fintype.card (Edge n) by omega
    exact Finset.sup_le (fun j hj => within G ((mem_filter.mp hj).2))
  rw [sum_eq_single_of_mem (lastOrder G) hmem (by
    intro j _ hn
    apply if_neg
    rintro ⟨he,hz⟩
    exact hn ((order_iff G (he.symm ▸ hm)).mpr hz).symm)]
  by_cases he : coreSize G (lastOrder G) = m
  · have hz := (order_iff G (he.symm ▸ hm)).mp rfl
    simp [he,hz]
  · simp [he]
