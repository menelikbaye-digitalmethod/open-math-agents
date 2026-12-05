import OMAReductions.R_Erdos1178_erdos_1178_R1

/-!
Project each edge to a triple, extending the argument for three edges in
GWDx’s PR #49609 to arbitrary e. Any e projected edges supported on e+3
vertices lift to edges supported on at most (r-2)e+3 vertices.
The remaining density conjecture is restricted to linear triple systems.
-/
namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R1

open Asymptotics Filter Finset

def H1 : Prop :=
  (fun n => (Hypergraph.extremalNumber n 3
    (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph 7 4) : ℝ))
    =o[atTop] (fun n => (n : ℝ)^2)

/-- The larger configurations need only be forced in systems partitioned into
four-edge blocks on seven vertices. The blocks may share vertices. -/
def H2 : Prop :=
  ∀ e : ℕ, 5 ≤ e → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin n)), G.IsUniform 3 → G.IsLinearHypergraph →
    ¬ G.ContainsSubgraph (e+3) e →
    (∃ B : Finset (Finset (Finset (Fin n))), B.biUnion id = G ∧
      (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint ∧ ∀ t ∈ B, t.card = 4 ∧ t.ContainsSubgraph 7 4) →
    (G.card : ℝ) ≤ ε*(n : ℝ)^2

/-- If any e members of A would have a small common cover, then A has fewer than e members. -/
lemma few {n v e k : ℕ} {H A : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (hn : v ≤ n) (hf : ¬ H.ContainsSubgraph v e) (ha : A ⊆ H)
    (hsize : S.card + e*k ≤ v) (hrest : ∀ a ∈ A, (a \ S).card ≤ k) : A.card < e := by
  classical
  by_contra! hm
  obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq hm
  let U := S ∪ T.biUnion (fun a => a \ S)
  have hU : U.card ≤ v := by
    refine (card_union_le _ _).trans (le_trans (Nat.add_le_add_left ?_ S.card) hsize)
    simpa only [← hT] using card_biUnion_le_card_mul T (fun a => a \ S) k
      (fun a h => hrest a (hTA h))
  obtain ⟨V, hUV, hV⟩ := exists_superset_card_eq hU (by simpa using hn)
  have hTV : T ⊆ H.filter (fun a => a ⊆ V) := by
    intro a hat
    refine mem_filter.mpr ⟨ha (hTA hat), fun x hx => hUV ?_⟩
    by_cases hs : x ∈ S
    · exact mem_union_left _ hs
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, hat, mem_sdiff.mpr ⟨hx,hs⟩⟩)
  exact hf ⟨V, hV, by simpa only [← hT] using card_le_card hTV⟩

lemma project_triples {n r e : ℕ} (hr : 3 ≤ r) (he : 1 ≤ e)
    (hn : (r-2)*e+3 ≤ n) :
    Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e ≤
      (e-1) * Hypergraph.configurationExtremalNumber n 3 (e+3) e := by
  classical
  have hsizes : (e+3) + e*(r-3) = (r-2)*e+3 := by
    have h : r-2 = (r-3)+1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_comm (r-3) e]
    omega
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter] at hH
  obtain ⟨hadm, hfree⟩ := hH
  have hU : H.IsUniform r := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  have hex (a : Finset (Fin n)) (ha : a ∈ H) : ∃ t ⊆ a, t.card = 3 :=
    exists_subset_card_eq (by rw [hU a ha]; exact hr)
  let pick (a : Finset (Fin n)) := if ha : a ∈ H then (hex a ha).choose else ∅
  have hp {a} (ha : a ∈ H) : pick a ⊆ a ∧ (pick a).card = 3 := by
    simpa only [pick, dif_pos ha] using (hex a ha).choose_spec
  have hsmall (S : Finset (Fin n)) (hS : S.card ≤ e+3) :
      (H.filter fun a => pick a ⊆ S).card < e := by
    apply few (k := r-3) hn hfree (filter_subset _ _)
    · exact hsizes ▸ Nat.add_le_add_right hS (e*(r-3))
    · intro a ha
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      apply (card_le_card (sdiff_subset_sdiff_right a hs)).trans
      rw [card_sdiff_of_subset (hp ha).1, hU a ha, (hp ha).2]
  have hcount : H.card ≤ (e-1) * (H.image pick).card := by
    apply card_le_mul_card_image
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have hc := hsmall (pick a) (by rw [(hp ha).2]; omega)
    have hsub : (H.filter fun x => pick x = pick a) ⊆ H.filter fun x => pick x ⊆ pick a := by
      intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, h.subset⟩
    have hh := card_le_card hsub
    omega
  apply hcount.trans
  apply Nat.mul_le_mul_left
  apply Finset.le_sup
  simp only [mem_filter, mem_powerset]
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _, (hp ha).2⟩
  · rintro ⟨S,hS,hm⟩
    let B := H.filter fun a => pick a ⊆ S
    have hi : ((H.image pick).filter fun t => t ⊆ S) ⊆ B.image pick := by
      intro t ht
      obtain ⟨ht,hs⟩ := mem_filter.mp ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,hs⟩)
    exact (not_le_of_gt (hsmall S hS.le)) (hm.trans ((card_le_card hi).trans card_image_le))

/-- A maximal linear subfamily covers every original triple by an intersecting pair. -/
theorem thin {n e : ℕ} (H : Finset (Finset (Fin n))) (hU : H.IsUniform 3)
    (hdeg : ∀ p : Finset (Fin n), p.card = 2 → (H.filter fun a => p ⊆ a).card < e) :
    ∃ G ⊆ H, G.IsLinearHypergraph ∧ H.card ≤ (3*(e-1))*G.card := by
  classical
  let candidates := H.powerset.filter Finset.IsLinearHypergraph
  have h0 : ∅ ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _), by simp [Finset.IsLinearHypergraph]⟩
  obtain ⟨G, hG, hmax⟩ := exists_max_image candidates Finset.card ⟨_,h0⟩
  obtain ⟨hg, hlin⟩ := mem_filter.mp hG
  have hGH : G ⊆ H := mem_powerset.mp hg
  refine ⟨G,hGH,hlin,?_⟩
  have covers (a : Finset (Fin n)) (ha : a ∈ H) : ∃ b ∈ G, 2 ≤ (a ∩ b).card := by
    by_cases h : a ∈ G
    · exact ⟨a,h,by simp [hU a ha]⟩
    by_contra! hbad
    have hi : (insert a G).IsLinearHypergraph := by
      intro x hx y hy hxy
      change x ∈ insert a G at hx
      change y ∈ insert a G at hy
      rcases mem_insert.mp hx with hxa | hxG
      · subst x
        rcases mem_insert.mp hy with hya | hyG
        · exact False.elim (hxy hya.symm)
        · exact Nat.le_of_lt_succ (hbad y hyG)
      · rcases mem_insert.mp hy with hya | hyG
        · subst y
          rw [inter_comm]
          exact Nat.le_of_lt_succ (hbad x hxG)
        · exact hlin hxG hyG hxy
    have hm := hmax (insert a G) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ha hGH),hi⟩)
    rw [card_insert_of_notMem h] at hm
    omega
  let B := fun b : Finset (Fin n) =>
    (b.powersetCard 2).biUnion (fun p => H.filter fun a => p ⊆ a)
  have hcover : H ⊆ G.biUnion B := by
    intro a ha
    obtain ⟨b,hb,hab⟩ := covers a ha
    obtain ⟨p,hp,hpc⟩ := exists_subset_card_eq hab
    have hpa : p ⊆ a := hp.trans inter_subset_left
    have hpb : p ⊆ b := hp.trans inter_subset_right
    exact mem_biUnion.mpr ⟨b,hb,mem_biUnion.mpr
      ⟨p,mem_powersetCard.mpr ⟨hpb,hpc⟩,mem_filter.mpr ⟨ha,hpa⟩⟩⟩
  have hsize (b : Finset (Fin n)) (hb : b ∈ G) : (B b).card ≤ 3*(e-1) := by
    have h := card_biUnion_le_card_mul (b.powersetCard 2)
      (fun p => H.filter fun a => p ⊆ a) (e-1) (fun p hp => by
        have := hdeg p (mem_powersetCard.mp hp).2
        omega)
    have hb3 : (b.powersetCard 2).card = 3 := by
      rw [card_powersetCard, hU b (hGH hb)]
      decide
    simpa only [B, hb3] using h
  exact (card_le_card hcover).trans (by
    simpa only [Nat.mul_comm G.card] using card_biUnion_le_card_mul G B (3*(e-1)) hsize)

lemma restrict_linear {n e : ℕ} (hn : e+3 ≤ n) :
    Hypergraph.configurationExtremalNumber n 3 (e+3) e ≤ (3*e)*(Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) := by
  classical
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter] at hH
  obtain ⟨hadm,hfree⟩ := hH
  have hU : H.IsUniform 3 := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  have hdeg (p : Finset (Fin n)) (hp : p.card = 2) : (H.filter fun a => p ⊆ a).card < e := by
    apply few (S := p) (k := 1) hn hfree (filter_subset _ _)
    · omega
    · intro a ha
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      rw [card_sdiff_of_subset hs, hU a ha, hp]
  obtain ⟨G,hGH,hlin,hcard'⟩ := thin H hU hdeg
  have hcard := hcard'.trans (Nat.mul_le_mul_right G.card (Nat.mul_le_mul_left 3 (Nat.sub_le e 1)))
  apply hcard.trans (Nat.mul_le_mul_left _ ?_)
  apply Finset.le_sup
  simp only [mem_filter, mem_powerset]
  refine ⟨hGH.trans (mem_powerset.mp hadm), hlin, ?_⟩
  rintro ⟨S,hS,hm⟩
  exact hfree ⟨S,hS,hm.trans (card_le_card (filter_subset_filter _ hGH))⟩

/-- Choose as many edge-disjoint four-edge configurations as possible.
The remaining triples contain no further four-edge configuration. -/
lemma pack_four {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∃ B : Finset (Finset (Finset (Fin n))), B.biUnion id ⊆ H ∧
      (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint ∧ (∀ t ∈ B, t.card = 4 ∧ t.ContainsSubgraph 7 4) ∧
      ¬ (H \ B.biUnion id).ContainsSubgraph 7 4 := by
  classical
  let C := H.powerset.filter (fun t => t.card = 4 ∧ t.ContainsSubgraph 7 4)
  let D := C.powerset.filter (fun B : Finset (Finset (Finset (Fin n))) =>
    (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint)
  have h0 : ∅ ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image D Finset.card ⟨_,h0⟩
  obtain ⟨hBC,hdis⟩ := mem_filter.mp hB
  have hb {t} (ht : t ∈ B) : t ∈ C := mem_powerset.mp hBC ht
  have hsub : B.biUnion id ⊆ H := biUnion_subset.mpr
    (fun t ht => mem_powerset.mp (mem_filter.mp (hb ht)).1)
  refine ⟨B,hsub,hdis,(fun t ht => (mem_filter.mp (hb ht)).2),?_⟩
  rintro ⟨S,hS,hm⟩
  obtain ⟨T,hT,h4⟩ := exists_subset_card_eq hm
  have hTH : T ⊆ H := fun a ha => (mem_sdiff.mp (mem_filter.mp (hT ha)).1).1
  have hsep {b} (hbB : b ∈ B) : Disjoint T b := by
    apply Finset.disjoint_left.mpr
    intro a ha hab
    exact (mem_sdiff.mp (mem_filter.mp (hT ha)).1).2 (mem_biUnion.mpr ⟨b,hbB,hab⟩)
  have hnot : T ∉ B := by
    intro hTB
    have h : T = ∅ := disjoint_self.mp (hsep hTB)
    simp [h] at h4
  have hTC : T ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr hTH,h4,S,hS,?_⟩
    rw [filter_true_of_mem (fun a ha => (mem_filter.mp (hT ha)).2), h4]
  have hmore : insert T B ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hTC (mem_powerset.mp hBC)),?_⟩
    rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
    exact ⟨hdis,fun b hb' _ => hsep hb'⟩
  have hm' := hmax _ hmore
  rw [card_insert_of_notMem hnot] at hm'
  omega

lemma linear_bound (base : H1) (packed : H2) (e : ℕ) (he : 4 ≤ e) :
    (fun n => (Hypergraph.extremalNumber n 3
      (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e) : ℝ))
      =o[atTop] (fun n => (n : ℝ)^2) := by
  classical
  by_cases h : e = 4
  · subst e
    exact base
  rw [isLittleO_iff]
  intro ε hε
  have half : 0 < ε/2 := by positivity
  have hbase := (isLittleO_iff.mp base) (c := ε/2) half
  filter_upwards [hbase, packed e (by omega) (ε/2) half] with n hsmall hp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsmall ⊢
  unfold Hypergraph.extremalNumber
  refine (Nat.cast_le.mpr (Finset.sup_le fun H hH => Nat.le_floor ?_)).trans
    (Nat.floor_le (by positivity))
  simp only [mem_filter] at hH
  obtain ⟨hadm,hlin,hfree⟩ := hH
  have hU : H.IsUniform 3 := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  obtain ⟨B,hBH,hdis,hblocks,hrem⟩ := pack_four H
  let G := B.biUnion id
  let R := H \ G
  have hRH : R ⊆ H := sdiff_subset
  have hg : (G.card : ℝ) ≤ (ε/2)*(n : ℝ)^2 := by
    apply hp G (fun a ha => hU a (hBH ha)) (fun _ ha _ hb hne => hlin (hBH ha) (hBH hb) hne) ?_ ⟨B,rfl,hdis,hblocks⟩
    rintro ⟨S,hS,hm⟩
    exact hfree ⟨S,hS,hm.trans (card_le_card (filter_subset_filter _ hBH))⟩
  have hr : R.card ≤ Hypergraph.extremalNumber n 3
      (fun X => X.IsLinearHypergraph ∧ ¬ X.ContainsSubgraph 7 4) := by
    unfold Hypergraph.extremalNumber
    apply Finset.le_sup
    simp only [mem_filter, mem_powerset]
    exact ⟨hRH.trans (mem_powerset.mp hadm),
      (fun _ ha _ hb hne => hlin (hRH ha) (hRH hb) hne),hrem⟩
  have hr' : (R.card : ℝ) ≤ (ε/2)*(n : ℝ)^2 := (by exact_mod_cast hr :
    (R.card : ℝ) ≤ (Hypergraph.extremalNumber n 3
      (fun X => X.IsLinearHypergraph ∧ ¬ X.ContainsSubgraph 7 4) : ℝ)).trans hsmall
  have hparts : R.card + G.card = H.card := card_sdiff_add_card_eq_card hBH
  have hparts' : (R.card : ℝ) + (G.card : ℝ) = H.card := by exact_mod_cast hparts
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1.H3 := by
  intro base packed r e hr he
  rw [isLittleO_iff]
  intro ε hε
  let K := (e-1)*(3*e)
  have hK : (0 : ℝ) < K := by
    have hp : 0 < K := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hp
  have hs := (isLittleO_iff.mp (linear_bound base packed e he)) (c := ε / (K : ℝ)) (div_pos hε hK)
  filter_upwards [eventually_ge_atTop (max ((r-2)*e+3) (e+3)), hs] with n hn hm
  have hg := project_triples hr (by omega : 1 ≤ e) ((le_max_left _ _).trans hn)
  have hl := restrict_linear ((le_max_right _ _).trans hn)
  have hnat : Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e ≤ K*(Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) := by
    simpa only [K, Nat.mul_assoc] using hg.trans (Nat.mul_le_mul_left (e-1) hl)
  have hreal : (Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e : ℝ) ≤
      (K : ℝ)*((Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) : ℝ) := by exact_mod_cast hnat
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm ⊢
  calc
    _ ≤ _ := hreal
    _ ≤ (K : ℝ)*((ε/(K : ℝ))*(n : ℝ)^2) := mul_le_mul_of_nonneg_left hm hK.le
    _ = _ := by field_simp [ne_of_gt hK]

end OMA.R_Erdos1178_erdos_1178_R1_H3_R1
