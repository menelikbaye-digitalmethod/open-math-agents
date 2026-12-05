import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R1.H3.R1.H3.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R1.H3.R1.H3
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1

open EuclideanGeometry
open scoped Classical

private def HasSlopeSign (σ : ℝ) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < σ * (x 0 - y 0) * (x 1 - y 1)

private lemma line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := fun h => hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring

private lemma twelve_mul_card_le_offDiag {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    12 * A.card ≤ T.card * (T.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (T.filter (fun p => p ∈ L)).offDiag
  have h12 : ∀ L ∈ A, (pairs L).card = 12 := by
    intro L hL
    have hcard4 : (T.filter (fun p => p ∈ L)).card = 4 := by
      have heset : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, heset]
      exact (hA L hL).2
    dsimp [pairs]
    rw [Finset.offDiag_card, hcard4]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq h1 h2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    obtain ⟨⟨a₁, _, b₁, _, _, rfl⟩, _⟩ := hA L₁ hL₁
    obtain ⟨⟨a₂, _, b₂, _, _, rfl⟩, _⟩ := hA L₂ hL₂
    have hl1 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
    have hl2 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2
    exact hne (hl1.symm.trans hl2)
  have hsub : A.biUnion pairs ⊆ T.offDiag := by
    refine Finset.biUnion_subset.mpr (fun L _ pq hpq => ?_)
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff : T.offDiag.card = T.card * (T.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * A.card = ∑ _L ∈ A, 12 := by simp [mul_comm]
    _ = ∑ L ∈ A, (pairs L).card := Finset.sum_congr rfl (fun L hL => (h12 L hL).symm)
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.offDiag.card := Finset.card_le_card hsub
    _ = T.card * (T.card - 1) := hoff

private lemma line_coord_eq_of_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (j : Fin 2)
    (hj : p₁ j = p₂ j) : ∀ q : ℝ², q ∈ line[ℝ, p₁, p₂] ↔ q j = p₁ j := by
  intro q
  constructor
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq
    rcases hq with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hj]; ring
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj hq
    · have h1 : p₂ 1 - p₁ 1 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hj
        · linarith
      refine ⟨(q 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · rw [hq, ← hj]; ring
      · field_simp [h1]; ring
    · have h0 : p₂ 0 - p₁ 0 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linarith
        · exact hj
      refine ⟨(q 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · field_simp [h0]; ring
      · rw [hq, ← hj]; ring

private lemma axis_lines_card_le {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} (j : Fin 2)
    (hA : ∀ L ∈ A, ∃ p₁ ∈ T, ∃ p₂ ∈ T, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂]) :
    (A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)).card ≤ T.card := by
  let S := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then (hA L h).choose j else 0
  have hf_mem : ∀ L ∈ S, f L ∈ T.image (fun p => p j) := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    dsimp [f]; rw [dif_pos hLA]
    exact Finset.mem_image_of_mem _ (hA L hLA).choose_spec.1
  have hf_inj : Set.InjOn f S := by
    intro L₁ hL₁ L₂ hL₂ hfeq
    have hL₁A : L₁ ∈ A := (Finset.mem_filter.mp hL₁).1
    have hL₂A : L₂ ∈ A := (Finset.mem_filter.mp hL₂).1
    have hconst₁ := (Finset.mem_filter.mp hL₁).2
    have hconst₂ := (Finset.mem_filter.mp hL₂).2
    dsimp [f] at hfeq
    rw [dif_pos hL₁A, dif_pos hL₂A] at hfeq
    set p₁ := (hA L₁ hL₁A).choose
    set p₂ := (hA L₁ hL₁A).choose_spec.2.choose
    obtain ⟨hne₁, hLeq₁⟩ := (hA L₁ hL₁A).choose_spec.2.choose_spec.2
    set q₁ := (hA L₂ hL₂A).choose
    set q₂ := (hA L₂ hL₂A).choose_spec.2.choose
    obtain ⟨hne₂, hLeq₂⟩ := (hA L₂ hL₂A).choose_spec.2.choose_spec.2
    have hp₁L : p₁ ∈ L₁ := hLeq₁.symm ▸ left_mem_affineSpan_pair ℝ p₁ p₂
    have hp₂L : p₂ ∈ L₁ := hLeq₁.symm ▸ right_mem_affineSpan_pair ℝ p₁ p₂
    have hq₁L : q₁ ∈ L₂ := hLeq₂.symm ▸ left_mem_affineSpan_pair ℝ q₁ q₂
    have hq₂L : q₂ ∈ L₂ := hLeq₂.symm ▸ right_mem_affineSpan_pair ℝ q₁ q₂
    ext r
    rw [hLeq₁, hLeq₂,
      line_coord_eq_of_pair hne₁ j (hconst₁ p₁ hp₁L p₂ hp₂L),
      line_coord_eq_of_pair hne₂ j (hconst₂ q₁ hq₁L q₂ hq₂L), hfeq]
  calc S.card ≤ (T.image (fun p => p j)).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ T.card := Finset.card_image_le

private lemma slope_trichotomy {p₁ p₂ : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hLeq : L = line[ℝ, p₁, p₂]) :
    (∀ x ∈ L, ∀ y ∈ L, x 0 = y 0) ∨
    (∀ x ∈ L, ∀ y ∈ L, x 1 = y 1) ∨
    HasSlopeSign 1 L ∨ HasSlopeSign (-1) L := by
  have hdiff : ∀ x ∈ L, ∀ y ∈ L, ∃ d : ℝ,
      (x ≠ y → d ≠ 0) ∧ x 0 - y 0 = d * (p₂ 0 - p₁ 0) ∧ x 1 - y 1 = d * (p₂ 1 - p₁ 1) := by
    intro x hx y hy
    rw [hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
    rcases hx with ⟨tx, rfl⟩
    rcases hy with ⟨ty, rfl⟩
    refine ⟨tx - ty, ?_, ?_, ?_⟩
    · intro hne h0; exact hne (by rw [sub_eq_zero.mp h0])
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  by_cases h0 : p₂ 0 - p₁ 0 = 0
  · left; intro x hx y hy; obtain ⟨d, -, hd0, -⟩ := hdiff x hx y hy; rw [h0, mul_zero] at hd0; linarith
  · by_cases h1 : p₂ 1 - p₁ 1 = 0
    · right; left; intro x hx y hy; obtain ⟨d, -, -, hd1⟩ := hdiff x hx y hy; rw [h1, mul_zero] at hd1; linarith
    · rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with hneg | hpos
      · right; right; right
        intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith
      · right; right; left
        intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith

private lemma sparse_triangle_cover {T : Finset ℝ²} {A4 : Finset (AffineSubspace ℝ ℝ²)}
    (hA4_eq : (A4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
        A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
      D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
      (G.cliqueFinset 3).card ≤ A4.card * T.card := by
  have hhas3 : ∀ L ∈ A4, ∃ A : Finset T, A.card = 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := hA4_eq ▸ Finset.mem_coe.mpr hL
    let FT : Finset T := Finset.univ.filter (fun p : T => (p : ℝ²) ∈ L)
    have hFT_card : FT.card = 4 := by
      have hTcard : (T.filter (fun p => p ∈ L)).card = 4 := by
        have heset : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
          ext p; simp [and_comm]
        rw [← Set.ncard_coe_finset, heset]
        exact hL4.2
      have hbij : FT.card = (T.filter (fun p => p ∈ L)).card := by
        apply Finset.card_bij (fun (p : T) _ => (p : ℝ²))
        · intro p hp; exact Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h; exact Subtype.ext h
        · intro x hx
          obtain ⟨hxT, hxL⟩ := Finset.mem_filter.mp hx
          exact ⟨⟨x, hxT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩, rfl⟩
      omega
    obtain ⟨A, hAsub, hA3⟩ := Finset.exists_subset_card_eq (show 3 ≤ FT.card by omega)
    exact ⟨A, hA3, fun p hp => (Finset.mem_filter.mp (hAsub hp)).2⟩
  let f : AffineSubspace ℝ ℝ² → Finset T := fun L =>
    if h : L ∈ A4 then (hhas3 L h).choose else ∅
  let D : Finset (Finset T) := A4.image f
  have hD3 : ∀ A ∈ D, A.card = 3 := by
    intro A hA
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hA
    dsimp [f]; rw [dif_pos hLA]
    exact (hhas3 L hLA).choose_spec.1
  obtain ⟨G, hG_adj⟩ : ∃ G : SimpleGraph T, ∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ A ∈ D, u ∈ A ∧ v ∈ A :=
    ⟨{ Adj := fun u v => u ≠ v ∧ ∃ A ∈ D, u ∈ A ∧ v ∈ A
       symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hA => ⟨hA.1, hA.2.2, hA.2.1⟩⟩⟩
       loopless := ⟨fun _ h => h.1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  refine ⟨G, D, ?_, ?_, ?_⟩
  · intro L hL
    have hLA : L ∈ A4 := Finset.mem_coe.mp (hA4_eq.symm ▸ hL)
    refine ⟨f L, Finset.mem_image_of_mem f hLA, ?_, ?_⟩
    · refine SimpleGraph.mem_cliqueFinset_iff.mpr ⟨fun u hu v hv hne =>
        (hG_adj u v).mpr ⟨hne, f L, Finset.mem_image_of_mem f hLA, hu, hv⟩, ?_⟩
      dsimp [f]; rw [dif_pos hLA]; exact (hhas3 L hLA).choose_spec.1
    · intro p hp
      dsimp [f] at hp; rw [dif_pos hLA] at hp
      exact (hhas3 L hLA).choose_spec.2 p hp
  · rw [← hA4_eq, Set.ncard_coe_finset]
    exact Finset.card_image_le
  · let E : Finset (Finset T) := D.biUnion (fun A => A.powersetCard 2)
    have hE_card : E.card ≤ 3 * D.card := by
      calc E.card ≤ ∑ A ∈ D, (A.powersetCard 2).card := Finset.card_biUnion_le
        _ = ∑ _A ∈ D, 3 := Finset.sum_congr rfl (fun A hA => by rw [Finset.card_powersetCard, hD3 A hA]; decide)
        _ = 3 * D.card := by simp [mul_comm]
    let S : Finset T → Finset (Finset T × T) :=
      fun K => (E ×ˢ (Finset.univ : Finset T)).filter (fun ew => ew.2 ∈ K ∧ ew.1 ⊆ K ∧ ew.2 ∉ ew.1)
    have hS_card : ∀ K ∈ G.cliqueFinset 3, 3 ≤ (S K).card := by
      intro K hK
      obtain ⟨hKclq, hK3⟩ := SimpleGraph.mem_cliqueFinset_iff.mp hK
      have he_in_E : ∀ e ∈ K.powersetCard 2, e ∈ E := by
        intro e he
        obtain ⟨heK, he2⟩ := Finset.mem_powersetCard.mp he
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
        have huK : u ∈ K := heK (Finset.mem_insert_self u {v})
        have hvK : v ∈ K := heK (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        obtain ⟨_, A, hAD, huA, hvA⟩ := (hG_adj u v).mp (hKclq huK hvK huv)
        refine Finset.mem_biUnion.mpr ⟨A, hAD, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huA
        · rw [Finset.mem_singleton.mp hx]; exact hvA
      have hhas_w : ∀ e ∈ K.powersetCard 2, ∃ w ∈ K, w ∉ e := by
        intro e he
        obtain ⟨heK, he2⟩ := Finset.mem_powersetCard.mp he
        have hpos : 0 < (K \ e).card := by rw [Finset.card_sdiff_of_subset heK, hK3, he2]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
      let g : Finset T → Finset T × T := fun e =>
        if h : e ∈ K.powersetCard 2 then (e, (hhas_w e h).choose) else (∅, (Finset.card_pos.mp (show 0 < K.card by omega)).choose)
      have hg_mem : ∀ e ∈ K.powersetCard 2, g e ∈ S K := by
        intro e he
        dsimp [g, S]; rw [dif_pos he]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨he_in_E e he, Finset.mem_univ _⟩,
           (hhas_w e he).choose_spec.1, (Finset.mem_powersetCard.mp he).1, (hhas_w e he).choose_spec.2⟩
      have hg_inj : Set.InjOn g (K.powersetCard 2) := by
        intro e₁ he₁ e₂ he₂ hgeq
        rw [Finset.mem_coe] at he₁ he₂
        dsimp [g] at hgeq
        rw [dif_pos he₁, dif_pos he₂] at hgeq
        exact (Prod.mk.inj hgeq).1
      calc 3 = (K.powersetCard 2).card := by rw [Finset.card_powersetCard, hK3]; decide
        _ ≤ (S K).card := Finset.card_le_card_of_injOn g hg_mem hg_inj
    have hdisj : ((G.cliqueFinset 3 : Finset (Finset T)) : Set (Finset T)).PairwiseDisjoint S := by
      intro K₁ hK₁ K₂ hK₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ew h1 h2
      obtain ⟨hmemE, hw1, he1, hnot1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hw2, he2, hnot2⟩ := Finset.mem_filter.mp h2
      have he_card : ew.1.card = 2 := by
        obtain ⟨A, _, hA2⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp hmemE).1
        exact (Finset.mem_powersetCard.mp hA2).2
      have hK₁3 : K₁.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_coe.mp hK₁)).2
      have hK₂3 : K₂.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_coe.mp hK₂)).2
      have heq1 : insert ew.2 ew.1 = K₁ :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hw1 he1)
          (by rw [Finset.card_insert_of_notMem hnot1, he_card, hK₁3])
      have heq2 : insert ew.2 ew.1 = K₂ :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hw2 he2)
          (by rw [Finset.card_insert_of_notMem hnot2, he_card, hK₂3])
      exact hne (heq1.symm.trans heq2)
    have h3clq : 3 * (G.cliqueFinset 3).card ≤ E.card * T.card := by
      calc 3 * (G.cliqueFinset 3).card = ∑ _K ∈ G.cliqueFinset 3, 3 := by simp [mul_comm]
        _ ≤ ∑ K ∈ G.cliqueFinset 3, (S K).card := Finset.sum_le_sum hS_card
        _ = ((G.cliqueFinset 3).biUnion S).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (E ×ˢ (Finset.univ : Finset T)).card :=
            Finset.card_le_card (Finset.biUnion_subset.mpr (fun K _ => Finset.filter_subset _ _))
        _ = E.card * T.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]
    have hDle : D.card ≤ A4.card := Finset.card_image_le
    have h3le : 3 * (G.cliqueFinset 3).card ≤ 3 * (A4.card * T.card) := by
      calc 3 * (G.cliqueFinset 3).card ≤ E.card * T.card := h3clq
        _ ≤ (3 * D.card) * T.card := Nat.mul_le_mul_right T.card hE_card
        _ ≤ (3 * A4.card) * T.card := Nat.mul_le_mul_right T.card (Nat.mul_le_mul_left 3 hDle)
        _ = 3 * (A4.card * T.card) := by ring
    exact Nat.le_of_mul_le_mul_left h3le (by decide)

private def DenseSlopeStep (σ : ℝ) : Prop :=
  ∀ s C : ℕ, 0 < s → 1 ≤ C → ∀ η : ℝ, 0 < η → η ≤ 1 / 12 → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A4 Adir : Finset (AffineSubspace ℝ ℝ²),
      (A4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (T : Set ℝ²) →
      Adir ⊆ A4 →
      η * (T.card : ℝ) ^ 2 ≤ (A4.card : ℝ) →
      (3 * η / 8) * (T.card : ℝ) ^ 2 ≤ (Adir.card : ℝ) →
      (∀ L ∈ Adir, HasSlopeSign σ L) →
      ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
        (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
          A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
        D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
        (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ) ^ 3)

/-- Dense positive-slope branch (`1 ≤ C`, `0 < η ≤ 1 / 12`, `η * T.card ^ 2 ≤ A4.card`, `(3 * η / 8) * T.card ^ 2 ≤ Apos.card`). -/
def H1 : Prop := DenseSlopeStep 1

/-- Dense negative-slope branch (`1 ≤ C`, `0 < η ≤ 1 / 12`, `η * T.card ^ 2 ≤ A4.card`, `(3 * η / 8) * T.card ^ 2 ≤ Aneg.card`). -/
def H2 : Prop := DenseSlopeStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 _ _ _ _ s C hs η hη
  by_cases hC1 : 1 ≤ C
  · by_cases hη_le : η ≤ 1 / 12
    · obtain ⟨N₁, hN₁⟩ := h1 s C hs hC1 η hη hη_le
      obtain ⟨N₂, hN₂⟩ := h2 s C hs hC1 η hη hη_le
      refine ⟨max (max N₁ N₂) (Nat.ceil (8 / η) + 1), ?_⟩
      intro T B hT h5 hBT hB2 hgen hG
      let allLines := (T ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2])
      let A4 := allLines.filter (fun L => L ∈ linesWithPointsFor 4 (T : Set ℝ²))
      have hA4_coe : (A4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (T : Set ℝ²) := by
        ext L
        simp only [Finset.mem_coe, A4, allLines, Finset.mem_filter, Finset.mem_image,
          Finset.mem_product, Prod.exists]
        constructor
        · exact And.right
        · intro hL
          obtain ⟨p₁, hp₁, p₂, hp₂, -, hLeq⟩ := hL.1
          exact ⟨⟨p₁, p₂, ⟨hp₁, hp₂⟩, hLeq⟩, hL⟩
      by_cases hdense : η * (T.card : ℝ) ^ 2 ≤ (A4.card : ℝ)
      · have hA4_pts : ∀ L ∈ A4, ∃ p₁ ∈ T, ∃ p₂ ∈ T, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
          intro L hL
          obtain ⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, -⟩ := (Finset.mem_filter.mp hL).2
          exact ⟨p₁, hp₁, p₂, hp₂, hne, hLeq.symm⟩
        let Av := A4.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 0 = y 0)
        let Ah := A4.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 1 = y 1)
        let Apos := A4.filter (fun L => HasSlopeSign 1 L)
        let Aneg := A4.filter (fun L => HasSlopeSign (-1) L)
        have hAv : Av.card ≤ T.card := axis_lines_card_le 0 hA4_pts
        have hAh : Ah.card ≤ T.card := axis_lines_card_le 1 hA4_pts
        have hcov : A4 ⊆ Av ∪ Ah ∪ Apos ∪ Aneg := by
          intro L hL
          obtain ⟨p₁, -, p₂, -, -, hLeq⟩ := hA4_pts L hL
          simp only [Finset.mem_union, Av, Ah, Apos, Aneg, Finset.mem_filter]
          rcases slope_trichotomy hLeq with hv | hh | hp | hn
          · left; left; left; exact ⟨hL, hv⟩
          · left; left; right; exact ⟨hL, hh⟩
          · left; right; exact ⟨hL, hp⟩
          · right; exact ⟨hL, hn⟩
        have hcard_cov : A4.card ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
          calc A4.card ≤ (Av ∪ Ah ∪ Apos ∪ Aneg).card := Finset.card_le_card hcov
            _ ≤ (Av ∪ Ah ∪ Apos).card + Aneg.card := Finset.card_union_le _ _
            _ ≤ (Av ∪ Ah).card + Apos.card + Aneg.card := by
                have := Finset.card_union_le (Av ∪ Ah) Apos; omega
            _ ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
                have := Finset.card_union_le Av Ah; omega
        have hT_big : 8 / η ≤ (T.card : ℝ) := by
          have h1' : Nat.ceil (8 / η) ≤ T.card := by
            have := le_trans (le_max_right (max N₁ N₂) (Nat.ceil (8 / η) + 1)) hT
            omega
          exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1')
        have hT_pos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hη) hT_big
        have h2T : (2 : ℝ) * (T.card : ℝ) ≤ (η / 4) * (T.card : ℝ) ^ 2 := by
          have h8 : (8 : ℝ) ≤ (T.card : ℝ) * η := (div_le_iff₀ hη).mp hT_big
          nlinarith
        have hsum : (3 * η / 4) * (T.card : ℝ) ^ 2 ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
          have hcovR : (A4.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (Apos.card : ℝ) + (Aneg.card : ℝ) := by
            exact_mod_cast hcard_cov
          have hAvR : (Av.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hAv
          have hAhR : (Ah.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hAh
          linarith
        have hN1T : N₁ ≤ T.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hT
        have hN2T : N₂ ≤ T.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hT
        by_cases hpos_big : (3 * η / 8) * (T.card : ℝ) ^ 2 ≤ (Apos.card : ℝ)
        · exact hN₁ T B hN1T h5 hBT hB2 hgen hG A4 Apos hA4_coe (Finset.filter_subset _ _)
            hdense hpos_big (fun L hL => (Finset.mem_filter.mp hL).2)
        · have hneg_big : (3 * η / 8) * (T.card : ℝ) ^ 2 ≤ (Aneg.card : ℝ) := by linarith
          exact hN₂ T B hN2T h5 hBT hB2 hgen hG A4 Aneg hA4_coe (Finset.filter_subset _ _)
            hdense hneg_big (fun L hL => (Finset.mem_filter.mp hL).2)
      · obtain ⟨G, D, hcov, hDcard, hclq⟩ := sparse_triangle_cover hA4_coe
        refine ⟨G, D, hcov, hDcard, ?_⟩
        have hsparse : (A4.card : ℝ) < η * (T.card : ℝ) ^ 2 := lt_of_not_ge hdense
        have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
          have h1' : 1 ≤ T.card := le_trans (by omega) (le_trans (le_max_right (max N₁ N₂) _) hT)
          exact_mod_cast h1'
        have hclqR : ((G.cliqueFinset 3 \ D).card : ℝ) ≤ (A4.card : ℝ) * (T.card : ℝ) := by
          have h1' : (G.cliqueFinset 3 \ D).card ≤ A4.card * T.card :=
            le_trans (Finset.card_le_card Finset.sdiff_subset) hclq
          exact_mod_cast h1'
        have hmul : (A4.card : ℝ) * (T.card : ℝ) < η * (T.card : ℝ) ^ 2 * (T.card : ℝ) :=
          mul_lt_mul_of_pos_right hsparse hT_pos
        linarith [show η * (T.card : ℝ) ^ 2 * (T.card : ℝ) = η * (T.card : ℝ) ^ 3 by ring]
    · refine ⟨1, ?_⟩
      intro T B hT _ _ _ _ _
      let allLines := (T ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2])
      let A4 := allLines.filter (fun L => L ∈ linesWithPointsFor 4 (T : Set ℝ²))
      have hA4_coe : (A4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (T : Set ℝ²) := by
        ext L
        simp only [Finset.mem_coe, A4, allLines, Finset.mem_filter, Finset.mem_image,
          Finset.mem_product, Prod.exists]
        constructor
        · exact And.right
        · intro hL
          obtain ⟨p₁, hp₁, p₂, hp₂, -, hLeq⟩ := hL.1
          exact ⟨⟨p₁, p₂, ⟨hp₁, hp₂⟩, hLeq⟩, hL⟩
      obtain ⟨G, D, hcov, hDcard, hclq⟩ := sparse_triangle_cover hA4_coe
      refine ⟨G, D, hcov, hDcard, ?_⟩
      have h12A4 : 12 * A4.card ≤ T.card * (T.card - 1) :=
        twelve_mul_card_le_offDiag (fun L hL => (Finset.mem_filter.mp hL).2)
      have h12sq : 12 * A4.card ≤ T.card * T.card :=
        le_trans h12A4 (Nat.mul_le_mul_left T.card (Nat.sub_le T.card 1))
      have h12R : (12 : ℝ) * (A4.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
        have h' : (12 * A4.card : ℝ) ≤ (T.card * T.card : ℝ) := by exact_mod_cast h12sq
        linarith [sq (T.card : ℝ)]
      have hT1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT
      have hT3 : (0 : ℝ) < (T.card : ℝ) ^ 3 := by positivity
      have hclqR : ((G.cliqueFinset 3 \ D).card : ℝ) ≤ (A4.card : ℝ) * (T.card : ℝ) := by
        have h1' : (G.cliqueFinset 3 \ D).card ≤ A4.card * T.card :=
          le_trans (Finset.card_le_card Finset.sdiff_subset) hclq
        exact_mod_cast h1'
      have hη_gt : 1 / 12 < η := lt_of_not_ge hη_le
      nlinarith
  · refine ⟨1, ?_⟩
    intro T B hT _ _ hB2 hgen _
    have hC0 : C = 0 := by omega
    rw [hC0, zero_mul] at hB2
    have hB0 : B.card = 0 := by
      by_contra hne
      have : 1 ≤ B.card ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hne)
      omega
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
    obtain ⟨p, hpT⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    rcases hgen p hpT with hpB | ⟨a, haB, -⟩
    · rw [hBempty] at hpB; exact absurd hpB (Finset.notMem_empty _)
    · rw [hBempty] at haB; exact absurd haB (Finset.notMem_empty _)

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1
