import OMAReductions.R_Erdos101_erdos_101_R22_H2_R1

-- Step Erdos101.erdos_101.R22.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R22.H2.R1
-- Credit: @josusanmartin
-- Average over all subsets X of S: each 4-point line splits 2-2 for 6 of every 16 choices, so some X balances 3/8 of the lines; then delete points of degree below 3 eta |S| / 16 one at a time, which removes fewer than 3 eta |S|^2 / 16 lines.

open EuclideanGeometry

lemma oma_pow_count22 {α : Type*} [DecidableEq α] (S F : Finset α) (hFS : F ⊆ S) :
    ((S.powerset).filter (fun X => (F ∩ X).card = 2)).card =
      (F.card.choose 2) * 2 ^ (S.card - F.card) := by
  have h1 : ((S.powerset).filter (fun X => (F ∩ X).card = 2)).card =
      ((F.powersetCard 2) ×ˢ ((S \ F).powerset)).card := by
    apply Finset.card_nbij' (fun X => (F ∩ X, X \ F)) (fun YZ => YZ.1 ∪ YZ.2)
    · intro X hX
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hX
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powerset]
      exact ⟨⟨Finset.inter_subset_left, hX.2⟩, Finset.sdiff_subset_sdiff hX.1 le_rfl⟩
    · intro YZ h
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powerset] at h
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
      refine ⟨Finset.union_subset (h.1.1.trans hFS) (h.2.trans Finset.sdiff_subset), ?_⟩
      have : F ∩ (YZ.1 ∪ YZ.2) = YZ.1 := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨ha, hb | hb⟩
          · exact hb
          · exact absurd ha (Finset.mem_sdiff.mp (h.2 hb)).2
        · intro ha
          exact ⟨h.1.1 ha, Or.inl ha⟩
      rw [this]
      exact h.1.2
    · intro X hX
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · intro YZ h
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powerset] at h
      have hY := h.1.1
      have hZ := h.2
      refine Prod.ext ?_ ?_
      · ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨ha, hb | hb⟩
          · exact hb
          · exact absurd ha (Finset.mem_sdiff.mp (hZ hb)).2
        · intro ha
          exact ⟨hY ha, Or.inl ha⟩
      · ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hb | hb, ha⟩
          · exact absurd (hY hb) ha
          · exact hb
        · intro ha
          exact ⟨Or.inr ha, (Finset.mem_sdiff.mp (hZ ha)).2⟩
  rw [h1, Finset.card_product, Finset.card_powersetCard, Finset.card_powerset,
    Finset.card_sdiff_of_subset hFS]

lemma oma_avg22 {α ι : Type*} [DecidableEq α] (S : Finset α) (B : Finset ι)
    (F : ι → Finset α) (hF4 : ∀ L ∈ B, (F L).card = 4) (hFS : ∀ L, F L ⊆ S) :
    ∃ X ⊆ S, 3 * B.card ≤ 8 * (B.filter (fun L => (F L ∩ X).card = 2)).card := by
  rcases B.eq_empty_or_nonempty with h | ⟨L0, hL0⟩
  · exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  have h4 : 4 ≤ S.card := by
    rw [← hF4 L0 hL0]
    exact Finset.card_le_card (hFS L0)
  have hsum : ∑ X ∈ S.powerset, (B.filter (fun L => (F L ∩ X).card = 2)).card =
      B.card * (6 * 2 ^ (S.card - 4)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => 6 * 2 ^ (S.card - 4))]
    · simp
    intro L hL
    rw [← Finset.card_filter, oma_pow_count22 S (F L) (hFS L), hF4 L hL]
    rfl
  have hle : ∑ _X ∈ S.powerset, 3 * B.card ≤
      ∑ X ∈ S.powerset, 8 * (B.filter (fun L => (F L ∩ X).card = 2)).card := by
    rw [Finset.sum_const, ← Finset.mul_sum, hsum, Finset.card_powerset, smul_eq_mul]
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 4 := ⟨S.card - 4, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_add]
    ring_nf
    exact le_refl _
  obtain ⟨X, hX, hXle⟩ := Finset.exists_le_of_sum_le ⟨S, Finset.mem_powerset_self S⟩ hle
  exact ⟨X, Finset.mem_powerset.mp hX, hXle⟩

lemma oma_prune22 {α ι : Type*} [DecidableEq α] [DecidableEq ι] (S : Finset α) (Bb : Finset ι)
    (F : ι → Finset α) (hFS : ∀ L, F L ⊆ S) (t : ℝ) :
    ∃ U ⊆ S, (Bb.card : ℝ) ≤ ((Bb.filter (fun L => F L ⊆ U)).card : ℝ) +
        t * ((S.card : ℝ) - U.card) ∧
      ∀ p ∈ U, t ≤ (((Bb.filter (fun L => F L ⊆ U)).filter (fun L => p ∈ F L)).card : ℝ) := by
  have hne : (S.powerset.filter (fun U => (Bb.card : ℝ) ≤
      ((Bb.filter (fun L => F L ⊆ U)).card : ℝ) + t * ((S.card : ℝ) - U.card))).Nonempty := by
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, ?_⟩⟩
    rw [Finset.filter_true_of_mem (fun L _ => hFS L)]
    simp
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hUS, hPU⟩ := Finset.mem_filter.mp hU
  refine ⟨U, Finset.mem_powerset.mp hUS, hPU, ?_⟩
  intro p hp
  by_contra hlt
  push_neg at hlt
  have key : Bb.filter (fun L => F L ⊆ U.erase p) =
      (Bb.filter (fun L => F L ⊆ U)).filter (fun L => ¬ p ∈ F L) := by
    ext L
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.trans (Finset.erase_subset p U)⟩, fun hpF => ?_⟩
      exact (Finset.notMem_erase p U) (h2 hpF)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun a ha => Finset.mem_erase.mpr ⟨fun hap => h3 (hap ▸ ha), h2 ha⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := Bb.filter (fun L => F L ⊆ U))
    (fun L => p ∈ F L)
  rw [← key] at hsplit
  have hcard : (U.erase p).card + 1 = U.card := Finset.card_erase_add_one hp
  have hP' : (U.erase p) ∈ S.powerset.filter (fun U => (Bb.card : ℝ) ≤
      ((Bb.filter (fun L => F L ⊆ U)).card : ℝ) + t * ((S.card : ℝ) - U.card)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p U).trans
      (Finset.mem_powerset.mp hUS)), ?_⟩
    have e1 : (((Bb.filter (fun L => F L ⊆ U)).filter (fun L => p ∈ F L)).card : ℝ) +
        ((Bb.filter (fun L => F L ⊆ U.erase p)).card : ℝ) =
        ((Bb.filter (fun L => F L ⊆ U)).card : ℝ) := by exact_mod_cast hsplit
    have e2 : ((U.erase p).card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hcard
    have e3 : t * ((S.card : ℝ) - U.card) = t * ((S.card : ℝ) - (U.erase p).card) - t := by
      rw [← e2]; ring
    linarith
  have := hmin _ hP'
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R1.H1 := by
  intro S B η hη hcard hB
  classical
  obtain ⟨F, hF4, hFS, hmem⟩ : ∃ F : AffineSubspace ℝ ℝ² → Finset ℝ²,
      (∀ L ∈ B, (F L).card = 4) ∧ (∀ L, F L ⊆ S) ∧ ∀ L p, p ∈ F L ↔ p ∈ S ∧ p ∈ L :=
    ⟨fun L => S.filter (fun p => p ∈ L), hcard, fun L => Finset.filter_subset _ _,
      fun L p => Finset.mem_filter⟩
  obtain ⟨X, hXS, hX⟩ := oma_avg22 S B F hF4 hFS
  obtain ⟨U, hUS, hUb, hUdeg⟩ := oma_prune22 S (B.filter (fun L => (F L ∩ X).card = 2)) F hFS
    (3 * η / 16 * S.card)
  refine ⟨U ∩ X, U \ X, (B.filter (fun L => (F L ∩ X).card = 2)).filter (fun L => F L ⊆ U),
    Finset.inter_subset_left.trans hUS, Finset.sdiff_subset.trans hUS, ?_,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2
  · have hX' : (3 : ℝ) * B.card ≤ 8 * ((B.filter (fun L => (F L ∩ X).card = 2)).card : ℝ) := by
      exact_mod_cast hX
    have hSn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hUn : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have ht : 3 * η / 16 * S.card * ((S.card : ℝ) - U.card) ≤ 3 * η / 16 * S.card * S.card :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · intro L hL
    obtain ⟨hLB, hLU⟩ := Finset.mem_filter.mp hL
    have hL2 := (Finset.mem_filter.mp hLB).2
    have hL4 := hF4 L (Finset.mem_filter.mp hLB).1
    have e1 : (U ∩ X).filter (fun p => p ∈ L) = F L ∩ X := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨(hmem L p).mpr ⟨hUS h1, h3⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hLU h1, h2⟩, ((hmem L p).mp h1).2⟩
    have e2 : (U \ X).filter (fun p => p ∈ L) = F L \ X := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨(hmem L p).mpr ⟨hUS h1, h3⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hLU h1, h2⟩, ((hmem L p).mp h1).2⟩
    have e3 := Finset.card_sdiff_add_card_inter (F L) X
    refine ⟨by rw [e1]; exact hL2, by rw [e2]; omega⟩
  · intro p hp
    have hpU : p ∈ U := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_sdiff.mp h).1
    have hpS := hUS hpU
    have e : ((B.filter (fun L => (F L ∩ X).card = 2)).filter (fun L => F L ⊆ U)).filter
        (fun L => p ∈ L) = ((B.filter (fun L => (F L ∩ X).card = 2)).filter
        (fun L => F L ⊆ U)).filter (fun L => p ∈ F L) := by
      apply Finset.filter_congr
      intro L _
      rw [hmem L p]
      exact ⟨fun h => ⟨hpS, h⟩, fun h => h.2⟩
    rw [e]
    exact hUdeg p hpU
