import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3

open EuclideanGeometry

theorem OMAkst_core {α : Type} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (hirr : ∀ x, ¬ adj x x) (K t : ℕ) (B : Finset α)
    (hP : B.card ^ 2 ≤ K * ((B ×ˢ B).filter (fun z => adj z.1 z.2)).card)
    (hn : 2 * K * (4 * K) ^ t * t + 4 * K * t + 1 ≤ B.card) :
    ∃ A ⊆ B, ∃ C ⊆ B, Disjoint A C ∧ t ≤ A.card ∧ t ≤ C.card ∧
      ∀ a ∈ A, ∀ b ∈ C, adj b a := by
  by_contra hcon
  have hn0 : 0 < B.card := lt_of_lt_of_le (Nat.succ_pos _) hn
  have hdn : ∀ v, (B.filter (adj v)).card ≤ B.card := fun v => Finset.card_filter_le _ _
  have hmaps : ∀ z ∈ (B ×ˢ B).filter (fun z => adj z.1 z.2), z.1 ∈ B :=
    fun z hz => (Finset.mem_product.1 (Finset.mem_filter.1 hz).1).1
  have hsum : ((B ×ˢ B).filter (fun z => adj z.1 z.2)).card ≤
      ∑ v ∈ B, (B.filter (adj v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := B) (fun z hz => hmaps z hz)]
    refine Finset.sum_le_sum (fun v hv => ?_)
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      obtain ⟨hz3, hz4⟩ := Finset.mem_filter.1 hz1
      exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 hz3).2, hz2 ▸ hz4⟩
    · intro z hz z' hz' h
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).2
      exact Prod.ext (h1.trans h2.symm) h
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      rw [zero_mul] at hP
      exact absurd (lt_of_lt_of_le (pow_pos hn0 2) hP) (lt_irrefl 0)
    · exact h
  obtain ⟨L, hLdef⟩ : ∃ L : Finset α,
      L = B.filter (fun v => B.card ≤ 2 * K * (B.filter (adj v)).card) := ⟨_, rfl⟩
  have hLB : L ⊆ B := by rw [hLdef]; exact Finset.filter_subset _ _
  have hLd : ∀ v ∈ L, B.card ≤ 2 * K * (B.filter (adj v)).card := by
    intro v hv
    rw [hLdef] at hv
    exact (Finset.mem_filter.1 hv).2
  have hL : B.card ≤ 2 * K * L.card := by
    have h1 : ∑ v ∈ B, 2 * K * (B.filter (adj v)).card ≤
        2 * K * L.card * B.card + B.card * B.card := by
      rw [← Finset.sum_filter_add_sum_filter_not B
        (fun v => B.card ≤ 2 * K * (B.filter (adj v)).card)]
      refine Nat.add_le_add ?_ ?_
      · rw [← hLdef]
        refine (Finset.sum_le_card_nsmul _ _ (2 * K * B.card)
          (fun v _ => Nat.mul_le_mul_left _ (hdn v))).trans ?_
        rw [smul_eq_mul]
        exact le_of_eq (by ring)
      · refine (Finset.sum_le_card_nsmul _ _ B.card (fun v hv => ?_)).trans ?_
        · exact le_of_lt (not_le.1 (Finset.mem_filter.1 hv).2)
        · rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h2 : 2 * K * ∑ v ∈ B, (B.filter (adj v)).card ≤
        2 * K * L.card * B.card + B.card * B.card := by
      rw [Finset.mul_sum]
      exact h1
    have h3 : 2 * (B.card ^ 2) ≤ 2 * K * ∑ v ∈ B, (B.filter (adj v)).card := by
      calc 2 * (B.card ^ 2)
          ≤ 2 * (K * ((B ×ˢ B).filter (fun z => adj z.1 z.2)).card) :=
            Nat.mul_le_mul_left _ hP
        _ ≤ 2 * (K * ∑ v ∈ B, (B.filter (adj v)).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
        _ = 2 * K * ∑ v ∈ B, (B.filter (adj v)).card := by ring
    have h4 : B.card * B.card ≤ (2 * K * L.card) * B.card := by
      have h5 := h3.trans h2
      have h6 : B.card ^ 2 = B.card * B.card := sq _
      rw [h6] at h5
      omega
    exact Nat.le_of_mul_le_mul_right h4 hn0
  have hcomm : ∀ T ∈ B.powersetCard t,
      (L.filter (fun v => ∀ x ∈ T, adj v x)).card ≤ t - 1 := by
    intro T hT
    obtain ⟨hTB, hTc⟩ := Finset.mem_powersetCard.1 hT
    by_contra hlt
    apply hcon
    refine ⟨T, hTB, L.filter (fun v => ∀ x ∈ T, adj v x),
      (Finset.filter_subset _ _).trans hLB, ?_, hTc.ge, by omega, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxT hxC
      exact hirr x ((Finset.mem_filter.1 hxC).2 x hxT)
    · intro a ha b hb
      exact (Finset.mem_filter.1 hb).2 a ha
  have hdc : L.card * (B.card / (2 * K)).choose t ≤ (B.card.choose t) * (t - 1) := by
    have hl : ∑ v ∈ L, ((B.powersetCard t).bipartiteAbove
          (fun v T => ∀ x ∈ T, adj v x) v).card
        = ∑ T ∈ B.powersetCard t, (L.bipartiteBelow
          (fun v T => ∀ x ∈ T, adj v x) T).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    have h1 : L.card * (B.card / (2 * K)).choose t ≤
        ∑ v ∈ L, ((B.powersetCard t).bipartiteAbove
          (fun v T => ∀ x ∈ T, adj v x) v).card := by
      rw [← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ (fun v hv => ?_)
      have hsub : (B.filter (adj v)).powersetCard t ⊆
          (B.powersetCard t).bipartiteAbove (fun v T => ∀ x ∈ T, adj v x) v := by
        intro T hT
        obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.1 hT
        rw [Finset.mem_bipartiteAbove]
        exact ⟨Finset.mem_powersetCard.2 ⟨hTs.trans (Finset.filter_subset _ _), hTc⟩,
          fun x hx => (Finset.mem_filter.1 (hTs hx)).2⟩
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose t (Nat.div_le_of_le_mul (hLd v hv))
    have h2 : ∑ T ∈ B.powersetCard t, (L.bipartiteBelow
          (fun v T => ∀ x ∈ T, adj v x) T).card ≤ (B.card.choose t) * (t - 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (t - 1) (fun T hT => ?_)).trans ?_
      · exact hcomm T hT
      · rw [Finset.card_powersetCard, smul_eq_mul]
    exact h1.trans ((le_of_eq hl).trans h2)
  obtain ⟨m, hm⟩ : ∃ m, m = B.card / (2 * K) := ⟨_, rfl⟩
  rw [← hm] at hdc
  have hm1 : B.card < 2 * K * (m + 1) := by
    rw [hm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have h4kt : 4 * K * t ≤ B.card :=
    (Nat.le_add_left (4 * K * t) _).trans ((Nat.le_succ _).trans hn)
  have hkt : 0 ≤ K * t := Nat.zero_le _
  have htm : t ≤ m + 1 := by
    by_contra h
    have h' : m + 1 ≤ t := by omega
    have h'' : 2 * K * (m + 1) ≤ 2 * K * t := Nat.mul_le_mul_left _ h'
    have e1 : 4 * K * t = 2 * (2 * K * t) := by ring
    omega
  obtain ⟨q, hq⟩ : ∃ q, m + 1 = q + t := ⟨m + 1 - t, by omega⟩
  have hq4 : B.card ≤ 4 * K * q := by
    rw [hq] at hm1
    have e1 : 2 * K * (q + t) = 2 * K * q + 2 * K * t := by ring
    have e2 : 4 * K * t = 2 * (2 * K * t) := by ring
    have e3 : 4 * K * q = 2 * (2 * K * q) := by ring
    omega
  have hqd : q ^ t ≤ m.descFactorial t := by
    have h := Nat.pow_sub_le_descFactorial m t
    have hq' : m + 1 - t = q := by omega
    rwa [hq'] at h
  have hmain : L.card * q ^ t ≤ B.card ^ t * (t - 1) := by
    have e1 : L.card * m.descFactorial t ≤ B.card.descFactorial t * (t - 1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      calc L.card * (t.factorial * m.choose t)
          = t.factorial * (L.card * m.choose t) := by ring
        _ ≤ t.factorial * (B.card.choose t * (t - 1)) := Nat.mul_le_mul_left _ hdc
        _ = t.factorial * B.card.choose t * (t - 1) := by ring
    calc L.card * q ^ t ≤ L.card * m.descFactorial t := Nat.mul_le_mul_left _ hqd
      _ ≤ B.card.descFactorial t * (t - 1) := e1
      _ ≤ B.card ^ t * (t - 1) := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)
  have hpow : B.card ^ t ≤ (4 * K) ^ t * q ^ t := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hq4 t
  have h3 : B.card * B.card ^ t ≤ (2 * K * (4 * K) ^ t * (t - 1)) * B.card ^ t := by
    calc B.card * B.card ^ t
        ≤ (2 * K * L.card) * ((4 * K) ^ t * q ^ t) := Nat.mul_le_mul hL hpow
      _ = 2 * K * (4 * K) ^ t * (L.card * q ^ t) := by ring
      _ ≤ 2 * K * (4 * K) ^ t * (B.card ^ t * (t - 1)) := Nat.mul_le_mul_left _ hmain
      _ = (2 * K * (4 * K) ^ t * (t - 1)) * B.card ^ t := by ring
  have h5 : B.card ≤ 2 * K * (4 * K) ^ t * (t - 1) :=
    Nat.le_of_mul_le_mul_right h3 (pow_pos hn0 t)
  have h6 : 2 * K * (4 * K) ^ t * (t - 1) ≤ 2 * K * (4 * K) ^ t * t :=
    Nat.mul_le_mul_left _ (Nat.sub_le t 1)
  have h7 : 2 * K * (4 * K) ^ t * t + 1 ≤ B.card :=
    (Nat.add_le_add_right (Nat.le_add_right _ _) 1).trans hn
  exact absurd (h5.trans h6) (Nat.not_le.2 h7)

open scoped Classical in
theorem OMAkst_main (K t : ℕ) : ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card →
    B.card ^ 2 ≤ K * V.card →
    ∀ f : ℝ² → AffineSubspace ℝ ℝ², Set.InjOn f V →
      (∀ M ∈ V.image f, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      ∃ A ⊆ B, ∃ C ⊆ B, Disjoint A C ∧ t ≤ A.card ∧ t ≤ C.card ∧
        ∀ a ∈ A, ∀ b ∈ C, line[ℝ, a, b] ∈ V.image f := by
  refine ⟨(2 * K * (4 * K) ^ t * t + 4 * K * t + 1) ^ 2, ?_⟩
  intro V B hN hK f hinj hline
  have hch : ∀ p : ℝ², ∃ ab : ℝ² × ℝ², p ∈ V →
      (ab.1 ∈ B ∧ ab.2 ∈ B ∧ ab.1 ≠ ab.2 ∧ f p = line[ℝ, ab.1, ab.2]) := by
    intro p
    by_cases hp : p ∈ V
    · obtain ⟨a, ha, b, hb, hab, h⟩ := hline (f p) (Finset.mem_image_of_mem f hp)
      exact ⟨(a, b), fun _ => ⟨ha, hb, hab, h⟩⟩
    · exact ⟨(p, p), fun h => absurd h hp⟩
  choose g hg using hch
  have hgi : Set.InjOn (fun p => ((g p).2, (g p).1)) (V : Set ℝ²) := by
    intro p hp p' hp' h
    have h1 : (g p).2 = (g p').2 := congrArg Prod.fst h
    have h2 : (g p).1 = (g p').1 := congrArg Prod.snd h
    apply hinj hp hp'
    rw [(hg p (Finset.mem_coe.1 hp)).2.2.2, (hg p' (Finset.mem_coe.1 hp')).2.2.2, h1, h2]
  have hVB : V.card ≤ B.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p => ((g p).2, (g p).1)) ?_ hgi
    intro p hp
    exact Finset.mem_product.2 ⟨(hg p hp).2.1, (hg p hp).1⟩
  have hn : 2 * K * (4 * K) ^ t * t + 4 * K * t + 1 ≤ B.card := by
    by_contra h
    have h' := Nat.pow_lt_pow_left (not_le.1 h) two_ne_zero
    exact absurd (hN.trans hVB) (not_le.2 h')
  obtain ⟨A, hA, C, hC, hd, hAt, hCt, h⟩ : ∃ A ⊆ B, ∃ C ⊆ B, Disjoint A C ∧
      t ≤ A.card ∧ t ≤ C.card ∧
      ∀ a ∈ A, ∀ b ∈ C, (b ≠ a ∧ line[ℝ, a, b] ∈ V.image f) := by
    refine OMAkst_core (fun b a : ℝ² => b ≠ a ∧ line[ℝ, a, b] ∈ V.image f)
      (fun x h => h.1 rfl) K t B ?_ hn
    refine hK.trans (Nat.mul_le_mul_left K ?_)
    refine Finset.card_le_card_of_injOn (fun p => ((g p).2, (g p).1)) ?_ hgi
    intro p hp
    have h0 := Finset.mem_image_of_mem f hp
    rw [(hg p hp).2.2.2] at h0
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(hg p hp).2.1, (hg p hp).1⟩,
      fun h => (hg p hp).2.2.1 h.symm, h0⟩
  exact ⟨A, hA, C, hC, hd, hAt, hCt, fun a ha b hb => (h a ha b hb).2⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3.H1 := by
  intro K t
  exact OMAkst_main K t
