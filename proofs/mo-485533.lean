import OMAStatements.S_mo_485533

namespace OMA.A_mo_485533

private lemma exists_jump_interval (f : ℝ → ℝ) (k : ℕ) {x a b : ℝ}
    (hx : x ∈ OMA.S_mo_485533.jumpSet f k)
    (ha : a < x ∨ (a = 0 ∧ x = 0)) (hb : x < b ∨ (b = 1 ∧ x = 1)) :
    ∃ u v : ℝ, a ≤ u ∧ u < v ∧ v ≤ b ∧ (1 : ℝ) / 2 ^ k < |f v - f u| := by
  rcases hx with ⟨hxIcc, hR | hL⟩
  · rcases hR with ⟨hx1, L, hLim, hgap⟩
    have hxb : x < b := by
      rcases hb with h | ⟨_, rfl⟩
      · exact h
      · exact absurd rfl hx1.ne
    have hax : a ≤ x := by
      rcases ha with h | ⟨rfl, rfl⟩
      · exact h.le
      · exact le_rfl
    have hε : 0 < |f x - L| - (1 : ℝ) / 2 ^ k := sub_pos.mpr hgap
    have hev1 : ∀ᶠ y in nhdsWithin x (Set.Ioi x), x < y := self_mem_nhdsWithin
    have hev2 : ∀ᶠ y in nhdsWithin x (Set.Ioi x), y < b :=
      nhdsWithin_le_nhds (Iio_mem_nhds hxb)
    have hev3 : ∀ᶠ y in nhdsWithin x (Set.Ioi x), |f y - L| < |f x - L| - (1 : ℝ) / 2 ^ k := by
      simpa [Real.dist_eq] using hLim.eventually (Metric.ball_mem_nhds L hε)
    have : (nhdsWithin x (Set.Ioi x)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨y, hxy, hyb, hyL⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨x, y, hax, hxy, hyb.le, ?_⟩
    have htri : |f x - L| ≤ |f y - f x| + |f y - L| := by
      simpa [abs_sub_comm (f y) (f x)] using abs_sub_le (f x) (f y) L
    linarith
  · rcases hL with ⟨hx0, L, hLim, hgap⟩
    have hax : a < x := by
      rcases ha with h | ⟨_, rfl⟩
      · exact h
      · exact absurd rfl hx0.ne'
    have hxb : x ≤ b := by
      rcases hb with h | ⟨rfl, rfl⟩
      · exact h.le
      · exact le_rfl
    have hε : 0 < |f x - L| - (1 : ℝ) / 2 ^ k := sub_pos.mpr hgap
    have hev1 : ∀ᶠ y in nhdsWithin x (Set.Iio x), y < x := self_mem_nhdsWithin
    have hev2 : ∀ᶠ y in nhdsWithin x (Set.Iio x), a < y :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hax)
    have hev3 : ∀ᶠ y in nhdsWithin x (Set.Iio x), |f y - L| < |f x - L| - (1 : ℝ) / 2 ^ k := by
      simpa [Real.dist_eq] using hLim.eventually (Metric.ball_mem_nhds L hε)
    have : (nhdsWithin x (Set.Iio x)).NeBot := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨y, hyx, hay, hyL⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨y, x, hay.le, hyx, hxb, ?_⟩
    have htri : |f x - L| ≤ |f x - f y| + |f y - L| := abs_sub_le (f x) (f y) L
    linarith

private lemma finset_card_le_of_subset (f : ℝ → ℝ) (K k : ℕ)
    (hvar : eVariationOn f (Set.Icc 0 1) ≤ K)
    (t : Finset ℝ) (ht : (t : Set ℝ) ⊆ OMA.S_mo_485533.jumpSet f k) :
    t.card ≤ K * 2 ^ k := by
  by_cases hm0 : t.card = 0
  · simp [hm0]
  set m := t.card
  let g : Fin m ↪o ℝ := t.orderEmbOfFin rfl
  have hg_mem : ∀ i : Fin m, g i ∈ OMA.S_mo_485533.jumpSet f k := fun i =>
    ht (Finset.orderEmbOfFin_mem t rfl i)
  let a : Fin m → ℝ := fun i =>
    if hi : (i : ℕ) = 0 then 0 else (g ⟨i.1 - 1, by omega⟩ + g i) / 2
  let b : Fin m → ℝ := fun i =>
    if hi : (i : ℕ) + 1 = m then 1 else (g i + g ⟨i.1 + 1, by omega⟩) / 2
  have ha0 : ∀ i : Fin m, 0 ≤ a i := by
    intro i
    dsimp [a]
    split_ifs with hi
    · exact le_rfl
    · have h1 : 0 ≤ g ⟨i.1 - 1, by omega⟩ := (hg_mem _).1.1
      have h2 : 0 ≤ g i := (hg_mem i).1.1
      linarith
  have hb1 : ∀ i : Fin m, b i ≤ 1 := by
    intro i
    dsimp [b]
    split_ifs with hi
    · exact le_rfl
    · have h1 : g i ≤ 1 := (hg_mem i).1.2
      have h2 : g ⟨i.1 + 1, by omega⟩ ≤ 1 := (hg_mem _).1.2
      linarith
  have ha_lt : ∀ i : Fin m, a i < g i ∨ (a i = 0 ∧ g i = 0) := by
    intro i
    dsimp [a]
    split_ifs with hi
    · rcases lt_or_eq_of_le (hg_mem i).1.1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h.symm⟩
    · left
      have hlt : g ⟨i.1 - 1, by omega⟩ < g i := by
        apply g.strictMono
        simp [Fin.lt_def]
        omega
      linarith
  have hb_gt : ∀ i : Fin m, g i < b i ∨ (b i = 1 ∧ g i = 1) := by
    intro i
    dsimp [b]
    split_ifs with hi
    · rcases lt_or_eq_of_le (hg_mem i).1.2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩
    · left
      have hlt : g i < g ⟨i.1 + 1, by omega⟩ := by
        apply g.strictMono
        simp [Fin.lt_def]
      linarith
  have hba_eq : ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m), b i = a ⟨i.1 + 1, hi⟩ := by
    intro i hi
    dsimp [a, b]
    rw [dif_neg (by omega)]
  have hwit : ∀ i : Fin m,
      ∃ u v : ℝ, a i ≤ u ∧ u < v ∧ v ≤ b i ∧ (1 : ℝ) / 2 ^ k < |f v - f u| :=
    fun i => exists_jump_interval f k (hg_mem i) (ha_lt i) (hb_gt i)
  choose u v hu_ge huv hv_le hgap using hwit
  let seq : ℕ → ℝ := fun j =>
    if hj : j / 2 < m then (if j % 2 = 0 then u ⟨j / 2, hj⟩ else v ⟨j / 2, hj⟩) else 1
  have hseq_mono : Monotone seq := by
    refine monotone_nat_of_le_succ fun j => ?_
    by_cases hj : j / 2 < m
    · by_cases heven : j % 2 = 0
      · have hj1 : (j + 1) / 2 = j / 2 := by omega
        have hodd1 : (j + 1) % 2 ≠ 0 := by omega
        have hj1_lt : (j + 1) / 2 < m := hj1 ▸ hj
        simp only [seq, dif_pos hj, dif_pos hj1_lt, if_pos heven, if_neg hodd1]
        have heq : (⟨(j + 1) / 2, hj1_lt⟩ : Fin m) = ⟨j / 2, hj⟩ := by ext; exact hj1
        rw [heq]
        exact (huv ⟨j / 2, hj⟩).le
      · have hj1 : (j + 1) / 2 = j / 2 + 1 := by omega
        have heven1 : (j + 1) % 2 = 0 := by omega
        simp only [seq, dif_pos hj, if_neg heven]
        by_cases hnext : (j + 1) / 2 < m
        · simp only [dif_pos hnext, if_pos heven1]
          have hj_next : j / 2 + 1 < m := hj1 ▸ hnext
          have h1 : v ⟨j / 2, hj⟩ ≤ b ⟨j / 2, hj⟩ := hv_le _
          have h2 : b ⟨j / 2, hj⟩ = a ⟨j / 2 + 1, hj_next⟩ := hba_eq ⟨j / 2, hj⟩ hj_next
          have h3 : a ⟨j / 2 + 1, hj_next⟩ ≤ u ⟨j / 2 + 1, hj_next⟩ := hu_ge _
          have heq : (⟨(j + 1) / 2, hnext⟩ : Fin m) = ⟨j / 2 + 1, hj_next⟩ := by
            ext; exact hj1
          rw [heq]
          linarith
        · simp only [dif_neg hnext]
          exact (hv_le ⟨j / 2, hj⟩).trans (hb1 ⟨j / 2, hj⟩)
    · have hj1 : ¬ (j + 1) / 2 < m := by omega
      simp only [seq, dif_neg hj, dif_neg hj1, le_rfl]
  have hseq_mem : ∀ j : ℕ, seq j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    by_cases hj : j / 2 < m
    · by_cases heven : j % 2 = 0
      · simp only [seq, dif_pos hj, if_pos heven]
        exact ⟨le_trans (ha0 _) (hu_ge _), le_trans (le_of_lt (huv _)) (le_trans (hv_le _) (hb1 _))⟩
      · simp only [seq, dif_pos hj, if_neg heven]
        exact ⟨le_trans (ha0 _) (le_trans (hu_ge _) (le_of_lt (huv _))), le_trans (hv_le _) (hb1 _)⟩
    · simp only [seq, dif_neg hj, Set.mem_Icc, zero_le_one, le_rfl, and_self]
  have hsum_le : ∑ j ∈ Finset.range (2 * m), edist (f (seq (j + 1))) (f (seq j)) ≤ K :=
    (eVariationOn.sum_le hseq_mono hseq_mem).trans hvar
  have heven_sub : (Finset.range m).image (fun i => 2 * i) ⊆ Finset.range (2 * m) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢
    omega
  have hsum_even :
      ∑ i ∈ Finset.range m, edist (f (seq (2 * i + 1))) (f (seq (2 * i))) ≤
        ∑ j ∈ Finset.range (2 * m), edist (f (seq (j + 1))) (f (seq j)) := by
    calc
      ∑ i ∈ Finset.range m, edist (f (seq (2 * i + 1))) (f (seq (2 * i)))
          = ∑ j ∈ (Finset.range m).image (fun i => 2 * i),
              edist (f (seq (j + 1))) (f (seq j)) := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            dsimp at hxy
            omega
      _ ≤ ∑ j ∈ Finset.range (2 * m), edist (f (seq (j + 1))) (f (seq j)) :=
          Finset.sum_le_sum_of_subset heven_sub
  have hterm_ge : ∀ i ∈ Finset.range m,
      ENNReal.ofReal ((1 : ℝ) / 2 ^ k) ≤ edist (f (seq (2 * i + 1))) (f (seq (2 * i))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : (2 * i) / 2 < m := by omega
    have h2 : (2 * i + 1) / 2 < m := by omega
    have hmod0 : (2 * i) % 2 = 0 := by omega
    have hmod1 : (2 * i + 1) % 2 ≠ 0 := by omega
    have heq1 : (⟨(2 * i + 1) / 2, h2⟩ : Fin m) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
    have heq0 : (⟨(2 * i) / 2, h1⟩ : Fin m) = ⟨i, hi⟩ := Fin.ext (by simp)
    simp only [seq, dif_pos h1, dif_pos h2, if_pos hmod0, if_neg hmod1, heq1, heq0]
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hgap ⟨i, hi⟩).le
  have hlower : (m : ENNReal) * ENNReal.ofReal ((1 : ℝ) / 2 ^ k) ≤ K := by
    calc
      (m : ENNReal) * ENNReal.ofReal ((1 : ℝ) / 2 ^ k)
          = ∑ _i ∈ Finset.range m, ENNReal.ofReal ((1 : ℝ) / 2 ^ k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range m, edist (f (seq (2 * i + 1))) (f (seq (2 * i))) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ K := hsum_even.trans hsum_le
  have hreal : (m : ℝ) * ((1 : ℝ) / 2 ^ k) ≤ (K : ℝ) := by
    have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top K) hlower
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 ^ k)] using hto
  have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
  have hmul : (m : ℝ) ≤ (K : ℝ) * 2 ^ k := by
    calc
      (m : ℝ) = ((m : ℝ) * (1 / 2 ^ k)) * 2 ^ k := by field_simp
      _ ≤ (K : ℝ) * 2 ^ k := mul_le_mul_of_nonneg_right hreal h2k_pos.le
  exact_mod_cast hmul

private lemma indicator_variation_le (ε : ℝ) :
    eVariationOn (Set.indicator (Set.Icc (1 / 2 : ℝ) (1 / 2 + ε)) (fun _ => (5 / 4 : ℝ)))
      (Set.Icc 0 1) ≤ (3 : ℕ) := by
  let f := Set.indicator (Set.Icc (1 / 2 : ℝ) (1 / 2 + ε)) (fun _ => (5 / 4 : ℝ))
  have hsum_le : ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u →
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤ ENNReal.ofReal (5 / 2) := by
    intro n u hu
    let A := (Finset.range n).filter (fun i => u i < 1 / 2 ∧ 1 / 2 ≤ u (i + 1))
    let B := (Finset.range n).filter (fun i => u i ≤ 1 / 2 + ε ∧ 1 / 2 + ε < u (i + 1))
    have hA_card : A.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      rw [Finset.mem_filter] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have := hu (Nat.succ_le_of_lt hij)
        linarith [hi.2.2, hj.2.1]
      · have := hu (Nat.succ_le_of_lt hji)
        linarith [hj.2.2, hi.2.1]
    have hB_card : B.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      rw [Finset.mem_filter] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have := hu (Nat.succ_le_of_lt hij)
        linarith [hi.2.2, hj.2.1]
      · have := hu (Nat.succ_le_of_lt hji)
        linarith [hj.2.2, hi.2.1]
    have hzero_out : ∀ i ∈ Finset.range n, i ∉ A ∪ B →
        edist (f (u (i + 1))) (f (u i)) = 0 := by
      intro i hi hnot
      rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hnot
      have h1 : ¬ (u i < 1 / 2 ∧ 1 / 2 ≤ u (i + 1)) := fun h => hnot.1 ⟨hi, h⟩
      have h2 : ¬ (u i ≤ 1 / 2 + ε ∧ 1 / 2 + ε < u (i + 1)) := fun h => hnot.2 ⟨hi, h⟩
      have hle : u i ≤ u (i + 1) := hu i.le_succ
      have heq : f (u (i + 1)) = f (u i) := by
        dsimp [f]
        by_cases hmem1 : u i ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε)
        · by_cases hmem2 : u (i + 1) ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε)
          · rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
          · exfalso
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem2
            rcases hmem2 with hlt | hgt
            · linarith [hmem1.1]
            · exact h2 ⟨hmem1.2, hgt⟩
        · by_cases hmem2 : u (i + 1) ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε)
          · exfalso
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem1
            rcases hmem1 with hlt | hgt
            · exact h1 ⟨hlt, hmem2.1⟩
            · linarith [hmem2.2]
          · rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2]
      rw [heq, edist_self]
    have hbound_each : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤ ENNReal.ofReal (5 / 4) := by
      intro i
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      dsimp [f]
      by_cases h1 : u (i + 1) ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε) <;>
        by_cases h2 : u i ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; norm_num
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; norm_num
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; norm_num
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; norm_num
    calc
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
          = ∑ i ∈ A ∪ B, edist (f (u (i + 1))) (f (u i)) := by
            symm
            refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _)) fun i hi hnot => hzero_out i hi hnot
      _ ≤ ∑ _i ∈ A ∪ B, ENNReal.ofReal (5 / 4) :=
          Finset.sum_le_sum fun i _ => hbound_each i
      _ = ((A ∪ B).card : ENNReal) * ENNReal.ofReal (5 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℕ) : ENNReal) * ENNReal.ofReal (5 / 4) := by
          have hcard2 : (A ∪ B).card ≤ 2 := (Finset.card_union_le A B).trans (by omega)
          gcongr
      _ = ENNReal.ofReal (5 / 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  refine le_trans (iSup_le fun p => hsum_le p.1 p.2.1 p.2.2.1) ?_
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  norm_num

end OMA.A_mo_485533

theorem OMA.solution : type_of% @OMA.S_mo_485533.main := by
  refine ⟨?_, ?_⟩
  · intro f K k hvar
    have hfin : (OMA.S_mo_485533.jumpSet f k).Finite := by
      by_contra hinf
      obtain ⟨t, ht_sub, ht_card⟩ :=
        Set.Infinite.exists_subset_card_eq hinf (K * 2 ^ k + 1)
      have hle := OMA.A_mo_485533.finset_card_le_of_subset f K k hvar t ht_sub
      omega
    have hncard : (OMA.S_mo_485533.jumpSet f k).ncard ≤ K * 2 ^ k := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact OMA.A_mo_485533.finset_card_le_of_subset f K k hvar hfin.toFinset
        (by simp [Set.Finite.coe_toFinset])
    refine ⟨hfin, hncard, ?_⟩
    let S := hfin.toFinset
    by_cases hne : S.offDiag.Nonempty
    · let diffs := S.offDiag.image (fun p => |p.1 - p.2|)
      have hdiffs_ne : diffs.Nonempty := hne.image _
      let m := diffs.min' hdiffs_ne
      have hm_pos : 0 < m := by
        rw [Finset.lt_min'_iff]
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
      refine ⟨m / 2, half_pos hm_pos, fun x hx y hy hxy => ?_⟩
      have hxS : x ∈ S := (Set.Finite.mem_toFinset hfin).mpr hx
      have hyS : y ∈ S := (Set.Finite.mem_toFinset hfin).mpr hy
      have hmem_off : (x, y) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hxS, hyS, hxy⟩
      have hle : m ≤ |x - y| := Finset.min'_le diffs _ (Finset.mem_image_of_mem _ hmem_off)
      linarith
    · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
      exfalso
      apply hne
      exact ⟨(x, y), Finset.mem_offDiag.mpr
        ⟨(Set.Finite.mem_toFinset hfin).mpr hx, (Set.Finite.mem_toFinset hfin).mpr hy, hxy⟩⟩
  · intro K hK3 k ⟨δ, hδ0, hsep⟩
    let ε : ℝ := min (1 / 4) (δ / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ0)
    have hε_le : ε ≤ 1 / 4 := min_le_left _ _
    have hε_lt : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ0)
    let f : ℝ → ℝ := Set.indicator (Set.Icc (1 / 2 : ℝ) (1 / 2 + ε)) (fun _ => (5 / 4 : ℝ))
    have hvar : eVariationOn f (Set.Icc 0 1) ≤ K :=
      (OMA.A_mo_485533.indicator_variation_le ε).trans
        (by exact_mod_cast hK3)
    have h2k_le : (1 : ℝ) / 2 ^ k ≤ 1 := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      exact div_le_one_of_le₀ this (by positivity)
    have hx_mem : (1 / 2 : ℝ) ∈ OMA.S_mo_485533.jumpSet f k := by
      refine ⟨⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, 0, ?_, ?_⟩⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_not : t ∉ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε) := fun h => by
          rw [Set.mem_Icc] at h
          linarith [Set.mem_Iio.mp ht]
        dsimp [f]
        rw [Set.indicator_of_notMem ht_not]
      · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε) := ⟨le_rfl, by linarith⟩
        dsimp [f]
        rw [Set.indicator_of_mem hmem, sub_zero, abs_of_pos (by norm_num)]
        linarith
    have hy_mem : (1 / 2 + ε) ∈ OMA.S_mo_485533.jumpSet f k := by
      refine ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, 0, ?_, ?_⟩⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_not : t ∉ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε) := fun h => by
          rw [Set.mem_Icc] at h
          linarith [Set.mem_Ioi.mp ht]
        dsimp [f]
        rw [Set.indicator_of_notMem ht_not]
      · have hmem : (1 / 2 + ε) ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + ε) := ⟨by linarith, le_rfl⟩
        dsimp [f]
        rw [Set.indicator_of_mem hmem, sub_zero, abs_of_pos (by norm_num)]
        linarith
    have hdist := hsep f hvar (1 / 2) hx_mem (1 / 2 + ε) hy_mem (by linarith)
    have habs : |(1 / 2 : ℝ) - (1 / 2 + ε)| = ε := by
      rw [show (1 / 2 : ℝ) - (1 / 2 + ε) = -ε by ring, abs_neg, abs_of_pos hε_pos]
    linarith
