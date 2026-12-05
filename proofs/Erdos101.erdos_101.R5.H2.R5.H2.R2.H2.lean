import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R2

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R2
-- Credit: @tarnhold

open EuclideanGeometry
open scoped Classical

private lemma exists_inj_proj (V : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) (V : Set ℝ²) := by
  classical
  let Bad : Finset ℝ := V.offDiag.image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, _, ht⟩ := Set.infinite_univ.exists_notMem_finset Bad
  refine ⟨t, fun p hp q hq heq => ?_⟩
  by_contra hpq
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by dsimp only at heq; rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have htval : t = -(p 0 - q 0) / (p 1 - q 1) := by
      apply (eq_div_iff hne).mpr
      linarith
    apply ht
    rw [htval]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩

private lemma four_points_of_mem {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (V.filter (fun p => p ∈ L)).card = 4 := by
  have heq : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
    ext p
    simp [and_comm]
  have h1 := hL.2
  rw [← heq, Set.ncard_coe_finset] at h1
  exact h1

private lemma line_eq_of_mem_mem_ne {V : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (hL1 : L1 ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hL2 : L2 ∈ linesWithPointsFor 4 (V : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := hL1
  obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := hL2
  have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2.H2 := by
  classical
  intro δ hδ
  let K : ℕ := Nat.ceil (4 / δ) + 1
  have hKpos : 0 < K := by dsimp [K]; omega
  have hKge : 4 / δ ≤ (K : ℝ) := by
    have h1 : (Nat.ceil (4 / δ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ K)
    exact (Nat.le_ceil _).trans h1
  let κ : ℝ := δ / (8 * (K : ℝ) ^ 4)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ, 4 * K, ?_⟩
  intro V S A hVge hSV hAcard hA
  obtain ⟨t, hxinj⟩ := exists_inj_proj V
  let x : ℝ² → ℝ := fun p => p 0 + t * p 1
  let n : ℕ := V.card
  have hn_pos : 0 < n := by omega
  have hn_ge : 4 * K ≤ n := hVge
  let e : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => V.filter (fun p => p ∈ L)
  have he_mem : ∀ L ∈ A, e L ⊆ V ∧ (e L).card = 4 ∧ ∃ p ∈ S, p ∈ e L := by
    intro L hL
    obtain ⟨hfour, p, hpS, hpL⟩ := hA L hL
    exact ⟨Finset.filter_subset _ _, four_points_of_mem hfour, p, hpS,
      Finset.mem_filter.mpr ⟨hSV hpS, hpL⟩⟩
  have he_lin : ∀ L1 ∈ A, ∀ L2 ∈ A, ∀ p ∈ e L1, ∀ q ∈ e L1,
      p ≠ q → p ∈ e L2 → q ∈ e L2 → L1 = L2 := by
    intro L1 hL1 L2 hL2 p hp1 q hq1 hpq hp2 hq2
    exact line_eq_of_mem_mem_ne (hA L1 hL1).1 (hA L2 hL2).1 hpq
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2
  let L : List ℝ := (V.image x).sort (· ≤ ·)
  have hLlen : L.length = n := by
    rw [Finset.length_sort, Finset.card_image_of_injOn hxinj]
  have hLmem : ∀ p ∈ V, x p ∈ L := fun p hp =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem x hp)
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (V.image x) (· ≤ ·)
  let pos : ℝ² → ℕ := fun p => L.idxOf (x p)
  have hpos_lt : ∀ p ∈ V, pos p < n := by
    intro p hp
    rw [← hLlen]
    exact List.idxOf_lt_length_of_mem (hLmem p hp)
  have hpos_get : ∀ p (hp : p ∈ V), L[pos p]'(by rw [hLlen]; exact hpos_lt p hp) = x p := by
    intro p hp
    exact List.getElem_idxOf (by rw [hLlen]; exact hpos_lt p hp)
  have hpos_lt_imp_x_lt : ∀ p ∈ V, ∀ q ∈ V, pos p < pos q → x p < x q := by
    intro p hp q hq hlt
    have hpw := List.pairwise_iff_getElem.mp hLsorted (pos p) (pos q)
      (by rw [hLlen]; exact hpos_lt p hp) (by rw [hLlen]; exact hpos_lt q hq) hlt
    rw [hpos_get p hp, hpos_get q hq] at hpw
    have hpq : p ≠ q := by intro h; subst h; omega
    have hxne : x p ≠ x q := fun hx => hpq (hxinj hp hq hx)
    exact lt_of_le_of_ne hpw hxne
  let blk : ℝ² → Fin K := fun p =>
    if h : p ∈ V then ⟨(pos p * K) / n, by
      have hp := hpos_lt p h
      have h1 : pos p * K < n * K := Nat.mul_lt_mul_of_pos_right hp hKpos
      exact Nat.div_lt_of_lt_mul h1⟩
    else ⟨0, hKpos⟩
  let block : Fin K → Finset ℝ² := fun c => V.filter (fun p => blk p = c)
  have hblk_lt : ∀ c1 c2 : Fin K, c1 < c2 → ∀ p ∈ block c1, ∀ q ∈ block c2, x p < x q := by
    intro c1 c2 hc p hp q hq
    obtain ⟨hpV, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqV, hqc⟩ := Finset.mem_filter.mp hq
    have hpv : (pos p * K) / n = c1.val := by
      have := congrArg Fin.val hpc
      simpa [blk, hpV] using this
    have hqv : (pos q * K) / n = c2.val := by
      have := congrArg Fin.val hqc
      simpa [blk, hqV] using this
    have hdivlt : (pos p * K) / n < (pos q * K) / n := by rw [hpv, hqv]; exact hc
    have hposlt : pos p < pos q := by
      by_contra hge
      have hle : pos q * K ≤ pos p * K := Nat.mul_le_mul_right K (by omega)
      have := Nat.div_le_div_right (c := n) hle
      omega
    exact hpos_lt_imp_x_lt p hpV q hqV hposlt
  have hblock_card : ∀ c : Fin K, (block c).card ≤ n / K + 1 := by
    intro c
    let lo : ℕ := (c.val * n + K - 1) / K
    have hsub : (block c).image pos ⊆ Finset.Ico lo (lo + (n / K + 1)) := by
      intro idx hidx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hidx
      obtain ⟨hpV, hpc⟩ := Finset.mem_filter.mp hp
      have hpv : (pos p * K) / n = c.val := by
        have := congrArg Fin.val hpc
        simpa [blk, hpV] using this
      have hlo_mul : c.val * n ≤ pos p * K := by
        have := Nat.mul_div_le (pos p * K) n
        rw [hpv, mul_comm] at this
        exact this
      have hhi_mul : pos p * K < (c.val + 1) * n := by
        have h1 : (pos p * K) / n < c.val + 1 := by omega
        exact Nat.lt_mul_of_div_lt h1 hn_pos
      have hlo_le : lo ≤ pos p := by
        dsimp [lo]
        rw [Nat.div_le_iff_le_mul_add_pred hKpos]
        rw [mul_comm K (pos p)]
        omega
      have hhi_lt : pos p < lo + (n / K + 1) := by
        have hlo_bound : c.val * n ≤ lo * K := by
          dsimp [lo]
          have hdiv : (c.val * n + K - 1) / K * K + (c.val * n + K - 1) % K = c.val * n + K - 1 := by
            rw [mul_comm]
            exact Nat.div_add_mod (c.val * n + K - 1) K
          have hmod := Nat.mod_lt (c.val * n + K - 1) hKpos
          omega
        have hndiv : n < (n / K + 1) * K := by
          have hdiv := Nat.div_add_mod n K
          have hmod := Nat.mod_lt n hKpos
          nlinarith
        have : pos p * K < (lo + (n / K + 1)) * K := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right this
      exact Finset.mem_Ico.mpr ⟨hlo_le, hhi_lt⟩
    have hinj : Set.InjOn pos (block c : Set ℝ²) := by
      intro p hp q hq heq
      have hpV := (Finset.mem_filter.mp hp).1
      have hqV := (Finset.mem_filter.mp hq).1
      have h1 := hpos_get p hpV
      have h2 := hpos_get q hqV
      have hx : x p = x q := by
        rw [← h1, ← h2]
        congr 1
      exact hxinj hpV hqV hx
    calc
      (block c).card = ((block c).image pos).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico lo (lo + (n / K + 1))).card := Finset.card_le_card hsub
      _ = n / K + 1 := by simp
  let Bad : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun l => ∃ p ∈ e l, ∃ q ∈ e l, p ≠ q ∧ blk p = blk q)
  have hBad_le : Bad.card ≤ K * ((n / K + 1) * (n / K)) := by
    let Pairs : Finset (ℝ² × ℝ²) := Finset.univ.biUnion (fun c : Fin K => (block c).offDiag)
    have hPairs_card : Pairs.card ≤ K * ((n / K + 1) * (n / K)) := by
      calc
        Pairs.card ≤ ∑ c : Fin K, (block c).offDiag.card := Finset.card_biUnion_le
        _ ≤ ∑ _c : Fin K, (n / K + 1) * (n / K) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.offDiag_card]
          have hbc := hblock_card c
          have h1 : (block c).card * (block c).card - (block c).card =
              (block c).card * ((block c).card - 1) := by
            cases h : (block c).card with
            | zero => simp
            | succ m => simp [Nat.mul_succ, Nat.add_sub_cancel]
          rw [h1]
          exact Nat.mul_le_mul hbc (Nat.sub_le_of_le_add hbc)
        _ = K * ((n / K + 1) * (n / K)) := by simp
    have hBad_inj : Bad.card ≤ Pairs.card := by
      let wit : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun l =>
        if h : ∃ p ∈ e l, ∃ q ∈ e l, p ≠ q ∧ blk p = blk q then
          let p := Classical.choose h
          let hq := Classical.choose_spec h
          let q := Classical.choose hq.2
          (p, q)
        else (0, 0)
      refine Finset.card_le_card_of_injOn wit ?_ ?_
      · intro l hl
        obtain ⟨hlA, hbad⟩ := Finset.mem_filter.mp hl
        have hwit : wit l = (Classical.choose hbad, Classical.choose (Classical.choose_spec hbad).2) := by
          dsimp [wit]; rw [dif_pos hbad]
        rw [hwit]
        set p := Classical.choose hbad
        have hp_spec := Classical.choose_spec hbad
        set q := Classical.choose hp_spec.2
        have hq_spec := Classical.choose_spec hp_spec.2
        have hpV : p ∈ V := (he_mem l hlA).1 hp_spec.1
        have hqV : q ∈ V := (he_mem l hlA).1 hq_spec.1
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨blk p, Finset.mem_univ _, ?_⟩)
        exact Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨hpV, rfl⟩,
           Finset.mem_filter.mpr ⟨hqV, hq_spec.2.2.symm⟩,
           hq_spec.2.1⟩
      · intro l1 hl1 l2 hl2 heq
        obtain ⟨hl1A, hbad1⟩ := Finset.mem_filter.mp hl1
        obtain ⟨hl2A, hbad2⟩ := Finset.mem_filter.mp hl2
        have hwit1 : wit l1 = (Classical.choose hbad1, Classical.choose (Classical.choose_spec hbad1).2) := by
          dsimp [wit]; rw [dif_pos hbad1]
        have hwit2 : wit l2 = (Classical.choose hbad2, Classical.choose (Classical.choose_spec hbad2).2) := by
          dsimp [wit]; rw [dif_pos hbad2]
        rw [hwit1, hwit2] at heq
        have hp1 := (Classical.choose_spec hbad1).1
        have hq1 := (Classical.choose_spec (Classical.choose_spec hbad1).2).1
        have hne1 := (Classical.choose_spec (Classical.choose_spec hbad1).2).2.1
        have hp2 := (Classical.choose_spec hbad2).1
        have hq2 := (Classical.choose_spec (Classical.choose_spec hbad2).2).1
        have heq1 : Classical.choose hbad1 = Classical.choose hbad2 := congrArg Prod.fst heq
        have heq2 : Classical.choose (Classical.choose_spec hbad1).2 =
            Classical.choose (Classical.choose_spec hbad2).2 := congrArg Prod.snd heq
        rw [← heq1] at hp2
        rw [← heq2] at hq2
        exact he_lin l1 hl1A l2 hl2A _ hp1 _ hq1 hne1 hp2 hq2
    exact hBad_inj.trans hPairs_card
  have hBad_real : (Bad.card : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
    have hq_ge4 : 4 ≤ n / K := (Nat.le_div_iff_mul_le hKpos).mpr hn_ge
    have hq_le : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))]
      exact_mod_cast Nat.div_mul_le_self n K
    have h1 : (((n / K + 1) : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * ((n / K : ℕ) : ℝ) := by
      push_cast
      have : (4 : ℝ) ≤ ((n / K : ℕ) : ℝ) := by exact_mod_cast hq_ge4
      linarith
    have h2 : (K : ℝ) * (((n / K + 1 : ℕ) : ℝ) * ((n / K : ℕ) : ℝ)) ≤
        (5 / 4 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) := by
      have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
      calc
        (K : ℝ) * (((n / K + 1 : ℕ) : ℝ) * ((n / K : ℕ) : ℝ))
            ≤ (K : ℝ) * (((5 / 4 : ℝ) * ((n / K : ℕ) : ℝ)) * ((n / K : ℕ) : ℝ)) := by gcongr
        _ ≤ (K : ℝ) * (((5 / 4 : ℝ) * ((n : ℝ) / (K : ℝ))) * ((n : ℝ) / (K : ℝ))) := by gcongr
        _ = (5 / 4 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) := by field_simp
    have h3 : (5 / 4 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
      have hinv : 1 / (K : ℝ) ≤ δ / 4 := by
        rw [div_le_div_iff₀ hKposR (by norm_num : (0 : ℝ) < 4)]
        have h4 : 4 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp hKge
        linarith
      have : (5 / 4 : ℝ) * (n : ℝ) ^ 2 * (1 / (K : ℝ)) ≤ (5 / 4 : ℝ) * (n : ℝ) ^ 2 * (δ / 4) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      have hring1 : (5 / 4 : ℝ) * (n : ℝ) ^ 2 / (K : ℝ) = (5 / 4 : ℝ) * (n : ℝ) ^ 2 * (1 / (K : ℝ)) := by ring
      rw [hring1]
      nlinarith
    have hBadR : (Bad.card : ℝ) ≤ (K : ℝ) * (((n / K + 1 : ℕ) : ℝ) * ((n / K : ℕ) : ℝ)) := by
      exact_mod_cast hBad_le
    exact hBadR.trans (h2.trans h3)
  let Good : Finset (AffineSubspace ℝ ℝ²) := A \ Bad
  have hGood_real : (δ / 2) * (n : ℝ) ^ 2 ≤ (Good.card : ℝ) := by
    have hnat : A.card ≤ Good.card + Bad.card := by
      have hsub : A ⊆ Good ∪ Bad := by
        intro l hl
        by_cases h : l ∈ Bad
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR : (A.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hnat
    linarith
  let Tag := (Fin 4 → Fin K) × Fin 4
  let Bucket : Tag → Finset (AffineSubspace ℝ ℝ²) := fun ⟨c, j⟩ =>
    Good.filter (fun l =>
      (∀ i1 i2 : Fin 4, i1 < i2 → c i1 < c i2) ∧
      (∀ i : Fin 4, ∃ p ∈ block (c i), p ∈ e l) ∧
      (∃ p ∈ block (c j) ∩ S, p ∈ e l))
  have hcover : Good ⊆ Finset.univ.biUnion Bucket := by
    intro l hl
    obtain ⟨hlA, hlnotB⟩ := Finset.mem_sdiff.mp hl
    have hblkinj : Set.InjOn blk (e l : Set ℝ²) := by
      intro p hp q hq heq
      by_contra hne
      exact hlnotB (Finset.mem_filter.mpr ⟨hlA, p, hp, q, hq, hne, heq⟩)
    let Cset : Finset (Fin K) := (e l).image blk
    have hCcard : Cset.card = 4 := by
      rw [Finset.card_image_of_injOn hblkinj, (he_mem l hlA).2.1]
    let cList : List (Fin K) := Cset.sort (· ≤ ·)
    have hcLen : cList.length = 4 := by rw [Finset.length_sort, hCcard]
    have hcSorted : cList.Pairwise (· < ·) := by
      have hpw := Finset.pairwise_sort Cset (· ≤ ·)
      have hnd := Cset.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hpw ⊢
      intro i1 i2 h1 h2 hlt
      have hle := hpw i1 i2 h1 h2 hlt
      have hne : cList[i1] ≠ cList[i2] := fun h => (ne_of_lt hlt) ((hnd.getElem_inj_iff).mp h)
      exact lt_of_le_of_ne hle hne
    let c : Fin 4 → Fin K := fun i => cList[i.val]'(by omega)
    have hc_strict : ∀ i1 i2 : Fin 4, i1 < i2 → c i1 < c i2 := fun i1 i2 hlt =>
      List.pairwise_iff_getElem.mp hcSorted i1.val i2.val (by omega) (by omega) hlt
    have hc_hit : ∀ i : Fin 4, ∃ p ∈ block (c i), p ∈ e l := by
      intro i
      have hmem : c i ∈ Cset := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      obtain ⟨p, hpe, hpb⟩ := Finset.mem_image.mp hmem
      exact ⟨p, Finset.mem_filter.mpr ⟨(he_mem l hlA).1 hpe, hpb⟩, hpe⟩
    obtain ⟨pS, hpS, hpSe⟩ := (he_mem l hlA).2.2
    have hpSc : blk pS ∈ cList := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨pS, hpSe, rfl⟩)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpSc
    let j : Fin 4 := ⟨idx, by omega⟩
    have hj_eq : c j = blk pS := hget
    refine Finset.mem_biUnion.mpr ⟨(c, j), Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨hl, hc_strict, hc_hit, ?_⟩
    exact ⟨pS, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(he_mem l hlA).1 hpSe, hj_eq.symm⟩, hpS⟩, hpSe⟩
  have hTag_card : Fintype.card Tag = 4 * K ^ 4 := by
    simp [Tag, mul_comm]
  have hTag_ne : (Finset.univ : Finset Tag).Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨⟨c, j⟩, _, hbd⟩ : ∃ tag ∈ (Finset.univ : Finset Tag),
      κ * (n : ℝ) ^ 2 ≤ ((Bucket tag).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ tag : Tag, ((Bucket tag).card : ℝ)) < ∑ _tag : Tag, κ * (n : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hTag_ne fun tag htag => hno tag htag
    rw [Finset.sum_const, Finset.card_univ, hTag_card, nsmul_eq_mul] at hlt
    have hsum_ge : (Good.card : ℝ) ≤ ∑ tag : Tag, ((Bucket tag).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hring : ((4 * K ^ 4 : ℕ) : ℝ) * (κ * (n : ℝ) ^ 2) = (δ / 2) * (n : ℝ) ^ 2 := by
      dsimp [κ]
      push_cast
      have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
      field_simp
      ring
    linarith
  have hGne : (Bucket (c, j)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hbd
    have hpos : 0 < κ * (n : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨l0, hl0⟩ := hGne
  have hc_strict : ∀ i1 i2 : Fin 4, i1 < i2 → c i1 < c i2 := (Finset.mem_filter.mp hl0).2.1
  let X : Fin 4 → Finset ℝ² := fun i => if i = j then block (c i) ∩ S else block (c i)
  refine ⟨t, X, j, ?_, ?_, ?_, Bucket (c, j), ?_, hbd, ?_⟩
  · intro i
    dsimp [X]
    split_ifs
    · exact Finset.inter_subset_left.trans (Finset.filter_subset _ _)
    · exact Finset.filter_subset _ _
  · dsimp [X]
    rw [if_pos rfl]
    exact Finset.inter_subset_right
  · intro i1 i2 hlt p hp q hq
    have hp' : p ∈ block (c i1) := by
      dsimp [X] at hp; split_ifs at hp
      · exact (Finset.mem_inter.mp hp).1
      · exact hp
    have hq' : q ∈ block (c i2) := by
      dsimp [X] at hq; split_ifs at hq
      · exact (Finset.mem_inter.mp hq).1
      · exact hq
    exact hblk_lt (c i1) (c i2) (hc_strict i1 i2 hlt) p hp' q hq'
  · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  · intro l hl i
    have hspec := (Finset.mem_filter.mp hl).2
    dsimp [X]
    split_ifs with hij
    · subst hij
      obtain ⟨p, hpX, hpe⟩ := hspec.2.2
      exact ⟨p, hpX, (Finset.mem_filter.mp hpe).2⟩
    · obtain ⟨p, hpX, hpe⟩ := hspec.2.1 i
      exact ⟨p, hpX, (Finset.mem_filter.mp hpe).2⟩
