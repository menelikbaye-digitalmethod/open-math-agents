import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R3.H3.R1
-- Uses: #253825
-- Proves 16 ≤ B.card (closing C = 0) and 16 * G.card ≤ (T \ B).card ^ 2 (via the 4 disjoint
-- anchor-row classes U 0, U 1, U 2, U 3 ⊆ T \ B), which forces 17 ≤ s for all n ≥ 1
-- (closing all 0 < s ≤ 16 unconditionally). Splits the remaining regime (17 ≤ s, 1 ≤ C)
-- into sparse high-degree core (2 * Vhi.card ≤ V.card) vs dense high-degree core (V.card < 2 * Vhi.card).

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma anchor_card_ge_16 {s n : ℕ} (hn : 1 ≤ n)
    {T B : Finset ℝ²}
    {W : ℝ² → Finset ℝ²} {χ : ℝ² → Fin 4 × Fin 4}
    {G : Finset (AffineSubspace ℝ ℝ²)} (hGcard : n ^ 2 ≤ s * G.card)
    (hW : ∀ p ∈ T, p ∉ B → W p ⊆ B)
    (hG : ∀ L ∈ G, (∀ p ∈ T, p ∈ L → p ∉ B) ∧
      ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
        ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) :
    16 ≤ B.card := by
  have hGne : G.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hcard0 : G.card = 0 := by omega
    rw [hcard0, mul_zero] at hGcard
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    omega
  obtain ⟨L, hL⟩ := hGne
  obtain ⟨hLnotB, pts, hpts⟩ := hG L hL
  have hex : ∀ ij : Fin 4 × Fin 4, ∃ a ∈ B, χ a = ij := by
    intro ⟨i, j⟩
    obtain ⟨hpiT, hpiL, hcolor⟩ := hpts i
    obtain ⟨a, haW, haχ⟩ := hcolor j
    have haB : a ∈ B := hW (pts i) hpiT (hLnotB (pts i) hpiT hpiL) haW
    exact ⟨a, haB, haχ⟩
  choose f hfB hfχ using hex
  have hinj : Function.Injective f := by
    intro x y hxy
    rw [← hfχ x, ← hfχ y, hxy]
  have hsub : Finset.univ.image f ⊆ B := by
    intro a ha
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp ha
    exact hfB ij
  have hcard : (Finset.univ.image f).card = 16 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  calc 16 = (Finset.univ.image f).card := hcard.symm
    _ ≤ B.card := Finset.card_le_card hsub

private lemma row_color_unique {W : Finset ℝ²} {χ : ℝ² → Fin 4 × Fin 4} {i k : Fin 4}
    (hWcard : W.card = 4)
    (hi : ∀ j : Fin 4, ∃ a ∈ W, χ a = (i, j))
    (hk : ∀ j : Fin 4, ∃ a ∈ W, χ a = (k, j)) :
    i = k := by
  have hsub : Finset.univ.image (fun j : Fin 4 => (i, j)) ⊆ W.image χ := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, haW, haχ⟩ := hi j
    exact Finset.mem_image.mpr ⟨a, haW, haχ⟩
  have hcard_img : (Finset.univ.image (fun j : Fin 4 => (i, j))).card = 4 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact (Prod.mk.inj hxy).2
  have hcard_le : (W.image χ).card ≤ 4 := le_trans Finset.card_image_le (le_of_eq hWcard)
  have heq : Finset.univ.image (fun j : Fin 4 => (i, j)) = W.image χ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨a, haW, haχ⟩ := hk 0
  have hmem : (k, (0 : Fin 4)) ∈ Finset.univ.image (fun j : Fin 4 => (i, j)) := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨a, haW, haχ⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  exact (Prod.mk.inj hj).1

private lemma sixteen_card_le_sq {T B : Finset ℝ²}
    {W : ℝ² → Finset ℝ²} {χ : ℝ² → Fin 4 × Fin 4}
    {G : Finset (AffineSubspace ℝ ℝ²)}
    (hWcard : ∀ p ∈ T, p ∉ B → (W p).card = 4)
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ p ∈ T, p ∈ L → p ∉ B) ∧
      ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
        ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) :
    16 * G.card ≤ (T \ B).card ^ 2 := by
  let U : Fin 4 → Finset ℝ² := fun i =>
    (T \ B).filter (fun p => ∀ j : Fin 4, ∃ a ∈ W p, χ a = (i, j))
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin 4)) U := by
    intro i _ k _ hik
    apply Finset.disjoint_left.mpr
    intro p hpi hpk
    have hpTB := (Finset.mem_filter.mp hpi).1
    have hpT := (Finset.mem_sdiff.mp hpTB).1
    have hpB := (Finset.mem_sdiff.mp hpTB).2
    exact hik (row_color_unique (hWcard p hpT hpB)
      (Finset.mem_filter.mp hpi).2 (Finset.mem_filter.mp hpk).2)
  have hsum_le : (U 0).card + (U 1).card + (U 2).card + (U 3).card ≤ (T \ B).card := by
    have hsub : Finset.univ.biUnion U ⊆ T \ B := by
      intro p hp
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpi).1
    have hcard : (Finset.univ.biUnion U).card = ∑ i : Fin 4, (U i).card :=
      Finset.card_biUnion (fun i _ k _ hik => hdisj (Set.mem_univ i) (Set.mem_univ k) hik)
    have hfin : ∑ i : Fin 4, (U i).card = (U 0).card + (U 1).card + (U 2).card + (U 3).card := by
      simp [Fin.sum_univ_four]
    linarith [Finset.card_le_card hsub]
  have hpair_prod : ∀ i k : Fin 4, i ≠ k → G.card ≤ (U i).card * (U k).card := by
    intro i k hik
    have hex : ∀ L : AffineSubspace ℝ ℝ², L ∈ G → ∃ pq : ℝ² × ℝ²,
        pq ∈ U i ×ˢ U k ∧ L = line[ℝ, pq.1, pq.2] := by
      intro L hL
      obtain ⟨hL4, hLnotB, pts, hpts⟩ := hG L hL
      obtain ⟨hiT, hiL, hicol⟩ := hpts i
      obtain ⟨hkT, hkL, hkcol⟩ := hpts k
      have hiU : pts i ∈ U i :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiT, hLnotB _ hiT hiL⟩, hicol⟩
      have hkU : pts k ∈ U k :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hkT, hLnotB _ hkT hkL⟩, hkcol⟩
      have hne : pts i ≠ pts k := fun h => hik (pts.injective h)
      have hLeq : line[ℝ, pts i, pts k] = L :=
        OMA.R_Erdos101_erdos_101_R1.line_through hL4 hiL hkL hne
      exact ⟨(pts i, pts k), Finset.mem_product.mpr ⟨hiU, hkU⟩, hLeq.symm⟩
    have hcard_le : G.card ≤ (U i ×ˢ U k).card := by
      let f : {L // L ∈ G} → ℝ² × ℝ² := fun L => Classical.choose (hex L.1 L.2)
      have hfmem : ∀ L : {L // L ∈ G}, f L ∈ U i ×ˢ U k := fun L =>
        (Classical.choose_spec (hex L.1 L.2)).1
      have hfinj : Function.Injective f := by
        intro L1 L2 hfeq
        apply Subtype.ext
        have h1 := (Classical.choose_spec (hex L1.1 L1.2)).2
        have h2 := (Classical.choose_spec (hex L2.1 L2.2)).2
        rw [h1, h2]
        exact congrArg (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) hfeq
      have hsub : (G.attach.image f) ⊆ U i ×ˢ U k := by
        intro pq hpq
        obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hpq
        exact hfmem L
      calc G.card = G.attach.card := (Finset.card_attach).symm
        _ = (G.attach.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (U i ×ˢ U k).card := Finset.card_le_card hsub
    simpa [Finset.card_product] using hcard_le
  have h02 := hpair_prod 0 2 (by decide)
  have h03 := hpair_prod 0 3 (by decide)
  have h12 := hpair_prod 1 2 (by decide)
  have h13 := hpair_prod 1 3 (by decide)
  have hprod : 4 * G.card ≤ ((U 0).card + (U 1).card) * ((U 2).card + (U 3).card) := by
    calc 4 * G.card ≤ (U 0).card * (U 2).card + (U 0).card * (U 3).card +
          (U 1).card * (U 2).card + (U 1).card * (U 3).card := by omega
      _ = ((U 0).card + (U 1).card) * ((U 2).card + (U 3).card) := by ring
  have hamgm : 4 * (((U 0).card + (U 1).card) * ((U 2).card + (U 3).card)) ≤
      ((U 0).card + (U 1).card + (U 2).card + (U 3).card) ^ 2 := by
    zify
    nlinarith [sq_nonneg (((U 0).card + (U 1).card : ℤ) - ((U 2).card + (U 3).card : ℤ))]
  have hsq_le : ((U 0).card + (U 1).card + (U 2).card + (U 3).card) ^ 2 ≤ (T \ B).card ^ 2 :=
    Nat.pow_le_pow_left hsum_le 2
  omega

private lemma density_param_ge_17 {s n : ℕ} (hn : 1 ≤ n)
    {T B : Finset ℝ²} (hTn : T.card ≤ n) (hBT : B ⊆ T) (hB16 : 16 ≤ B.card)
    {G : Finset (AffineSubspace ℝ ℝ²)} (hGcard : n ^ 2 ≤ s * G.card)
    (h16 : 16 * G.card ≤ (T \ B).card ^ 2) :
    17 ≤ s := by
  have hsdiff : (T \ B).card < n := by
    rw [Finset.card_sdiff_of_subset hBT]
    omega
  have hsq : (T \ B).card ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hsdiff (by decide)
  have h1 : 16 * n ^ 2 ≤ s * (T \ B).card ^ 2 := by
    calc 16 * n ^ 2 ≤ 16 * (s * G.card) := Nat.mul_le_mul_left 16 hGcard
      _ = s * (16 * G.card) := by ring
      _ ≤ s * (T \ B).card ^ 2 := Nat.mul_le_mul_left s h16
  by_contra hs
  push Not at hs
  have hs16 : s ≤ 16 := by omega
  have h2 : s * (T \ B).card ^ 2 ≤ 16 * (T \ B).card ^ 2 := Nat.mul_le_mul_right _ hs16
  have h3 : 16 * (T \ B).card ^ 2 < 16 * n ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
  omega

def H1 : Prop :=
  ∀ s C : ℕ, 17 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B Vhi : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T → Vhi ⊆ V →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  16 ≤ B.card → 2 * Vhi.card ≤ V.card →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
  (G Ghi : Finset (AffineSubspace ℝ ℝ²)), Ghi ⊆ G →
  n ^ 2 ≤ s * G.card →
  9 * n ^ 3 ≤ s ^ 2 * ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card ^ 2 →
  2 * n ≤ s * Vhi.card → 2 * n ^ 2 ≤ 3 * s * Ghi.card →
  (∀ p ∈ Vhi, n ≤ s * (G.filter (fun L => p ∈ L)).card) →
  (∀ L ∈ Ghi, ∃ p ∈ Vhi, p ∈ L) →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
  ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
  a ≠ b ∧ c' ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c',e] ∧
  p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c',e]) →
  (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ p ∈ T, p ∈ L → p ∉ B) ∧
  (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
  ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) ∧
  ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
  ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i,j)) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
  c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

def H2 : Prop :=
  ∀ s C : ℕ, 17 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B Vhi : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T → Vhi ⊆ V →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  16 ≤ B.card → V.card < 2 * Vhi.card →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
  (G Ghi : Finset (AffineSubspace ℝ ℝ²)), Ghi ⊆ G →
  n ^ 2 ≤ s * G.card →
  9 * n ^ 3 ≤ s ^ 2 * ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card ^ 2 →
  2 * n ≤ s * Vhi.card → 2 * n ^ 2 ≤ 3 * s * Ghi.card →
  (∀ p ∈ Vhi, n ≤ s * (G.filter (fun L => p ∈ L)).card) →
  (∀ L ∈ Ghi, ∃ p ∈ Vhi, p ∈ L) →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
  ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
  a ≠ b ∧ c' ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c',e] ∧
  p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c',e]) →
  (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ p ∈ T, p ∈ L → p ∉ B) ∧
  (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
  ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) ∧
  ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
  ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i,j)) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
  c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3.H3 := by
  intro h1 h2 s C hs
  by_cases hvalid : 17 ≤ s ∧ 1 ≤ C
  · obtain ⟨hs17, hC1⟩ := hvalid
    obtain ⟨d1, c1, hc1, N1, hH1⟩ := h1 s C hs17 hC1
    obtain ⟨d2, c2, hc2, N2, hH2⟩ := h2 s C hs17 hC1
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max 1 (max N1 N2), ?_⟩
    intro n hn T V B Vhi hTn hBV hVT hVhiV hNC hBC W χ G Ghi hGhiG
      hGcard hsq hVhiCard hGhiCard hVhiDeg hGhiHit hW hV3 hG
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
    have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hn
    have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hn
    have hB16 : 16 ≤ B.card :=
      anchor_card_ge_16 hn1 hGcard (fun p hp hpB => (hW p hp hpB).1)
        (fun L hL => ⟨(hG L hL).2.1, (hG L hL).2.2.2⟩)
    by_cases hsparse : 2 * Vhi.card ≤ V.card
    · obtain ⟨P, hPne, hPdeg, hPcard⟩ :=
        hH1 n hnN1 T V B Vhi hTn hBV hVT hVhiV hNC hBC hB16 hsparse
          W χ G Ghi hGhiG hGcard hsq hVhiCard hGhiCard hVhiDeg hGhiHit hW hV3 hG
      refine ⟨P, hPne, le_trans hPdeg (le_max_left d1 d2), ?_⟩
      have hmin : min c1 c2 * (n : ℝ) ≤ c1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg n)
      exact le_trans hmin hPcard
    · push Not at hsparse
      obtain ⟨P, hPne, hPdeg, hPcard⟩ :=
        hH2 n hnN2 T V B Vhi hTn hBV hVT hVhiV hNC hBC hB16 hsparse
          W χ G Ghi hGhiG hGcard hsq hVhiCard hGhiCard hVhiDeg hGhiHit hW hV3 hG
      refine ⟨P, hPne, le_trans hPdeg (le_max_right d1 d2), ?_⟩
      have hmin : min c1 c2 * (n : ℝ) ≤ c2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg n)
      exact le_trans hmin hPcard
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro n hn T V B Vhi hTn hBV hVT _hVhiV _hNC hBC W χ G Ghi _hGhiG
      hGcard _hsq _hVhiCard _hGhiCard _hVhiDeg _hGhiHit hW _hV3 hG
    exfalso
    have hB16 : 16 ≤ B.card :=
      anchor_card_ge_16 hn hGcard (fun p hp hpB => (hW p hp hpB).1)
        (fun L hL => ⟨(hG L hL).2.1, (hG L hL).2.2.2⟩)
    have h16 : 16 * G.card ≤ (T \ B).card ^ 2 :=
      sixteen_card_le_sq (fun p hp hpB => (hW p hp hpB).2.1)
        (fun L hL => ⟨(hG L hL).1, (hG L hL).2.1, (hG L hL).2.2.2⟩)
    have hs17 : 17 ≤ s :=
      density_param_ge_17 hn hTn (hBV.trans hVT) hB16 hGcard h16
    have hC1 : 1 ≤ C := by
      by_contra hC0
      have hCz : C = 0 := by omega
      rw [hCz, zero_mul] at hBC
      have h16sq : 256 ≤ B.card ^ 2 := by nlinarith
      omega
    exact hvalid ⟨hs17, hC1⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1
