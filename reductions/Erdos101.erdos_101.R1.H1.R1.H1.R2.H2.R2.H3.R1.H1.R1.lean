import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H3.R1.H1.R1
-- Proves two sharp capacity bounds on the sparse marked regime (2 |V| <= n) and extracts
-- a regularized linear-minimum-degree core by iterative peeling:
-- (1) Every line in G contains at least 3 points of V, giving 6 |G| <= |V| (|V| - 1) < n^2 / 4
--     and closing all 13 <= s <= 24 unconditionally for every C >= 1.
-- (2) Anchor-secant double counting with NonCollinearFor 5 on T yields 2 |T \ B| <= |B| (|B| - 1),
--     which together with 16 |G| <= |T \ B|^2 closes all s C^2 <= 64 unconditionally.
-- (3) H1 is a self-contained iterative minimum-degree core peeling theorem on (V, G) with 2 |V| <= n,
--     producing a sub-configuration (V', G') retaining at least n^2 / (2 s) lines where every line
--     still meets V' in at least 3 points and every point of V' has linear degree n <= s deg(p).
-- (4) H2 isolates the remaining bounded-degree curve capture conjecture in the regime
--     25 <= s and 65 <= s C^2, equipped with both the secant-capacity bound and the peeled core.

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma offdiag_card (S : Finset ℝ²) :
    ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)).card + S.card = S.card * S.card := by
  have hdisj : Disjoint ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)) (S.image (fun p => (p, p))) := by
    refine Finset.disjoint_left.mpr ?_
    intro pq hpq1 hpq2
    obtain ⟨_, hne⟩ := Finset.mem_filter.mp hpq1
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hpq2
    exact hne rfl
  have hunion : (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2) ∪ S.image (fun p => (p, p)) = S ×ˢ S := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro (⟨⟨hx, hy⟩, _⟩ | ⟨z, hz, hEq⟩)
      · exact ⟨hx, hy⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨hz, hz⟩
    · rintro ⟨hx, hy⟩
      by_cases hxy : x = y
      · right
        exact ⟨x, hx, by simp [hxy]⟩
      · left
        exact ⟨⟨hx, hy⟩, hxy⟩
  have hdiag_card : (S.image (fun p => (p, p))).card = S.card := by
    rw [Finset.card_image_of_injective]
    intro a b hab
    exact (Prod.mk.inj hab).1
  calc ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)).card + S.card
      = ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)).card + (S.image (fun p => (p, p))).card := by
        rw [hdiag_card]
    _ = ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2) ∪ S.image (fun p => (p, p))).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ = (S ×ˢ S).card := by rw [hunion]
    _ = S.card * S.card := Finset.card_product S S

private lemma six_card_le_marked_pairs {T V : Finset ℝ²}
    {G : Finset (AffineSubspace ℝ ℝ²)}
    (hV3 : ∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card)
    (hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    6 * G.card ≤ V.card * (V.card - 1) := by
  let Pairs : Finset (ℝ² × ℝ²) := (V ×ˢ V).filter (fun pq => pq.1 ≠ pq.2)
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    ((V.filter (fun p => p ∈ L)) ×ˢ (V.filter (fun p => p ∈ L))).filter (fun pq => pq.1 ≠ pq.2)
  have hFsub : G.biUnion F ⊆ Pairs := by
    intro pq hpq
    obtain ⟨L, _, hLpq⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hLpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hq).1⟩, hne⟩
  have hdisj : Set.PairwiseDisjoint (G : Set (AffineSubspace ℝ ℝ²)) F := by
    intro L1 hL1 L2 hL2 hneL
    refine Finset.disjoint_left.mpr ?_
    intro pq hpq1 hpq2
    obtain ⟨hprod1, hpqne⟩ := Finset.mem_filter.mp hpq1
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp hprod1
    obtain ⟨hprod2, _⟩ := Finset.mem_filter.mp hpq2
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp hprod2
    have h1 := OMA.R_Erdos101_erdos_101_R1.line_through (hG4 L1 hL1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpqne
    have h2 := OMA.R_Erdos101_erdos_101_R1.line_through (hG4 L2 hL2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpqne
    exact hneL (h1.symm.trans h2)
  have hFge6 : ∀ L ∈ G, 6 ≤ (F L).card := by
    intro L hL
    have hS3 : 3 ≤ (V.filter (fun p => p ∈ L)).card := hV3 L hL
    have hoff := offdiag_card (V.filter (fun p => p ∈ L))
    nlinarith
  have hlow : 6 * G.card ≤ (G.biUnion F).card := by
    rw [Finset.card_biUnion (fun L1 hL1 L2 hL2 hneL => hdisj hL1 hL2 hneL)]
    calc 6 * G.card = ∑ _L ∈ G, 6 := by simp [mul_comm]
      _ ≤ ∑ L ∈ G, (F L).card := Finset.sum_le_sum hFge6
  have hPairs_le : Pairs.card ≤ V.card * (V.card - 1) := by
    have hoff : Pairs.card + V.card = V.card * V.card := offdiag_card V
    have hmul : V.card * V.card - V.card = V.card * (V.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  exact le_trans hlow (le_trans (Finset.card_le_card hFsub) hPairs_le)

private lemma anchor_secant_capacity {T B : Finset ℝ²}
    (hBT : B ⊆ T) (hNC : NonCollinearFor 5 (T : Set ℝ²))
    {W : ℝ² → Finset ℝ²}
    (hW : ∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
        a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) :
    2 * (T \ B).card ≤ B.card * (B.card - 1) := by
  let SecB : Finset (AffineSubspace ℝ ℝ²) :=
    (B.powersetCard 2).image (fun (S : Finset ℝ²) => affineSpan ℝ (S : Set ℝ²))
  have hmem_sec : ∀ {a b : ℝ²}, a ∈ B → b ∈ B → a ≠ b → line[ℝ, a, b] ∈ SecB := by
    intro a b ha hb hab
    refine Finset.mem_image.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton]
  have hdeg_ge : ∀ p ∈ T \ B, 2 ≤ (SecB.filter (fun L => p ∈ L)).card := by
    intro p hp
    obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hWB, _, a, ha, b, hb, c', hc', e, he, hab, hce, hne, hpab, hpce⟩ := hW p hpT hpB
    have h1 : line[ℝ, a, b] ∈ SecB.filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hmem_sec (hWB ha) (hWB hb) hab, hpab⟩
    have h2 : line[ℝ, c', e] ∈ SecB.filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hmem_sec (hWB hc') (hWB he) hce, hpce⟩
    have hsub : ({line[ℝ, a, b], line[ℝ, c', e]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
        SecB.filter (fun L => p ∈ L) :=
      Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
    calc 2 = ({line[ℝ, a, b], line[ℝ, c', e]} : Finset (AffineSubspace ℝ ℝ²)).card :=
          (Finset.card_pair hne).symm
      _ ≤ (SecB.filter (fun L => p ∈ L)).card := Finset.card_le_card hsub
  have hline_le : ∀ L ∈ SecB, ((T \ B).filter (fun p => p ∈ L)).card ≤ 2 := by
    intro L hL
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hScard
    have hspan : affineSpan ℝ (({a, b} : Finset ℝ²) : Set ℝ²) = line[ℝ, a, b] := by
      simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [hspan]
    have hcap4 : (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 :=
      OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2.cap_secant_card T hNC a b
    have haB : a ∈ B := hSB (by simp)
    have hbB : b ∈ B := hSB (by simp)
    have hdisj : Disjoint ({a, b} : Finset ℝ²) ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      have hxnotB : x ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).2
      exact hxnotB (hSB hx)
    have hsub : ({a, b} : Finset ℝ²) ∪ (T \ B).filter (fun p => p ∈ line[ℝ, a, b]) ⊆
        T.filter (fun p => p ∈ line[ℝ, a, b]) := by
      refine Finset.union_subset ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx'
        · rw [hxa]
          exact Finset.mem_filter.mpr ⟨hBT haB, left_mem_affineSpan_pair ℝ a b⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨hBT hbB, right_mem_affineSpan_pair ℝ a b⟩
      · intro x hx
        obtain ⟨hxTB, hxL⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxTB).1, hxL⟩
    have hunion : (({a, b} : Finset ℝ²) ∪ (T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card =
        2 + ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab]
    have hle := Finset.card_le_card hsub
    omega
  have hsum : 2 * (T \ B).card ≤ 2 * SecB.card := by
    calc 2 * (T \ B).card
        = ∑ _p ∈ T \ B, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ T \ B, (SecB.filter (fun L => p ∈ L)).card := Finset.sum_le_sum hdeg_ge
      _ = ∑ L ∈ SecB, ((T \ B).filter (fun p => p ∈ L)).card :=
          Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
      _ ≤ ∑ _L ∈ SecB, 2 := Finset.sum_le_sum hline_le
      _ = 2 * SecB.card := by simp [mul_comm]
  have hSec_le : SecB.card ≤ B.card.choose 2 := by
    calc SecB.card ≤ (B.powersetCard 2).card := Finset.card_image_le
      _ = B.card.choose 2 := Finset.card_powersetCard 2 B
  have hchoose : 2 * B.card.choose 2 = B.card * (B.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self B.card).two_dvd
  omega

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
      calc G.card = G.attach.card := Finset.card_attach.symm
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

def H1 : Prop :=
  ∀ s n : ℕ, 1 ≤ s → ∀ V : Finset ℝ², 2 * V.card ≤ n →
  ∀ G : Finset (AffineSubspace ℝ ℝ²), n ^ 2 ≤ s * G.card →
  (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
  ∃ V' ⊆ V, ∃ G' ⊆ G, n ^ 2 ≤ 2 * s * G'.card ∧
    (∀ L ∈ G', 3 ≤ (V'.filter (fun p => p ∈ L)).card) ∧
    ∀ p ∈ V', n ≤ s * (G'.filter (fun L => p ∈ L)).card

def H2 : Prop :=
  ∀ s C : ℕ, 25 ≤ s → 1 ≤ C → 65 ≤ s * C ^ 2 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  9 * n ≤ s * V.card → 16 ≤ B.card → 2 * V.card ≤ n →
  2 * (T \ B).card ≤ B.card * (B.card - 1) →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
  (G : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G.card →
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
  ∀ V' ⊆ V, ∀ G' ⊆ G, n ^ 2 ≤ 2 * s * G'.card →
  (∀ L ∈ G', 3 ≤ (V'.filter (fun p => p ∈ L)).card) →
  (∀ p ∈ V', n ≤ s * (G'.filter (fun L => p ∈ L)).card) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
  c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1.H1 := by
  intro h1 h2 s C hs13 hC1
  by_cases hvalid : 25 ≤ s ∧ 65 ≤ s * C ^ 2
  · obtain ⟨hs25, hcap⟩ := hvalid
    obtain ⟨d, c, hc, N, hcurve⟩ := h2 s C hs25 hC1 hcap
    refine ⟨d, c, hc, N, ?_⟩
    intro n hn T V B hTn hBV hVT hNC hBC hml hB16 hsparse W χ G hGcard hW hV3 hG
    have hsec : 2 * (T \ B).card ≤ B.card * (B.card - 1) :=
      anchor_secant_capacity (hBV.trans hVT) hNC hW
    obtain ⟨V', hV'V, G', hG'G, hG'card, hV'3, hdeg⟩ :=
      h1 s n (by omega) V hsparse G hGcard hV3
    exact hcurve n hn T V B hTn hBV hVT hNC hBC hml hB16 hsparse hsec
      W χ G hGcard hW hV3 hG V' hV'V G' hG'G hG'card hV'3 hdeg
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro n hn T V B _hTn hBV hVT hNC hBC _hml hB16 hsparse W χ G hGcard hW hV3 hG
    exfalso
    have hs25 : 25 ≤ s := by
      have h6 : 6 * G.card ≤ V.card * (V.card - 1) :=
        six_card_le_marked_pairs hV3 (fun L hL => (hG L hL).1)
      have hVpos : 1 ≤ V.card := by
        have hB_le : B.card ≤ V.card := Finset.card_le_card hBV
        omega
      have hlt_V : V.card * (V.card - 1) < V.card ^ 2 := by
        have hsub : V.card - 1 < V.card := by omega
        calc V.card * (V.card - 1) < V.card * V.card :=
            Nat.mul_lt_mul_of_pos_left hsub (by omega)
          _ = V.card ^ 2 := (sq V.card).symm
      have h6lt : 6 * G.card < V.card ^ 2 := lt_of_le_of_lt h6 hlt_V
      have h4V : 4 * V.card ^ 2 ≤ n ^ 2 := by
        have hsq : (2 * V.card) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hsparse 2
        nlinarith
      have h24lt : 24 * G.card < n ^ 2 := by omega
      have hspos : 0 < s := by omega
      have hmul : s * (24 * G.card) < s * n ^ 2 := Nat.mul_lt_mul_of_pos_left h24lt hspos
      have h24n : 24 * n ^ 2 ≤ s * (24 * G.card) := by
        calc 24 * n ^ 2 ≤ 24 * (s * G.card) := Nat.mul_le_mul_left 24 hGcard
          _ = s * (24 * G.card) := by ring
      have h24lt' : 24 * n ^ 2 < s * n ^ 2 := lt_of_le_of_lt h24n hmul
      have h24s : 24 < s := Nat.lt_of_mul_lt_mul_right h24lt'
      omega
    have hcap : 65 ≤ s * C ^ 2 := by
      have hsec : 2 * (T \ B).card ≤ B.card * (B.card - 1) :=
        anchor_secant_capacity (hBV.trans hVT) hNC hW
      have hlt_B : B.card * (B.card - 1) < B.card ^ 2 := by
        have hsub : B.card - 1 < B.card := by omega
        calc B.card * (B.card - 1) < B.card * B.card :=
            Nat.mul_lt_mul_of_pos_left hsub (by omega)
          _ = B.card ^ 2 := (sq B.card).symm
      have hlt_TB : 2 * (T \ B).card < C * n := lt_of_le_of_lt hsec (lt_of_lt_of_le hlt_B hBC)
      have hsq_TB : 4 * (T \ B).card ^ 2 < C ^ 2 * n ^ 2 := by
        have hsq : (2 * (T \ B).card) ^ 2 < (C * n) ^ 2 := Nat.pow_lt_pow_left hlt_TB (by decide)
        nlinarith
      have h16 : 16 * G.card ≤ (T \ B).card ^ 2 :=
        sixteen_card_le_sq (fun p hp hpB => (hW p hp hpB).2.1)
          (fun L hL => ⟨(hG L hL).1, (hG L hL).2.1, (hG L hL).2.2.2⟩)
      have h64_le : 64 * n ^ 2 ≤ 4 * s * (T \ B).card ^ 2 := by
        calc 64 * n ^ 2 ≤ 64 * (s * G.card) := Nat.mul_le_mul_left 64 hGcard
          _ = 4 * s * (16 * G.card) := by ring
          _ ≤ 4 * s * (T \ B).card ^ 2 := Nat.mul_le_mul_left (4 * s) h16
      have hspos : 0 < s := by omega
      have h64_lt : 64 * n ^ 2 < s * C ^ 2 * n ^ 2 := by
        have hmul : s * (4 * (T \ B).card ^ 2) < s * (C ^ 2 * n ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hsq_TB hspos
        have hl : 4 * s * (T \ B).card ^ 2 = s * (4 * (T \ B).card ^ 2) := by ring
        have hr : s * C ^ 2 * n ^ 2 = s * (C ^ 2 * n ^ 2) := by ring
        omega
      have h64_lt' : 64 < s * C ^ 2 := Nat.lt_of_mul_lt_mul_right h64_lt
      omega
    exact hvalid ⟨hs25, hcap⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1
