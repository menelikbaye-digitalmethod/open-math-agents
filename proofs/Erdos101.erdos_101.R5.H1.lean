import OMAReductions.R_Erdos101_erdos_101_R5

/-!
# Focal-triangle three-web extraction on a linear minimum-degree core

For each point `p ∈ V`, the disjoint triples of neighbors on its `≥ τ |V|` four-point
lines produce at least `3 τ |V|` neighbors `q ∈ N(p)`. Because `NonCollinearFor 5 V`
caps every line at most 4 points of `V`, sequentially choosing `q1 ∈ N(p)`,
`q2 ∈ N(p) \ line[q1, p]`, and `q3 ∈ N(p) \ (line[q1, p] ∪ line[q2, p] ∪ line[q1, q2])`
yields at least `(2 τ |V|)^3 = 8 τ^3 |V|^3` non-collinear focal triangles `(q1, q2, q3)`
with `p` strictly off all three side lines. Summing over all `p ∈ V` and averaging over
`V × V × V` extracts a focal triangle `(q1, q2, q3)` whose fiber `W ⊆ V` has cardinality
at least `8 τ^3 |V|`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R5H1Proof

private lemma line_cap_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {a b : ℝ²} : (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨W, hWsub, hW5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (V.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hWV : (W : Set ℝ²) ⊆ (V : Set ℝ²) :=
    Finset.coe_subset.mpr (hWsub.trans (Finset.filter_subset _ V))
  have hW_sub_L : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hWsub hx)).2
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hnc (W : Set ℝ²) hWV W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) (hLcol.subset hW_sub_L)

private lemma not_mem_line_swap {a b c : ℝ²} (hab : a ≠ b) (hcb : c ∉ line[ℝ, a, b]) :
    b ∉ line[ℝ, a, c] := by
  intro hmem
  have heq : line[ℝ, a, b] = line[ℝ, a, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a c) hmem hab
  exact hcb (heq ▸ right_mem_affineSpan_pair ℝ a c)

private lemma not_collinear_of_not_mem_line {a b c : ℝ²} (hab : a ≠ b) (hc : c ∉ line[ℝ, a, b]) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hrb⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b _))
  obtain ⟨rc, hrc⟩ := hv c (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
  have hrb0 : rb ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_vadd] at hrb
    exact hab hrb.symm
  have hmem : c ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨rc / rb, ?_⟩
    rw [AffineMap.lineMap_apply, hrb, hrc, vadd_vsub, smul_smul, div_mul_cancel₀ _ hrb0]
  exact hc hmem

private lemma neighbors_card_ge {V : Finset ℝ²} {p : ℝ²} (hp : p ∈ V)
    {A : Finset (AffineSubspace ℝ ℝ²)} (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    3 * A.card ≤ (V.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card := by
  let Np := V.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
  let others (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (V.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
    have hq2' := (Finset.mem_erase.mp hq2).2
    have h1 : line[ℝ, q, p] = L1 :=
      OMA.R_Erdos101_erdos_101_R5.line_through (hA L1 hL1).2 (Finset.mem_filter.mp hq1').2 (hA L1 hL1).1 hqp
    have h2 : line[ℝ, q, p] = L2 :=
      OMA.R_Erdos101_erdos_101_R5.line_through (hA L2 hL2).2 (Finset.mem_filter.mp hq2').2 (hA L2 hL2).1 hqp
    exact hne (h1.symm.trans h2)
  have hcard : ∀ L ∈ A, (others L).card = 3 := by
    intro L hL
    have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hA L hL).2
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, (hA L hL).1⟩), h4]
  have hsub : A.biUnion others ⊆ Np := by
    intro q hq
    obtain ⟨L, hLA, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqVL⟩ := Finset.mem_erase.mp hqL
    obtain ⟨hqV, hqmem⟩ := Finset.mem_filter.mp hqVL
    have hline : line[ℝ, q, p] = L :=
      OMA.R_Erdos101_erdos_101_R5.line_through (hA L hLA).2 hqmem (hA L hLA).1 hqp
    exact Finset.mem_filter.mpr ⟨hqV, hqp, hline.symm ▸ (hA L hLA).2⟩
  calc 3 * A.card = ∑ _L ∈ A, 3 := by simp [mul_comm]
    _ = ∑ L ∈ A, (others L).card := Finset.sum_congr rfl fun L hL => (hcard L hL).symm
    _ = (A.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Np.card := Finset.card_le_card hsub

end Erdos101R5H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5.H1 := by
  intro τ hτ
  let η : ℝ := 8 * τ ^ 3
  have hη : 0 < η := by positivity
  let N0 : ℕ := max 1 (Nat.ceil (12 / τ))
  refine ⟨η, hη, N0, ?_⟩
  intro V hVN hnc hstars
  have hVpos : 0 < V.card := by
    have := (le_max_left 1 (Nat.ceil (12 / τ))).trans hVN
    omega
  have hVR_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
  have h12 : (12 : ℝ) ≤ τ * (V.card : ℝ) := by
    have hceil : 12 / τ ≤ (V.card : ℝ) := by
      have h1 : (Nat.ceil (12 / τ) : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast (le_max_right 1 (Nat.ceil (12 / τ))).trans hVN
      exact (Nat.le_ceil (12 / τ)).trans h1
    linarith [(div_le_iff₀ hτ).mp hceil]
  let valid : ℝ² → ℝ² × ℝ² × ℝ² → Prop := fun p q =>
    ¬ Collinear ℝ ({q.1, q.2.1, q.2.2} : Set ℝ²) ∧
    p ∉ line[ℝ, q.1, q.2.1] ∧ p ∉ line[ℝ, q.2.1, q.2.2] ∧ p ∉ line[ℝ, q.2.2, q.1] ∧
    line[ℝ, q.1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    line[ℝ, q.2.1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    line[ℝ, q.2.2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)
  let Q3 : Finset (ℝ² × ℝ² × ℝ²) := V ×ˢ (V ×ˢ V)
  have hgood_p : ∀ p ∈ V,
      8 * τ ^ 3 * (V.card : ℝ) ^ 3 ≤ ((Q3.filter (fun q => valid p q)).card : ℝ) := by
    intro p hpV
    obtain ⟨Ap, hAp_card, hAp⟩ := hstars p hpV
    let Np := V.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    have hNp_card : 3 * τ * (V.card : ℝ) ≤ (Np.card : ℝ) := by
      have h3 := Erdos101R5H1Proof.neighbors_card_ge hpV hAp
      have h3R : (3 : ℝ) * (Ap.card : ℝ) ≤ (Np.card : ℝ) := by exact_mod_cast h3
      linarith
    have h2tau : 2 * τ * (V.card : ℝ) ≤ (Np.card : ℝ) - 12 := by linarith
    let N2 (q1 : ℝ²) : Finset ℝ² := Np \ (V.filter (fun x => x ∈ line[ℝ, q1, p]))
    let N3 (q1 q2 : ℝ²) : Finset ℝ² :=
      Np \ ((V.filter (fun x => x ∈ line[ℝ, q1, p])) ∪
            (V.filter (fun x => x ∈ line[ℝ, q2, p])) ∪
            (V.filter (fun x => x ∈ line[ℝ, q1, q2])))
    have hN2_card : ∀ q1, 2 * τ * (V.card : ℝ) ≤ ((N2 q1).card : ℝ) := by
      intro q1
      have hcap := Erdos101R5H1Proof.line_cap_four hnc (a := q1) (b := p)
      have hsdiff : Np.card - (V.filter (fun x => x ∈ line[ℝ, q1, p])).card ≤ (N2 q1).card :=
        Finset.le_card_sdiff _ _
      have hsdiffR : (Np.card : ℝ) - 4 ≤ ((N2 q1).card : ℝ) := by
        have h1 : (Np.card : ℝ) ≤ ((N2 q1).card : ℝ) + ((V.filter (fun x => x ∈ line[ℝ, q1, p])).card : ℝ) := by
          exact_mod_cast (show Np.card ≤ (N2 q1).card + (V.filter (fun x => x ∈ line[ℝ, q1, p])).card by omega)
        have hcapR : ((V.filter (fun x => x ∈ line[ℝ, q1, p])).card : ℝ) ≤ 4 := by exact_mod_cast hcap
        linarith
      linarith
    have hN3_card : ∀ q1 q2, 2 * τ * (V.card : ℝ) ≤ ((N3 q1 q2).card : ℝ) := by
      intro q1 q2
      have hcap1 := Erdos101R5H1Proof.line_cap_four hnc (a := q1) (b := p)
      have hcap2 := Erdos101R5H1Proof.line_cap_four hnc (a := q2) (b := p)
      have hcap3 := Erdos101R5H1Proof.line_cap_four hnc (a := q1) (b := q2)
      let bad := (V.filter (fun x => x ∈ line[ℝ, q1, p])) ∪
                 (V.filter (fun x => x ∈ line[ℝ, q2, p])) ∪
                 (V.filter (fun x => x ∈ line[ℝ, q1, q2]))
      have hbad_le : bad.card ≤ 12 := by
        have h1 := Finset.card_union_le
          ((V.filter (fun x => x ∈ line[ℝ, q1, p])) ∪ (V.filter (fun x => x ∈ line[ℝ, q2, p])))
          (V.filter (fun x => x ∈ line[ℝ, q1, q2]))
        have h2 := Finset.card_union_le
          (V.filter (fun x => x ∈ line[ℝ, q1, p])) (V.filter (fun x => x ∈ line[ℝ, q2, p]))
        dsimp only [bad]
        omega
      have hsdiff : Np.card - bad.card ≤ (N3 q1 q2).card := Finset.le_card_sdiff _ _
      have hsdiffR : (Np.card : ℝ) - 12 ≤ ((N3 q1 q2).card : ℝ) := by
        have h1 : (Np.card : ℝ) ≤ ((N3 q1 q2).card : ℝ) + (bad.card : ℝ) := by
          exact_mod_cast (show Np.card ≤ (N3 q1 q2).card + bad.card by omega)
        have hbadR : (bad.card : ℝ) ≤ 12 := by exact_mod_cast hbad_le
        linarith
      linarith
    let G := Np.biUnion (fun q1 => (N2 q1).biUnion (fun q2 => (N3 q1 q2).image (fun q3 => (q1, q2, q3))))
    have hG_sub : G ⊆ Q3.filter (fun q => valid p q) := by
      intro q hq
      obtain ⟨q1, hq1, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨q2, hq2, hq''⟩ := Finset.mem_biUnion.mp hq'
      obtain ⟨q3, hq3, rfl⟩ := Finset.mem_image.mp hq''
      obtain ⟨hq1V, hq1p, hL1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2Np, hq2not⟩ := Finset.mem_sdiff.mp hq2
      obtain ⟨hq2V, hq2p, hL2⟩ := Finset.mem_filter.mp hq2Np
      obtain ⟨hq3Np, hq3not⟩ := Finset.mem_sdiff.mp hq3
      obtain ⟨hq3V, hq3p, hL3⟩ := Finset.mem_filter.mp hq3Np
      have hq2_not_L1 : q2 ∉ line[ℝ, q1, p] := fun hm =>
        hq2not (Finset.mem_filter.mpr ⟨hq2V, hm⟩)
      have hq3_not_L1 : q3 ∉ line[ℝ, q1, p] := fun hm =>
        hq3not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq3V, hm⟩)))
      have hq3_not_L2 : q3 ∉ line[ℝ, q2, p] := fun hm =>
        hq3not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq3V, hm⟩)))
      have hq3_not_12 : q3 ∉ line[ℝ, q1, q2] := fun hm =>
        hq3not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq3V, hm⟩))
      have hq12 : q1 ≠ q2 := fun he => hq2_not_L1 (he ▸ left_mem_affineSpan_pair ℝ q1 p)
      have hp_not_12 : p ∉ line[ℝ, q1, q2] :=
        Erdos101R5H1Proof.not_mem_line_swap hq1p hq2_not_L1
      have hp_not_23 : p ∉ line[ℝ, q2, q3] :=
        Erdos101R5H1Proof.not_mem_line_swap hq2p hq3_not_L2
      have hp_not_31 : p ∉ line[ℝ, q3, q1] := by
        have h13 : p ∉ line[ℝ, q1, q3] := Erdos101R5H1Proof.not_mem_line_swap hq1p hq3_not_L1
        rwa [Set.pair_comm q3 q1]
      have hncol : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) :=
        Erdos101R5H1Proof.not_collinear_of_not_mem_line hq12 hq3_not_12
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1V, Finset.mem_product.mpr ⟨hq2V, hq3V⟩⟩,
        hncol, hp_not_12, hp_not_23, hp_not_31, hL1, hL2, hL3⟩
    have hG_card : G.card = ∑ q1 ∈ Np, ∑ q2 ∈ N2 q1, (N3 q1 q2).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q2 _ => ?_
          exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxa
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hxb
          exact hab (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
        obtain ⟨_, _, hx1⟩ := Finset.mem_biUnion.mp hxa
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, hx2⟩ := Finset.mem_biUnion.mp hxb
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hab (Prod.mk.inj heq).1.symm
    have hG_ge : 8 * τ ^ 3 * (V.card : ℝ) ^ 3 ≤ (G.card : ℝ) := by
      have hGR : (G.card : ℝ) = ∑ q1 ∈ Np, ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) := by
        rw [hG_card]; push_cast; rfl
      rw [hGR]
      have hinner : ∀ q1 ∈ Np, (2 * τ * (V.card : ℝ)) ^ 2 ≤
          ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) := by
        intro q1 _
        calc (2 * τ * (V.card : ℝ)) ^ 2
            = (2 * τ * (V.card : ℝ)) * (2 * τ * (V.card : ℝ)) := sq _
          _ ≤ ((N2 q1).card : ℝ) * (2 * τ * (V.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (hN2_card q1) (by positivity)
          _ = ∑ _q2 ∈ N2 q1, (2 * τ * (V.card : ℝ)) := by simp
          _ ≤ ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) :=
              Finset.sum_le_sum fun q2 _ => hN3_card q1 q2
      calc 8 * τ ^ 3 * (V.card : ℝ) ^ 3
          = (2 * τ * (V.card : ℝ)) * (2 * τ * (V.card : ℝ)) ^ 2 := by ring
        _ ≤ (Np.card : ℝ) * (2 * τ * (V.card : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ∑ _q1 ∈ Np, (2 * τ * (V.card : ℝ)) ^ 2 := by simp
        _ ≤ ∑ q1 ∈ Np, ∑ q2 ∈ N2 q1, ((N3 q1 q2).card : ℝ) :=
            Finset.sum_le_sum hinner
    have hle : (G.card : ℝ) ≤ ((Q3.filter (fun q => valid p q)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hG_sub
    exact hG_ge.trans hle
  have hswap : (∑ p ∈ V, (Q3.filter (fun q => valid p q)).card) =
      ∑ q ∈ Q3, (V.filter (fun p => valid p q)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p q => valid p q)
  have hQ3_ne : Q3.Nonempty := by
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hVpos
    exact ⟨(v0, v0, v0), Finset.mem_product.mpr ⟨hv0, Finset.mem_product.mpr ⟨hv0, hv0⟩⟩⟩
  obtain ⟨q, hqQ3, hq_max⟩ := Finset.exists_max_image Q3 (fun q => (V.filter (fun p => valid p q)).card) hQ3_ne
  let W := V.filter (fun p => valid p q)
  have hsum_lo : 8 * τ ^ 3 * (V.card : ℝ) ^ 4 ≤ ∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ) := by
    have hswapR : (∑ p ∈ V, ((Q3.filter (fun q => valid p q)).card : ℝ)) =
        ∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ) := by
      exact_mod_cast hswap
    rw [← hswapR]
    calc 8 * τ ^ 3 * (V.card : ℝ) ^ 4
        = (V.card : ℝ) * (8 * τ ^ 3 * (V.card : ℝ) ^ 3) := by ring
      _ = ∑ _p ∈ V, (8 * τ ^ 3 * (V.card : ℝ) ^ 3) := by simp
      _ ≤ ∑ p ∈ V, ((Q3.filter (fun q => valid p q)).card : ℝ) :=
          Finset.sum_le_sum hgood_p
  have hsum_hi : (∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ)) ≤
      (V.card : ℝ) ^ 3 * (W.card : ℝ) := by
    have hQ3_card : (Q3.card : ℝ) = (V.card : ℝ) ^ 3 := by
      have h1 : Q3.card = V.card * (V.card * V.card) := by
        simp [Q3, Finset.card_product]
      have h1R : (Q3.card : ℝ) = (V.card : ℝ) * ((V.card : ℝ) * (V.card : ℝ)) := by exact_mod_cast h1
      linarith [show (V.card : ℝ) * ((V.card : ℝ) * (V.card : ℝ)) = (V.card : ℝ) ^ 3 by ring]
    calc (∑ q' ∈ Q3, ((V.filter (fun p => valid p q')).card : ℝ))
        ≤ ∑ _q' ∈ Q3, (W.card : ℝ) := Finset.sum_le_sum fun q' hq' => by exact_mod_cast hq_max q' hq'
      _ = (Q3.card : ℝ) * (W.card : ℝ) := by simp
      _ = (V.card : ℝ) ^ 3 * (W.card : ℝ) := by rw [hQ3_card]
  have hW_ge : η * (V.card : ℝ) ≤ (W.card : ℝ) := by
    have h1 : (V.card : ℝ) ^ 3 * (η * (V.card : ℝ)) ≤ (V.card : ℝ) ^ 3 * (W.card : ℝ) := by
      dsimp [η]
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hW_pos : 0 < W.card := by
    have hR : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hW_ge
    exact_mod_cast hR
  obtain ⟨p0, hp0W⟩ := Finset.card_pos.mp hW_pos
  have hvalid0 : valid p0 q := (Finset.mem_filter.mp hp0W).2
  obtain ⟨hq1V, hq23⟩ := Finset.mem_product.mp hqQ3
  obtain ⟨hq2V, hq3V⟩ := Finset.mem_product.mp hq23
  refine ⟨q.1, q.2.1, q.2.2, hq1V, hq2V, hq3V, hvalid0.1, W, Finset.filter_subset _ V, hW_ge, ?_⟩
  intro p hpW
  exact (Finset.mem_filter.mp hpW).2.2
