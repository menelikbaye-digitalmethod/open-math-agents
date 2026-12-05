import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

-- Step Erdos101.erdos_101.R9.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R1.H2.R1
-- Credit: @remik354

namespace OMA.Proof_Erdos101_R9_H2_R1_H2_R1_H1

open Finset Fintype SimpleGraph SzemerediRegularity
open scoped Classical BigOperators

private lemma unreduced_edges_subset_gen {α : Type*} [DecidableEq α] [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset α)} {ε' d : ℝ} :
    ((univ : Finset α) ×ˢ univ).filter (fun (x, y) ↦ G.Adj x y ∧ ¬ (G.regularityReduced P ε' d).Adj x y) ⊆
      (P.nonUniforms G ε').biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G d).biUnion fun (U, V) ↦ G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists,
    not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
    or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform ε' U V
  · exact Or.inr <| Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂, hx, hy, h⟩
  · exact Or.inl ⟨U, V, hU, hV, hUV, h₂, hx, hy⟩

private lemma regularityReduced_edges_card_gen {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset α)} {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hε'le : ε' ≤ ε / 8)
    (hP : P.IsEquipartition) (hPε' : P.IsUniform G ε') (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P ε' (ε / 4)).edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) := by
  let A := (P.nonUniforms G ε').biUnion fun (U, V) ↦ U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (ε / 4)).biUnion fun (U, V) ↦ G.interedges U V
  have h2 : 2 * (#G.edgeFinset - #(G.regularityReduced P ε' (ε / 4)).edgeFinset : ℝ) <
      2 * ε * (card α ^ 2 : ℕ) := by
    calc
      2 * (#G.edgeFinset - #(G.regularityReduced P ε' (ε / 4)).edgeFinset : ℝ)
        = (#((univ ×ˢ univ).filter fun (x, y) ↦
            G.Adj x y ∧ ¬ (G.regularityReduced P ε' (ε / 4)).Adj x y) : ℝ) := by
          rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
          · norm_cast
            rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
          · gcongr with xy _
            exact fun hxy ↦ regularityReduced_le hxy
      _ ≤ #(A ∪ B ∪ C) := by gcongr; exact unreduced_edges_subset_gen
      _ ≤ #(A ∪ B) + #C := mod_cast (card_union_le _ _)
      _ ≤ #A + #B + #C := by gcongr; exact mod_cast card_union_le _ _
      _ < 4 * ε' * card α ^ 2 + _ + _ := by
          gcongr; exact hP.sum_nonUniforms_lt univ_nonempty hε' hPε'
      _ ≤ 4 * (ε / 8) * card α ^ 2 + ε / 2 * card α ^ 2 + 4 * (ε / 4) * card α ^ 2 := by
          gcongr
          · exact hP.card_biUnion_offDiag_le hε hP'
          · exact hP.card_interedges_sparsePairs_le (G := G) (ε := ε / 4) (by positivity)
      _ = 2 * ε * (card α ^ 2 : ℕ) := by norm_cast; ring
  linarith

private lemma bad_deg_card_le {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ε' : ℝ} {s t : Finset α}
    (dst : 2 * ε' ≤ G.edgeDensity s t) (hst : G.IsUniform ε' s t) :
    (#(s.filter (fun x => (#(t.filter (fun y => G.Adj x y)) : ℝ) <
      (G.edgeDensity s t - ε') * #t)) : ℝ) ≤ #s * ε' := by
  let B := s.filter (fun x => (#(t.filter (fun y => G.Adj x y)) : ℝ) <
    (G.edgeDensity s t - ε') * #t)
  have hε'pos : 0 < ε' := hst.pos
  have hε'le1 : ε' ≤ 1 :=
    (le_mul_of_one_le_left hε'pos.le (by norm_num)).trans (dst.trans (mod_cast G.edgeDensity_le_one s t))
  have hinter : (#(Rel.interedges G.Adj B t) : ℝ) ≤ #B * #t * (G.edgeDensity s t - ε') := by
    refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
      card_biUnion_le).trans ?_
    simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#t : ℝ)]
    exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2.le
  have hdens : (G.edgeDensity B t : ℝ) ≤ G.edgeDensity s t - ε' := by
    rw [edgeDensity_def]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) (by linarith) ?_
    rw [mul_comm]
    exact hinter
  by_contra! h
  have hu : |(G.edgeDensity B t - G.edgeDensity s t : ℝ)| < ε' :=
    hst (filter_subset _ _) Subset.rfl h.le (mul_le_of_le_one_right (Nat.cast_nonneg _) hε'le1)
  rw [abs_sub_lt_iff] at hu
  linarith

private lemma isUniform_of_sub {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ε' d : ℝ} {s t s' t' : Finset α}
    (hd : 0 < d) (hd1 : d ≤ 1) (hε' : 0 < ε') (hε'd : ε' ≤ d ^ 2 / 8)
    (hs' : s' ⊆ s) (ht' : t' ⊆ t)
    (hcs : (d / 2) * #s ≤ #s') (hct : (d / 2) * #t ≤ #t')
    (ust : G.IsUniform ε' s t) :
    G.IsUniform (2 * ε' / d) s' t' := by
  intro A hAs B hBt hA hB
  have hε''_pos : 0 < 2 * ε' / d := by positivity
  have hA' : (#s : ℝ) * ε' ≤ #A := by
    have h1 : (2 * ε' / d) * ((d / 2) * #s) = #s * ε' := by
      field_simp [hd.ne']
    have h2 : (2 * ε' / d) * ((d / 2) * #s) ≤ (2 * ε' / d) * #s' :=
      mul_le_mul_of_nonneg_left hcs hε''_pos.le
    linarith [mul_comm (#s' : ℝ) (2 * ε' / d)]
  have hB' : (#t : ℝ) * ε' ≤ #B := by
    have h1 : (2 * ε' / d) * ((d / 2) * #t) = #t * ε' := by
      field_simp [hd.ne']
    have h2 : (2 * ε' / d) * ((d / 2) * #t) ≤ (2 * ε' / d) * #t' :=
      mul_le_mul_of_nonneg_left hct hε''_pos.le
    linarith [mul_comm (#t' : ℝ) (2 * ε' / d)]
  have hs'' : (#s : ℝ) * ε' ≤ #s' := by
    have hle : ε' ≤ d / 2 := by nlinarith
    calc (#s : ℝ) * ε' ≤ #s * (d / 2) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = (d / 2) * #s := mul_comm _ _
      _ ≤ #s' := hcs
  have ht'' : (#t : ℝ) * ε' ≤ #t' := by
    have hle : ε' ≤ d / 2 := by nlinarith
    calc (#t : ℝ) * ε' ≤ #t * (d / 2) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = (d / 2) * #t := mul_comm _ _
      _ ≤ #t' := hct
  have hAB := ust (hAs.trans hs') (hBt.trans ht') hA' hB'
  have hst' := ust hs' ht' hs'' ht''
  have htri : |(G.edgeDensity A B - G.edgeDensity s' t' : ℝ)| < 2 * ε' := by
    calc |(G.edgeDensity A B - G.edgeDensity s' t' : ℝ)|
        = |(G.edgeDensity A B - G.edgeDensity s t : ℝ) +
            (G.edgeDensity s t - G.edgeDensity s' t' : ℝ)| := by ring_nf
      _ ≤ |(G.edgeDensity A B - G.edgeDensity s t : ℝ)| +
            |(G.edgeDensity s t - G.edgeDensity s' t' : ℝ)| := abs_add_le _ _
      _ = |(G.edgeDensity A B - G.edgeDensity s t : ℝ)| +
            |(G.edgeDensity s' t' - G.edgeDensity s t : ℝ)| := by congr 1; exact abs_sub_comm _ _
      _ < ε' + ε' := add_lt_add hAB hst'
      _ = 2 * ε' := by ring
  have h2le : 2 * ε' ≤ 2 * ε' / d := by
    rw [le_div_iff₀ hd]
    nlinarith
  exact htri.trans_le h2le

set_option maxHeartbeats 800000 in
private lemma k4_counting {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 4)
    {U0 U1 U2 U3 : Finset α}
    (h01u : G.IsUniform (d ^ 2 / 8) U0 U1) (h01d : d ≤ G.edgeDensity U0 U1)
    (h02u : G.IsUniform (d ^ 2 / 8) U0 U2) (h02d : d ≤ G.edgeDensity U0 U2)
    (h03u : G.IsUniform (d ^ 2 / 8) U0 U3) (h03d : d ≤ G.edgeDensity U0 U3)
    (h12u : G.IsUniform (d ^ 2 / 8) U1 U2) (h12d : d ≤ G.edgeDensity U1 U2)
    (h13u : G.IsUniform (d ^ 2 / 8) U1 U3) (h13d : d ≤ G.edgeDensity U1 U3)
    (h23u : G.IsUniform (d ^ 2 / 8) U2 U3) (h23d : d ≤ G.edgeDensity U2 U3) :
    (d ^ 6 / 2048) * #U0 * #U1 * #U2 * #U3 ≤
      #(((U0 ×ˢ U1 ×ˢ U2 ×ˢ U3).filter fun (a, b, c, e) ↦
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a e ∧ G.Adj b c ∧ G.Adj b e ∧ G.Adj c e)) := by
  let ε' : ℝ := d ^ 2 / 8
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  have h2ε'_le_d : 2 * ε' ≤ d := by dsimp [ε']; nlinarith
  let B1 := U0.filter (fun x => (#(U1.filter (fun y => G.Adj x y)) : ℝ) <
    (G.edgeDensity U0 U1 - ε') * #U1)
  let B2 := U0.filter (fun x => (#(U2.filter (fun y => G.Adj x y)) : ℝ) <
    (G.edgeDensity U0 U2 - ε') * #U2)
  let B3 := U0.filter (fun x => (#(U3.filter (fun y => G.Adj x y)) : ℝ) <
    (G.edgeDensity U0 U3 - ε') * #U3)
  have hB1 : (#B1 : ℝ) ≤ #U0 * ε' := bad_deg_card_le G (h2ε'_le_d.trans h01d) h01u
  have hB2 : (#B2 : ℝ) ≤ #U0 * ε' := bad_deg_card_le G (h2ε'_le_d.trans h02d) h02u
  have hB3 : (#B3 : ℝ) ≤ #U0 * ε' := bad_deg_card_le G (h2ε'_le_d.trans h03d) h03u
  let X' := U0 \ (B1 ∪ B2 ∪ B3)
  have hX'card : (1 / 2 : ℝ) * #U0 ≤ #X' := by
    have hsub : B1 ∪ B2 ∪ B3 ⊆ U0 :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have hUcard : (#(B1 ∪ B2 ∪ B3) : ℝ) ≤ #B1 + #B2 + #B3 := by
      have h1 : (B1 ∪ B2 ∪ B3).card ≤ B1.card + B2.card + B3.card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      exact_mod_cast h1
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    have h3ε : 3 * ε' ≤ 1 / 2 := by dsimp [ε']; nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) U0.card]
  let ε'' : ℝ := 2 * ε' / d
  have hε''_eq : ε'' = d / 4 := by dsimp [ε'', ε']; field_simp [hd.ne']; ring
  let fiber : α → Finset (α × α × α × α) := fun x =>
    let T1 := U1.filter (fun y => G.Adj x y)
    let T2 := U2.filter (fun y => G.Adj x y)
    let T3 := U3.filter (fun y => G.Adj x y)
    ((T1 ×ˢ T2 ×ˢ T3).filter fun (b, c, e) => G.Adj b c ∧ G.Adj b e ∧ G.Adj c e).image (x, ·)
  have hsub_all : X'.biUnion fiber ⊆
      (U0 ×ˢ U1 ×ˢ U2 ×ˢ U3).filter fun (a, b, c, e) ↦
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a e ∧ G.Adj b c ∧ G.Adj b e ∧ G.Adj c e := by
    intro q hq
    obtain ⟨x, hx, hqf⟩ := mem_biUnion.mp hq
    obtain ⟨⟨b, c, e⟩, hbce, rfl⟩ := mem_image.mp hqf
    obtain ⟨hprod, hbc, hbe, hce⟩ := mem_filter.mp hbce
    obtain ⟨hb, hce'⟩ := mem_product.mp hprod
    obtain ⟨hc, he⟩ := mem_product.mp hce'
    obtain ⟨hbU, hab⟩ := mem_filter.mp hb
    obtain ⟨hcU, hac⟩ := mem_filter.mp hc
    obtain ⟨heU, hae⟩ := mem_filter.mp he
    have hxU : x ∈ U0 := (mem_sdiff.mp hx).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hxU, mem_product.mpr ⟨hbU, mem_product.mpr ⟨hcU, heU⟩⟩⟩,
      hab, hac, hae, hbc, hbe, hce⟩
  have hdisj : Set.PairwiseDisjoint (X' : Set α) fiber := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqx hqy
    obtain ⟨_, _, rfl⟩ := mem_image.mp hqx
    obtain ⟨_, _, hEq⟩ := mem_image.mp hqy
    exact hxy (congrArg Prod.fst hEq).symm
  have hfib_lb : ∀ x ∈ X', (d ^ 6 / 1024) * #U1 * #U2 * #U3 ≤ (#(fiber x) : ℝ) := by
    intro x hx
    obtain ⟨hxU, hxnot⟩ := mem_sdiff.mp hx
    have hnot1 : x ∉ B1 := fun h => hxnot (mem_union_left _ (mem_union_left _ h))
    have hnot2 : x ∉ B2 := fun h => hxnot (mem_union_left _ (mem_union_right _ h))
    have hnot3 : x ∉ B3 := fun h => hxnot (mem_union_right _ h)
    let T1 := U1.filter (fun y => G.Adj x y)
    let T2 := U2.filter (fun y => G.Adj x y)
    let T3 := U3.filter (fun y => G.Adj x y)
    have hT1 : (d / 2) * #U1 ≤ #T1 := by
      have hge : (G.edgeDensity U0 U1 - ε') * #U1 ≤ #T1 := by
        by_contra hlt; push Not at hlt; exact hnot1 (mem_filter.mpr ⟨hxU, hlt⟩)
      have : d / 2 ≤ G.edgeDensity U0 U1 - ε' := by dsimp [ε']; nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) U1.card]
    have hT2 : (d / 2) * #U2 ≤ #T2 := by
      have hge : (G.edgeDensity U0 U2 - ε') * #U2 ≤ #T2 := by
        by_contra hlt; push Not at hlt; exact hnot2 (mem_filter.mpr ⟨hxU, hlt⟩)
      have : d / 2 ≤ G.edgeDensity U0 U2 - ε' := by dsimp [ε']; nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) U2.card]
    have hT3 : (d / 2) * #U3 ≤ #T3 := by
      have hge : (G.edgeDensity U0 U3 - ε') * #U3 ≤ #T3 := by
        by_contra hlt; push Not at hlt; exact hnot3 (mem_filter.mpr ⟨hxU, hlt⟩)
      have : d / 2 ≤ G.edgeDensity U0 U3 - ε' := by dsimp [ε']; nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) U3.card]
    have hu12 : G.IsUniform ε'' T1 T2 :=
      isUniform_of_sub G hd (by linarith) hε' le_rfl (filter_subset _ _) (filter_subset _ _) hT1 hT2 h12u
    have hu13 : G.IsUniform ε'' T1 T3 :=
      isUniform_of_sub G hd (by linarith) hε' le_rfl (filter_subset _ _) (filter_subset _ _) hT1 hT3 h13u
    have hu23 : G.IsUniform ε'' T2 T3 :=
      isUniform_of_sub G hd (by linarith) hε' le_rfl (filter_subset _ _) (filter_subset _ _) hT2 hT3 h23u
    have hε'le : ε' ≤ d / 2 := by dsimp [ε']; nlinarith
    have hd12 : 2 * ε'' ≤ G.edgeDensity T1 T2 := by
      have h := h12u (filter_subset _ _) (filter_subset _ _)
        (by calc (#U1 : ℝ) * ε' ≤ #U1 * (d / 2) := mul_le_mul_of_nonneg_left hε'le (Nat.cast_nonneg _)
              _ = (d / 2) * #U1 := mul_comm _ _
              _ ≤ #T1 := hT1)
        (by calc (#U2 : ℝ) * ε' ≤ #U2 * (d / 2) := mul_le_mul_of_nonneg_left hε'le (Nat.cast_nonneg _)
              _ = (d / 2) * #U2 := mul_comm _ _
              _ ≤ #T2 := hT2)
      rw [abs_sub_lt_iff] at h
      rw [hε''_eq]; nlinarith
    have hd13 : 2 * ε'' ≤ G.edgeDensity T1 T3 := by
      have h := h13u (filter_subset _ _) (filter_subset _ _)
        (by calc (#U1 : ℝ) * ε' ≤ #U1 * (d / 2) := mul_le_mul_of_nonneg_left hε'le (Nat.cast_nonneg _)
              _ = (d / 2) * #U1 := mul_comm _ _
              _ ≤ #T1 := hT1)
        (by calc (#U3 : ℝ) * ε' ≤ #U3 * (d / 2) := mul_le_mul_of_nonneg_left hε'le (Nat.cast_nonneg _)
              _ = (d / 2) * #U3 := mul_comm _ _
              _ ≤ #T3 := hT3)
      rw [abs_sub_lt_iff] at h
      rw [hε''_eq]; nlinarith
    have hd23 : 2 * ε'' ≤ G.edgeDensity T2 T3 := by
      have h := h23u (filter_subset _ _) (filter_subset _ _)
        (by calc (#U2 : ℝ) * ε' ≤ #U2 * (d / 2) := mul_le_mul_of_nonneg_left hε'le (Nat.cast_nonneg _)
              _ = (d / 2) * #U2 := mul_comm _ _
              _ ≤ #T2 := hT2)
        (by calc (#U3 : ℝ) * ε' ≤ #U3 * (d / 2) := mul_le_mul_of_nonneg_left hε'le (Nat.cast_nonneg _)
              _ = (d / 2) * #U3 := mul_comm _ _
              _ ≤ #T3 := hT3)
      rw [abs_sub_lt_iff] at h
      rw [hε''_eq]; nlinarith
    have htri := G.triangle_counting' hd12 hu12 hd13 hu13 hd23 hu23
    have hcard_eq : (fiber x).card =
        ((T1 ×ˢ T2 ×ˢ T3).filter fun (b, c, e) => G.Adj b c ∧ G.Adj b e ∧ G.Adj c e).card :=
      card_image_of_injective _ (Prod.mk_right_injective x)
    rw [hcard_eq]
    have h1m : (1 / 2 : ℝ) ≤ 1 - 2 * ε'' := by rw [hε''_eq]; linarith
    have hc1 : (d ^ 6 / 1024) * #U1 * #U2 * #U3 ≤ (1 - 2 * ε'') * ε'' ^ 3 * #T1 * #T2 * #T3 := by
      have hprod : ((d / 2) * #U1) * ((d / 2) * #U2) * ((d / 2) * #U3) ≤ #T1 * #T2 * #T3 := by
        have h12' : ((d / 2) * #U1) * ((d / 2) * #U2) ≤ #T1 * #T2 :=
          mul_le_mul hT1 hT2 (by positivity) (by positivity)
        exact mul_le_mul h12' hT3 (by positivity) (by positivity)
      have hcoeff : (1 / 2 : ℝ) * (d / 4) ^ 3 ≤ (1 - 2 * ε'') * ε'' ^ 3 := by
        rw [hε''_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hmul := mul_le_mul hcoeff hprod (by positivity) (by positivity)
      calc (d ^ 6 / 1024) * #U1 * #U2 * #U3
          = ((1 / 2 : ℝ) * (d / 4) ^ 3) * (((d / 2) * #U1) * ((d / 2) * #U2) * ((d / 2) * #U3)) := by ring
        _ ≤ ((1 - 2 * ε'') * ε'' ^ 3) * (#T1 * #T2 * #T3) := hmul
        _ = (1 - 2 * ε'') * ε'' ^ 3 * #T1 * #T2 * #T3 := by ring
    exact hc1.trans htri
  refine le_trans ?_ (Nat.cast_le.2 <| card_le_card hsub_all)
  rw [card_biUnion hdisj, Nat.cast_sum]
  have hsum : (#X' : ℝ) * ((d ^ 6 / 1024) * #U1 * #U2 * #U3) ≤ ∑ x ∈ X', (#(fiber x) : ℝ) := by
    simpa [nsmul_eq_mul] using card_nsmul_le_sum X' (fun x => (#(fiber x) : ℝ)) _ hfib_lb
  have hleft : (d ^ 6 / 2048) * #U0 * #U1 * #U2 * #U3 ≤
      (#X' : ℝ) * ((d ^ 6 / 1024) * #U1 * #U2 * #U3) := by
    have hmul := mul_le_mul_of_nonneg_right hX'card (by positivity : 0 ≤ (d ^ 6 / 1024) * #U1 * #U2 * #U3)
    linarith
  exact hleft.trans hsum

private lemma card_part_lb {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {P : Finpartition (univ : Finset α)} {M : ℕ}
    (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ M)
    {s : Finset α} (hs : s ∈ P.parts) :
    (card α : ℝ) / (2 * (M : ℝ)) ≤ #s := by
  have hPpos : 0 < #P.parts := Finset.Nonempty.card_pos ⟨s, hs⟩
  have hMpos : 0 < M := lt_of_lt_of_le hPpos hP₃
  have haux : card α < 2 * #P.parts * (card α / #P.parts) := by
    have hk : 0 < #P.parts := hPpos
    have hn : #P.parts ≤ card α := P.card_parts_le_card
    rw [mul_assoc, two_mul, ← add_lt_add_iff_right (card α % #P.parts), add_right_comm, add_assoc,
      Nat.mod_add_div (card α) #P.parts, add_comm, add_lt_add_iff_right]
    apply (Nat.mod_lt (card α) hk).trans_le
    simpa using Nat.mul_le_mul_left #P.parts ((Nat.one_le_div_iff hk).2 hn)
  calc (card α : ℝ) / (2 * (M : ℝ))
      ≤ (card α : ℝ) / (2 * (#P.parts : ℝ)) := by gcongr
    _ ≤ ((card α / #P.parts : ℕ) : ℝ) :=
        (div_le_iff₀' (by positivity)).2 (by exact_mod_cast haux.le)
    _ ≤ (#s : ℝ) := by exact_mod_cast hP₁.average_le_card_part hs

private lemma four_cover : ∀ i j k l : Fin 4, i < j → k < l → (i, j) ≠ (k, l) →
    ∃ r : Fin 4, ∀ m : Fin 4, m ≠ r → m = i ∨ m = j ∨ m = k ∨ m = l := by
  decide

set_option maxHeartbeats 800000 in
theorem solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1.H1 := by
  intro δ hδ
  let ε : ℝ := min (δ / 32) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have h32ε : 32 * ε ≤ δ := by have := min_le_left (δ / 32) (1 / 2); linarith
  let d : ℝ := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hd_le : d ≤ 1 / 4 := by dsimp [d]; linarith
  let ε' : ℝ := d ^ 2 / 8
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  have hε'_le : ε' ≤ ε / 8 := by dsimp [ε', d]; nlinarith
  let l : ℕ := Nat.ceil (4 / ε)
  have hl : 4 / ε ≤ (l : ℝ) := Nat.le_ceil _
  let M : ℕ := SzemerediRegularity.bound ε' l
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.pos_of_ne_zero (fun h => by
      have := SzemerediRegularity.le_bound (ε := ε') (l := l)
      have hlpos : 0 < l := Nat.ceil_pos.mpr (by positivity)
      omega)
  let c0 : ℝ := (d ^ 6 / 2048) * (2 / (M : ℝ)) ^ 4
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  let η : ℝ := c0 / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N1, hN1⟩ := exists_nat_gt (8 / c0)
  let N : ℕ := max (max l N1) 1
  refine ⟨η, hη, N, ?_⟩
  intro A E _ _ x hNA hEdense hinj
  have hApos : 0 < Fintype.card A := by
    have : 1 ≤ Fintype.card A := (le_max_right _ _).trans hNA
    omega
  have : Nonempty A := Fintype.card_pos_iff.mp hApos
  let α := Fin 4 × A
  have hcardα : Fintype.card α = 4 * Fintype.card A := by
    simp [α, Fintype.card_prod, Fintype.card_fin]
  have hE_le_sq : Fintype.card E ≤ Fintype.card A ^ 2 := by
    have h1 := Fintype.card_le_of_injective (fun e : E => (x e 0, x e 1)) (hinj 0 1 (by decide))
    simpa [Fintype.card_prod, sq] using h1
  let G : SimpleGraph α := {
    Adj := fun u v => u.1 ≠ v.1 ∧ ∃ e : E, x e u.1 = u.2 ∧ x e v.1 = v.2
    symm := ⟨fun _ _ ⟨hne, e, hu, hv⟩ => ⟨hne.symm, e, hv, hu⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  have hl_le_α : l ≤ Fintype.card α := by
    have h1 : l ≤ Fintype.card A := ((le_max_left l N1).trans (le_max_left _ _)).trans hNA
    omega
  obtain ⟨P, hP₁, hP₂, hP₃, hP₄⟩ := szemeredi_regularity G hε' hl_le_α
  have hP_lb : 4 / ε ≤ (#P.parts : ℝ) := hl.trans (by exact_mod_cast hP₂)
  let G' := G.regularityReduced P ε' d
  have hdel : (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (Fintype.card α ^ 2 : ℕ) :=
    regularityReduced_edges_card_gen hε hε' hε'_le hP₁ hP₄ hP_lb
  -- Step 1: Some e0 : E has all 6 edges surviving in G'.
  have hex_e0 : ∃ e0 : E, ∀ i j : Fin 4, i < j → G'.Adj (i, x e0 i) (j, x e0 j) := by
    by_contra! hmiss
    choose i0 j0 hij0 hnotG' using hmiss
    let missEdge : E → Sym2 α := fun e => s((i0 e, x e (i0 e)), (j0 e, x e (j0 e)))
    have hmem_sdiff : ∀ e : E, missEdge e ∈ G.edgeFinset \ G'.edgeFinset := by
      intro e
      rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset]
      refine ⟨?_, hnotG' e⟩
      exact ⟨(hij0 e).ne, e, rfl, rfl⟩
    have hmiss_inj : Function.Injective missEdge := by
      intro e1 e2 heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : i0 e1 = i0 e2 := congrArg Prod.fst h1
        have hj : j0 e1 = j0 e2 := congrArg Prod.fst h2
        have hxi : x e1 (i0 e1) = x e2 (i0 e1) := by
          have := congrArg Prod.snd h1; simpa [hi] using this
        have hxj : x e1 (j0 e1) = x e2 (j0 e1) := by
          have := congrArg Prod.snd h2; simpa [hj] using this
        exact hinj (i0 e1) (j0 e1) (hij0 e1) (Prod.ext hxi hxj)
      · have hi : i0 e1 = j0 e2 := congrArg Prod.fst h1
        have hj : j0 e1 = i0 e2 := congrArg Prod.fst h2
        have h1' := hij0 e1
        have h2' := hij0 e2
        rw [hi, hj] at h1'
        exact absurd h1' (lt_asymm h2')
    have hE_le_del : Fintype.card E ≤ (G.edgeFinset \ G'.edgeFinset).card := by
      simpa using card_le_card_of_injOn (s := (univ : Finset E)) missEdge
        (fun e _ => hmem_sdiff e) (fun a _ b _ h => hmiss_inj h)
    have hG'sub : G'.edgeFinset ⊆ G.edgeFinset :=
      edgeFinset_mono regularityReduced_le
    have hcard_sdiff_eq : ((G.edgeFinset \ G'.edgeFinset).card : ℝ) =
        (#G.edgeFinset - #G'.edgeFinset : ℝ) := by
      rw [card_sdiff_of_subset hG'sub, Nat.cast_sub (card_le_card hG'sub)]
    have hE_lt : (Fintype.card E : ℝ) < ε * (Fintype.card α ^ 2 : ℕ) := by
      have : (Fintype.card E : ℝ) ≤ ((G.edgeFinset \ G'.edgeFinset).card : ℝ) := by
        exact_mod_cast hE_le_del
      linarith
    have hαsq : (Fintype.card α ^ 2 : ℕ) = 16 * Fintype.card A ^ 2 := by
      rw [hcardα]; ring
    rw [hαsq, Nat.cast_mul, Nat.cast_pow] at hE_lt
    push_cast at hE_lt
    nlinarith [sq_nonneg (Fintype.card A : ℝ)]
  obtain ⟨e0, he0⟩ := hex_e0
  -- Step 2: Extract the 4 pairwise ε'-uniform, d-dense parts U0, U1, U2, U3.
  have hpart_ex : ∀ i : Fin 4, ∃ U ∈ P.parts, (i, x e0 i) ∈ U :=
    fun i => P.exists_mem (mem_univ _)
  choose U hUparts hUmem using hpart_ex
  have hU_pair : ∀ i j : Fin 4, i < j →
      U i ≠ U j ∧ G.IsUniform ε' (U i) (U j) ∧ d ≤ G.edgeDensity (U i) (U j) := by
    intro i j hij
    obtain ⟨_, V1, hV1, V2, hV2, hm1, hm2, hne, hu, hde⟩ := he0 i j hij
    have h1 : U i = V1 := P.disjoint.elim (hUparts i) hV1 (not_disjoint_iff.mpr ⟨_, hUmem i, hm1⟩)
    have h2 : U j = V2 := P.disjoint.elim (hUparts j) hV2 (not_disjoint_iff.mpr ⟨_, hUmem j, hm2⟩)
    rw [h1, h2]
    exact ⟨hne, hu, hde⟩
  have hU_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact P.disjoint (hUparts i) (hUparts j) (hU_pair i j hlt).1
    · exact (P.disjoint (hUparts j) (hUparts i) (hU_pair j i hgt).1).symm
  -- Step 3: Apply k4_counting to (U 0, U 1, U 2, U 3).
  let K4 := (U 0 ×ˢ U 1 ×ˢ U 2 ×ˢ U 3).filter fun (a, b, c, e) ↦
    G.Adj a b ∧ G.Adj a c ∧ G.Adj a e ∧ G.Adj b c ∧ G.Adj b e ∧ G.Adj c e
  have hK4_lb : (d ^ 6 / 2048) * #(U 0) * #(U 1) * #(U 2) * #(U 3) ≤ (#K4 : ℝ) :=
    k4_counting G hd hd_le
      (hU_pair 0 1 (by decide)).2.1 (hU_pair 0 1 (by decide)).2.2
      (hU_pair 0 2 (by decide)).2.1 (hU_pair 0 2 (by decide)).2.2
      (hU_pair 0 3 (by decide)).2.1 (hU_pair 0 3 (by decide)).2.2
      (hU_pair 1 2 (by decide)).2.1 (hU_pair 1 2 (by decide)).2.2
      (hU_pair 1 3 (by decide)).2.1 (hU_pair 1 3 (by decide)).2.2
      (hU_pair 2 3 (by decide)).2.1 (hU_pair 2 3 (by decide)).2.2
  have hU_lb : ∀ i : Fin 4, (2 / (M : ℝ)) * (Fintype.card A : ℝ) ≤ (#(U i) : ℝ) := by
    intro i
    have h1 := card_part_lb hP₁ hP₃ (hUparts i)
    rw [hcardα] at h1
    push_cast at h1
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hEq : 4 * (Fintype.card A : ℝ) / (2 * (M : ℝ)) = (2 / (M : ℝ)) * (Fintype.card A : ℝ) := by
      field_simp [hMposR.ne']; ring
    linarith
  have hK4_c0 : c0 * (Fintype.card A : ℝ) ^ 4 ≤ (#K4 : ℝ) := by
    have h0 := hU_lb 0; have h1 := hU_lb 1; have h2 := hU_lb 2; have h3 := hU_lb 3
    have h01 : ((2 / (M : ℝ)) * (Fintype.card A : ℝ)) ^ 2 ≤ (#(U 0) : ℝ) * #(U 1) := by
      rw [sq]; exact mul_le_mul h0 h1 (by positivity) (by positivity)
    have h23 : ((2 / (M : ℝ)) * (Fintype.card A : ℝ)) ^ 2 ≤ (#(U 2) : ℝ) * #(U 3) := by
      rw [sq]; exact mul_le_mul h2 h3 (by positivity) (by positivity)
    have h0123 : ((2 / (M : ℝ)) * (Fintype.card A : ℝ)) ^ 4 ≤
        (#(U 0) : ℝ) * #(U 1) * #(U 2) * #(U 3) := by
      have hm := mul_le_mul h01 h23 (by positivity) (by positivity)
      linarith [show ((2 / (M : ℝ)) * (Fintype.card A : ℝ)) ^ 4 =
        ((2 / (M : ℝ)) * (Fintype.card A : ℝ)) ^ 2 * ((2 / (M : ℝ)) * (Fintype.card A : ℝ)) ^ 2 by ring,
        show (#(U 0) : ℝ) * #(U 1) * (#(U 2) * #(U 3)) =
        #(U 0) * #(U 1) * #(U 2) * #(U 3) by ring]
    have hmul := mul_le_mul_of_nonneg_left h0123 (by positivity : 0 ≤ d ^ 6 / 2048)
    have hEq : c0 * (Fintype.card A : ℝ) ^ 4 =
        (d ^ 6 / 2048) * ((2 / (M : ℝ)) * (Fintype.card A : ℝ)) ^ 4 := by
      dsimp [c0]; ring
    linarith [show (d ^ 6 / 2048) * (#(U 0) * #(U 1) * #(U 2) * #(U 3) : ℝ) =
      (d ^ 6 / 2048) * #(U 0) * #(U 1) * #(U 2) * #(U 3) by ring]
  -- Step 4: Map K4 injectively into Q_all : Finset (Fin 4 → A) of all 4-cliques across Fin 4.
  let Qall : Finset (Fin 4 → A) :=
    Finset.univ.filter fun q : Fin 4 → A =>
      ∀ i j : Fin 4, i < j → ∃ e : E, x e i = q i ∧ x e j = q j
  have hK4_le_Qall : K4.card ≤ Qall.card := by
    have hperm : ∀ t ∈ K4, ∃ q : Fin 4 → A, q ∈ Qall ∧
        ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset α) = Finset.univ.image (fun i : Fin 4 => (i, q i)) := by
      intro t ht
      obtain ⟨hprod, h01, h02, h03, h12, h13, h23⟩ := mem_filter.mp ht
      let v : Fin 4 → α := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      have hv_adj : ∀ r s : Fin 4, r ≠ s → G.Adj (v r) (v s) := by
        intro r s hrs
        fin_cases r <;> fin_cases s <;>
          first | exact (hrs rfl).elim | exact h01 | exact h01.symm | exact h02 | exact h02.symm
                | exact h03 | exact h03.symm | exact h12 | exact h12.symm | exact h13 | exact h13.symm
                | exact h23 | exact h23.symm
      have hf_inj : Function.Injective (fun r : Fin 4 => (v r).1) := by
        intro r s hrs
        by_contra hne
        exact (hv_adj r s hne).1 hrs
      have hf_surj : Function.Surjective (fun r : Fin 4 => (v r).1) :=
        Finite.injective_iff_surjective.mp hf_inj
      let eFin : Fin 4 ≃ Fin 4 := Equiv.ofBijective (fun r : Fin 4 => (v r).1) ⟨hf_inj, hf_surj⟩
      let q : Fin 4 → A := fun i => (v (eFin.symm i)).2
      have hv_eq : ∀ i : Fin 4, v (eFin.symm i) = (i, q i) := by
        intro i
        apply Prod.ext
        · exact eFin.apply_symm_apply i
        · rfl
      refine ⟨q, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · intro i j hij
        have hne : eFin.symm i ≠ eFin.symm j := fun h => hij.ne (eFin.symm.injective h)
        obtain ⟨_, e, h1, h2⟩ := hv_adj (eFin.symm i) (eFin.symm j) hne
        rw [hv_eq i] at h1
        rw [hv_eq j] at h2
        exact ⟨e, h1, h2⟩
      · ext z
        simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
        constructor
        · intro hz
          have hexr : ∃ r : Fin 4, v r = z := by
            rcases hz with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          obtain ⟨r, rfl⟩ := hexr
          refine ⟨eFin r, ?_⟩
          rw [← hv_eq (eFin r), eFin.symm_apply_apply]
        · rintro ⟨i, rfl⟩
          rw [← hv_eq i]
          generalize eFin.symm i = r
          fin_cases r <;> simp [v]
    choose qOf hqOf_mem hqOf_set using hperm
    let φ : α × α × α × α → (Fin 4 → A) := fun t => if h : t ∈ K4 then qOf t h else fun _ => Classical.arbitrary A
    refine card_le_card_of_injOn φ ?_ ?_
    · intro t ht
      have htm : t ∈ K4 := ht
      change φ t ∈ Qall
      dsimp only [φ]
      rw [dif_pos htm]
      exact hqOf_mem t htm
    · intro t1 ht1 t2 ht2 heq
      have h1 : t1 ∈ K4 := ht1
      have h2 : t2 ∈ K4 := ht2
      change φ t1 = φ t2 at heq
      dsimp only [φ] at heq
      rw [dif_pos h1, dif_pos h2] at heq
      have hset : ({t1.1, t1.2.1, t1.2.2.1, t1.2.2.2} : Finset α) =
          {t2.1, t2.2.1, t2.2.2.1, t2.2.2.2} := by
        rw [hqOf_set t1 h1, hqOf_set t2 h2, heq]
      obtain ⟨hp1, _⟩ := mem_filter.mp h1
      obtain ⟨hp2, _⟩ := mem_filter.mp h2
      have h10 : t1.1 ∈ U 0 := (mem_product.mp hp1).1
      have h11 : t1.2.1 ∈ U 1 := (mem_product.mp (mem_product.mp hp1).2).1
      have h12 : t1.2.2.1 ∈ U 2 := (mem_product.mp (mem_product.mp (mem_product.mp hp1).2).2).1
      have h13 : t1.2.2.2 ∈ U 3 := (mem_product.mp (mem_product.mp (mem_product.mp hp1).2).2).2
      have h20 : t2.1 ∈ U 0 := (mem_product.mp hp2).1
      have h21 : t2.2.1 ∈ U 1 := (mem_product.mp (mem_product.mp hp2).2).1
      have h22 : t2.2.2.1 ∈ U 2 := (mem_product.mp (mem_product.mp (mem_product.mp hp2).2).2).1
      have h23 : t2.2.2.2 ∈ U 3 := (mem_product.mp (mem_product.mp (mem_product.mp hp2).2).2).2
      have huniq : ∀ (i : Fin 4) (u : α), u ∈ U i →
          u ∈ ({t2.1, t2.2.1, t2.2.2.1, t2.2.2.2} : Finset α) →
          u = ![t2.1, t2.2.1, t2.2.2.1, t2.2.2.2] i := by
        intro i u hu hmem
        simp only [mem_insert, mem_singleton] at hmem
        fin_cases i <;> rcases hmem with rfl | rfl | rfl | rfl
        all_goals first
          | rfl
          | exact (Finset.disjoint_left.mp (hU_disj 0 1 (by decide)) hu h21).elim
          | exact (Finset.disjoint_left.mp (hU_disj 0 2 (by decide)) hu h22).elim
          | exact (Finset.disjoint_left.mp (hU_disj 0 3 (by decide)) hu h23).elim
          | exact (Finset.disjoint_left.mp (hU_disj 1 0 (by decide)) hu h20).elim
          | exact (Finset.disjoint_left.mp (hU_disj 1 2 (by decide)) hu h22).elim
          | exact (Finset.disjoint_left.mp (hU_disj 1 3 (by decide)) hu h23).elim
          | exact (Finset.disjoint_left.mp (hU_disj 2 0 (by decide)) hu h20).elim
          | exact (Finset.disjoint_left.mp (hU_disj 2 1 (by decide)) hu h21).elim
          | exact (Finset.disjoint_left.mp (hU_disj 2 3 (by decide)) hu h23).elim
          | exact (Finset.disjoint_left.mp (hU_disj 3 0 (by decide)) hu h20).elim
          | exact (Finset.disjoint_left.mp (hU_disj 3 1 (by decide)) hu h21).elim
          | exact (Finset.disjoint_left.mp (hU_disj 3 2 (by decide)) hu h22).elim
      have he0' : t1.1 = t2.1 := huniq 0 t1.1 h10 (hset ▸ by simp)
      have he1' : t1.2.1 = t2.2.1 := huniq 1 t1.2.1 h11 (hset ▸ by simp)
      have he2' : t1.2.2.1 = t2.2.2.1 := huniq 2 t1.2.2.1 h12 (hset ▸ by simp)
      have he3' : t1.2.2.2 = t2.2.2.2 := huniq 3 t1.2.2.2 h13 (hset ▸ by simp)
      exact Prod.ext he0' (Prod.ext he1' (Prod.ext he2' he3'))
  -- Step 5: Remove degenerate q ∈ Qall that agree with some x e on at least 3 coordinates.
  let Qbad : Finset (Fin 4 → A) :=
    ((univ : Finset (Fin 4)) ×ˢ (univ : Finset E) ×ˢ (univ : Finset A)).image
      (fun (r, e, a) => Function.update (x e) r a)
  have hQbad_card : Qbad.card ≤ 4 * Fintype.card A ^ 3 := by
    calc Qbad.card
        ≤ ((univ : Finset (Fin 4)) ×ˢ (univ : Finset E) ×ˢ (univ : Finset A)).card := card_image_le
      _ = 4 * (Fintype.card E * Fintype.card A) := by
          simp [Fintype.card_fin]
      _ ≤ 4 * (Fintype.card A ^ 2 * Fintype.card A) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hE_le_sq)
      _ = 4 * Fintype.card A ^ 3 := by ring
  let Q := Qall \ Qbad
  refine ⟨Q, ?_, ?_⟩
  · have hsub_card : Qall.card ≤ Q.card + Qbad.card := card_le_card_sdiff_add_card
    have hQallR : c0 * (Fintype.card A : ℝ) ^ 4 ≤ (Qall.card : ℝ) :=
      hK4_c0.trans (by exact_mod_cast hK4_le_Qall)
    have hQbadR : (Qbad.card : ℝ) ≤ 4 * (Fintype.card A : ℝ) ^ 3 := by exact_mod_cast hQbad_card
    have hsubR : (Qall.card : ℝ) ≤ (Q.card : ℝ) + (Qbad.card : ℝ) := by exact_mod_cast hsub_card
    have hN1A : (N1 : ℝ) ≤ (Fintype.card A : ℝ) := by
      exact_mod_cast ((le_max_right l N1).trans (le_max_left _ _)).trans hNA
    have hbig : 8 < c0 * (Fintype.card A : ℝ) := by
      have := (div_lt_iff₀ hc0).mp (hN1.trans_le hN1A)
      linarith
    have h4le : 4 * (Fintype.card A : ℝ) ^ 3 ≤ (c0 / 2) * (Fintype.card A : ℝ) ^ 4 := by
      have hcub : (0 : ℝ) ≤ (Fintype.card A : ℝ) ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right hbig.le hcub
      nlinarith
    dsimp [η]
    linarith
  · intro q hq
    obtain ⟨hqAll, hqNotBad⟩ := mem_sdiff.mp hq
    have hq_adj := (mem_filter.mp hqAll).2
    let side : Fin 4 → Fin 4 → E := fun i j =>
      if h : i < j then Classical.choose (hq_adj i j h) else e0
    have hside_spec : ∀ i j : Fin 4, i < j → x (side i j) i = q i ∧ x (side i j) j = q j := by
      intro i j hij
      simp only [side, dif_pos hij]
      exact Classical.choose_spec (hq_adj i j hij)
    refine ⟨side, hside_spec, ?_⟩
    intro i j k l hij hkl hne heq
    apply hqNotBad
    let e := side i j
    have hi : x e i = q i := (hside_spec i j hij).1
    have hj : x e j = q j := (hside_spec i j hij).2
    have hkl' := hside_spec k l hkl
    have hk : x e k = q k := by
      have h := hkl'.1
      rw [← heq] at h
      exact h
    have hl' : x e l = q l := by
      have h := hkl'.2
      rw [← heq] at h
      exact h
    have hcov : ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l → x e m = q m := by
      intro m hm
      rcases hm with h | h | h | h
      · rw [h]; exact hi
      · rw [h]; exact hj
      · rw [h]; exact hk
      · rw [h]; exact hl'
    obtain ⟨r, hr⟩ := four_cover i j k l hij hkl hne
    refine mem_image.mpr ⟨(r, e, q r), mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩, ?_⟩
    funext m
    by_cases hmr : m = r
    · subst hmr; simp
    · simp [Function.update_of_ne hmr, hcov m (hr m hmr)]

end OMA.Proof_Erdos101_R9_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1.H1 :=
  OMA.Proof_Erdos101_R9_H2_R1_H2_R1_H1.solution
