import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1

/-! Discard anchor incidences and overlapping witness sets by finite counting. -/

open EuclideanGeometry Finset
open scoped Classical

-- Counting lemmas adapted from Erdos101.erdos_101.R3.H2.R3.
namespace AnchorCleanup

-- Adapted from @barislabs note #189753.
private theorem at_most_four (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  classical
  by_contra h
  have large : 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨U, sub, five⟩ := Finset.exists_subset_card_eq large
  apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hp)).2
  exact ⟨u, hu.symm⟩

-- Adapted from @barislabs note #189769.
private theorem lines_meeting_anchors_card (T B : Finset ℝ²)
    (L4 : Finset (AffineSubspace ℝ ℝ²))
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (L4.filter (fun L => ∃ a ∈ B, a ∈ L)).card ≤ B.card * T.card := by
  classical
  let candidates := (B ×ˢ T).image (fun e => line[ℝ, e.1, e.2])
  have incl : L4.filter (fun L => ∃ a ∈ B, a ∈ L) ⊆ candidates := by
    intro L hL
    obtain ⟨hL_mem, a, ha, onL⟩ := Finset.mem_filter.mp hL
    have hL' := hL4 L hL_mem
    dsimp only [linesWithPointsFor] at hL'
    rcases hL'.1 with ⟨p, hp, q, hq, pq, rfl⟩
    obtain ⟨x, hx, ne, hline⟩ : ∃ x ∈ T, a ≠ x ∧ x ∈ line[ℝ, p, q] := by
      by_cases ap : a = p
      · exact ⟨q, hq, ap ▸ pq, right_mem_affineSpan_pair ..⟩
      · exact ⟨p, hp, ap, left_mem_affineSpan_pair ..⟩
    exact Finset.mem_image.mpr
      ⟨(a, x), Finset.mem_product.mpr ⟨ha, hx⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne onL hline ne⟩
  calc (L4.filter (fun L => ∃ a ∈ B, a ∈ L)).card
      ≤ candidates.card := Finset.card_le_card incl
    _ ≤ (B ×ˢ T).card := Finset.card_image_le
    _ = B.card * T.card := Finset.card_product ..

-- Adapted from @barislabs note #189769.
private theorem shared_lines_card (T B U : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (L4 : Finset (AffineSubspace ℝ ℝ²))
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (cap : NonCollinearFor 5 (T : Set ℝ²))
    (size : ∀ p ∈ T \ B, (W p).card ≤ 4)
    (cover : ∀ q ∈ T \ B, ∀ a ∈ W q, ∃ b ∈ B, q ∈ line[ℝ, a, b]) :
    (L4.filter (fun L =>
      ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ ∃ a ∈ W p, a ∈ W q)).card ≤
    (T \ B).card * (16 * B.card) := by
  classical
  let joins (p a b : ℝ²) := (T.filter (fun q => q ∈ line[ℝ, a, b])).image (fun q => line[ℝ, p, q])
  let pencil (p a : ℝ²) := B.biUnion (joins p a)
  let throughPoint (p : ℝ²) := (W p).biUnion (pencil p)
  let candidates := (T \ B).biUnion throughPoint
  have incl :
      L4.filter (fun L =>
        ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ ∃ a ∈ W p, a ∈ W q) ⊆
      candidates := by
    intro L hL
    obtain ⟨hL_mem, p, hp, q, hq, ne, pl, ql, a, ap, aq⟩ := Finset.mem_filter.mp hL
    have hL' := hL4 L hL_mem
    dsimp only [linesWithPointsFor] at hL'
    rcases hL'.1 with ⟨u, _, v, _, _, rfl⟩
    obtain ⟨b, hb, qab⟩ := cover q hq a aq
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hp, Finset.mem_biUnion.mpr ⟨a, ap, Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩⟩⟩
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, qab⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne pl ql ne⟩
  have pencil_size (p a : ℝ²) : (pencil p a).card ≤ B.card * 4 :=
    calc (pencil p a).card
        ≤ ∑ b ∈ B, (joins p a b).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ B, 4 := Finset.sum_le_sum fun b _ =>
          Finset.card_image_le.trans (at_most_four T cap a b)
      _ = B.card * 4 := by simp
  have point_size (p : ℝ²) (hp : p ∈ T \ B) : (throughPoint p).card ≤ 16 * B.card :=
    calc (throughPoint p).card
        ≤ ∑ a ∈ W p, (pencil p a).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ W p, B.card * 4 := Finset.sum_le_sum fun a _ => pencil_size p a
      _ = (W p).card * (B.card * 4) := by simp
      _ ≤ 4 * (B.card * 4) := Nat.mul_le_mul_right _ (size p hp)
      _ = 16 * B.card := by ring
  calc (L4.filter (fun L =>
          ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ ∃ a ∈ W p, a ∈ W q)).card
      ≤ candidates.card := Finset.card_le_card incl
    _ ≤ ∑ p ∈ T \ B, (throughPoint p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T \ B, 16 * B.card := Finset.sum_le_sum point_size
    _ = (T \ B).card * (16 * B.card) := by simp

private lemma four_set_card_le {a b c d : ℝ²} : ({a, b, c, d} : Finset ℝ²).card ≤ 4 := by
  calc
    _ ≤ ({b, c, d} : Finset ℝ²).card + 1 := Finset.card_insert_le ..
    _ ≤ (({c, d} : Finset ℝ²).card + 1) + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le ..) _
    _ ≤ ((({d} : Finset ℝ²).card + 1) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) _) _
    _ = 4 := by simp

end AnchorCleanup

open AnchorCleanup OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1.H1
  intro gen T B G U hcap hGB _hBT hUT hgen A hA
  have select (p : ℝ²) (hp : p ∈ U \ B) :
      ∃ W : Finset ℝ²,
        ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
          W = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧
          line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, rest⟩ :=
      (hgen p (mem_sdiff.mp hp).1).resolve_left (fun h => (mem_sdiff.mp hp).2 (hGB h))
    exact ⟨{a,b,c,d}, a,ha,b,hb,c,hc,d,hd,rfl,rest⟩
  choose chosen hChosen using select
  let W (p : ℝ²) := if hp : p ∈ U \ B then chosen p hp else ∅
  have hW (p : ℝ²) (hp : p ∈ U \ B) :
      ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        W p = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧
        line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
    simpa only [W, dif_pos hp] using hChosen p hp
  have support (p : ℝ²) (hp : p ∈ U \ B) : W p ⊆ G ∧ (W p).card ≤ 4 ∧ gen (W p) p := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hw, rest⟩ := hW p hp
    rw [hw]
    refine ⟨?_, four_set_card_le, Or.inr ⟨a, by simp, b, by simp, c, by simp, d, by simp, rest⟩⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have outside (p : ℝ²) (ha : (W p).Nonempty) : p ∈ U \ B := by
    by_contra h
    have hw : W p = ∅ := by simp only [W, dif_neg h]
    exact (not_nonempty_iff_eq_empty.mpr hw) ha
  let anchor (L : AffineSubspace ℝ ℝ²) : Prop := ∃ a ∈ B, a ∈ L
  let collision (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ ∃ a ∈ W p, a ∈ W q
  let J := A.filter (fun L => ¬ anchor L ∧ ¬ collision L)
  refine ⟨J, Finset.filter_subset .., ?_, ?_⟩
  · have split : A.card ≤ J.card + (A.filter anchor).card + (A.filter collision).card := by
      have he : J ∪ (A.filter anchor ∪ A.filter collision) = A := by
        ext L
        simp only [J, mem_union, mem_filter]
        by_cases ha : anchor L <;> by_cases hc : collision L <;> simp [ha, hc]
      calc
        _ = (J ∪ (A.filter anchor ∪ A.filter collision)).card := by rw [he]
        _ ≤ J.card + (A.filter anchor ∪ A.filter collision).card := card_union_le ..
        _ ≤ _ := by
          have hh := card_union_le (A.filter anchor) (A.filter collision)
          omega
    have ha : (A.filter anchor).card ≤ B.card * T.card :=
      (lines_meeting_anchors_card U B A hA).trans
        (Nat.mul_le_mul_left _ (Finset.card_le_card hUT))
    have hc : (A.filter collision).card ≤ T.card * (16 * B.card) := by
      refine (shared_lines_card T B U W A hA hcap ?_ ?_).trans
        (Nat.mul_le_mul_right _ (Finset.card_le_card sdiff_subset))
      · intro p _
        by_cases h : (W p).Nonempty
        · exact (support p (outside p h)).2.1
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
          omega
      · intro p _ x hx
        obtain ⟨a, ha, b, hb, c, hc, d, hd, hw, _, _, _, pl, pr⟩ :=
          hW p (outside p ⟨x,hx⟩)
        rw [hw] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨b, hGB hb, pl⟩
        · exact ⟨a, hGB ha, by simpa only [Set.pair_comm x a] using pl⟩
        · exact ⟨d, hGB hd, pr⟩
        · exact ⟨c, hGB hc, by simpa only [Set.pair_comm x c] using pr⟩
    calc
      _ ≤ J.card + B.card * T.card + T.card * (16 * B.card) := by omega
      _ = _ := by ring
  · let pts (L : AffineSubspace ℝ ℝ²) := U.filter (fun x => x ∈ L)
    let e (L : AffineSubspace ℝ ℝ²) (h : L ∈ A) :
        Fin 4 ≃ pts L := (Finset.equivFinOfCardEq (four_points (hA L h))).symm
    let p (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ² :=
      if h : L ∈ A then (e L h i).val else 0
    refine ⟨p, fun L i => W (p L i), ?_⟩
    intro L hL
    obtain ⟨ha, hn, hcoll⟩ := mem_filter.mp hL
    have pm (i : Fin 4) : p L i ∈ pts L := by
      simpa only [p, dif_pos ha] using (e L ha i).property
    have pi : Function.Injective (p L) := by
      intro i j hij
      apply (e L ha).injective
      apply Subtype.ext
      simpa only [p, dif_pos ha] using hij
    have pU (i : Fin 4) := (mem_filter.mp (pm i)).1
    have pL (i : Fin 4) := (mem_filter.mp (pm i)).2
    have pB (i : Fin 4) : p L i ∉ B := fun h => hn ⟨p L i, h, pL i⟩
    have pT (i : Fin 4) : p L i ∈ T \ B := mem_sdiff.mpr ⟨hUT (pU i), pB i⟩
    refine ⟨pi, (line_through (hA L ha) (pL 0) (pL 1) (pi.ne (by decide))).symm, ?_, ?_⟩
    · intro i j hij
      exact disjoint_left.mpr (fun x hx hx' =>
        hcoll ⟨p L i, pT i, p L j, pT j, pi.ne hij, pL i, pL j, x, hx, hx'⟩)
    · intro i
      obtain ⟨hs, hc, hg⟩ := support (p L i) (mem_sdiff.mpr ⟨pU i, pB i⟩)
      exact ⟨hs, hc, pU i, pB i, pL i, hg⟩
