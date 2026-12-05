import OMAReductions.R_Erdos101_erdos_101_R17_H2_R1

namespace OMA.P_Erdos101_erdos_101_R17_H2_R1_H1

open Finset EuclideanGeometry
open scoped BigOperators Classical

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma mem_line_iff_exists_lineMap (p q r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ ∃ s : ℝ, AffineMap.lineMap p q s = r := by
  constructor
  · intro hr
    let L0 : AffineSubspace ℝ ℝ² :=
      { carrier := Set.range (AffineMap.lineMap p q)
        smul_vsub_vadd_mem' := by
          rintro c _ _ _ ⟨s1, rfl⟩ ⟨s2, rfl⟩ ⟨s3, rfl⟩
          refine ⟨c * (s1 - s2) + s3, ?_⟩
          ext i; simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring }
    have hle : line[ℝ, p, q] ≤ L0 := affineSpan_le.mpr (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩)
    exact hle hr
  · rintro ⟨s, rfl⟩
    exact AffineMap.lineMap_mem s (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)

private lemma line_eq_of_mem_of_ne {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_le.mpr (by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  obtain ⟨sp, hsp⟩ := (mem_line_iff_exists_lineMap a b p).mp hp
  obtain ⟨sq, hsq⟩ := (mem_line_iff_exists_lineMap a b q).mp hq
  have hsne : sq - sp ≠ 0 := fun h => hpq (by
    have h' : sp = sq := by linarith
    rw [← hsp, ← hsq, h'])
  have ha : a ∈ line[ℝ, p, q] := (mem_line_iff_exists_lineMap p q a).mpr ⟨-sp / (sq - sp), by
    rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp [hsne]; ring⟩
  have hb : b ∈ line[ℝ, p, q] := (mem_line_iff_exists_lineMap p q b).mpr ⟨(1 - sp) / (sq - sp), by
    rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp [hsne]; ring⟩
  exact le_antisymm hle (affineSpan_le.mpr (by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption))

private theorem h1_80519 :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
      ∀ S H : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
        H ⊆ S → η * (S.card : ℝ) ≤ (H.card : ℝ) →
        (∀ b ∈ H, η * (S.card : ℝ) ≤
          (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ)) →
        ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ∃ T : Finset ℝ², T ⊆ S ∧ ρ * (S.card : ℝ) ≤ (T.card : ℝ) ∧
          ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
            line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, u, x] ≠ line[ℝ, v, x] := by
  intro η hη
  refine ⟨η ^ 4, by positivity, Nat.ceil (10 / η ^ 4) + 10, ?_⟩
  intro S H hSN hcap hHS hHcard hdeg
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hSbig : 10 / η ^ 4 ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (10 / η ^ 4) ≤ S.card by omega))
  have hη4S : 10 ≤ η ^ 4 * (S.card : ℝ) := by
    have := (div_le_iff₀ (show (0 : ℝ) < η ^ 4 by positivity)).mp hSbig; linarith
  have hHleS : (H.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hHS
  have hη_le1 : η ≤ 1 := by nlinarith
  have hη2S : 10 ≤ η ^ 2 * (S.card : ℝ) := by
    have hη2_le1 : η ^ 2 ≤ 1 := by nlinarith
    have : η ^ 4 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    nlinarith
  -- Helper: any L ∈ linesWithPointsFor 4 S has (S.filter (· ∈ L)).card = 4
  have hline4 : ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²), (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p; simp [and_comm]
    rw [← Set.ncard_coe_finset, hcoe, hL.2]
  -- Helper: for any b ∈ H, |{x ∈ S \ {b} | line[ℝ, b, x] ∈ linesWithPointsFor 4 S}| ≥ 3 * η * |S|
  let nbr : ℝ² → Finset ℝ² := fun b => (S.erase b).filter (fun x => line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hnbr_ge : ∀ b ∈ H, 3 * η * (S.card : ℝ) ≤ ((nbr b).card : ℝ) := by
    intro b hb
    have hLb_fin : ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).Finite := by
      refine ((S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet).subset ?_
      intro L hL
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hL.1.1
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)
    let Lb : Finset (AffineSubspace ℝ ℝ²) := hLb_fin.toFinset
    have hLb_card : (Lb.card : ℝ) = ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard := by
      exact_mod_cast (Set.ncard_eq_toFinset_card _ hLb_fin).symm
    have hbiU_sub : Lb.biUnion (fun L => (S.erase b).filter (fun x => x ∈ L)) ⊆ nbr b := by
      intro x hx
      obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp hx
      have hLmem := (Set.Finite.mem_toFinset hLb_fin).mp hL
      obtain ⟨hx_er, hxinL⟩ := Finset.mem_filter.mp hxL
      have hxb : b ≠ x := (Finset.mem_erase.mp hx_er).1.symm
      obtain ⟨p, _, q, _, _, hLeq⟩ := hLmem.1.1
      have hline_eq : line[ℝ, b, x] = L := by
        rw [← hLeq]
        exact line_eq_of_mem_of_ne hxb (hLeq ▸ hLmem.2) (hLeq ▸ hxinL)
      exact Finset.mem_filter.mpr ⟨hx_er, hline_eq ▸ hLmem.1⟩
    have hdisj : (Lb : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.erase b).filter (fun x => x ∈ L)) := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hL1m := (Set.Finite.mem_toFinset hLb_fin).mp hL1
      have hL2m := (Set.Finite.mem_toFinset hLb_fin).mp hL2
      have hxb : b ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hx1).1).1.symm
      obtain ⟨p1, _, q1, _, _, hLeq1⟩ := hL1m.1.1
      obtain ⟨p2, _, q2, _, _, hLeq2⟩ := hL2m.1.1
      have e1 : line[ℝ, b, x] = L1 := by rw [← hLeq1]; exact line_eq_of_mem_of_ne hxb (hLeq1 ▸ hL1m.2) (hLeq1 ▸ (Finset.mem_filter.mp hx1).2)
      have e2 : line[ℝ, b, x] = L2 := by rw [← hLeq2]; exact line_eq_of_mem_of_ne hxb (hLeq2 ▸ hL2m.2) (hLeq2 ▸ (Finset.mem_filter.mp hx2).2)
      exact hne (e1.symm.trans e2)
    have heach3 : ∀ L ∈ Lb, ((S.erase b).filter (fun x => x ∈ L)).card = 3 := by
      intro L hL
      have hLmem := (Set.Finite.mem_toFinset hLb_fin).mp hL
      have h4 := hline4 L hLmem.1
      have heq : (S.erase b).filter (fun x => x ∈ L) = (S.filter (fun x => x ∈ L)).erase b := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have hbmem : b ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hHS hb, hLmem.2⟩
      rw [heq, Finset.card_erase_of_mem hbmem, h4]
    have hnat : 3 * Lb.card ≤ (nbr b).card := by
      calc 3 * Lb.card = ∑ _L ∈ Lb, 3 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ = ∑ L ∈ Lb, ((S.erase b).filter (fun x => x ∈ L)).card := (Finset.sum_congr rfl heach3).symm
        _ = (Lb.biUnion (fun L => (S.erase b).filter (fun x => x ∈ L))).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (nbr b).card := Finset.card_le_card hbiU_sub
    have hR : 3 * (Lb.card : ℝ) ≤ ((nbr b).card : ℝ) := by exact_mod_cast hnat
    have hd := hdeg b hb
    rw [← hLb_card] at hd
    linarith
  -- Flip to c(x) := |{b ∈ H | x ∈ nbr b}|
  let cdeg : ℝ² → ℕ := fun x => (H.filter (fun b => x ∈ nbr b)).card
  have hsum_cdeg : ∑ x ∈ S, cdeg x = ∑ b ∈ H, (nbr b).card := by
    have h1 : ∀ x ∈ S, cdeg x = ∑ b ∈ H, if x ∈ nbr b then 1 else 0 := fun x _ => by
      simp only [cdeg, Finset.card_filter]
    have h2 : ∀ b ∈ H, (nbr b).card = ∑ x ∈ S, if x ∈ nbr b then 1 else 0 := fun b _ => by
      rw [← Finset.card_filter]
      congr 1; ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
  set C : ℝ := ∑ x ∈ S, (cdeg x : ℝ)
  have hC_ge : 3 * η ^ 2 * (S.card : ℝ) ^ 2 ≤ C := by
    have hCeq : C = ∑ b ∈ H, ((nbr b).card : ℝ) := by
      simp only [C, ← Nat.cast_sum, hsum_cdeg]
    rw [hCeq]
    calc 3 * η ^ 2 * (S.card : ℝ) ^ 2
        = (η * (S.card : ℝ)) * (3 * η * (S.card : ℝ)) := by ring
      _ ≤ (H.card : ℝ) * (3 * η * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hHcard (by positivity)
      _ = ∑ _b ∈ H, (3 * η * (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ H, ((nbr b).card : ℝ) := Finset.sum_le_sum hnbr_ge
  -- Double-count common neighbors over H.offDiag!
  let CN : ℝ² × ℝ² → Finset ℝ² := fun uv => S.filter (fun x => x ∈ nbr uv.1 ∧ x ∈ nbr uv.2)
  have hCN_sum : ∑ uv ∈ H.offDiag, (CN uv).card = ∑ x ∈ S, (cdeg x * cdeg x - cdeg x) := by
    have hL : ∑ uv ∈ H.offDiag, (CN uv).card =
        ((S ×ˢ H.offDiag).filter (fun xuv => xuv.1 ∈ nbr xuv.2.1 ∧ xuv.1 ∈ nbr xuv.2.2)).card := by
      simp only [CN, Finset.card_filter, Finset.sum_product_right]
    have hR : ∑ x ∈ S, (cdeg x * cdeg x - cdeg x) =
        ((S ×ˢ H.offDiag).filter (fun xuv => xuv.1 ∈ nbr xuv.2.1 ∧ xuv.1 ∈ nbr xuv.2.2)).card := by
      have hterm : ∀ x ∈ S, cdeg x * cdeg x - cdeg x =
          (H.offDiag.filter (fun uv => x ∈ nbr uv.1 ∧ x ∈ nbr uv.2)).card := by
        intro x _
        have heq : (H.filter (fun b => x ∈ nbr b)).offDiag =
            H.offDiag.filter (fun uv => x ∈ nbr uv.1 ∧ x ∈ nbr uv.2) := by
          ext uv; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
        rw [← heq, Finset.offDiag_card]
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.card_filter, Finset.sum_product]
    rw [hL, hR]
  have hCN_sum_ge : (9 / 2 : ℝ) * η ^ 4 * (S.card : ℝ) ^ 3 ≤ ∑ uv ∈ H.offDiag, ((CN uv).card : ℝ) := by
    have hcast : ∑ uv ∈ H.offDiag, ((CN uv).card : ℝ) = (∑ x ∈ S, (cdeg x : ℝ) ^ 2) - C := by
      rw [← Nat.cast_sum, hCN_sum, Nat.cast_sum]
      have heq : ∑ x ∈ S, ((cdeg x * cdeg x - cdeg x : ℕ) : ℝ) =
          ∑ x ∈ S, ((cdeg x : ℝ) ^ 2 - (cdeg x : ℝ)) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, sq]
      rw [heq, Finset.sum_sub_distrib]
    rw [hcast]
    have hcs := sq_sum_le_card_mul_sum_sq S (fun x => (cdeg x : ℝ))
    have hC_pos : 0 ≤ C := le_trans (by positivity) hC_ge
    have hC_ge2S : 2 * (S.card : ℝ) ≤ C := by
      have : 2 * (S.card : ℝ) ≤ 3 * η ^ 2 * (S.card : ℝ) ^ 2 := by
        nlinarith [hη2S, hSpos]
      linarith
    have hhalf : C / 2 ≤ C - (S.card : ℝ) := by linarith
    have h1 : C * (C / 2) ≤ C * (C - (S.card : ℝ)) := mul_le_mul_of_nonneg_left hhalf hC_pos
    have h2 : (3 * η ^ 2 * (S.card : ℝ) ^ 2) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hC_ge 2
    have h3 : (9 / 2 : ℝ) * η ^ 4 * (S.card : ℝ) ^ 4 ≤ (S.card : ℝ) * ((∑ x ∈ S, (cdeg x : ℝ) ^ 2) - C) := by
      nlinarith [hcs, h1, h2]
    nlinarith [hSpos]
  -- Pigeonhole over H.offDiag!
  have hHoff_ne : H.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hCN_sum_ge
    nlinarith [show (0 : ℝ) < (9 / 2 : ℝ) * η ^ 4 * (S.card : ℝ) ^ 3 by positivity]
  obtain ⟨uv0, huv0, huv0_max⟩ := Finset.exists_max_image H.offDiag (fun uv => (CN uv).card) hHoff_ne
  have hCN0_ge : (9 / 2 : ℝ) * η ^ 4 * (S.card : ℝ) ≤ ((CN uv0).card : ℝ) := by
    have hHoff_le : (H.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have hnat : H.offDiag.card ≤ S.card * S.card := by
        rw [Finset.offDiag_card]
        have := Nat.mul_le_mul (Finset.card_le_card hHS) (Finset.card_le_card hHS)
        omega
      have : H.offDiag.card ≤ S.card ^ 2 := by simpa [sq] using hnat
      exact_mod_cast this
    have hsum_le : ∑ uv ∈ H.offDiag, ((CN uv).card : ℝ) ≤ (S.card : ℝ) ^ 2 * ((CN uv0).card : ℝ) := by
      calc ∑ uv ∈ H.offDiag, ((CN uv).card : ℝ)
          ≤ ∑ _uv ∈ H.offDiag, ((CN uv0).card : ℝ) :=
            Finset.sum_le_sum (fun uv huv => by exact_mod_cast huv0_max uv huv)
        _ = (H.offDiag.card : ℝ) * ((CN uv0).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) ^ 2 * ((CN uv0).card : ℝ) :=
            mul_le_mul_of_nonneg_right hHoff_le (Nat.cast_nonneg _)
    nlinarith [show (0 : ℝ) < (S.card : ℝ) ^ 2 by positivity]
  obtain ⟨huH, hvH, huv_ne⟩ := Finset.mem_offDiag.mp huv0
  -- Filter out points x ∈ CN uv0 with line[ℝ, u, x] = line[ℝ, v, x] (all lie on line[ℝ, u, v], hence ≤ 4!)
  let T := (CN uv0).filter (fun x => line[ℝ, uv0.1, x] ≠ line[ℝ, uv0.2, x])
  let Bad := (CN uv0).filter (fun x => line[ℝ, uv0.1, x] = line[ℝ, uv0.2, x])
  have hBad_le4 : Bad.card ≤ 4 := by
    have hBad_sub : Bad ⊆ S.filter (fun x => x ∈ line[ℝ, uv0.1, uv0.2]) := by
      intro x hx
      obtain ⟨hxCN, hleq⟩ := Finset.mem_filter.mp hx
      have hxS := (Finset.mem_filter.mp hxCN).1
      have hxu : x ≠ uv0.1 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxCN).2.1).1).1
      have hv_on : uv0.2 ∈ line[ℝ, uv0.1, x] := hleq ▸ left_mem_affineSpan_pair ℝ uv0.2 x
      have hu_on : uv0.1 ∈ line[ℝ, uv0.1, x] := left_mem_affineSpan_pair ℝ uv0.1 x
      have hline_uv : line[ℝ, uv0.1, uv0.2] = line[ℝ, uv0.1, x] :=
        line_eq_of_mem_of_ne huv_ne hu_on hv_on
      exact Finset.mem_filter.mpr ⟨hxS, hline_uv ▸ right_mem_affineSpan_pair ℝ uv0.1 x⟩
    by_contra hgt
    have h5 : 5 ≤ (S.filter (fun x => x ∈ line[ℝ, uv0.1, uv0.2])).card := by
      have := Finset.card_le_card hBad_sub; omega
    obtain ⟨T5, hT5sub, hT5card⟩ := Finset.exists_subset_card_eq h5
    have hcol : Collinear ℝ (T5 : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨uv0.1, uv0.2 -ᵥ uv0.1, fun p hp => ?_⟩
      obtain ⟨s, hs⟩ := (mem_line_iff_exists_lineMap uv0.1 uv0.2 p).mp (Finset.mem_filter.mp (hT5sub hp)).2
      exact ⟨s, hs.symm⟩
    exact hcap (T5 : Set ℝ²) (Finset.coe_subset.mpr (hT5sub.trans (Finset.filter_subset _ _)))
      T5.finite_toSet (by rw [Set.ncard_coe_finset, hT5card]) hcol
  have hT_card : T.card + Bad.card = (CN uv0).card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun x => line[ℝ, uv0.1, x] = line[ℝ, uv0.2, x])
  have hT_ge : η ^ 4 * (S.card : ℝ) ≤ (T.card : ℝ) := by
    have h1 : (T.card : ℝ) + (Bad.card : ℝ) = ((CN uv0).card : ℝ) := by exact_mod_cast hT_card
    have h2 : (Bad.card : ℝ) ≤ 4 := by exact_mod_cast hBad_le4
    linarith
  refine ⟨uv0.1, huH, uv0.2, hvH, huv_ne, T, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hT_ge, ?_⟩
  intro x hx
  obtain ⟨hxCN, hneq⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hxu, hxv⟩ := Finset.mem_filter.mp hxCN
  obtain ⟨hxu_er, hxu_L⟩ := Finset.mem_filter.mp hxu
  obtain ⟨hxv_er, hxv_L⟩ := Finset.mem_filter.mp hxv
  exact ⟨(Finset.mem_erase.mp hxu_er).1, (Finset.mem_erase.mp hxv_er).1, hxu_L, hxv_L, hneq⟩

end OMA.P_Erdos101_erdos_101_R17_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R1.H1 :=
  OMA.P_Erdos101_erdos_101_R17_H2_R1_H1.h1_80519
