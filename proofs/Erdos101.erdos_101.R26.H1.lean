import OMAReductions.R_Erdos101_erdos_101_R26
import Mathlib.Tactic

/-!
# Proof of Erdos101.erdos_101.R26.H1

Constructs the explicit Cramer-rule line-intersection map `g (L, M)` across two pencils
`Ba = {L ∈ B : a ∈ L ∧ b ∉ L}` and `Bb = {M ∈ B : b ∈ M ∧ a ∉ M}` (`a ≠ b ∈ S`). For each `L ∈ Ba`,
at most `1` line `M ∈ Bb` is parallel to `L` (`det2 = 0`) and at most `3` non-parallel lines `M ∈ Bb`
intersect `L` at a point of `(S ∩ L) \ {a}`, leaving `|Ba| * |Bb| ≤ |E| + 4 * |Ba|` transverse
off-`S` crossings on which `g` is strictly injective.
-/

namespace ProofErdos101R26H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private noncomputable def ptOf (S : Finset ℝ²) (x : ℝ²) (L : AffineSubspace ℝ ℝ²) : ℝ² :=
  if h : ((S.filter (fun p => p ∈ L)).erase x).Nonempty then Classical.choose h else x

private lemma ptOf_spec {S : Finset ℝ²} {x : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ptOf S x L ≠ x ∧ ptOf S x L ∈ S ∧ ptOf S x L ∈ L := by
  have hc4 := four_points hL
  have hsub : 3 ≤ ((S.filter (fun p => p ∈ L)).erase x).card := by
    by_cases hx : x ∈ S.filter (fun p => p ∈ L)
    · have h1 := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  have hne : ((S.filter (fun p => p ∈ L)).erase x).Nonempty :=
    Finset.card_pos.mp (by omega)
  dsimp [ptOf]
  rw [dif_pos hne]
  have hmem := Classical.choose_spec hne
  obtain ⟨hnotx, hfilt⟩ := Finset.mem_erase.mp hmem
  obtain ⟨hinS, hinL⟩ := Finset.mem_filter.mp hfilt
  exact ⟨hnotx, hinS, hinL⟩

private def det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma sub_coord_nonzero {p x : ℝ²} (hne : p ≠ x) :
    (p - x) 0 ≠ 0 ∨ (p - x) 1 ≠ 0 := by
  by_contra! hall
  apply hne
  apply r2_ext
  · have h0 : p 0 - x 0 = 0 := by simpa [PiLp.sub_apply] using hall.1
    linarith
  · have h1 : p 1 - x 1 = 0 := by simpa [PiLp.sub_apply] using hall.2
    linarith

private lemma det2_trans_real {u0 u1 v10 v11 v20 v21 : ℝ} (hu : u0 ≠ 0 ∨ u1 ≠ 0)
    (h1 : u0 * v11 - u1 * v10 = 0) (h2 : u0 * v21 - u1 * v20 = 0) :
    v10 * v21 - v11 * v20 = 0 := by
  rcases hu with hu0 | hu1
  · have hmul : u0 * (v10 * v21 - v11 * v20) = 0 := by linear_combination v10 * h2 - v20 * h1
    exact (mul_eq_zero.mp hmul).resolve_left hu0
  · have hmul : u1 * (v10 * v21 - v11 * v20) = 0 := by linear_combination v11 * h2 - v21 * h1
    exact (mul_eq_zero.mp hmul).resolve_left hu1

private lemma det2_trans {u v1 v2 : ℝ²} (hu : u 0 ≠ 0 ∨ u 1 ≠ 0)
    (h1 : det2 u v1 = 0) (h2 : det2 u v2 = 0) : det2 v1 v2 = 0 :=
  det2_trans_real hu h1 h2

private lemma cramer_real {a0 a1 b0 b1 u0 u1 v0 v1 : ℝ} (hd : u0 * v1 - u1 * v0 ≠ 0) :
    (((b0 - a0) * v1 - (b1 - a1) * v0) / (u0 * v1 - u1 * v0)) * u0 + a0 =
      (((b0 - a0) * u1 - (b1 - a1) * u0) / (u0 * v1 - u1 * v0)) * v0 + b0 ∧
    (((b0 - a0) * v1 - (b1 - a1) * v0) / (u0 * v1 - u1 * v0)) * u1 + a1 =
      (((b0 - a0) * u1 - (b1 - a1) * u0) / (u0 * v1 - u1 * v0)) * v1 + b1 := by
  let d := u0 * v1 - u1 * v0
  have hd' : d ≠ 0 := hd
  change (((b0 - a0) * v1 - (b1 - a1) * v0) / d) * u0 + a0 =
      (((b0 - a0) * u1 - (b1 - a1) * u0) / d) * v0 + b0 ∧
    (((b0 - a0) * v1 - (b1 - a1) * v0) / d) * u1 + a1 =
      (((b0 - a0) * u1 - (b1 - a1) * u0) / d) * v1 + b1
  constructor
  · apply mul_right_cancel₀ hd'
    rw [add_mul, add_mul, mul_right_comm _ u0 d, div_mul_cancel₀ _ hd',
      mul_right_comm _ v0 d, div_mul_cancel₀ _ hd']
    dsimp [d]; ring
  · apply mul_right_cancel₀ hd'
    rw [add_mul, add_mul, mul_right_comm _ u1 d, div_mul_cancel₀ _ hd',
      mul_right_comm _ v1 d, div_mul_cancel₀ _ hd']
    dsimp [d]; ring

private lemma cramer_intersection {a p b q : ℝ²} (hd : det2 (p - a) (q - b) ≠ 0) :
    AffineMap.lineMap a p
        (((b 0 - a 0) * (q - b) 1 - (b 1 - a 1) * (q - b) 0) / det2 (p - a) (q - b)) =
      AffineMap.lineMap b q
        (((b 0 - a 0) * (p - a) 1 - (b 1 - a 1) * (p - a) 0) / det2 (p - a) (q - b)) := by
  have hu0 : p 0 - a 0 = (p - a) 0 := by simp [PiLp.sub_apply]
  have hu1 : p 1 - a 1 = (p - a) 1 := by simp [PiLp.sub_apply]
  have hv0 : q 0 - b 0 = (q - b) 0 := by simp [PiLp.sub_apply]
  have hv1 : q 1 - b 1 = (q - b) 1 := by simp [PiLp.sub_apply]
  obtain ⟨hc0, hc1⟩ := cramer_real (a0 := a 0) (a1 := a 1) (b0 := b 0) (b1 := b 1)
    (u0 := (p - a) 0) (u1 := (p - a) 1) (v0 := (q - b) 0) (v1 := (q - b) 1) hd
  apply r2_ext
  · rw [lineMap_coord, lineMap_coord, hu0, hv0]; exact hc0
  · rw [lineMap_coord, lineMap_coord, hu1, hv1]; exact hc1

private lemma collinear_real {b0 b1 q10 q11 q20 q21 : ℝ}
    (hv1 : q10 - b0 ≠ 0 ∨ q11 - b1 ≠ 0)
    (hd : (q10 - b0) * (q21 - b1) - (q11 - b1) * (q20 - b0) = 0) :
    ∃ r : ℝ, r * (q10 - b0) + b0 = q20 ∧ r * (q11 - b1) + b1 = q21 := by
  rcases hv1 with h0 | h1
  · refine ⟨(q20 - b0) / (q10 - b0), ?_, ?_⟩
    · field_simp [h0]; ring
    · field_simp [h0]; linear_combination -hd
  · refine ⟨(q21 - b1) / (q11 - b1), ?_, ?_⟩
    · field_simp [h1]; linear_combination hd
    · field_simp [h1]; ring

private lemma collinear_of_det2_zero {b q1 q2 : ℝ²} (hq1 : q1 ≠ b)
    (hd : det2 (q1 - b) (q2 - b) = 0) : ∃ r : ℝ, AffineMap.lineMap b q1 r = q2 := by
  have hv1 := sub_coord_nonzero hq1
  dsimp [det2] at hd
  simp only [PiLp.sub_apply] at hv1 hd
  obtain ⟨r, hr0, hr1⟩ := collinear_real hv1 hd
  refine ⟨r, r2_ext ?_ ?_⟩
  · rw [lineMap_coord]; exact hr0
  · rw [lineMap_coord]; exact hr1

private noncomputable def detPair (S : Finset ℝ²) (a b : ℝ²)
    (L M : AffineSubspace ℝ ℝ²) : ℝ :=
  det2 (ptOf S a L - a) (ptOf S b M - b)

private noncomputable def gInter (S : Finset ℝ²) (a b : ℝ²)
    (lm : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) : ℝ² :=
  let u := ptOf S a lm.1 - a
  let v := ptOf S b lm.2 - b
  AffineMap.lineMap a (ptOf S a lm.1)
    (((b 0 - a 0) * v 1 - (b 1 - a 1) * v 0) / det2 u v)

private lemma gInter_mem {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)} {a b : ℝ²}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {L M : AffineSubspace ℝ ℝ²}
    (hLB : L ∈ B) (haL : a ∈ L) (hMB : M ∈ B) (hbM : b ∈ M)
    (hd : detPair S a b L M ≠ 0) :
    gInter S a b (L, M) ∈ L ∧ gInter S a b (L, M) ∈ M := by
  obtain ⟨_hpa_ne, _, hpaL⟩ := ptOf_spec (x := a) (hB L hLB)
  obtain ⟨_hpb_ne, _, hpbM⟩ := ptOf_spec (x := b) (hB M hMB)
  have h_in_L : gInter S a b (L, M) ∈ L := by
    rw [gInter]
    exact AffineMap.lineMap_mem _ haL hpaL
  have h_cramer := cramer_intersection (a := a) (p := ptOf S a L) (b := b) (q := ptOf S b M) hd
  have h_in_M : gInter S a b (L, M) ∈ M := by
    rw [gInter]
    dsimp only
    rw [h_cramer]
    exact AffineMap.lineMap_mem _ hbM hpbM
  exact ⟨h_in_L, h_in_M⟩

theorem prove_h1 : OMA.R_Erdos101_erdos_101_R26.H1 := by
  intro S B a b haS _hbS _hab hB Ba Bb
  let IsGood : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Prop :=
    fun lm => detPair S a b lm.1 lm.2 ≠ 0 ∧ gInter S a b lm ∉ S
  let E := (Ba ×ˢ Bb).filter IsGood
  refine ⟨E, gInter S a b, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · let BadPair := (Ba ×ˢ Bb).filter (fun lm => ¬ IsGood lm)
    have hpart_prod : (Ba ×ˢ Bb).card = E.card + BadPair.card := by
      simpa [E, BadPair] using
        (Finset.sum_filter_add_sum_filter_not (Ba ×ˢ Bb) IsGood (fun _ => (1 : ℕ))).symm
    let fibBad : AffineSubspace ℝ ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
      fun L => (Bb.filter (fun M => ¬ IsGood (L, M))).image (fun M => (L, M))
    have hBad_sub : BadPair ⊆ Ba.biUnion fibBad := by
      intro lm hlm
      obtain ⟨hlmP, hbad⟩ := Finset.mem_filter.mp hlm
      obtain ⟨hL, hM⟩ := Finset.mem_product.mp hlmP
      exact Finset.mem_biUnion.mpr ⟨lm.1, hL,
        Finset.mem_image.mpr ⟨lm.2, Finset.mem_filter.mpr ⟨hM, by simpa using hbad⟩, Prod.eta lm⟩⟩
    have hfib_le4 : ∀ L ∈ Ba, (fibBad L).card ≤ 4 := by
      intro L hL
      obtain ⟨hLB, haL, hbnotL⟩ := Finset.mem_filter.mp hL
      obtain ⟨hpa_ne, _, _⟩ := ptOf_spec (x := a) (hB L hLB)
      have hu_nz : (ptOf S a L - a) 0 ≠ 0 ∨ (ptOf S a L - a) 1 ≠ 0 := sub_coord_nonzero hpa_ne
      let ParL := Bb.filter (fun M => detPair S a b L M = 0)
      let HitSL := Bb.filter (fun M => detPair S a b L M ≠ 0 ∧ gInter S a b (L, M) ∈ S)
      have hbad_sub_union :
          Bb.filter (fun M => ¬ IsGood (L, M)) ⊆ ParL ∪ HitSL := by
        intro M hM
        obtain ⟨hMBb, hneg⟩ := Finset.mem_filter.mp hM
        by_cases hd0 : detPair S a b L M = 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hMBb, hd0⟩)
        · have hginS : gInter S a b (L, M) ∈ S := by
            dsimp [IsGood] at hneg; tauto
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hMBb, hd0, hginS⟩)
      have hPar_le1 : ParL.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun M1 h1 M2 h2 => ?_
        obtain ⟨hM1Bb, hd1⟩ := Finset.mem_filter.mp h1
        obtain ⟨hM2Bb, hd2⟩ := Finset.mem_filter.mp h2
        obtain ⟨hM1B, hb1, _⟩ := Finset.mem_filter.mp hM1Bb
        obtain ⟨hM2B, hb2, _⟩ := Finset.mem_filter.mp hM2Bb
        obtain ⟨hpb1_ne, _, hpb1M⟩ := ptOf_spec (x := b) (hB M1 hM1B)
        obtain ⟨hpb2_ne, _, hpb2M⟩ := ptOf_spec (x := b) (hB M2 hM2B)
        have hd12 : det2 (ptOf S b M1 - b) (ptOf S b M2 - b) = 0 := det2_trans hu_nz hd1 hd2
        obtain ⟨r, hr⟩ := collinear_of_det2_zero hpb1_ne hd12
        have hpb2_in_M1 : ptOf S b M2 ∈ M1 := by
          rw [← hr]
          exact AffineMap.lineMap_mem r hb1 hpb1M
        exact (line_through (hB M1 hM1B) hb1 hpb2_in_M1 hpb2_ne.symm).symm.trans
          (line_through (hB M2 hM2B) hb2 hpb2M hpb2_ne.symm)
      have hHit_le3 : HitSL.card ≤ 3 := by
        let remL := (S.filter (fun p => p ∈ L)).erase a
        have hrem_card : remL.card = 3 := by
          have ha_mem : a ∈ S.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨haS, haL⟩
          have hc4 := four_points (hB L hLB)
          have h1 := Finset.card_erase_add_one ha_mem
          dsimp [remL]; omega
        let φ : AffineSubspace ℝ ℝ² → ℝ² := fun M => gInter S a b (L, M)
        have hφ_inj : Set.InjOn φ (HitSL : Set (AffineSubspace ℝ ℝ²)) := by
          intro M1 h1 M2 h2 heq
          obtain ⟨hM1Bb, hd1, _⟩ := Finset.mem_filter.mp h1
          obtain ⟨hM2Bb, hd2, _⟩ := Finset.mem_filter.mp h2
          obtain ⟨hM1B, hb1, _⟩ := Finset.mem_filter.mp hM1Bb
          obtain ⟨hM2B, hb2, _⟩ := Finset.mem_filter.mp hM2Bb
          obtain ⟨hzL1, hzM1⟩ := gInter_mem hB hLB haL hM1B hb1 hd1
          obtain ⟨_, hzM2⟩ := gInter_mem hB hLB haL hM2B hb2 hd2
          have hzb : b ≠ φ M1 := fun e => hbnotL (e ▸ hzL1)
          have hzM2' : φ M1 ∈ M2 := heq.symm ▸ hzM2
          exact (line_through (hB M1 hM1B) hb1 hzM1 hzb).symm.trans
            (line_through (hB M2 hM2B) hb2 hzM2' hzb)
        have hφ_sub : HitSL.image φ ⊆ remL := by
          intro z hz
          obtain ⟨M, hMH, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hMBb, hd, hzS⟩ := Finset.mem_filter.mp hMH
          obtain ⟨hMB, hbM, hanotM⟩ := Finset.mem_filter.mp hMBb
          obtain ⟨hzL, hzM⟩ := gInter_mem hB hLB haL hMB hbM hd
          have hza : φ M ≠ a := fun e => hanotM (e ▸ hzM)
          exact Finset.mem_erase.mpr ⟨hza, Finset.mem_filter.mpr ⟨hzS, hzL⟩⟩
        rw [← Finset.card_image_of_injOn hφ_inj]
        exact (Finset.card_le_card hφ_sub).trans (le_of_eq hrem_card)
      calc
        (fibBad L).card ≤ (Bb.filter (fun M => ¬ IsGood (L, M))).card := Finset.card_image_le
        _ ≤ (ParL ∪ HitSL).card := Finset.card_le_card hbad_sub_union
        _ ≤ ParL.card + HitSL.card := Finset.card_union_le _ _
        _ ≤ 1 + 3 := Nat.add_le_add hPar_le1 hHit_le3
        _ = 4 := rfl
    have hBad_le : BadPair.card ≤ 4 * Ba.card := by
      calc
        BadPair.card ≤ (Ba.biUnion fibBad).card := Finset.card_le_card hBad_sub
        _ ≤ ∑ L ∈ Ba, (fibBad L).card := Finset.card_biUnion_le
        _ ≤ ∑ _L ∈ Ba, 4 := Finset.sum_le_sum hfib_le4
        _ = Ba.card * 4 := by simp
        _ = 4 * Ba.card := Nat.mul_comm _ _
    rw [Finset.card_product] at hpart_prod
    omega
  · intro lm hlm
    obtain ⟨hlmP, hd, hnotS⟩ := Finset.mem_filter.mp hlm
    obtain ⟨hL, hM⟩ := Finset.mem_product.mp hlmP
    obtain ⟨hLB, haL, _⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMB, hbM, _⟩ := Finset.mem_filter.mp hM
    obtain ⟨h1, h2⟩ := gInter_mem hB hLB haL hMB hbM hd
    exact ⟨h1, h2, hnotS⟩
  · intro lm1 h1 lm2 h2 heq
    obtain ⟨hlm1P, hd1, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨hlm2P, hd2, _⟩ := Finset.mem_filter.mp h2
    obtain ⟨hL1, hM1⟩ := Finset.mem_product.mp hlm1P
    obtain ⟨hL2, hM2⟩ := Finset.mem_product.mp hlm2P
    obtain ⟨hL1B, haL1, hbnotL1⟩ := Finset.mem_filter.mp hL1
    obtain ⟨hL2B, haL2, _⟩ := Finset.mem_filter.mp hL2
    obtain ⟨hM1B, hbM1, hanotM1⟩ := Finset.mem_filter.mp hM1
    obtain ⟨hM2B, hbM2, _⟩ := Finset.mem_filter.mp hM2
    obtain ⟨hz1L1, hz1M1⟩ := gInter_mem hB hL1B haL1 hM1B hbM1 hd1
    obtain ⟨hz2L2, hz2M2⟩ := gInter_mem hB hL2B haL2 hM2B hbM2 hd2
    have hz1L2 : gInter S a b lm1 ∈ lm2.1 := heq.symm ▸ hz2L2
    have hz1M2 : gInter S a b lm1 ∈ lm2.2 := heq.symm ▸ hz2M2
    have hza : a ≠ gInter S a b lm1 := fun e => hanotM1 (e ▸ hz1M1)
    have hzb : b ≠ gInter S a b lm1 := fun e => hbnotL1 (e ▸ hz1L1)
    have hLeq : lm1.1 = lm2.1 :=
      (line_through (hB lm1.1 hL1B) haL1 hz1L1 hza).symm.trans
        (line_through (hB lm2.1 hL2B) haL2 hz1L2 hza)
    have hMeq : lm1.2 = lm2.2 :=
      (line_through (hB lm1.2 hM1B) hbM1 hz1M1 hzb).symm.trans
        (line_through (hB lm2.2 hM2B) hbM2 hz1M2 hzb)
    exact Prod.ext hLeq hMeq

end ProofErdos101R26H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R26.H1 :=
  ProofErdos101R26H1.prove_h1
