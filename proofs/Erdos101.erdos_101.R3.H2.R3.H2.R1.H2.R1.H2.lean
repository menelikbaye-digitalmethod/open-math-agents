import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H2`
-/

namespace Erdos101erdos101R3H2R3H2R1H2R1H2

open EuclideanGeometry
open scoped Classical

private lemma diag_line_eq {p q : ℝ²} (hpq : p ≠ q) (hd : p 0 - p 1 = q 0 - q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 - u 1 = p 0 - p 1} := by
  have h0 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp h).symm
    · have : q 0 = p 0 := sub_eq_zero.mp h
      change p 1 = q 1
      linarith
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 - (AffineMap.lineMap p q t) 1 = p 0 - p 1
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -t * hd
  · intro hud
    have hud' : u 0 - u 1 = p 0 - p 1 := hud
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ h0]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hq1 : q 1 - p 1 = q 0 - p 0 := by linarith
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [hq1, div_mul_cancel₀ _ h0]
      linarith

private lemma four_lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma line_eq_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

end Erdos101erdos101R3H2R3H2R1H2R1H2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro T
  have hfin := Erdos101erdos101R3H2R3H2R1H2R1H2.four_lines_finite T
  let Ld := hfin.toFinset.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
  have hLd_four : ∀ L ∈ Ld, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp (Finset.mem_filter.mp hL).1
  have hdisj : (Ld : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => T.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨_, p₁, _, q₁, _, hp₁, hq₁, hpq₁, hc₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨_, p₂, _, q₂, _, hp₂, hq₂, hpq₂, hc₂⟩ := Finset.mem_filter.mp hL₂
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 - u 1 = p₁ 0 - p₁ 1} := by
      rw [← Erdos101erdos101R3H2R3H2R1H2R1H2.line_eq_of_four (hLd_four L₁ hL₁) hp₁ hq₁ hpq₁]
      exact Erdos101erdos101R3H2R3H2R1H2R1H2.diag_line_eq hpq₁ hc₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 - u 1 = p₂ 0 - p₂ 1} := by
      rw [← Erdos101erdos101R3H2R3H2R1H2R1H2.line_eq_of_four (hLd_four L₂ hL₂) hp₂ hq₂ hpq₂]
      exact Erdos101erdos101R3H2R3H2R1H2R1H2.diag_line_eq hpq₂ hc₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 0 - r 1 = p₁ 0 - p₁ 1 := by
      have : r ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
      rw [heq₁] at this; exact this
    have hr₂' : r 0 - r 1 = p₂ 0 - p₂ 1 := by
      have : r ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
      rw [heq₂] at this; exact this
    apply hne
    apply SetLike.coe_injective
    rw [heq₁, heq₂, ← hr₁', ← hr₂']
  have hcard4 : ∀ L ∈ Ld, (T.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    Erdos101erdos101R3H2R3H2R1H2R1H2.four_points (hLd_four L hL)
  have hLd_le : 4 * Ld.card ≤ T.card := by
    have hsub : Ld.biUnion (fun L => T.filter (fun r => r ∈ L)) ⊆ T := by
      intro r hr
      obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.mem_filter.mp hrL).1
    calc 4 * Ld.card = ∑ _L ∈ Ld, 4 := by simp [mul_comm]
      _ = ∑ L ∈ Ld, (T.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
      _ = (Ld.biUnion (fun L => T.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  let Sd := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let cover : Finset (Finset ℝ²) := Ld.biUnion (fun L =>
    ((T.filter (fun p => p ∈ L)) ×ˢ ((T.filter (fun p => p ∈ L)) ×ˢ T)).image
      (fun xyz => ({xyz.1, xyz.2.1, xyz.2.2} : Finset ℝ²)))
  have hcover : Sd ⊆ cover := by
    intro s hs
    obtain ⟨hs3, x, hx, y, hy, hxy, hc, hfour⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsT, hscard⟩ := Finset.mem_powersetCard.mp hs3
    have hrem_pos : 0 < ((s.erase x).erase y).card := by
      have h1 : (s.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hscard]
      have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [Finset.card_erase_of_mem hy', h1]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzs : z ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hseq : ({x, y, z} : Finset ℝ²) = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hscard]
        · simp [hzy.symm]
        · simp [hxy, hzx.symm]
    refine Finset.mem_biUnion.mpr ⟨line[ℝ, x, y], ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hfour,
        x, hsT hx, y, hsT hy, left_mem_affineSpan_pair ℝ x y, right_mem_affineSpan_pair ℝ x y, hxy, hc⟩
    · refine Finset.mem_image.mpr ⟨(x, y, z), ?_, hseq⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hsT hx, left_mem_affineSpan_pair ℝ x y⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hsT hy, right_mem_affineSpan_pair ℝ x y⟩, hsT hzs⟩⟩
  calc Sd.card ≤ cover.card := Finset.card_le_card hcover
    _ ≤ ∑ L ∈ Ld, (((T.filter (fun p => p ∈ L)) ×ˢ ((T.filter (fun p => p ∈ L)) ×ˢ T)).image
          (fun xyz => ({xyz.1, xyz.2.1, xyz.2.2} : Finset ℝ²))).card := Finset.card_biUnion_le
    _ ≤ ∑ L ∈ Ld, ((T.filter (fun p => p ∈ L)) ×ˢ ((T.filter (fun p => p ∈ L)) ×ˢ T)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ L ∈ Ld, 16 * T.card := by
        refine Finset.sum_congr rfl fun L hL => ?_
        simp only [Finset.card_product, hcard4 L hL]; ring
    _ = Ld.card * (16 * T.card) := by simp
    _ = 4 * (4 * Ld.card) * T.card := by ring
    _ ≤ 4 * T.card * T.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLd_le)
    _ = 4 * T.card ^ 2 := by ring
