import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib

open EuclideanGeometry
open scoped Classical

private lemma eq_affineSpan_pair_of_mem_lines {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {u v : ℝ²} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    L = affineSpan ℝ {u, v} := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, -⟩ := hL
  apply le_antisymm
  · rw [affineSpan_le]
    obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hu
    obtain ⟨b, hb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hv
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ha hb
    have hab : a ≠ b := fun h => huv (by rw [← ha, ← hb, h])
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hp_mem : p ∈ affineSpan ℝ {u, v} := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-a * (b - a)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← ha, ← hb]
      have hmul : (-a * (b - a)⁻¹) * (b - a) = -a := inv_mul_cancel_right₀ hba (-a)
      calc
        (-a * (b - a)⁻¹) • ((b • (q - p) + p) - (a • (q - p) + p)) + (a • (q - p) + p)
            = ((-a * (b - a)⁻¹) * (b - a) + a) • (q - p) + p := by module
        _ = p := by rw [hmul, neg_add_cancel, zero_smul, zero_add]
    have hq_mem : q ∈ affineSpan ℝ {u, v} := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - a) * (b - a)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← ha, ← hb]
      have hmul : ((1 - a) * (b - a)⁻¹) * (b - a) = 1 - a := inv_mul_cancel_right₀ hba (1 - a)
      calc
        ((1 - a) * (b - a)⁻¹) • ((b • (q - p) + p) - (a • (q - p) + p)) + (a • (q - p) + p)
            = (((1 - a) * (b - a)⁻¹) * (b - a) + a) • (q - p) + p := by module
        _ = q := by rw [hmul, sub_add_cancel, one_smul, sub_add_cancel]
    rintro w (rfl | rfl)
    · exact hp_mem
    · exact hq_mem
  · rw [affineSpan_le]
    rintro w (rfl | rfl)
    · exact hu
    · exact hv

private lemma line_eq_of_two_mem {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {u v : ℝ²} (hu1 : u ∈ L1) (hv1 : v ∈ L1) (hu2 : u ∈ L2) (hv2 : v ∈ L2) (huv : u ≠ v) :
    L1 = L2 :=
  (eq_affineSpan_pair_of_mem_lines h1 hu1 hv1 huv).trans
    (eq_affineSpan_pair_of_mem_lines h2 hu2 hv2 huv).symm

private lemma unique_on_line {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hcard : (W.filter (fun p => p ∈ L)).card = 1)
    {p q : ℝ²} (hpW : p ∈ W) (hpL : p ∈ L) (hqW : q ∈ W) (hqL : q ∈ L) : p = q :=
  Finset.card_le_one_iff.mp hcard.le (Finset.mem_filter.mpr ⟨hpW, hpL⟩) (Finset.mem_filter.mpr ⟨hqW, hqL⟩)


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H3 := by
  intro s S W0 W1 W2 _ _ _ hd01 hd02 hd12 L1 L2 L3 hL1 hL2 hL3
    hc01 hc11 hc21 hc02 hc12 hc22 _ _ _
    x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
    hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3 ho1 ho2 ho3
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd01 hx (h ▸ hy)
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hd02 hx (h ▸ hz)
  have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hd12 hy (h ▸ hz)
  have hpos : 0 < (1 - t2) * (t1 / (1 - t1)) / t3 ∧ t1 ≠ 0 ∧ 1 - t1 ≠ 0 := by
    fin_cases s
    · simp only [Fin.zero_eta, true_and, Fin.reduceEq, false_and, or_false] at ho1 ho2 ho3
      refine ⟨?_, by linarith, by linarith⟩
      exact div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos ho1 (by linarith))) ho3
    · simp only [Fin.mk_one, Fin.reduceEq, false_and, true_and, false_or, or_false] at ho1 ho2 ho3
      refine ⟨?_, by linarith, by linarith⟩
      have h1 : 0 < 1 - t2 := by linarith
      have h2 : 0 < 1 - t1 := by linarith
      have h3 : 0 < t1 := ho1.1
      have h4 : 0 < t3 := ho3.1
      positivity
    · simp only [Fin.reduceFinMk, Fin.reduceEq, false_and, true_and, false_or] at ho1 ho2 ho3
      refine ⟨?_, by linarith, by linarith⟩
      exact div_pos
        (mul_pos_of_neg_of_neg (by linarith) (div_neg_of_pos_of_neg (by linarith) (by linarith)))
        (by linarith)
  refine ⟨hpos.1, ?_, ?_⟩
  · intro hdeg
    have hall : L1 = L2 ∧ L1 = L3 := by
      rcases hdeg with h12 | h13 | h23
      · refine ⟨h12, ?_⟩
        have hw1z : w1 = z := unique_on_line hc21 hw1 hw11 hz (h12 ▸ hz2)
        exact line_eq_of_two_mem hL1 hL3 hy1 (hw1z ▸ hw11) hy3 hz3 hyz
      · refine ⟨?_, h13⟩
        have hw1z : w1 = z := unique_on_line hc21 hw1 hw11 hz (h13 ▸ hz3)
        exact line_eq_of_two_mem hL1 hL2 hx1 (hw1z ▸ hw11) hx2 hz2 hxz
      · have hw2y : w2 = y := unique_on_line hc12 hw2 hw22 hy (h23 ▸ hy3)
        have h12 : L1 = L2 := line_eq_of_two_mem hL1 hL2 hx1 hy1 hx2 (hw2y ▸ hw22) hxy
        exact ⟨h12, h12.trans h23⟩
    have hw1z : w1 = z := unique_on_line hc21 hw1 hw11 hz (hall.1 ▸ hz2)
    have hw2y : w2 = y := unique_on_line hc11 hw2 (hall.1 ▸ hw22) hy hy1
    have hw3x : w3 = x := unique_on_line hc01 hw3 (hall.2 ▸ hw33) hx hx1
    rw [hw1z] at ht1
    rw [hw2y] at ht2
    rw [hw3x] at ht3
    have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have ht12 : t2 = t1 := by
      have hdiff : (t2 - t1) • (y - x) = 0 := by
        calc
          (t2 - t1) • (y - x) = ((1 - t2) • x + t2 • y) - ((1 - t1) • x + t1 • y) := by module
          _ = z - z := by rw [← ht2, ← ht1]
          _ = 0 := sub_self z
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hyx_ne)
    have ht13 : t3 = t1 := by
      have hdiff : (t3 - t1) • (y - x) = 0 := by
        calc
          (t3 - t1) • (y - x) = ((1 - t3) • x + t3 • y) - ((1 - t1) • x + t1 • y) := by module
          _ = z - z := by rw [← ht3, ← ht1]
          _ = 0 := sub_self z
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hyx_ne)
    subst ht12; subst ht13
    have := hpos.2.1; have := hpos.2.2
    field_simp
  · rintro ⟨hne12, -, hne23⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hw1z
      exact hne12 (line_eq_of_two_mem hL1 hL2 hx1 (hw1z ▸ hw11) hx2 hz2 hxz)
    · intro hw2y
      exact hne12 (line_eq_of_two_mem hL1 hL2 hx1 hy1 hx2 (hw2y ▸ hw22) hxy)
    · intro hw3x
      exact hne23 (line_eq_of_two_mem hL2 hL3 hx2 hz2 (hw3x ▸ hw33) hz3 hxz)

