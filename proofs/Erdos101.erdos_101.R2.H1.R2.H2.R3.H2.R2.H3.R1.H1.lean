import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1
import Mathlib

namespace E101P54653H1
open EuclideanGeometry Finset
open scoped Classical

lemma isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

lemma isLine_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : IsLine L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact isLine_pair hab

lemma lines_eq_of_two_pts {L M : AffineSubspace ℝ ℝ²} (hL : IsLine L) (hM : IsLine M)
    {a b : ℝ²} (hab : a ≠ b) (haL : a ∈ L) (hbL : b ∈ L) (haM : a ∈ M) (hbM : b ∈ M) :
    L = M := by
  have h1 : line[ℝ, a, b] = L := by
    apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) haL).mpr
    apply Submodule.eq_of_le_of_finrank_eq
    · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem haL hbL)
    · exact (isLine_pair hab).trans hL.symm
  have h2 : line[ℝ, a, b] = M := by
    apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) haM).mpr
    apply Submodule.eq_of_le_of_finrank_eq
    · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem haM hbM)
    · exact (isLine_pair hab).trans hM.symm
  exact h1.symm.trans h2

lemma unique_on_part {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hcard : (V.filter (fun p => p ∈ L)).card = 1)
    {p q : ℝ²} (hpV : p ∈ V) (hpL : p ∈ L) (hqV : q ∈ V) (hqL : q ∈ L) : p = q :=
  Finset.card_le_one.mp hcard.le p (mem_filter.mpr ⟨hpV, hpL⟩) q (mem_filter.mpr ⟨hqV, hqL⟩)

lemma affine_param_unique {a b : ℝ²} (hab : a ≠ b) {t s : ℝ}
    (h : (1 - t) • a + t • b = (1 - s) • a + s • b) : t = s := by
  have hsub : (t - s) • (b - a) = 0 := by
    have hd : ((1 - t) • a + t • b) - ((1 - s) • a + s • b) = 0 := by
      rw [h, sub_self]
    rw [← hd]
    module
  rcases smul_eq_zero.mp hsub with hts | hba
  · linarith
  · exact (sub_ne_zero.mpr hab.symm hba).elim

lemma h1_sol : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1.H1 := by
  classical
  intro S V0 V1 V2 _ _ _ d01 d02 d12 L1 L2 L3 hL1 hL2 hL3
    c01 c11 c21 c02 c12 c22 c03 c13 c23
    x hx y hy z hz w1 hw1 w2 hw2 w3 hw3
    hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3
    t1 t2 t3 ht1 ht2 ht3
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp d01 hx (h ▸ hy)
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp d02 hx (h ▸ hz)
  have hyz : y ≠ z := fun h => Finset.disjoint_left.mp d12 hy (h ▸ hz)
  have hxw1 : x ≠ w1 := fun h => Finset.disjoint_left.mp d02 hx (h ▸ hw1)
  have hyw1 : y ≠ w1 := fun h => Finset.disjoint_left.mp d12 hy (h ▸ hw1)
  have hw2z : w2 ≠ z := fun h => Finset.disjoint_left.mp d12 hw2 (h ▸ hz)
  have hw3z : w3 ≠ z := fun h => Finset.disjoint_left.mp d02 hw3 (h ▸ hz)
  have ht1_0 : t1 ≠ 0 := by
    rintro rfl
    exact hxw1 (by simpa using ht1.symm)
  have ht1_1 : 1 - t1 ≠ 0 := by
    intro h0
    have h1 : t1 = 1 := by linarith
    rw [h1] at ht1
    exact hyw1 (by simpa using ht1.symm)
  have ht2_1 : 1 - t2 ≠ 0 := by
    intro h0
    have h1 : t2 = 1 := by linarith
    rw [h1] at ht2
    exact hw2z (by simpa using ht2.symm)
  have ht3_0 : t3 ≠ 0 := by
    rintro rfl
    exact hw3z (by simpa using ht3.symm)
  refine ⟨div_ne_zero (mul_ne_zero ht2_1 (div_ne_zero ht1_0 ht1_1)) ht3_0, ?_⟩
  intro hdeg
  have hall : L1 = L2 ∧ L1 = L3 := by
    have i1 := isLine_of_four hL1
    have i2 := isLine_of_four hL2
    have i3 := isLine_of_four hL3
    rcases hdeg with h12 | h13 | h23
    · refine ⟨h12, ?_⟩
      have hw1z : w1 = z := unique_on_part c21 hw1 hw11 hz (h12.symm ▸ hz2)
      exact lines_eq_of_two_pts i1 i3 hyz hy1 (hw1z ▸ hw11) hy3 hz3
    · refine ⟨?_, h13⟩
      have hw1z : w1 = z := unique_on_part c21 hw1 hw11 hz (h13.symm ▸ hz3)
      exact lines_eq_of_two_pts i1 i2 hxz hx1 (hw1z ▸ hw11) hx2 hz2
    · have hl12 : L1 = L2 := by
        have hw2y : w2 = y := unique_on_part c12 hw2 hw22 hy (h23.symm ▸ hy3)
        exact lines_eq_of_two_pts i1 i2 hxy hx1 hy1 hx2 (hw2y ▸ hw22)
      exact ⟨hl12, hl12.trans h23⟩
  obtain ⟨rfl, rfl⟩ := hall
  have hw1z : w1 = z := unique_on_part c21 hw1 hw11 hz hz2
  have hw2y : w2 = y := unique_on_part c11 hw2 hw22 hy hy1
  have hw3x : w3 = x := unique_on_part c01 hw3 hw33 hx hx1
  rw [hw1z] at ht1
  rw [hw2y] at ht2
  rw [hw3x] at ht3
  have h12 : t1 = t2 := affine_param_unique hxy (ht1.symm.trans ht2)
  have h13 : t1 = t3 := affine_param_unique hxy (ht1.symm.trans ht3)
  rw [← h12, ← h13]
  field_simp

end E101P54653H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1.H1 :=
  E101P54653H1.h1_sol
