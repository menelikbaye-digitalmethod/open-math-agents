import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H1`

Distinct vertical four-point lines are pairwise disjoint on `W` and each carries four
points of `W`, so `4 * |Av| ≤ |W|`.
-/

namespace Erdos101R2H1R1H1R3H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 = p 0
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simpa [← h0] using hu0.symm
    · simp [div_mul_cancel₀ _ h1]

private lemma line_eq_of_four {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma four_points {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    (W.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((W.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ W := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

end Erdos101R2H1R1H1R3H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1.H1 := by
  intro W A hA
  let Av := A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hdisj : (Av : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => W.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hL₁A, p₁, _, q₁, _, hp₁, hq₁, hpq₁, h0₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂A, p₂, _, q₂, _, hp₂, hq₂, hpq₂, h0₂⟩ := Finset.mem_filter.mp hL₂
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 = p₁ 0} := by
      rw [← Erdos101R2H1R1H1R3H2R1H1.line_eq_of_four (hA L₁ hL₁A) hp₁ hq₁ hpq₁]
      exact Erdos101R2H1R1H1R3H2R1H1.vertical_line_eq hpq₁ h0₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 = p₂ 0} := by
      rw [← Erdos101R2H1R1H1R3H2R1H1.line_eq_of_four (hA L₂ hL₂A) hp₂ hq₂ hpq₂]
      exact Erdos101R2H1R1H1R3H2R1H1.vertical_line_eq hpq₂ h0₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 0 = p₁ 0 := by
      have : r ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
      rw [heq₁] at this; exact this
    have hr₂' : r 0 = p₂ 0 := by
      have : r ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
      rw [heq₂] at this; exact this
    apply hne
    apply SetLike.coe_injective
    rw [heq₁, heq₂, ← hr₁', ← hr₂']
  have hcard4 : ∀ L ∈ Av, (W.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    Erdos101R2H1R1H1R3H2R1H1.four_points (hA L (Finset.mem_filter.mp hL).1)
  have hsub : Av.biUnion (fun L => W.filter (fun r => r ∈ L)) ⊆ W := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  calc 4 * Av.card = ∑ _L ∈ Av, 4 := by simp [mul_comm]
    _ = ∑ L ∈ Av, (W.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
    _ = (Av.biUnion (fun L => W.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.card := Finset.card_le_card hsub
