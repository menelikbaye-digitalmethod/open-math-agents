import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H1`

Distinct vertical four-point lines are pairwise disjoint on `T` and each carries four points
of `T`, so `4 * |Gv| ≤ |T| ≤ n`. For `n ≥ s`, `2 * s * |Gv| ≤ s * n ≤ n^2`, hence
`n^2 ≤ 2 * s * |Gnv|`.
-/

namespace Erdos101R1H1R1H1R2H2R1H1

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

private lemma line_eq_of_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma four_points {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

end Erdos101R1H1R1H1R2H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro s hs
  refine ⟨s, ?_⟩
  intro n hn T hTn G hGcard hGfour
  let Gv := G.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Gnv := G.filter (fun L => ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)
  have hdisj : (Gv : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => T.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hL₁G, p₁, _, q₁, _, hp₁, hq₁, hpq₁, h0₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂G, p₂, _, q₂, _, hp₂, hq₂, hpq₂, h0₂⟩ := Finset.mem_filter.mp hL₂
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 = p₁ 0} := by
      rw [← Erdos101R1H1R1H1R2H2R1H1.line_eq_of_four (hGfour L₁ hL₁G) hp₁ hq₁ hpq₁]
      exact Erdos101R1H1R1H1R2H2R1H1.vertical_line_eq hpq₁ h0₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 = p₂ 0} := by
      rw [← Erdos101R1H1R1H1R2H2R1H1.line_eq_of_four (hGfour L₂ hL₂G) hp₂ hq₂ hpq₂]
      exact Erdos101R1H1R1H1R2H2R1H1.vertical_line_eq hpq₂ h0₂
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
  have hcard4 : ∀ L ∈ Gv, (T.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    Erdos101R1H1R1H1R2H2R1H1.four_points (hGfour L (Finset.mem_filter.mp hL).1)
  have hsub : Gv.biUnion (fun L => T.filter (fun r => r ∈ L)) ⊆ T := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  have hvert_le : 4 * Gv.card ≤ n := by
    calc 4 * Gv.card = ∑ _L ∈ Gv, 4 := by simp [mul_comm]
      _ = ∑ L ∈ Gv, (T.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
      _ = (Gv.biUnion (fun L => T.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ ≤ n := hTn
  have hGsub : G ⊆ Gv ∪ Gnv := by
    intro L hL
    by_cases hv : ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h0
      exact hv ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩
  have hcard : G.card ≤ Gv.card + Gnv.card :=
    (Finset.card_le_card hGsub).trans (Finset.card_union_le Gv Gnv)
  have h2Gv : 2 * s * Gv.card ≤ n ^ 2 := by
    calc 2 * s * Gv.card ≤ 4 * s * Gv.card := Nat.mul_le_mul_right _ (by omega)
      _ = s * (4 * Gv.card) := by ring
      _ ≤ s * n := Nat.mul_le_mul_left s hvert_le
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := (sq n).symm
  have h2G : 2 * n ^ 2 ≤ 2 * s * Gv.card + 2 * s * Gnv.card := by
    calc 2 * n ^ 2 ≤ 2 * (s * G.card) := Nat.mul_le_mul_left 2 hGcard
      _ = 2 * s * G.card := by ring
      _ ≤ 2 * s * (Gv.card + Gnv.card) := Nat.mul_le_mul_left _ hcard
      _ = 2 * s * Gv.card + 2 * s * Gnv.card := by ring
  refine ⟨Gnv, Finset.filter_subset _ G, by omega, fun L hL => (Finset.mem_filter.mp hL).2⟩
