import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R2.H2.R1.H1`

Vertical-line elimination for four-partite rainbow families: distinct vertical four-point lines
are pairwise disjoint on `S`, so at most `|S| / 4` lines in `A` are vertical, leaving at least
`(ρ / 2) * |S|^2` non-vertical lines for `|S| ≥ Nat.ceil (1 / (2 * ρ)) + 1`.
-/

namespace Erdos101R2H1R2H2R1H1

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
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h0' : q 0 = p 0 := h0.symm
      change (u 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = u 0
      rw [h0', sub_self, mul_zero, zero_add]; exact hu0.symm
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = u 1
      rw [div_mul_cancel₀ _ h1]; ring

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma vertical_four_lines_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card := by
  let Av := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hdisj : (Av : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hL₁A, p₁, _, q₁, _, hp₁, hq₁, hpq₁, h0₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂A, p₂, _, q₂, _, hp₂, hq₂, hpq₂, h0₂⟩ := Finset.mem_filter.mp hL₂
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 = p₁ 0} := by
      rw [← OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor (hA L₁ hL₁A) hp₁ hq₁ hpq₁]
      exact vertical_line_eq hpq₁ h0₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 = p₂ 0} := by
      rw [← OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor (hA L₂ hL₂A) hp₂ hq₂ hpq₂]
      exact vertical_line_eq hpq₂ h0₂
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
  have hcard4 : ∀ L ∈ Av, (S.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    four_points (hA L (Finset.mem_filter.mp hL).1)
  have hsub : Av.biUnion (fun L => S.filter (fun r => r ∈ L)) ⊆ S := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  calc 4 * Av.card = ∑ _L ∈ Av, 4 := by simp [mul_comm]
    _ = ∑ L ∈ Av, (S.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
    _ = (Av.biUnion (fun L => S.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

end Erdos101R2H1R2H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1.H1 := by
  intro ρ hρ
  refine ⟨max 1 (Nat.ceil (1 / (2 * ρ)) + 1), ?_⟩
  intro S hN _ V0 V1 V2 V3 _ _ _ _ _ _ _ _ _ _ A hA hAr
  let Av := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Anv := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)
  have hAsub : A ⊆ Av ∪ Anv := by
    intro L hL
    by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h0
      exact hv ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩
  have hcard_le : A.card ≤ Av.card + Anv.card :=
    (Finset.card_le_card hAsub).trans (Finset.card_union_le Av Anv)
  have hcard_R : (A.card : ℝ) ≤ (Av.card : ℝ) + (Anv.card : ℝ) := by exact_mod_cast hcard_le
  have hvert_R : 4 * (Av.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Erdos101R2H1R2H2R1H1.vertical_four_lines_le (fun L hL => (hAr L hL).1)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < S.card by omega)
  have hS_gt : 1 / (2 * ρ) ≤ (S.card : ℝ) := by
    have hc : 1 / (2 * ρ) ≤ (Nat.ceil (1 / (2 * ρ)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / (2 * ρ)) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have hlin : (S.card : ℝ) / 4 ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by
    have h1 : 1 ≤ 2 * ρ * (S.card : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp hS_gt
      linarith
    nlinarith
  refine ⟨Anv, Finset.filter_subset _ A, by linarith, fun L hL => (Finset.mem_filter.mp hL).2⟩
