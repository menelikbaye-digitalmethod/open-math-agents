import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R3.H2.R1.H1`

Distinct vertical four-point lines are pairwise disjoint on `S` and each carries four
points of `S`, so `4 * |Av| ≤ |S|`.
-/

namespace Erdos101R1H2R3H2R1H1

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

private lemma line_eq_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

end Erdos101R1H2R3H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1.H1 := by
  intro S A hA
  let Av := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have fiber (L) (hL : L ∈ Av) : ∃ x : ℝ, (L : Set ℝ²) = {u : ℝ² | u 0 = x} := by
    obtain ⟨hA', p, _, q, _, hp, hq, hpq, hx⟩ := Finset.mem_filter.mp hL
    refine ⟨p 0, ?_⟩
    rw [← Erdos101R1H2R3H2R1H1.line_eq_of_four (hA L hA') hp hq hpq]
    exact Erdos101R1H2R3H2R1H1.vertical_line_eq hpq hx
  have hdisj : (Av : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (fun r => r ∈ L)) := by
    intro L hL M hM hne
    obtain ⟨x, hx⟩ := fiber L hL
    obtain ⟨y, hy⟩ := fiber M hM
    apply Finset.disjoint_left.mpr
    intro r hr hs
    have hrL : r ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hr).2
    have hrM : r ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hs).2
    rw [hx, Set.mem_ofPred_eq] at hrL
    rw [hy, Set.mem_ofPred_eq] at hrM
    exact hne (SetLike.coe_injective (by rw [hx, hy, ← hrL, ← hrM]))
  have hcard4 : ∀ L ∈ Av, (S.filter (fun r => r ∈ L)).card = 4 := fun L hL =>
    Erdos101R1H2R3H2R1H1.four_points (hA L (Finset.mem_filter.mp hL).1)
  have hsub : Av.biUnion (fun L => S.filter (fun r => r ∈ L)) ⊆ S := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  calc 4 * Av.card = ∑ _L ∈ Av, 4 := by simp [mul_comm]
    _ = ∑ L ∈ Av, (S.filter (fun r => r ∈ L)).card := (Finset.sum_congr rfl hcard4).symm
    _ = (Av.biUnion (fun L => S.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub
