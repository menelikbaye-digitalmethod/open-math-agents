import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1
import Mathlib

namespace Erdos101erdos101R2H1R3H2R2H2R1H2
open EuclideanGeometry
open scoped Classical
private lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 1 = p 1} := by
  have h0 : q 0 - p 0 ≠ 0 := by
    intro h; apply hpq; ext i; fin_cases i
    · exact (sub_eq_zero.mp h).symm
    · exact h1
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 1 = p 1
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h1]
  · intro hu1
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ h0]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h1' : q 1 = p 1 := h1.symm
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [h1', sub_self, mul_zero, zero_add]; exact hu1.symm
private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2
end Erdos101erdos101R2H1R3H2R2H2R1H2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1.H2 := by
  intro S T₁ hInj hPts
  let Td := T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
  have hdisj : (Td : Set (S × S × S)).PairwiseDisjoint (fun e => S.filter (fun r => r ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])) := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨he₁T, hc₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂T, hc₂⟩ := Finset.mem_filter.mp he₂
    have hne₁ : (e₁.1 : ℝ²) ≠ (e₁.2.1 : ℝ²) := Subtype.coe_ne_coe.mpr (hPts e₁ he₁T).1
    have hne₂ : (e₂.1 : ℝ²) ≠ (e₂.2.1 : ℝ²) := Subtype.coe_ne_coe.mpr (hPts e₂ he₂T).1
    have heq₁ : (line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] : Set ℝ²) = {u : ℝ² | u 1 = (e₁.1 : ℝ²) 1} := Erdos101erdos101R2H1R3H2R2H2R1H2.horizontal_line_eq hne₁ hc₁
    have heq₂ : (line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] : Set ℝ²) = {u : ℝ² | u 1 = (e₂.1 : ℝ²) 1} := Erdos101erdos101R2H1R3H2R2H2R1H2.horizontal_line_eq hne₂ hc₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 1 = (e₁.1 : ℝ²) 1 := by
      have : r ∈ (line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
      rw [heq₁] at this; exact this
    have hr₂' : r 1 = (e₂.1 : ℝ²) 1 := by
      have : r ∈ (line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
      rw [heq₂] at this; exact this
    have hL : line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] = line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] :=
      SetLike.coe_injective (by rw [heq₁, heq₂, ← hr₁', ← hr₂'])
    exact hne (hInj he₁T he₂T hL)
  have hcard4 : ∀ e ∈ Td, (S.filter (fun r => r ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4 := fun e he =>
    Erdos101erdos101R2H1R3H2R2H2R1H2.four_points (hPts e (Finset.mem_filter.mp he).1).2
  have hsub : Td.biUnion (fun e => S.filter (fun r => r ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])) ⊆ S := by
    intro r hr; obtain ⟨e, _, hre⟩ := Finset.mem_biUnion.mp hr; exact (Finset.mem_filter.mp hre).1
  calc 4 * Td.card = ∑ _e ∈ Td, 4 := by simp [mul_comm]
    _ = ∑ e ∈ Td, (S.filter (fun r => r ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card := (Finset.sum_congr rfl hcard4).symm
    _ = (Td.biUnion (fun e => S.filter (fun r => r ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub
