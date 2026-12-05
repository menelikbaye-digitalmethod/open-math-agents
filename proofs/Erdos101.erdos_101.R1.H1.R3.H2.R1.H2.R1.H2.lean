import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H2`
-/

namespace Erdos101erdos101R1H1R3H2R1H2R1H2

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

private lemma dir_at_focal_le_three {S W : Finset ℝ²} (hWS : W ⊆ S) {q : ℝ²} (hqS : q ∈ S)
    (hqW : q ∉ W) (hfour : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (W.filter (fun p => p 0 - p 1 = q 0 - q 1)).card ≤ 3 := by
  by_cases hne : (W.filter (fun p => p 0 - p 1 = q 0 - q 1)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hp₀W, hp₀c⟩ := Finset.mem_filter.mp hp₀
    have hqp₀ : q ≠ p₀ := fun h => hqW (h ▸ hp₀W)
    have hline : (line[ℝ, q, p₀] : Set ℝ²) = {u : ℝ² | u 0 - u 1 = q 0 - q 1} :=
      diag_line_eq hqp₀ hp₀c.symm
    have hsub : W.filter (fun p => p 0 - p 1 = q 0 - q 1) ⊆ (S.filter (fun p => p ∈ line[ℝ, q, p₀])).erase q := by
      intro p hp
      obtain ⟨hpW, hpc⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_erase.mpr ⟨fun h => hqW (h ▸ hpW), Finset.mem_filter.mpr ⟨hWS hpW, ?_⟩⟩
      change p ∈ (line[ℝ, q, p₀] : Set ℝ²)
      rw [hline]; exact hpc
    have h4 : (S.filter (fun p => p ∈ line[ℝ, q, p₀])).card = 4 := by
      have he : ((S.filter (fun p => p ∈ line[ℝ, q, p₀]) : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, q, p₀] : Set ℝ²) ∩ S := by ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, he]
      exact (hfour p₀ hp₀W).2
    have hqmem : q ∈ S.filter (fun p => p ∈ line[ℝ, q, p₀]) :=
      Finset.mem_filter.mpr ⟨hqS, left_mem_affineSpan_pair ℝ q p₀⟩
    calc (W.filter (fun p => p 0 - p 1 = q 0 - q 1)).card
        ≤ ((S.filter (fun p => p ∈ line[ℝ, q, p₀])).erase q).card := Finset.card_le_card hsub
      _ = (S.filter (fun p => p ∈ line[ℝ, q, p₀])).card - 1 := Finset.card_erase_of_mem hqmem
      _ = 3 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

end Erdos101erdos101R1H1R3H2R1H2R1H2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro S W hWS _ q1 q2 q3 hq1 hq2 hq3 _ hWprop
  have hq1W : q1 ∉ W := fun h => (hWprop q1 h).1 (left_mem_affineSpan_pair ℝ q1 q2)
  have hq2W : q2 ∉ W := fun h => (hWprop q2 h).1 (right_mem_affineSpan_pair ℝ q1 q2)
  have hq3W : q3 ∉ W := fun h => (hWprop q3 h).2.1 (right_mem_affineSpan_pair ℝ q2 q3)
  let F1 := W.filter (fun p => p 0 - p 1 = q1 0 - q1 1)
  let F2 := W.filter (fun p => p 0 - p 1 = q2 0 - q2 1)
  let F3 := W.filter (fun p => p 0 - p 1 = q3 0 - q3 1)
  have hsub : W.filter (fun p => p 0 - p 1 = q1 0 - q1 1 ∨ p 0 - p 1 = q2 0 - q2 1 ∨ p 0 - p 1 = q3 0 - q3 1) ⊆ F1 ∪ F2 ∪ F3 := by
    intro p hp
    obtain ⟨hpW, hc⟩ := Finset.mem_filter.mp hp
    rcases hc with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpW, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpW, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpW, h⟩)
  have h1 : F1.card ≤ 3 :=
    Erdos101erdos101R1H1R3H2R1H2R1H2.dir_at_focal_le_three hWS hq1 hq1W (fun p hp => (hWprop p hp).2.2.2.1)
  have h2 : F2.card ≤ 3 :=
    Erdos101erdos101R1H1R3H2R1H2R1H2.dir_at_focal_le_three hWS hq2 hq2W (fun p hp => (hWprop p hp).2.2.2.2.1)
  have h3 : F3.card ≤ 3 :=
    Erdos101erdos101R1H1R3H2R1H2R1H2.dir_at_focal_le_three hWS hq3 hq3W (fun p hp => (hWprop p hp).2.2.2.2.2)
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le (F1 ∪ F2) F3).trans
    (Nat.add_le_add_right (Finset.card_union_le F1 F2) F3.card))
  omega
