import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H2`
-/

namespace Erdos101erdos101R3H2R1H2R2H2R1H2

open EuclideanGeometry
open scoped Classical

private lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 1 = p 1} := by
  have h0 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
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
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ h0]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h1' : q 1 = p 1 := h1.symm
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [h1', sub_self, mul_zero, zero_add]; exact hu1.symm

end Erdos101erdos101R3H2R1H2R2H2R1H2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro S0 S1 hdisj A
  let Ad := A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1)
  have hpd : (Ad : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S0.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨_, p₁, hp₁, q₁, hq₁, rfl, hc₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨_, p₂, hp₂, q₂, hq₂, rfl, hc₂⟩ := Finset.mem_filter.mp hL₂
    have hpq₁ : p₁ ≠ q₁ := Finset.disjoint_left.mp hdisj hp₁ |> fun h hpq => h (hpq ▸ hq₁)
    have hpq₂ : p₂ ≠ q₂ := Finset.disjoint_left.mp hdisj hp₂ |> fun h hpq => h (hpq ▸ hq₂)
    have heq₁ : (line[ℝ, p₁, q₁] : Set ℝ²) = {u : ℝ² | u 1 = p₁ 1} := Erdos101erdos101R3H2R1H2R2H2R1H2.horizontal_line_eq hpq₁ hc₁
    have heq₂ : (line[ℝ, p₂, q₂] : Set ℝ²) = {u : ℝ² | u 1 = p₂ 1} := Erdos101erdos101R3H2R1H2R2H2R1H2.horizontal_line_eq hpq₂ hc₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 1 = p₁ 1 := by
      have : r ∈ (line[ℝ, p₁, q₁] : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
      rw [heq₁] at this; exact this
    have hr₂' : r 1 = p₂ 1 := by
      have : r ∈ (line[ℝ, p₂, q₂] : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
      rw [heq₂] at this; exact this
    apply hne
    apply SetLike.coe_injective
    rw [heq₁, heq₂, ← hr₁', ← hr₂']
  have hge1 : ∀ L ∈ Ad, 1 ≤ (S0.filter (fun r => r ∈ L)).card := by
    intro L hL
    obtain ⟨_, p, hp, q, _, rfl, _⟩ := Finset.mem_filter.mp hL
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ p q⟩⟩
  have hsub : Ad.biUnion (fun L => S0.filter (fun r => r ∈ L)) ⊆ S0 := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  calc Ad.card = ∑ _L ∈ Ad, 1 := by simp
    _ ≤ ∑ L ∈ Ad, (S0.filter (fun r => r ∈ L)).card := Finset.sum_le_sum hge1
    _ = (Ad.biUnion (fun L => S0.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hpd).symm
    _ ≤ S0.card := Finset.card_le_card hsub
