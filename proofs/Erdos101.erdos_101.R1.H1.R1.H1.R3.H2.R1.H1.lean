import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R1.H1`

Distinct vertical three-point lines are pairwise disjoint on `W` and each contains at least
three points of `W`, so `3 * |Av| ≤ |W|`, leaving at least `(η / 2) * |W|^2` non-vertical lines.
-/

namespace Erdos101R1H1R1H1R3H2R1H1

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

end Erdos101R1H1R1H1R3H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro η hη
  refine ⟨max 1 (Nat.ceil (2 / (3 * η)) + 1), ?_⟩
  intro W hN A hAcard hA3
  let Av := A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Anv := A.filter (fun L => ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)
  have hdisj : (Av : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => W.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hL₁A, p₁, _, q₁, _, hp₁, hq₁, hpq₁, h0₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hL₂A, p₂, _, q₂, _, hp₂, hq₂, hpq₂, h0₂⟩ := Finset.mem_filter.mp hL₂
    obtain ⟨a₁, _, b₁, _, _, _, _, _, _, hL₁eq, _⟩ := hA3 L₁ hL₁A
    obtain ⟨a₂, _, b₂, _, _, _, _, _, _, hL₂eq, _⟩ := hA3 L₂ hL₂A
    have heq₁ : (L₁ : Set ℝ²) = {u : ℝ² | u 0 = p₁ 0} := by
      have hl : line[ℝ, p₁, q₁] = L₁ := hL₁eq ▸ affineSpan_pair_eq_of_mem_of_mem_of_ne (hL₁eq ▸ hp₁) (hL₁eq ▸ hq₁) hpq₁
      rw [← hl]; exact Erdos101R1H1R1H1R3H2R1H1.vertical_line_eq hpq₁ h0₁
    have heq₂ : (L₂ : Set ℝ²) = {u : ℝ² | u 0 = p₂ 0} := by
      have hl : line[ℝ, p₂, q₂] = L₂ := hL₂eq ▸ affineSpan_pair_eq_of_mem_of_mem_of_ne (hL₂eq ▸ hp₂) (hL₂eq ▸ hq₂) hpq₂
      rw [← hl]; exact Erdos101R1H1R1H1R3H2R1H1.vertical_line_eq hpq₂ h0₂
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
  have hcard3 : ∀ L ∈ Av, 3 ≤ (W.filter (fun r => r ∈ L)).card := by
    intro L hL
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩ := hA3 L (Finset.mem_filter.mp hL).1
    have hsub : ({p₁, p₂, p₃} : Finset ℝ²) ⊆ W.filter (fun r => r ∈ L) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr | hr
      · rw [hr]; exact Finset.mem_filter.mpr ⟨hp₁, hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂⟩
      · rw [hr]; exact Finset.mem_filter.mpr ⟨hp₂, hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂⟩
      · rw [hr]; exact Finset.mem_filter.mpr ⟨hp₃, hp₃L⟩
    have h3 : ({p₁, p₂, p₃} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    exact h3 ▸ Finset.card_le_card hsub
  have hsubW : Av.biUnion (fun L => W.filter (fun r => r ∈ L)) ⊆ W := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  have hvert_nat : 3 * Av.card ≤ W.card := by
    calc 3 * Av.card = ∑ _L ∈ Av, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ Av, (W.filter (fun r => r ∈ L)).card := Finset.sum_le_sum hcard3
      _ = (Av.biUnion (fun L => W.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card hsubW
  have hAsub : A ⊆ Av ∪ Anv := by
    intro L hL
    by_cases hv : ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h0
      exact hv ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩
  have hcard_le : A.card ≤ Av.card + Anv.card :=
    (Finset.card_le_card hAsub).trans (Finset.card_union_le Av Anv)
  have hcard_R : (A.card : ℝ) ≤ (Av.card : ℝ) + (Anv.card : ℝ) := by exact_mod_cast hcard_le
  have hvert_R : 3 * (Av.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hvert_nat
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
    have : 1 ≤ W.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < W.card by omega)
  have hW_gt : 2 / (3 * η) ≤ (W.card : ℝ) := by
    have hc : 2 / (3 * η) ≤ (Nat.ceil (2 / (3 * η)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / (3 * η)) ≤ W.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have hlin : (W.card : ℝ) / 3 ≤ (η / 2) * (W.card : ℝ) ^ 2 := by
    have h1 : 2 ≤ 3 * η * (W.card : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * η)).mp hW_gt
      linarith
    nlinarith
  refine ⟨Anv, Finset.filter_subset _ A, by linarith, fun L hL => (Finset.mem_filter.mp hL).2⟩
