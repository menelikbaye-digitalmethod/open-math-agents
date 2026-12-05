import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R2.H2.R3
-- Credit: @k-sandhu

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.H1
  intro c hc _hc12 S _hNC hLcard
  have hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite S
  set L0 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset with hL0_def
  have hL0_mem : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun l hl =>
    (Set.Finite.mem_toFinset hfin).mp hl
  have hncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = L0.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext l
    exact (Set.Finite.mem_toFinset hfin).symm
  rw [hncard] at hLcard
  let ρ : ℝ := c / 2
  have hρ : 0 < ρ := by positivity
  let L_of : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun U => L0.filter (fun l => l ∈ linesWithPointsFor 4 (U : Set ℝ²))
  let ψ : Finset ℝ² → ℝ :=
    fun U => ((L_of U).card : ℝ) - ρ * (S.card : ℝ) * (U.card : ℝ)
  have hSmem : S ∈ S.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  obtain ⟨W', hW'mem, hW'max⟩ := Finset.exists_max_image S.powerset ψ ⟨S, hSmem⟩
  have hW'S : W' ⊆ S := Finset.mem_powerset.mp hW'mem
  let L' : Finset (AffineSubspace ℝ ℝ²) := L_of W'
  have hL'L : L' ⊆ L0 := Finset.filter_subset _ L0
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (W' : Set ℝ²) := fun l hl =>
    (Finset.mem_filter.mp hl).2
  have hL_of_S : L_of S = L0 := Finset.filter_true_of_mem (fun l hl => hL0_mem l hl)
  have hL'_card : (c / 2) * (S.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hψS : ψ S ≤ ψ W' := hW'max S hSmem
    have h1 : (L0.card : ℝ) - ρ * (S.card : ℝ) * (S.card : ℝ) ≤
        (L'.card : ℝ) - ρ * (S.card : ℝ) * (W'.card : ℝ) := by
      simpa only [ψ, L', hL_of_S] using hψS
    have hsq : ρ * (S.card : ℝ) * (S.card : ℝ) = (c / 2) * (S.card : ℝ) ^ 2 := by
      simp only [ρ]
      ring
    have hnn : 0 ≤ ρ * (S.card : ℝ) * (W'.card : ℝ) :=
      mul_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hc2 : c * (S.card : ℝ) ^ 2 = 2 * ((c / 2) * (S.card : ℝ) ^ 2) := by ring
    linarith
  have h12 : 12 * L'.card ≤ W'.card ^ 2 := by
    have hp := OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.four_line_pair_packing hL'4
    have hle : W'.card * (W'.card - 1) ≤ W'.card * W'.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc 12 * L'.card ≤ W'.card * (W'.card - 1) := hp
      _ ≤ W'.card * W'.card := hle
      _ = W'.card ^ 2 := (sq W'.card).symm
  have hW'_card : (6 * c) * (S.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ^ 2 := by
    have h12r : (12 : ℝ) * (L'.card : ℝ) ≤ (W'.card : ℝ) ^ 2 := by
      have h : ((12 * L'.card : ℕ) : ℝ) ≤ ((W'.card ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h12
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using h
    linarith
  refine ⟨W', L', hW'S, hL'4, hL'_card, hW'_card, ?_⟩
  intro p hp
  have hE_mem : W'.erase p ∈ S.powerset :=
    Finset.mem_powerset.mpr ((Finset.erase_subset p W').trans hW'S)
  have hψE : ψ (W'.erase p) ≤ ψ W' := hW'max (W'.erase p) hE_mem
  have hE_card : (W'.erase p).card + 1 = W'.card := Finset.card_erase_add_one hp
  have hL'_cover : L' ⊆ L_of (W'.erase p) ∪ L'.filter (fun l => p ∈ l) := by
    intro l hl
    by_cases hpl : p ∈ l
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hpl⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL'L hl, ?_⟩)
      have hl4 := hL'4 l hl
      refine ⟨?_, ?_⟩
      · rcases hl4.1 with ⟨a, ha, b, hb, hab, rfl⟩
        have ha_mem : a ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
          subset_affineSpan ℝ _ (by simp)
        have hb_mem : b ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
          subset_affineSpan ℝ _ (by simp)
        have hap : a ≠ p := fun h => hpl (h ▸ ha_mem)
        have hbp : b ≠ p := fun h => hpl (h ▸ hb_mem)
        refine ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, Finset.mem_coe.mp ha⟩),
          b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, Finset.mem_coe.mp hb⟩), hab, rfl⟩
      · have hinter :
            (l : Set ℝ²) ∩ ((W'.erase p : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (W' : Set ℝ²) := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_erase, SetLike.mem_coe]
          constructor
          · rintro ⟨hxl, _, hxW'⟩; exact ⟨hxl, hxW'⟩
          · rintro ⟨hxl, hxW'⟩; exact ⟨hxl, fun hxp => hpl (hxp ▸ hxl), hxW'⟩
        rw [hinter]
        exact hl4.2
  have hL'_card_le : L'.card ≤ (L_of (W'.erase p)).card + (L'.filter (fun l => p ∈ l)).card :=
    (Finset.card_le_card hL'_cover).trans (Finset.card_union_le _ _)
  have hE_card_r : ((W'.erase p).card : ℝ) + 1 = (W'.card : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hE_card]
  have hL'_card_r :
      (L'.card : ℝ) ≤ ((L_of (W'.erase p)).card : ℝ) + ((L'.filter (fun l => p ∈ l)).card : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hL'_card_le
  have hψE' :
      ((L_of (W'.erase p)).card : ℝ) - ρ * (S.card : ℝ) * ((W'.erase p).card : ℝ) ≤
      (L'.card : ℝ) - ρ * (S.card : ℝ) * (W'.card : ℝ) := hψE
  rw [← hE_card_r, mul_add, mul_one] at hψE'
  show ρ * (S.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)
  linarith
