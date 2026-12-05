import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R7.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R7.H2.R1.H2.R3
-- Credit: @k-sandhu

namespace Erdos101R7R3H1

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_mem_linesWithPointsFor {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = affineSpan ℝ ({p, q} : Set ℝ²) := by
  rcases hL.1 with ⟨a, _, b, _, _, rfl⟩
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

end Erdos101R7R3H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.H1
  intro ρ hρ _hρ12 W L _hNC hL hLcard
  let L_of : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun U => L.filter (fun l => l ∈ linesWithPointsFor 4 (U : Set ℝ²))
  let ψ : Finset ℝ² → ℝ :=
    fun U => ((L_of U).card : ℝ) - ρ * (W.card : ℝ) * (U.card : ℝ)
  have hWmem : W ∈ W.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  obtain ⟨W', hW'mem, hW'max⟩ := Finset.exists_max_image W.powerset ψ ⟨W, hWmem⟩
  have hW'W : W' ⊆ W := Finset.mem_powerset.mp hW'mem
  let L' : Finset (AffineSubspace ℝ ℝ²) := L_of W'
  have hL'L : L' ⊆ L := Finset.filter_subset _ L
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (W' : Set ℝ²) := fun l hl =>
    (Finset.mem_filter.mp hl).2
  have hL_of_W : L_of W = L := Finset.filter_true_of_mem (fun l hl => hL l hl)
  have hL'_card : (2 * ρ) * (W.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hψW : ψ W ≤ ψ W' := hW'max W hWmem
    have h1 : (L.card : ℝ) - ρ * (W.card : ℝ) * (W.card : ℝ) ≤
        (L'.card : ℝ) - ρ * (W.card : ℝ) * (W'.card : ℝ) := by
      simpa only [ψ, L', hL_of_W] using hψW
    have hsq : ρ * (W.card : ℝ) * (W.card : ℝ) = ρ * (W.card : ℝ) ^ 2 := by ring
    have hnn : 0 ≤ ρ * (W.card : ℝ) * (W'.card : ℝ) :=
      mul_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  have h12 : 12 * L'.card ≤ W'.card ^ 2 := by
    let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
      fun l => (W'.filter (fun p => p ∈ l)).offDiag
    have hdisj : Set.PairwiseDisjoint (L' : Set (AffineSubspace ℝ ℝ²)) P := by
      intro l₁ hl₁ l₂ hl₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ab hab₁ hab₂
      simp only [P, Finset.mem_offDiag, Finset.mem_filter] at hab₁ hab₂
      have h1 := Erdos101R7R3H1.line_eq_of_mem_linesWithPointsFor
        (hL'4 l₁ (Finset.mem_coe.mp hl₁)) hab₁.1.2 hab₁.2.1.2 hab₁.2.2
      have h2 := Erdos101R7R3H1.line_eq_of_mem_linesWithPointsFor
        (hL'4 l₂ (Finset.mem_coe.mp hl₂)) hab₂.1.2 hab₂.2.1.2 hab₂.2.2
      exact hne (h1.trans h2.symm)
    have hsub : L'.biUnion P ⊆ W'.offDiag := by
      intro ab hab
      rw [Finset.mem_biUnion] at hab
      obtain ⟨l, _, habP⟩ := hab
      simp only [P, Finset.mem_offDiag, Finset.mem_filter] at habP
      exact Finset.mem_offDiag.mpr ⟨habP.1.1, habP.2.1.1, habP.2.2⟩
    have hcardP : ∀ l ∈ L', (P l).card = 12 := by
      intro l hl
      have hcoe :
          ((W'.filter (fun p => p ∈ l) : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (W' : Set ℝ²) := by
        ext x
        simp [Set.mem_inter_iff, and_comm]
      have h4 : (W'.filter (fun p => p ∈ l)).card = 4 := by
        have h := (hL'4 l hl).2
        rw [← hcoe, Set.ncard_coe_finset] at h
        exact h
      dsimp only [P]
      rw [Finset.offDiag_card, h4]
    calc 12 * L'.card
        = ∑ _l ∈ L', 12 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ l ∈ L', (P l).card := Finset.sum_congr rfl fun l hl => (hcardP l hl).symm
      _ = (L'.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W'.offDiag.card := Finset.card_le_card hsub
      _ = W'.card * W'.card - W'.card := Finset.offDiag_card W'
      _ ≤ W'.card * W'.card := Nat.sub_le _ _
      _ = W'.card ^ 2 := (sq W'.card).symm
  have hW'_card : (24 * ρ) * (W.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ^ 2 := by
    have h12r : (12 : ℝ) * (L'.card : ℝ) ≤ (W'.card : ℝ) ^ 2 := by
      have h : ((12 * L'.card : ℕ) : ℝ) ≤ ((W'.card ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h12
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using h
    linarith
  refine ⟨W', L', hW'W, hL'L, hL'4, hL'_card, hW'_card, ?_⟩
  intro p hp
  have hE_mem : W'.erase p ∈ W.powerset :=
    Finset.mem_powerset.mpr ((Finset.erase_subset p W').trans hW'W)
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
          simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase, SetLike.mem_coe]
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
      ((L_of (W'.erase p)).card : ℝ) - ρ * (W.card : ℝ) * ((W'.erase p).card : ℝ) ≤
      (L'.card : ℝ) - ρ * (W.card : ℝ) * (W'.card : ℝ) := hψE
  rw [← hE_card_r, mul_add, mul_one] at hψE'
  linarith
