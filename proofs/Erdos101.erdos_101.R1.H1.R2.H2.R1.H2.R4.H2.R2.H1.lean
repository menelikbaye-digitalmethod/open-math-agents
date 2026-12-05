import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2.R2.H1`

Four-slot minimum-degree pruning. Maximise
`Φ U = |U| - (δ / 8) |S| Σ_{i : Fin 4} |U.image (fun M => pt M i)|` over `U ⊆ D`.
Each image lies in `S`, so `Φ D ≥ (δ / 2) |S|²` and the maximiser `D'` has at least that many
elements. If some slot-`i` fibre of `L ∈ D'` had fewer than `(δ / 8) |S|` elements, deleting it
would lower `|U|` by less than `(δ / 8) |S|` and the slot-`i` image by at least one, raising `Φ`.

The engine below is adapted from the merged three-slot proof
`proofs/Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R1.H1.lean` (credit: DPS0340).
-/

namespace DeskOneR38

open Finset
open scoped Classical

/-- Four-slot minimum-degree pruning by potential maximisation. Adapted from the merged
three-slot engine `proofs/Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R1.H1.lean` (credit DPS0340). -/
theorem prune {α β : Type*} (δ : ℝ) (hδ : 0 < δ) (S : Finset β) (D : Finset α)
    (pt : α → Fin 4 → β)
    (hD : δ * (S.card : ℝ) ^ 2 ≤ D.card)
    (hpt : ∀ L ∈ D, ∀ i : Fin 4, pt L i ∈ S) :
    ∃ D' ⊆ D, (δ / 2) * (S.card : ℝ) ^ 2 ≤ D'.card ∧
      ∀ L ∈ D', ∀ i : Fin 4,
        (δ / 8) * (S.card : ℝ) ≤ (D'.filter (fun M => pt M i = pt L i)).card := by
  obtain ⟨img, himg⟩ : ∃ img : Finset α → Fin 4 → Finset β,
      ∀ U i, img U i = U.image (fun M => pt M i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Finset α → ℕ, ∀ U, σ U = ∑ i : Fin 4, (img U i).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset α → ℝ,
      ∀ U, Φ U = (U.card : ℝ) - (δ / 8) * (S.card : ℝ) * (σ U : ℝ) := ⟨_, fun _ => rfl⟩
  have hne : D.powerset.Nonempty := ⟨D, Finset.mem_powerset_self D⟩
  obtain ⟨D₁, hD₁_mem, hD₁_max⟩ := Finset.exists_max_image D.powerset Φ hne
  have hD₁_sub : D₁ ⊆ D := Finset.mem_powerset.mp hD₁_mem
  have hσD : σ D ≤ 4 * S.card := by
    have h : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (img D i).card ≤ S.card := by
      intro i _
      rw [himg]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hx
      exact hpt M hM i
    have h2 := Finset.sum_le_card_nsmul _ _ _ h
    rw [hσ]
    simpa using h2
  have hfac_nn : 0 ≤ (δ / 8) * (S.card : ℝ) := by positivity
  have hΦD : (δ / 2) * (S.card : ℝ) ^ 2 ≤ Φ D := by
    have hσD' : (σ D : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hσD
    have hmul := mul_le_mul_of_nonneg_left hσD' hfac_nn
    rw [hΦ]
    nlinarith
  have hΦ_le_card : Φ D₁ ≤ (D₁.card : ℝ) := by
    have hnn : 0 ≤ (δ / 8) * (S.card : ℝ) * (σ D₁ : ℝ) :=
      mul_nonneg hfac_nn (Nat.cast_nonneg _)
    rw [hΦ]
    linarith
  have hD₁_card : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (D₁.card : ℝ) :=
    hΦD.trans ((hD₁_max D (Finset.mem_powerset_self D)).trans hΦ_le_card)
  refine ⟨D₁, hD₁_sub, hD₁_card, ?_⟩
  intro L hL i
  by_contra hlt
  push Not at hlt
  set D₂ := D₁.filter (fun M => pt M i ≠ pt L i) with hD₂
  have hD₂_sub : D₂ ⊆ D₁ := Finset.filter_subset _ D₁
  have hD₂_mem : D₂ ∈ D.powerset := Finset.mem_powerset.mpr (hD₂_sub.trans hD₁_sub)
  have hcard_split : D₂.card + (D₁.filter (fun M => pt M i = pt L i)).card = D₁.card := by
    have hsd : D₂ = D₁ \ (D₁.filter (fun M => pt M i = pt L i)) := by
      ext f; simp only [hD₂, Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hsd]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ D₁)
  have himg_sub : img D₂ i ⊆ (img D₁ i).erase (pt L i) := by
    rw [himg, himg]
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hf1, hfne⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_image_of_mem _ hf1⟩
  have hLimg : pt L i ∈ img D₁ i := by
    rw [himg]
    exact Finset.mem_image_of_mem _ hL
  have himg_lt : (img D₂ i).card + 1 ≤ (img D₁ i).card := by
    have h1 := Finset.card_le_card himg_sub
    have h2 := Finset.card_erase_add_one hLimg
    omega
  have himg_le : ∀ j : Fin 4, (img D₂ j).card ≤ (img D₁ j).card := by
    intro j
    rw [himg, himg]
    exact Finset.card_le_card (Finset.image_subset_image hD₂_sub)
  have hσ_lt : σ D₂ + 1 ≤ σ D₁ := by
    have hsplit : ∀ U : Finset α, σ U = (img U i).card +
        ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase i, (img U j).card := by
      intro U
      rw [hσ]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hrest : ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase i, (img D₂ j).card ≤
        ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase i, (img D₁ j).card :=
      Finset.sum_le_sum (fun j _ => himg_le j)
    rw [hsplit D₂, hsplit D₁]
    omega
  have hσ_cast : (σ D₂ : ℝ) + 1 ≤ (σ D₁ : ℝ) := by exact_mod_cast hσ_lt
  have hcard_cast : (D₂.card : ℝ) + ((D₁.filter (fun M => pt M i = pt L i)).card : ℝ) =
      (D₁.card : ℝ) := by
    exact_mod_cast hcard_split
  have hmul := mul_le_mul_of_nonneg_left hσ_cast hfac_nn
  have hmax := hD₁_max D₂ hD₂_mem
  rw [hΦ, hΦ] at hmax
  linarith

end DeskOneR38

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R2.H1 := by
  intro δ hδ S D pt hD hpt
  obtain ⟨D', hsub, hcard, hdeg⟩ := DeskOneR38.prune δ hδ S D pt hD hpt
  refine ⟨D', hsub, hcard, fun L hL i => ?_⟩
  convert hdeg L hL i using 3
  ext M
  simp only [Finset.mem_filter]
