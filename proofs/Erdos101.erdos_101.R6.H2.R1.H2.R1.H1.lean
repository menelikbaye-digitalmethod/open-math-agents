import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1_H2_R1

/-!
# Step Erdos101.erdos_101.R6.H2.R1.H2.R1.H1

Four-partite minimum-degree peeling by a potential function. Put `κ = (c / 8) |A|` and
`Φ(S) = |S| - κ (|π₁ S| + |π₂ S| + |π₃ S| + |π₄ S|)`, where `πᵢ S` is the image of the `i`-th coordinate.
Take `R' ⊆ R` maximising `Φ`.
* Each `πᵢ R ⊆ Aᵢ ⊆ A`, so `Φ(R) ≥ c |A|² - 4 κ |A| = (c / 2) |A|²`, and `|R'| ≥ Φ(R') ≥ Φ(R)`.
* If `a ∈ πᵢ R'` lies in `d` quadruples of `R'`, deleting them gives `T ⊆ R` with `|T| = |R'| - d`,
  `|πᵢ T| ≤ |πᵢ R'| - 1` and `|πⱼ T| ≤ |πⱼ R'|`, so `Φ(T) ≥ Φ(R') - d + κ`; maximality gives `κ ≤ d`.
-/

-- Step Erdos101.erdos_101.R6.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R1.H2.R1
-- Credit: @SulkBash

namespace Erdos101Peel4

open Finset

/-- Deleting every element with `f`-value `a` removes exactly the fibre and the value `a` itself. -/
lemma peel {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (f : α → β) (a : β)
    (ha : a ∈ S.image f) :
    (S.filter (fun r => ¬ f r = a)).card + (S.filter (fun r => f r = a)).card = S.card ∧
    ((S.filter (fun r => ¬ f r = a)).image f).card + 1 ≤ (S.image f).card := by
  constructor
  · rw [add_comm]
    exact card_filter_add_card_filter_not _
  · have hsub : (S.filter (fun r => ¬ f r = a)).image f ⊆ (S.image f).erase a := by
      intro b hb
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
      obtain ⟨hrS, hra⟩ := mem_filter.mp hr
      exact mem_erase.mpr ⟨hra, mem_image_of_mem f hrS⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ha] at h
    have hpos : 0 < (S.image f).card := card_pos.mpr ⟨a, ha⟩
    omega

lemma image_filter_le {α β : Type*} [DecidableEq β] (S : Finset α) (p : α → Prop)
    [DecidablePred p] (g : α → β) :
    ((S.filter p).image g).card ≤ (S.image g).card :=
  card_le_card (image_subset_image (filter_subset _ _))

/-- The real-arithmetic core of the peeling step. -/
lemma step {t d s Y X κ : ℝ} (hκ : 0 ≤ κ) (hts : t + d = s) (hYX : Y + 1 ≤ X)
    (hmax : t - κ * Y ≤ s - κ * X) : κ ≤ d := by
  nlinarith [mul_le_mul_of_nonneg_left hYX hκ]

end Erdos101Peel4

open Finset Erdos101Peel4 EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1.H1 := by
  intro c hc A A0 A1 A2 A3 h0 h1 h2 h3 R hR hcard
  set κ : ℝ := c / 8 * (A.card : ℝ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Φ : Finset (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ := fun S =>
    (S.card : ℝ) - κ * (((S.image Prod.fst).card : ℝ) + ((S.image (fun r => r.2.1)).card : ℝ) +
      ((S.image (fun r => r.2.2.1)).card : ℝ) + ((S.image (fun r => r.2.2.2)).card : ℝ)) with hΦ
  obtain ⟨R', hR'mem, hmax⟩ := exists_max_image R.powerset Φ ⟨R, mem_powerset_self R⟩
  have hR'sub : R' ⊆ R := mem_powerset.mp hR'mem
  have himg : ∀ g : ℝ² × ℝ² × ℝ² × ℝ² → ℝ², (∀ r ∈ R, g r ∈ A) →
      ((R.image g).card : ℝ) ≤ A.card := by
    intro g hg
    exact_mod_cast card_le_card (fun b hb => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
      exact hg r hr)
  have hi1 := himg Prod.fst (fun r hr => h0 (hR r hr).1)
  have hi2 := himg (fun r => r.2.1) (fun r hr => h1 (hR r hr).2.1)
  have hi3 := himg (fun r => r.2.2.1) (fun r hr => h2 (hR r hr).2.2.1)
  have hi4 := himg (fun r => r.2.2.2) (fun r hr => h3 (hR r hr).2.2.2)
  have hΦR : c / 2 * (A.card : ℝ) ^ 2 ≤ Φ R := by
    have hsum := mul_le_mul_of_nonneg_left
      (show ((R.image Prod.fst).card : ℝ) + ((R.image (fun r => r.2.1)).card : ℝ) +
        ((R.image (fun r => r.2.2.1)).card : ℝ) + ((R.image (fun r => r.2.2.2)).card : ℝ) ≤
        4 * (A.card : ℝ) by linarith) hκ0
    have h4 : κ * (4 * (A.card : ℝ)) = c / 2 * (A.card : ℝ) ^ 2 := by rw [hκ]; ring
    simp only [hΦ]
    linarith
  have hΦR' : Φ R ≤ Φ R' := hmax R (mem_powerset_self R)
  have hnn : 0 ≤ κ * (((R'.image Prod.fst).card : ℝ) + ((R'.image (fun r => r.2.1)).card : ℝ) +
      ((R'.image (fun r => r.2.2.1)).card : ℝ) + ((R'.image (fun r => r.2.2.2)).card : ℝ)) := by
    positivity
  refine ⟨R', hR'sub, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hΦ] at hΦR'
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' Prod.fst a ha
    have hT : R'.filter (fun r => ¬ r.1 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e2 := image_filter_le R' (fun r => ¬ r.1 = a) (fun r => r.2.1)
    have e3 := image_filter_le R' (fun r => ¬ r.1 = a) (fun r => r.2.2.1)
    have e4 := image_filter_le R' (fun r => ¬ r.1 = a) (fun r => r.2.2.2)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.1 = a)).image Prod.fst).card : ℝ) + 1 ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast hc2
    have e2' : (((R'.filter (fun r => ¬ r.1 = a)).image (fun r => r.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast e2
    have e3' : (((R'.filter (fun r => ¬ r.1 = a)).image (fun r => r.2.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast e3
    have e4' : (((R'.filter (fun r => ¬ r.1 = a)).image (fun r => r.2.2.2)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast e4
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' (fun r => r.2.1) a ha
    have hT : R'.filter (fun r => ¬ r.2.1 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e1 := image_filter_le R' (fun r => ¬ r.2.1 = a) Prod.fst
    have e3 := image_filter_le R' (fun r => ¬ r.2.1 = a) (fun r => r.2.2.1)
    have e4 := image_filter_le R' (fun r => ¬ r.2.1 = a) (fun r => r.2.2.2)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.2.1 = a)).image (fun r => r.2.1)).card : ℝ) + 1 ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast hc2
    have e1' : (((R'.filter (fun r => ¬ r.2.1 = a)).image Prod.fst).card : ℝ) ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast e1
    have e3' : (((R'.filter (fun r => ¬ r.2.1 = a)).image (fun r => r.2.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast e3
    have e4' : (((R'.filter (fun r => ¬ r.2.1 = a)).image (fun r => r.2.2.2)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast e4
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' (fun r => r.2.2.1) a ha
    have hT : R'.filter (fun r => ¬ r.2.2.1 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e1 := image_filter_le R' (fun r => ¬ r.2.2.1 = a) Prod.fst
    have e2 := image_filter_le R' (fun r => ¬ r.2.2.1 = a) (fun r => r.2.1)
    have e4 := image_filter_le R' (fun r => ¬ r.2.2.1 = a) (fun r => r.2.2.2)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image (fun r => r.2.2.1)).card : ℝ) + 1 ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast hc2
    have e1' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image Prod.fst).card : ℝ) ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast e1
    have e2' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image (fun r => r.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast e2
    have e4' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image (fun r => r.2.2.2)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast e4
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' (fun r => r.2.2.2) a ha
    have hT : R'.filter (fun r => ¬ r.2.2.2 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e1 := image_filter_le R' (fun r => ¬ r.2.2.2 = a) Prod.fst
    have e2 := image_filter_le R' (fun r => ¬ r.2.2.2 = a) (fun r => r.2.1)
    have e3 := image_filter_le R' (fun r => ¬ r.2.2.2 = a) (fun r => r.2.2.1)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image (fun r => r.2.2.2)).card : ℝ) + 1 ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast hc2
    have e1' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image Prod.fst).card : ℝ) ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast e1
    have e2' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image (fun r => r.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast e2
    have e3' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image (fun r => r.2.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast e3
    linarith
