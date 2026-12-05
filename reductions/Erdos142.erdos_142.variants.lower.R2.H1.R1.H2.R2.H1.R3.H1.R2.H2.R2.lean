import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2

/-! A short list of forbidden overlaps shows that any unresolved input
   has large overlaps at four prescribed shifts and three spacings. -/

open Finset
open Erdos142 (r)
open scoped BigOperators

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2

def H1 : Prop :=
  ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree 4 →
    ∀ d s : ℕ, (d,s) ∈ ({(2,1),(2,2),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2),(4,4),(6,2),(6,3),(6,4)} : Finset (ℕ × ℕ)) →
    (A.filter fun x => x + s ∈ A ∧ x + 2*s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2*s ∈ A).card = 0

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m n : ℕ, 0 < n → 2 ^ m * r 3 n = n →
      1 ≤ D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) ∧
      (max 1 (n / 1000000) < 6 → (n : ℝ) + 1 ≤ D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ))

def H3 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ D ∧ ∀ m n : ℕ, 0 < n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      (max 1 (n/1000000) : ℕ) * ((n : ℝ) * ((1 : ℝ)/2^m)^(1+δ)) <
        ((max 1 (n/1000000) + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x+i∈A ∧ x+2*i∈A).card)^2 : ℕ) : ℝ) →
      6 ≤ max 1 (n / 1000000) →
      let C (d s : ℕ) := (1 : ℝ) + ((A.filter fun x => x + s ∈ A ∧ x + 2*s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2*s ∈ A).card : ℝ)
      let B := D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
      B < C 2 3 → B < C 4 3 → B < C 3 4 → B < C 6 1 →
      ∃ d : ℕ, 0 < d ∧ d ≤ max 1 (n / 1000000) ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2*s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2*s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H2 := by
  classical
  intro hZero hScale hDense
  obtain ⟨δ, D₁, hδ, hδ₁, hD₁, hLarge⟩ := hDense
  obtain ⟨D₀, hD₀, hBounds⟩ := hScale δ hδ hδ₁
  let D := max D₀ D₁
  refine ⟨δ, D, hδ, hD₀.trans (le_max_left _ _), ?_⟩
  intro m n hn hCross hEarlier A hSub hAP hTrigger
  let L := max 1 (n / 1000000)
  let ratio : ℝ := ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
  let B (E : ℝ) := E * (n : ℝ) * ratio
  let count (d s : ℕ) := (A.filter fun x => x + s ∈ A ∧ x + 2*s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2*s ∈ A).card
  let C (d s : ℕ) := (1 : ℝ) + (count d s : ℝ)
  let Good (E : ℝ) := ∃ d : ℕ, 0 < d ∧ d ≤ L ∧ ∀ s : ℕ, 0 < s → s ≤ 4 → C d s ≤ B E
  have mono {E F : ℝ} (h : E ≤ F) : B E ≤ B F :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity)) (by dsimp [ratio]; positivity)
  have lift {E : ℝ} (hED : E ≤ D) : Good E → Good D := by
    rintro ⟨d, hd, hLd, hc⟩
    exact ⟨d, hd, hLd, fun s hs hs4 => (hc s hs hs4).trans (mono hED)⟩
  have hBase : 1 ≤ B D := (hBounds m n hn hCross).1.trans (mono (le_max_left _ _))
  change Good D
  by_cases hsmall : L < 6
  · refine ⟨1, by decide, le_max_left _ _, ?_⟩
    intro s _ _
    have hA : A.card ≤ n := by simpa [Nat.card_Icc] using (Finset.card_le_card hSub)
    have hm : count 1 s ≤ n := (Finset.card_filter_le _ _).trans hA
    have hmR : (count 1 s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    exact (show C 1 s ≤ (n : ℝ) + 1 by dsimp [C]; linarith only [hmR]).trans
      (((hBounds m n hn hCross).2 hsmall).trans (mono (le_max_left _ _)))
  have hL : 6 ≤ L := le_of_not_gt hsmall
  by_cases hgood : Good D
  · exact hgood
  have hit (d : ℕ) (hd : 0 < d) (hLd : d ≤ L) :
      ∃ s : ℕ, 0 < s ∧ s ≤ 4 ∧ B D < C d s := by
    by_contra hNone
    apply hgood
    refine ⟨d, hd, hLd, ?_⟩
    intro s hs hs4
    exact le_of_not_gt (fun h => hNone ⟨s, hs, hs4, h⟩)
  have killed (d s : ℕ) (hds : (d,s) ∈ ({(2,1),(2,2),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2),(4,4),(6,2),(6,3),(6,4)} : Finset (ℕ × ℕ))) :
      ¬ B D < C d s := by
    have hz : count d s = 0 := hZero A hAP d s hds
    simpa [C, hz] using (not_lt_of_ge hBase)
  have h23 : B D < C 2 3 := by
    obtain ⟨t, ht, ht4, h⟩ := hit 2 (by decide) ((by decide : 2 ≤ 6).trans hL)
    interval_cases t
    · exact (killed 2 1 (by decide) h).elim
    · exact (killed 2 2 (by decide) h).elim
    · exact h
    · exact (killed 2 4 (by decide) h).elim
  have h43 : B D < C 4 3 := by
    obtain ⟨t, ht, ht4, h⟩ := hit 4 (by decide) ((by decide : 4 ≤ 6).trans hL)
    interval_cases t
    · exact (killed 4 1 (by decide) h).elim
    · exact (killed 4 2 (by decide) h).elim
    · exact h
    · exact (killed 4 4 (by decide) h).elim
  have h34 : B D < C 3 4 := by
    obtain ⟨t, ht, ht4, h⟩ := hit 3 (by decide) ((by decide : 3 ≤ 6).trans hL)
    interval_cases t
    · exact (killed 3 1 (by decide) h).elim
    · exact (killed 3 2 (by decide) h).elim
    · exact (killed 3 3 (by decide) h).elim
    · exact h
  have h61 : B D < C 6 1 := by
    obtain ⟨t, ht, ht4, h⟩ := hit 6 (by decide) ((by decide : 6 ≤ 6).trans hL)
    interval_cases t
    · exact h
    · exact (killed 6 2 (by decide) h).elim
    · exact (killed 6 3 (by decide) h).elim
    · exact (killed 6 4 (by decide) h).elim
  apply lift (le_max_right D₀ D₁)
  have hscale : B D₁ ≤ B D := mono (le_max_right D₀ D₁)
  exact hLarge m n hn hCross hEarlier A hSub hAP hTrigger hL
    (hscale.trans_lt h23) (hscale.trans_lt h43) (hscale.trans_lt h34) (hscale.trans_lt h61)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2
