import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1_H4_R1

-- Reduction Erdos1.erdos_1.variants.least_N_9.R2.H1.R1.H4.R1.H2.R1 of step Erdos1.erdos_1.variants.least_N_9.R2.H1.R1.H4.R1.H2
-- Credit: @jarrettbranch

/-! The second-largest element is 149. Split by the third-largest: it is at least 146, or every
element other than 149 and 151 is at most 145. Each case is a separate, smaller search. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1_H4_R1_H2_R1
open Finset
open scoped Pointwise

/-- Some element lies in [146, 149). -/
def H1 : Prop :=
  ∀ B : Finset ℕ, B ⊆ Icc 1 151 → 149 ∈ B → (∀ x ∈ B, 149 < x → x = 151) → (∃ b ∈ B, 146 ≤ b ∧ b < 149) → 151 ∈ B → (hc : B.card = 6) →
    (∀ U ∈ B.powerset, ∀ hu : U.Nonempty,
      ([0,1,2,4,7,13,23,43,78,148] : List ℕ)[U.card+3]! ≤ U.max' hu) →
    2 ≤ (B.filter (96 ≤ ·)).card →
    (∀ S ∈ B.powerset, ∀ T ∈ B.powerset, S.sum id = T.sum id → S = T) →
    let P := B.powerset.image (fun S ↦ ((S.sum id : ℕ) : ℤ))
    let D := P - P
    let C := (Icc 1 (B.min' (card_pos.mp (by omega)) - 1)).filter fun (x : ℕ) ↦ (x : ℤ) ∉ D
    3 < C.card → ∀ R ∈ C.powersetCard 3,
    87381 ≤ (∑ x ∈ B, x^2) + ∑ x ∈ R, x^2 →
    (∀ W ∈ (B ∪ R).powerset, ∀ k ∈ range (W.card + 1),
      let V := (W.powersetCard k).image (fun s ↦ s.sum id)
      ∀ hv : V.Nonempty, W.card.choose k ≤ V.max' hv + 1 - V.min' hv) →
    148 ≤ ((B ∪ R).powerset.image (fun S ↦ S.sum id % 151)).card →
    (let V := (B ∪ R).powerset.image (fun S ↦ S.sum id)
     ∀ k ∈ ({158,207,224} : Finset ℕ), ∃ t ∈ V, (V.filter (· ≤ t)).card = k ∧
       k+(if k=224 then 143 else 148) ≤ (V.filter (· ≤ t+151)).card) →
    (∀ x ∈ R, ∀ y ∈ R, x < y → (y : ℤ) - x ∉ D ∧ (y : ℤ) + x ∉ D) →
    ∃ J ∈ R.powerset, ((J.sum id : ℕ) : ℤ) - ((R \ J).sum id : ℕ) ∈ D

/-- Every element other than 149 and 151 is at most 145. -/
def H2 : Prop :=
  ∀ B : Finset ℕ, B ⊆ Icc 1 151 → 149 ∈ B → (∀ x ∈ B, 149 < x → x = 151) → (∀ x ∈ B, 145 < x → x = 149 ∨ x = 151) → 151 ∈ B → (hc : B.card = 6) →
    (∀ U ∈ B.powerset, ∀ hu : U.Nonempty,
      ([0,1,2,4,7,13,23,43,78,148] : List ℕ)[U.card+3]! ≤ U.max' hu) →
    2 ≤ (B.filter (96 ≤ ·)).card →
    (∀ S ∈ B.powerset, ∀ T ∈ B.powerset, S.sum id = T.sum id → S = T) →
    let P := B.powerset.image (fun S ↦ ((S.sum id : ℕ) : ℤ))
    let D := P - P
    let C := (Icc 1 (B.min' (card_pos.mp (by omega)) - 1)).filter fun (x : ℕ) ↦ (x : ℤ) ∉ D
    3 < C.card → ∀ R ∈ C.powersetCard 3,
    87381 ≤ (∑ x ∈ B, x^2) + ∑ x ∈ R, x^2 →
    (∀ W ∈ (B ∪ R).powerset, ∀ k ∈ range (W.card + 1),
      let V := (W.powersetCard k).image (fun s ↦ s.sum id)
      ∀ hv : V.Nonempty, W.card.choose k ≤ V.max' hv + 1 - V.min' hv) →
    148 ≤ ((B ∪ R).powerset.image (fun S ↦ S.sum id % 151)).card →
    (let V := (B ∪ R).powerset.image (fun S ↦ S.sum id)
     ∀ k ∈ ({158,207,224} : Finset ℕ), ∃ t ∈ V, (V.filter (· ≤ t)).card = k ∧
       k+(if k=224 then 143 else 148) ≤ (V.filter (· ≤ t+151)).card) →
    (∀ x ∈ R, ∀ y ∈ R, x < y → (y : ℤ) - x ∉ D ∧ (y : ℤ) + x ∉ D) →
    ∃ J ∈ R.powerset, ((J.sum id : ℕ) : ℤ) - ((R \ J).sum id : ℕ) ∈ D

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1_H4_R1.H2 := by
  intro h1 h2 B hB ha hgap
  by_cases hex : ∃ b ∈ B, 146 ≤ b ∧ b < 149
  · exact h1 B hB ha hgap hex
  · refine h2 B hB ha hgap fun x hx hlt => ?_
    have hle := (mem_Icc.mp (hB hx)).2
    by_cases hxa : x < 149
    · exact absurd ⟨x, hx, by omega, hxa⟩ hex
    · by_cases e : x = 149
      · exact Or.inl e
      · exact Or.inr (hgap x hx (by omega))

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1_H4_R1_H2_R1
