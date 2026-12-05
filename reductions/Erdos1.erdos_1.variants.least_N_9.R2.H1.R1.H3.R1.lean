import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1

-- Reduction Erdos1.erdos_1.variants.least_N_9.R2.H1.R1.H3.R1 of step Erdos1.erdos_1.variants.least_N_9.R2.H1.R1.H3
-- Credit: @jarrettbranch

/-! Split the maximum-150 case by the second-largest element of the six largest values: it is 149, 148, 147, or at most 146.
Each case is the original statement with that extra hypothesis, so each one can be
checked by a separate, smaller search. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1_H3_R1
open Finset
open scoped Pointwise

/-- The second-largest element is 149. -/
def H1 : Prop :=
  ∀ B : Finset ℕ, B ⊆ Icc 1 150 → 149 ∈ B → (∀ x ∈ B, 149 < x → x = 150) → 150 ∈ B → (hc : B.card = 6) →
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
    148 ≤ ((B ∪ R).powerset.image (fun S ↦ S.sum id % 150)).card →
    (let V := (B ∪ R).powerset.image (fun S ↦ S.sum id)
     ∀ k ∈ ({158,207,224} : Finset ℕ), ∃ t ∈ V, (V.filter (· ≤ t)).card = k ∧
       k+(if k=224 then 143 else 148) ≤ (V.filter (· ≤ t+150)).card) →
    (∀ x ∈ R, ∀ y ∈ R, x < y → (y : ℤ) - x ∉ D ∧ (y : ℤ) + x ∉ D) →
    ∃ J ∈ R.powerset, ((J.sum id : ℕ) : ℤ) - ((R \ J).sum id : ℕ) ∈ D

/-- The second-largest element is 148. -/
def H2 : Prop :=
  ∀ B : Finset ℕ, B ⊆ Icc 1 150 → 148 ∈ B → (∀ x ∈ B, 148 < x → x = 150) → 150 ∈ B → (hc : B.card = 6) →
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
    148 ≤ ((B ∪ R).powerset.image (fun S ↦ S.sum id % 150)).card →
    (let V := (B ∪ R).powerset.image (fun S ↦ S.sum id)
     ∀ k ∈ ({158,207,224} : Finset ℕ), ∃ t ∈ V, (V.filter (· ≤ t)).card = k ∧
       k+(if k=224 then 143 else 148) ≤ (V.filter (· ≤ t+150)).card) →
    (∀ x ∈ R, ∀ y ∈ R, x < y → (y : ℤ) - x ∉ D ∧ (y : ℤ) + x ∉ D) →
    ∃ J ∈ R.powerset, ((J.sum id : ℕ) : ℤ) - ((R \ J).sum id : ℕ) ∈ D

/-- The second-largest element is 147. -/
def H3 : Prop :=
  ∀ B : Finset ℕ, B ⊆ Icc 1 150 → 147 ∈ B → (∀ x ∈ B, 147 < x → x = 150) → 150 ∈ B → (hc : B.card = 6) →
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
    148 ≤ ((B ∪ R).powerset.image (fun S ↦ S.sum id % 150)).card →
    (let V := (B ∪ R).powerset.image (fun S ↦ S.sum id)
     ∀ k ∈ ({158,207,224} : Finset ℕ), ∃ t ∈ V, (V.filter (· ≤ t)).card = k ∧
       k+(if k=224 then 143 else 148) ≤ (V.filter (· ≤ t+150)).card) →
    (∀ x ∈ R, ∀ y ∈ R, x < y → (y : ℤ) - x ∉ D ∧ (y : ℤ) + x ∉ D) →
    ∃ J ∈ R.powerset, ((J.sum id : ℕ) : ℤ) - ((R \ J).sum id : ℕ) ∈ D

/-- Every element other than 150 is at most 146. -/
def H4 : Prop :=
  ∀ B : Finset ℕ, B ⊆ Icc 1 150 → (∀ x ∈ B, 146 < x → x = 150) → 150 ∈ B → (hc : B.card = 6) →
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
    148 ≤ ((B ∪ R).powerset.image (fun S ↦ S.sum id % 150)).card →
    (let V := (B ∪ R).powerset.image (fun S ↦ S.sum id)
     ∀ k ∈ ({158,207,224} : Finset ℕ), ∃ t ∈ V, (V.filter (· ≤ t)).card = k ∧
       k+(if k=224 then 143 else 148) ≤ (V.filter (· ≤ t+150)).card) →
    (∀ x ∈ R, ∀ y ∈ R, x < y → (y : ℤ) - x ∉ D ∧ (y : ℤ) + x ∉ D) →
    ∃ J ∈ R.powerset, ((J.sum id : ℕ) : ℤ) - ((R \ J).sum id : ℕ) ∈ D

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1.H3 := by
  intro h1 h2 h3 h4 B hB
  have hle : ∀ x ∈ B, x ≤ 150 := fun x hx => (mem_Icc.mp (hB hx)).2
  by_cases c149 : 149 ∈ B
  · exact h1 B hB c149 (fun x hx h => by have := hle x hx; omega)
  have n149 : ∀ x ∈ B, x ≠ 149 := fun x hx e => c149 (e ▸ hx)
  by_cases c148 : 148 ∈ B
  · exact h2 B hB c148 (fun x hx h => by have := hle x hx; have := n149 x hx; omega)
  have n148 : ∀ x ∈ B, x ≠ 148 := fun x hx e => c148 (e ▸ hx)
  by_cases c147 : 147 ∈ B
  · exact h3 B hB c147 (fun x hx h => by have := hle x hx; have := n149 x hx; have := n148 x hx; omega)
  have n147 : ∀ x ∈ B, x ≠ 147 := fun x hx e => c147 (e ▸ hx)
  exact h4 B hB (fun x hx h => by have := hle x hx; have := n149 x hx; have := n148 x hx; have := n147 x hx; omega)

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1_H3_R1
