import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H3.R1.H2 (exact maximum 159,
second-largest element in 152..153) into the two slices with second-largest element exactly 152
and exactly 153. Measured with the free-mask search of the sibling slice proofs (the engine of
upstream pull request #75236, with the envelope bounds recomputed for maximum 159), the whole
step is about 42.5 million search nodes, too many for one file under the checker's time limit;
the two slices are about 21.2 and 21.3 million nodes, each within the size of one slice proof. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H2_R1

open Finset

/-- Nine-element candidates of exact maximum 159 with second-largest element exactly 152. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → (∃ y ∈ A.erase 159, 152 ≤ y) →
    (∀ y ∈ A.erase 159, y ≤ 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 159 with second-largest element exactly 153. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → (∃ y ∈ A.erase 159, 153 ≤ y) →
    (∀ y ∈ A.erase 159, y ≤ 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 A hA hm hex hle hc hsq hsum htwo
  by_cases c : ∃ y ∈ A.erase 159, 153 ≤ y
  · exact h2 A hA hm c hle hc hsq hsum htwo
  · refine h1 A hA hm hex (fun y hy => ?_) hc hsq hsum htwo
    by_contra hgt
    exact c ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H2_R1
