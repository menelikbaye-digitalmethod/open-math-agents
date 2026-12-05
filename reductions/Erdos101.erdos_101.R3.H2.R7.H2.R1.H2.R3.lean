import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3

open EuclideanGeometry
open scoped Classical

-- For each common anchor there are at most twice as many supported points
-- as anchors. Two distinct supported points determine their core line.
def H1 : Prop :=
  ∀ T B U : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → U ⊆ T \ B →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    (A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
        p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c])).card ≤ 4 * B.card ^ 3

-- On the remaining lines the four points use pairwise disjoint anchor sets.
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (T.card ≤ 3 * ((((B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)).image
      (fun ab => line[ℝ, ab.1, ab.2])).filter
      (fun L => ((T \ B).filter (fun p => p ∈ L)).card = 2)).card) →
    ∀ U : Finset ℝ², U ⊆ T \ B →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    (∀ L ∈ A, ¬ (∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
        p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c])) →
    s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1.H2 := by
  intro count sparse s hs
  obtain ⟨N, bound⟩ := sparse (8 * s) (by positivity)
  refine ⟨max N (3 * (96 * s)^2), ?_⟩
  intro T B hn cap sub budget gen sat U hu A ha _
  let bad := fun (L : AffineSubspace ℝ ℝ²) => ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
        p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c]
  let E := A.filter bad
  have he : E.card ≤ 4 * B.card^3 := count T B U cap sub hu A ha
  have hg := bound T B ((le_max_left _ _).trans hn) cap sub budget gen sat U hu
    (A \ E) (fun L hl => ha L (Finset.mem_sdiff.mp hl).1)
    (fun L hl h => (Finset.mem_sdiff.mp hl).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hl).1, h⟩))
  have hsize : 3 * (96*s)^2 ≤ T.card := (le_max_right _ _).trans hn
  have hsq : (96*s*B.card)^2 ≤ T.card^2 := calc
    _ = (96*s)^2 * B.card^2 := mul_pow _ _ _
    _ ≤ (96*s)^2 * (3*T.card) := Nat.mul_le_mul_left _ budget
    _ = (3*(96*s)^2)*T.card := by ring
    _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right T.card hsize
  have hb : 96*s*B.card ≤ T.card := by nlinarith
  have herr : 8*s*E.card ≤ T.card^2 := calc
    _ ≤ 8*s*(4*B.card^3) := Nat.mul_le_mul_left _ he
    _ = (32*s*B.card)*B.card^2 := by ring
    _ ≤ (32*s*B.card)*(3*T.card) := Nat.mul_le_mul_left _ budget
    _ = (96*s*B.card)*T.card := by ring
    _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right T.card hb
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset bad A)
  change (A \ E).card + E.card = A.card at hc
  nlinarith [congrArg (fun n : ℕ => 8*s*n) hc]

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3
