import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H2
-- Credit: @John-A-McMahon
-- H1: incidence bound. Every point of T outside B lies on two distinct lines spanned by B, and a line
--     spanned by two points of B carries at most two further points of T (no five collinear), so
--     double counting point / ordered-B-pair incidences gives 2 * |T \ B| <= |B| * (|B| - 1).
-- H2: the remaining case C >= 2, with the H1 bound available as an extra hypothesis.
-- main: for C = 1 the H1 bound, |B|^2 <= |T| and 2 |B| <= |T| are contradictory, so that case is vacuous.

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  ∀ T B : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    2 * (T \ B).card ≤ B.card * (B.card - 1)

def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 2 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → 2 * B.card ≤ T.card →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    2 * (T \ B).card ≤ B.card * (B.card - 1) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
      12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      2 * s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 s C hs hC
  by_cases hC2 : 2 ≤ C
  · obtain ⟨N, hN⟩ := h2 s C hs hC2
    refine ⟨N, ?_⟩
    intro T B hT hNC hBT hB3 h2B hBC hgen hG A hA h12 hAL
    exact hN T B hT hNC hBT hB3 h2B hBC hgen (h1 T B hNC hBT hgen) hG A hA h12 hAL
  · refine ⟨0, ?_⟩
    intro T B _hT hNC hBT hB3 h2B hBC hgen _hG _A _hA _h12 _hAL
    exfalso
    have hC1 : C = 1 := by omega
    subst hC1
    have hinc := h1 T B hNC hBT hgen
    have hsd : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
    obtain ⟨k, hk⟩ : ∃ k, B.card = k + 1 := ⟨B.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel] at hinc
    rw [hk] at hsd hBC h2B hB3
    nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
