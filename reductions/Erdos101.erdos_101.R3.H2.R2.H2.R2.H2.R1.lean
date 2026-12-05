import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1
open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card

def H3 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    let U := T \ B
    T.card ≤ 2 * U.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ A' : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      T.card ^ 2 ≤ 2 * s * A'.card → False

private lemma four_finite (U : Finset ℝ²) : (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  apply (U.finite_toSet.image2 (fun p q => line[ℝ, p, q]) U.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 s C hs
  obtain ⟨N₀, hN₀⟩ := h3 s C hs
  refine ⟨max N₀ (2 * s + 1), ?_⟩
  intro T B hN hcap hBT hB2 hgen hclean _ U hUsize hUdense hcap2 h4dist
  have hfin := four_finite U
  let A := hfin.toFinset
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun L hL => hfin.mem_toFinset.mp hL
  have hAcard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = A.card := Set.ncard_eq_toFinset_card _ hfin
  rw [hAcard] at hUdense
  let Av := A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Ah := A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A' := A.filter (fun L => ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : A ⊆ Av ∪ Ah ∪ A' := by
    intro L hL
    by_cases hv : ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq =>
      ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩, fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩⟩)
  have hcard : A.card ≤ Av.card + Ah.card + A'.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Av Ah) A'.card))
  have hUT : U.card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
  have hv4 : 4 * Av.card ≤ T.card := (h1 U A hA).trans hUT
  have hh4 : 4 * Ah.card ≤ T.card := (h2 U A hA).trans hUT
  have hTge : 2 * s + 1 ≤ T.card := (le_max_right N₀ (2 * s + 1)).trans hN
  have hbad : 4 * s * (Av.card + Ah.card) ≤ 2 * s * T.card := by nlinarith
  have h2sT : 2 * s * T.card < T.card ^ 2 := by nlinarith
  have hA'dense : T.card ^ 2 ≤ 2 * s * A'.card := by
    have h4 : 4 * s * A.card ≤ 4 * s * (Av.card + Ah.card) + 4 * s * A'.card := by nlinarith
    nlinarith
  exact hN₀ T B ((le_max_left N₀ (2 * s + 1)).trans hN) hcap hBT hB2 hgen hclean hUsize hcap2 h4dist A'
    (fun L hL => ⟨hA L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩) hA'dense

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1
