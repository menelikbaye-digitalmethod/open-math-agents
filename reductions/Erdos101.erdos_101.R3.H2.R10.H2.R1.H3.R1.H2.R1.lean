import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Peeling low-degree vertices leaves a nonempty family when the deletion budget
is strictly smaller than the number of rows. -/
def H1 : Prop :=
  ∀ {P E : Type} [DecidableEq P] [DecidableEq E]
    (V : Finset P) (F : Finset E) (inc : P → E → Prop) [DecidableRel inc]
    (d : ℕ), V.card * d < F.card →
    ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ V, (∃ L ∈ G, inc p L) →
      d < (G.filter (inc p)).card

/-- Every nonempty transversal family has an incident point of low degree. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ,
    ∀ T B V : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → V ⊆ T \ B → 2 * (T \ B).card ≤ B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
      ∀ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
        (∀ p ∈ V, (W p).card = 2 ∧ ∀ K ∈ W p, p ∈ K ∧
          ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K = line[ℝ, a, b]) →
        (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) →
        ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (V.filter (fun p => p ∈ L)).card = 4) →
          ∀ color : ℝ² → Fin 4,
          (∀ L ∈ F, ∀ i : Fin 4,
            (V.filter (fun p => p ∈ L ∧ color p = i)).card = 1) →
          F.Nonempty → ∃ p ∈ V, (∃ L ∈ F, p ∈ L) ∧
            (F.filter (fun L => p ∈ L)).card ≤ T.card / (8 * s)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1.H2 := by
  classical
  intro peel low s C hs
  obtain ⟨N, hN⟩ := low s C hs
  refine ⟨max N 1, ?_⟩
  intro T B V hn hnc hb hv hlo hhi W hw hd F hf color hc
  by_contra! h
  have hnpos : 0 < T.card := le_trans (le_max_right _ _) hn
  have hvsize : V.card ≤ T.card :=
    Finset.card_le_card (fun p hp => (Finset.mem_sdiff.mp (hv hp)).1)
  let d := T.card / (8 * s)
  have hdiv : d * (8 * s) ≤ T.card := Nat.div_mul_le_self _ _
  have hbudget : V.card * d < F.card := by
    by_contra! hsmall
    have h₁ := Nat.mul_le_mul_right (8 * s) hsmall
    have h₂ := Nat.mul_le_mul_right (d * (8 * s)) hvsize
    have h₃ := Nat.mul_le_mul_left T.card hdiv
    have hpos : 0 < T.card ^ 2 := by positivity
    nlinarith only [h, h₁, h₂, h₃, hpos]
  obtain ⟨G, hG, hne, hdeg⟩ := peel V F (fun p L => p ∈ L) d hbudget
  obtain ⟨p, hp, hmem, hlow⟩ := hN T B V (le_trans (le_max_left _ _) hn)
    hnc hb hv hlo hhi W hw hd G (fun L hL => hf L (hG hL)) color
    (fun L hL => hc L (hG hL)) hne
  exact (Nat.not_lt_of_ge hlow) (hdeg p hp hmem)

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1
