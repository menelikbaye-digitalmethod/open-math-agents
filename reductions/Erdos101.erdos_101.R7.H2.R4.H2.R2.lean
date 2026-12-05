import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4

-- Reduction Erdos101.erdos_101.R7.H2.R4.H2.R2 of step Erdos101.erdos_101.R7.H2.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2

open EuclideanGeometry
open scoped Classical Finset

-- Triangle removal applied to the three pair projections of rainbow blocks.
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
    ∀ (A B D : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      A.card ≤ n → B.card ≤ n → D.card ≤ n →
      Disjoint A B → Disjoint A D → Disjoint B D →
      (∀ F ∈ Q, (F ∩ A).card = 1 ∧ (F ∩ B).card = 1 ∧ (F ∩ D).card = 1) →
      (∀ F ∈ Q, ∀ G ∈ Q, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x ∈ G → y ∈ G → F = G) →
      ρ * (n : ℝ) ^ 2 ≤ Q.card →
      δ * (n : ℝ) ^ 3 ≤ (((A ×ˢ (B ×ˢ D)).filter (fun t =>
          (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧
          (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
          (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))).card : ℝ)

-- Count all projected triangles, allowing three different supporting lines.
def H2 : Prop :=
  ∀ η ρ δ : ℝ, 0 < η → η ≤ 1 / 3 → 0 < ρ → 0 < δ → ∃ N : ℕ,
    ∀ (U A B D E : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      let W := A ∪ B ∪ D ∪ E
      N ≤ W.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      Disjoint A B → Disjoint A D → Disjoint A E →
      Disjoint B D → Disjoint B E → Disjoint D E →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧
          ∀ c ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card) →
        (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
          (F ∩ A).card = 1 ∧ (F ∩ B).card = 1 ∧ (F ∩ D).card = 1 ∧ (F ∩ E).card = 1 ∧
          ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L)) →
        (∀ p ∈ W, ρ * (U.card : ℝ) ≤ (Q.filter (fun F => p ∈ F)).card) →
        (((A ×ˢ (B ×ˢ D)).filter (fun t =>
          (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧
          (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
          (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))).card : ℝ) < δ * (U.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R4.H2 := by
  intro removal sparse η ρ hη hηmax hρ
  obtain ⟨δ, hδ, count⟩ := removal ρ hρ
  obtain ⟨N, upper⟩ := sparse η ρ δ hη hηmax hρ hδ
  refine ⟨N, ?_⟩
  intro U A B D E Q W hN hWU h5 hAB hAD hAE hBD hBE hDE m C hm hc
    _ _ _ _ _ blocks deg _
  have low := upper U A B D E Q hN hWU h5 hAB hAD hAE hBD hBE hDE m C hm
    (fun k => ⟨(hc k).1, fun c h => ((hc k).2.2 c h).1⟩) blocks deg
  by_contra! dense
  have subA : A ⊆ U := fun x hx => hWU (by simp [W, hx])
  have subB : B ⊆ U := fun x hx => hWU (by simp [W, hx])
  have subD : D ⊆ U := fun x hx => hWU (by simp [W, hx])
  apply (not_le_of_gt low)
  apply count U.card A B D Q (Finset.card_le_card subA) (Finset.card_le_card subB)
    (Finset.card_le_card subD) hAB hAD hBD _ _ dense
  · intro F hF
    obtain ⟨_, _, a, b, d, _⟩ := blocks F hF
    exact ⟨a, b, d⟩
  · intro F hF G hG x hx y hy hxy hxG hyG
    obtain ⟨_, _, _, _, _, _, L, hL, eL⟩ := blocks F hF
    obtain ⟨_, _, _, _, _, _, M, hM, eM⟩ := blocks G hG
    exact OMA.R_Erdos101_erdos_101_R7_H2_R4.four_block_unique_of_two_pts
      hL hM eL eM hxy hx hy hxG hyG

end OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2
