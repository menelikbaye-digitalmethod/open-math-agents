import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

-- The graph joining neighbors with a common direction at an anchor has
-- maximum degree twelve. A maximal independent set covers it by closed
-- neighborhoods of size at most thirteen.
def H1 : Prop :=
  ∀ S B W : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    B ⊆ S → B.card = 6 → W ⊆ S → Disjoint B W →
    ∃ U ⊆ W, W.card ≤ 13 * U.card ∧
      ∀ a ∈ B, Set.InjOn (fun w : ℝ² => line[ℝ, a, w]) (U : Set ℝ²)

def H2 : Prop :=
  ∀ τ δ : ℝ, 0 < τ → 0 < δ → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * (S.card : ℝ) ≤ (T.card : ℝ) →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ B W : Finset ℝ², B ⊆ T → B.card = 6 → W ⊆ S → Disjoint B W →
        NonCollinearFor 4 (B : Set ℝ²) →
        (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
          (∀ a ∈ B, eval (fun i => a i) F = 0) → F = 0) →
        δ * (S.card : ℝ) ≤ (W.card : ℝ) →
        (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ a ∈ B, Set.InjOn (fun w : ℝ² => line[ℝ, a, w]) (W : Set ℝ²)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
          c * (S.card : ℝ) ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1.H2 := by
  intro thin capture τ δ hτ hδ
  obtain ⟨e, c, hc, N, h⟩ := capture τ (δ / 13) hτ (by positivity)
  refine ⟨e, c, hc, N, ?_⟩
  intro S T hN hTS hS hT stars B W hBT hB hWS hd hnc hconic hW lines
  obtain ⟨U, hUW, hsize, hinj⟩ := thin S B W hS (hBT.trans hTS) hB hWS hd
  apply h S T hN hTS hS hT stars B U hBT hB (hUW.trans hWS) (hd.mono_right hUW) hnc hconic
  · have hreal : (W.card : ℝ) ≤ 13 * (U.card : ℝ) := by exact_mod_cast hsize
    linarith
  · exact fun a ha w hw => lines a ha w (hUW hw)
  · exact hinj

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3
