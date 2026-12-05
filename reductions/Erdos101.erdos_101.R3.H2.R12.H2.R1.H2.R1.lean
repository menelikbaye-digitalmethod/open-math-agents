import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/- Partition the ordered first coordinates into strips of roughly equal population.
A vertical fiber has at most four points. Charge each secant with two colors in
one strip to their pair, then pigeonhole the surviving secants by strip tuple. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ,
    ∀ (T : Finset ℝ²) (U : Fin 4 → Finset ℝ²),
      N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      (∀ i, U i ⊆ T) → Pairwise (fun i j => Disjoint (U i) (U j)) →
      T.card ^ 2 ≤ k * ((Finset.image₂ (fun p q => line[ℝ, p, q]) (U 0) (U 1)) ∩
        (Finset.image₂ (fun p q => line[ℝ, p, q]) (U 2) (U 3))).card →
      ∃ V : Fin 4 → Finset ℝ², (∀ i, V i ⊆ U i) ∧
        (∀ i j, i ≠ j →
          (∀ p ∈ V i, ∀ q ∈ V j, p 0 < q 0) ∨
          (∀ p ∈ V i, ∀ q ∈ V j, q 0 < p 0)) ∧
        T.card ^ 2 ≤ d * ((Finset.image₂ (fun p q => line[ℝ, p, q]) (V 0) (V 1)) ∩
        (Finset.image₂ (fun p q => line[ℝ, p, q]) (V 2) (V 3))).card

/- The geometric estimate for four colors separated in the first coordinate. -/
def H2 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ (u : (Fin 4 × Bool) ↪ ℝ²) (U : Fin 4 → Finset ℝ²),
      (∀ t, u t ∈ T \ B) → (∀ i, U i ⊆ T \ B) →
      Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ i, ∀ p ∈ U i,
        line[ℝ, u (i, false), p] ≠ line[ℝ, u (i, true), p] ∧
        ∀ j, line[ℝ, u (i, j), p] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          ∀ b ∈ B, b ∉ line[ℝ, u (i, j), p]) →
      (∀ i j, i ≠ j →
        (∀ p ∈ U i, ∀ q ∈ U j, p 0 < q 0) ∨
        (∀ p ∈ U i, ∀ q ∈ U j, q 0 < p 0)) →
      k * ((Finset.image₂ (fun p q => line[ℝ, p, q]) (U 0) (U 1)) ∩
        (Finset.image₂ (fun p q => line[ℝ, p, q]) (U 2) (U 3))).card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1.H2 := by
  intro extract separated k C hk
  obtain ⟨d, hd, N₁, splitStrips⟩ := extract k hk
  obtain ⟨N₂, bound⟩ := separated d C hd
  refine ⟨max N₁ N₂, ?_⟩
  intro T B hN h5 hB hsize hgen u U hu hU hdisj hrays
  by_contra! hdense
  obtain ⟨V, hVU, hsep, hmany⟩ := splitStrips T U ((le_max_left _ _).trans hN)
    h5 (fun i p hp => (Finset.mem_sdiff.mp (hU i hp)).1) hdisj hdense
  exact (bound T B ((le_max_right _ _).trans hN) h5 hB hsize hgen u V hu
    (fun i => (hVU i).trans (hU i))
    (fun i j hij => (hdisj hij).mono (hVU i) (hVU j))
    (fun i p hp => hrays i p (hVU i hp)) hsep).not_ge hmany

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H2_R1
