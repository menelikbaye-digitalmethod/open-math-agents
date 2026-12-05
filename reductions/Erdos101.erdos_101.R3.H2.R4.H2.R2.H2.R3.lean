import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3

open EuclideanGeometry
open scoped Classical

-- Lines lost by excluding shared black witnesses have vanishing density.
def H1 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ W B : Finset ℝ²,
    N ≤ W.card → Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * W.card →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      (∀ p ∈ W, ∀ M ∈ ({f p, g p} : Finset (AffineSubspace ℝ ℝ²)),
        p ∈ M ∧ (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
        (W.filter (fun q => q ∈ M)).card ≤ 2) →
      ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) ≤
        ({L ∈ linesWithPointsFor 4 (W : Set ℝ²) |
        ∀ p ∈ W, p ∈ L → ∀ q ∈ W, q ∈ L → p ≠ q → ∀ b ∈ B,
          (b ∈ f p ∨ b ∈ g p) → b ∉ f q ∧ b ∉ g q}.ncard : ℝ) + ε * (W.card : ℝ) ^ 2

-- On every surviving line the four points use disjoint black witnesses.
def H2 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ W B : Finset ℝ²,
    N ≤ W.card → Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * W.card →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      (∀ p ∈ W, f p ≠ g p) →
      (∀ p ∈ W, ∀ M ∈ ({f p, g p} : Finset (AffineSubspace ℝ ℝ²)),
        p ∈ M ∧ (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
        (W.filter (fun q => q ∈ M)).card ≤ 2) →
      ({L ∈ linesWithPointsFor 4 (W : Set ℝ²) |
        ∀ p ∈ W, p ∈ L → ∀ q ∈ W, q ∈ L → p ≠ q → ∀ b ∈ B,
          (b ∈ f p ∨ b ∈ g p) → b ∉ f q ∧ b ∉ g q}.ncard : ℝ) < ε * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2.H2 := by
  classical
  intro h1 h2 K δ hδ _
  obtain ⟨N₁, h₁⟩ := h1 K (δ / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := h2 K (δ / 2) (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro W B hN hd hn hB M0 M1 hdis _ hM hcover
  have select (M : Finset (AffineSubspace ℝ ℝ²))
      (h : ∀ p ∈ W, ∃ L ∈ M, p ∈ L) :
      ∃ f : ℝ² → AffineSubspace ℝ ℝ², ∀ p ∈ W, f p ∈ M ∧ p ∈ f p := by
    let f (p : ℝ²) := if hp : p ∈ W then (h p hp).choose else ⊥
    exact ⟨f, fun p hp => by simpa [f, hp] using (h p hp).choose_spec⟩
  obtain ⟨f, hf⟩ := select M0 (fun p hp => (hcover p hp).1)
  obtain ⟨g, hg⟩ := select M1 (fun p hp => (hcover p hp).2)
  have hne : ∀ p ∈ W, f p ≠ g p := by
    intro p hp he
    exact Finset.disjoint_left.mp hdis (hf p hp).1 (he ▸ (hg p hp).1)
  have cert : ∀ p ∈ W, ∀ M ∈ ({f p, g p} : Finset (AffineSubspace ℝ ℝ²)),
      p ∈ M ∧ (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
      (W.filter (fun q => q ∈ M)).card ≤ 2 := by
    intro p hp M hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨(hf p hp).2, hM _ (Finset.mem_union_left _ (hf p hp).1)⟩
    · exact ⟨(hg p hp).2, hM _ (Finset.mem_union_right _ (hg p hp).1)⟩
  have hA := h₁ W B (le_trans (le_max_left _ _) hN) hd hn hB f g cert
  have hC := h₂ W B (le_trans (le_max_right _ _) hN) hd hn hB f g hne cert
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3
