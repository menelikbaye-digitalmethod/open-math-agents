import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R4.H2.R1.H2.R3 of step Erdos101.erdos_101.R3.H2.R4.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

/-- Dense graphs of anchor pairs contain a complete bipartite graph of any fixed size.
Each distinct line can be represented by one edge on its two chosen anchors. -/
def H1 : Prop :=
  ∀ K t : ℕ, ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card →
    B.card ^ 2 ≤ K * V.card →
    ∀ f : ℝ² → AffineSubspace ℝ ℝ², Set.InjOn f V →
      (∀ M ∈ V.image f, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      ∃ A ⊆ B, ∃ C ⊆ B, Disjoint A C ∧ t ≤ A.card ∧ t ≤ C.card ∧
        ∀ a ∈ A, ∀ b ∈ C, line[ℝ, a, b] ∈ V.image f

/-- Uniformly rich four-line pencils bound the size of a complete bipartite
family of first witness lines between two disjoint sets of anchors. -/
def H2 : Prop :=
  ∀ K d : ℕ, ∃ t : ℕ, ∀ V B : Finset ℝ²,
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      (∀ p ∈ V, V.card ≤ d * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
      ¬ (∃ A ⊆ B, ∃ C ⊆ B, Disjoint A C ∧ t ≤ A.card ∧ t ≤ C.card ∧
        ∀ a ∈ A, ∀ b ∈ C, line[ℝ, a, b] ∈ V.image f)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1.H2 := by
  classical
  intro dense bound K d
  obtain ⟨t, ht⟩ := bound K d
  obtain ⟨N, hN⟩ := dense K t
  refine ⟨N, ?_⟩
  intro V B hsize hdis hnc hB f g hf hg hsep hmem hlines
  by_contra! hrich
  exact ht V B hdis hnc hB f g hf hg hsep hmem hlines hrich
    (hN V B hsize hB f hf (fun M hM => hlines M (Finset.mem_union_left _ hM)))

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3
