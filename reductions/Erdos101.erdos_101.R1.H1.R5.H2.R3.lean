import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Extract a dense bipartite graph of secants with witnesses in two further slabs.
Partitioning the ordered points into equal-size blocks loses few secants:
a line meeting one block twice can be charged to that pair within the block. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
    (∀ p ∈ S, ∀ q ∈ S, p 0 = q 0 → p = q) →
    NonCollinearFor 5 (S : Set ℝ²) → τ * S.card ≤ T.card →
    (∀ p ∈ T, ∃ Ls : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ Ls.card ∧
      ∀ L ∈ Ls, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ A B C D : Finset ℝ², A ⊆ T ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧
      [A, B, C, D].Nodup ∧
      (∀ U ∈ [A, B, C, D], ∀ V ∈ [A, B, C, D], U ≠ V →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0)) ∧
      δ * S.card ^ 2 ≤ ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
        Collinear ℝ ({ab.1, ab.2, u, v} : Set ℝ²))).card

/-- Inverse incidence problem for a dense graph of pairs whose connecting
lines simultaneously meet two other separated point sets. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S A B C D : Finset ℝ², N ≤ S.card → A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ S, ∀ q ∈ S, p 0 = q 0 → p = q) →
    [A, B, C, D].Nodup →
    (∀ U ∈ [A, B, C, D], ∀ V ∈ [A, B, C, D], U ≠ V →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0)) →
    δ * S.card ^ 2 ≤ ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
        Collinear ℝ ({ab.1, ab.2, u, v} : Set ℝ²))).card →
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ d ∧
      c * S.card ≤ (A.filter (fun p => eval (fun i => p i) f = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5.H2 := by
  intro extract capture τ hτ
  obtain ⟨δ, hδ, n, he⟩ := extract τ hτ
  obtain ⟨d, c, hc, m, hi⟩ := capture δ hδ
  refine ⟨max 2 d, 1, le_max_left _ _, le_rfl, c, hc, max n m, ?_⟩
  intro S T hN hTS hx hnc hT hstars
  obtain ⟨A, B, C, D, ha, hb, hC, hd, hdistinct, hsep, hcount⟩ :=
    he S T ((le_max_left _ _).trans hN) hTS hx hnc hT hstars
  obtain ⟨f, hf, hdeg, hmass⟩ := hi S A B C D ((le_max_right _ _).trans hN)
    (ha.trans hTS) hb hC hd hnc hx hdistinct hsep hcount
  right
  right
  refine ⟨{f}, by simp, by simp, ?_, hmass.trans ?_⟩
  · simpa using And.intro hf (hdeg.trans (le_max_right 2 d))
  · exact_mod_cast Finset.card_le_card (by
      intro p hp
      obtain ⟨hpA, hzero⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨ha hpA, f, by simp, hzero⟩)

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3
