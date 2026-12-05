import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2

/-!
# General-position shearing and rich V-pair incidence lower bound for regularized rainbow cores

We reduce `Erdos101.erdos_101.R1.H1.R2.H2` by isolating a finite general-position and
bipartite incidence counting step (`H1`): any sufficiently large regularized four-partite
rainbow configuration `(S, W0, W1, W2, W3, B)` admits a horizontal shear parameter `t : ℝ`
making the sheared first coordinate `p ↦ p 0 + t * p 1` strictly injective on `S` (so every
line in `B` is non-vertical in the sheared coordinates), together with at least
`(η ^ 3 / 2) * |S|^3` ordered pairs of distinct lines `(L1, L2) ∈ B × B` intersecting at
a point of `W0`. The remaining step (`H2`) performs bounded-degree curve capture given the
non-vertical shear parameter and cubic V-pair incidence count.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- General-position shear and cubic V-pair incidence count: any sufficiently large
regularized four-partite rainbow configuration admits a shear `p ↦ p 0 + t * p 1`
injective on `S` and at least `(η ^ 3 / 2) * |S|^3` ordered pairs of distinct lines in `B`
sharing a point of `W0`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) ∧
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ)

/-- Bounded-degree curve capture on a regularized four-partite rainbow configuration
equipped with a strictly non-vertical shear parameter `t` and cubic `W0`-V-pair count. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro hprep hcap η hη
  obtain ⟨N1, hN1⟩ := hprep η hη
  obtain ⟨d, c, hc, N2, hN2⟩ := hcap η hη
  refine ⟨d, c, hc, max N1 N2, ?_⟩
  intro S W0 W1 W2 W3 hS hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg
  obtain ⟨⟨t, ht⟩, hV⟩ := hN1 S W0 W1 W2 W3 ((le_max_left ..).trans hS)
    hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg
  exact hN2 S W0 W1 W2 W3 ((le_max_right ..).trans hS)
    hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2
