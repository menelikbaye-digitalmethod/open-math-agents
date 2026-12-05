import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2

/-! Reduction extracting a linear-fraction low-occupancy subset on the second pencil.
H1 proves that whenever a four-point pencil has average W-occupancy at most two, at least
a quarter of W lies on rays with at most two W-points and therefore at least one external
point in S outside W and the pencil center.
H2 isolates the algebraic curve extraction step equipped with this low-occupancy core. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Sharp pencil low-occupancy theorem: average W-occupancy at most two forces a subset W0 of size
at least |W|/4 whose rays through q2 each contain at most two W-points and an external S-point. -/
def H1 : Prop :=
  ∀ (S W : Finset ℝ²) (q2 : ℝ²),
    W ⊆ S → q2 ∈ S →
    (∀ p ∈ W, p ≠ q2 ∧ line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    W.card ≤ 2 * (W.image (fun p => line[ℝ, q2, p])).card →
    ∃ W₀ : Finset ℝ², W₀ ⊆ W ∧ W.card ≤ 4 * W₀.card ∧
      ∀ p ∈ W₀, (W.filter (fun q => q ∈ line[ℝ, q2, p])).card ≤ 2 ∧
        ∃ r ∈ S \ W, r ≠ q2 ∧ r ∈ line[ℝ, q2, p]

/-- Algebraic curve extraction core equipped with the low-occupancy subset W0 on the second pencil. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
    line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  let P1 := W.image (fun p => line[ℝ, q1, p])
  let P2 := W.image (fun p => line[ℝ, q2, p])
  let P3 := W.image (fun p => line[ℝ, q3, p])
  Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
  η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
  3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
  W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
  2 * P1.card < W.card → W.card ≤ 3 * P1.card →
  (∃ L ∈ P1, 3 ≤ (W.filter (fun p => p ∈ L)).card) → W.card ≤ 2 * P2.card →
  ∀ W₀ : Finset ℝ², W₀ ⊆ W → W.card ≤ 4 * W₀.card →
    (∀ p ∈ W₀, (W.filter (fun q => q ∈ line[ℝ, q2, p])).card ≤ 2 ∧
      ∃ r ∈ S \ W, r ≠ q2 ∧ r ∈ line[ℝ, q2, p]) →
  ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2.H1 := by
  intro h1 h2 η hη hηlt
  obtain ⟨d, c, hc, N, hN⟩ := h2 η hη hηlt
  refine ⟨d, c, hc, N, ?_⟩
  intro S W hS hWS hNC hWcard q1 q2 q3 hq1 hq2 hq3 hncol hW hdeg
  dsimp only
  intro hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 h3P1W hsat1 hW2P2
    A0 hA0 hA0card t ht
  have hP2_cond : ∀ p ∈ W, p ≠ q2 ∧ line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    exact ⟨fun h => (hW p hp).1 (h ▸ right_mem_affineSpan_pair ℝ q1 q2), (hW p hp).2.2.2.2.1⟩
  obtain ⟨W₀, hW₀sub, hW₀card, hW₀prop⟩ := h1 S W q2 hWS hq2 hP2_cond hW2P2
  exact hN S W hS hWS hNC hWcard q1 q2 q3 hq1 hq2 hq3 hncol hW hdeg
    hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 h3P1W hsat1 hW2P2
    W₀ hW₀sub hW₀card hW₀prop A0 hA0 hA0card t ht

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2
