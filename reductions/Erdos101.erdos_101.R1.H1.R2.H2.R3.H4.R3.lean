import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4

def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * (S.card - 1)

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H4 : Prop :=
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
    (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
    (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
  (∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3) →
  (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
  12 * B.card ≤ S.card * (S.card - 1) →
  (∀ p ∈ S, 3 * (B.filter (fun L => p ∈ L)).card + 1 ≤ S.card) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H4 := by
  intro h1 h2 h3 h4 η hη
  obtain ⟨d, c, hc, N, hN⟩ := h4 η hη
  refine ⟨d, c, hc, N, fun S W0 W1 W2 W3 hSN s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 h5 w0 w1 w2 w3 B hBcard hB hdeg hcov _ _ _ => ?_⟩
  have hB4 : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hB L hL).1
  exact hN S W0 W1 W2 W3 hSN s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 h5 w0 w1 w2 w3 B hBcard hB hdeg hcov
    (h1 S h5 B hB4) (h2 S h5 B hB4) (h3 S h5 B hB4)

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3
