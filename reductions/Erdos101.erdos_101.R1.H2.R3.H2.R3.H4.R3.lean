import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H4 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
    ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ q : ℝ², q ∈ L ∧ eval (fun i => q i) F ≠ 0) →
  (∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4) →
  (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1) →
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card) →
  (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3.H4 := by
  intro h1 h2 h3 h4 _ d ε hε
  obtain ⟨N, hN⟩ := h4 d ε hε
  refine ⟨N, fun n hn S hSn h5 F hF0 hF4 hFd hFS hFnol A hA _ _ _ => ?_⟩
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hA L hL).1
  exact hN n hn S hSn h5 F hF0 hF4 hFd hFS hFnol A hA (h1 S h5 A hA4) (h2 S A hA4) (h3 S h5 A hA4)

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3
