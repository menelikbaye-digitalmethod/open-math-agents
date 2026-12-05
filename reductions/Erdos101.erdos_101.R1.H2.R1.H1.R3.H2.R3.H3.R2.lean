import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H2 : Prop :=
  ∀ S : Finset ℝ², (linesWithPointsFor 4 (S : Set ℝ²)).Finite

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℝ²,
    ε * (n : ℝ) ^ 2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
    (linesWithPointsFor 4 (S : Set ℝ²)).Nonempty ∧ 4 ≤ S.card

def H4 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → 4 ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  (linesWithPointsFor 4 (S : Set ℝ²)).Finite →
  (linesWithPointsFor 4 (S : Set ℝ²)).Nonempty →
  (∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ε * (n : ℝ) ^ 2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
    {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4 d ε hε
  obtain ⟨N, hN⟩ := h4 d ε hε
  refine ⟨max N 1, fun n hn S hSn h5 _ F hFi hF4 hFd hFS _ hcard => ?_⟩
  obtain ⟨hne, hS4⟩ := h3 ε hε n (le_trans (le_max_right N 1) hn) S hcard
  exact hN n (le_trans (le_max_left N 1) hn) S hSn hS4 h5 (h2 S) hne (h1 S h5) F hFi hF4 hFd hFS hcard

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2
