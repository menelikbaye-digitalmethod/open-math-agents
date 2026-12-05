import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
    F ≠ 0 ∧ 1 ≤ F.totalDegree ∧ 4 ≤ d

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 0 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  F ≠ 0 → 4 ≤ d → (pderiv 0 F).totalDegree ≤ F.totalDegree → (pderiv 1 F).totalDegree ≤ F.totalDegree →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ε * (n : ℝ) ^ 2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
    {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4 d ε hε
  obtain ⟨N, hN⟩ := h4 d ε hε
  refine ⟨N, fun n hn S hSn h5 _ F hFi hF4 hFd hFS _ hcard => ?_⟩
  obtain ⟨hF0, _, hd4⟩ := h1 d F hFi hF4 hFd
  exact hN n hn S hSn h5 F hFi hF4 hFd hF0 hd4 (h3 F) (h2 F) hFS hcard

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R3
