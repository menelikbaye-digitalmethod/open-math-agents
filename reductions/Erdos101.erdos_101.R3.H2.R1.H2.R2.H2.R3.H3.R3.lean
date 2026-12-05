import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R3

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R1 hiding H1 H2 main
open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  (∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 1 F).totalDegree ≤ F.totalDegree) →
  (∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree) →
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
  Irreducible G0 → Irreducible G1 → Irreducible G2 →
  2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
  2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
  2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
  ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
  ∀ S0 S1 S2 : Finset ℝ²,
  S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
  Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S1 S2 →
  (∀ p ∈ S0, MvPolynomial.eval (fun i => p i) G0 = 0) →
  (∀ p ∈ S1, MvPolynomial.eval (fun i => p i) G1 = 0) →
  (∀ p ∈ S2, MvPolynomial.eval (fun i => p i) G2 = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, ∃ p ∈ S0, ∃ q ∈ S1, ∃ r ∈ S2, L = line[ℝ, p, q] ∧ r ∈ L) →
  (A.card : ℝ) < c * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R3
