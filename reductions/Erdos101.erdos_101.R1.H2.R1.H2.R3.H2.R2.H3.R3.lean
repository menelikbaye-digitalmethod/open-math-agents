import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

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
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ F G H : MvPolynomial (Fin 2) ℝ,
  Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
  Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
  (∀ x ∈ U, eval (fun i => x i) F = 0) →
  (∀ y ∈ V, eval (fun i => y i) G = 0) →
  (∀ z ∈ W, eval (fun i => z i) H = 0) →
  let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
  q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
  line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
  ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
  z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  Q.card = ∑ z ∈ W, (Q.filter (fun q =>
  z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
  z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card →
  ∀ t : ℝ, (∀ p ∈ U ∪ V ∪ W, ∀ q ∈ U ∪ V ∪ W, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
  (Q.card : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R3
