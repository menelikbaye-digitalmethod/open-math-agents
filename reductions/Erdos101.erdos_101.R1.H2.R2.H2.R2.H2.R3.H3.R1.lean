import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

def H2 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S

def H3 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S

def H4 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S) →
  ((∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
 (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
 (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
 (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
 ∀ (p₀ v : ℝ²) (t₀ : ℝ),
 MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
 ∀ R : Finset ℝ,
 (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
 ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
 ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
 ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
 (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
 (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
 ∀ A : Finset (AffineSubspace ℝ ℝ²),
 (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
 ∀ G ∈ C, ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) →
 (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1
