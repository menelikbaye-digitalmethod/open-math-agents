import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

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
  ∀ C : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B Uhi : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card → Uhi ⊆ W \ B →
  ∀ χ : ℝ² → Fin 12,
  ∀ A Ahi : Finset (AffineSubspace ℝ ℝ²), Ahi ⊆ A →
  ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
  (2 * ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi.card : ℝ) →
  (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
  ∑ p ∈ W \ B, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
  (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ Ahi, ∃ p ∈ Uhi, p ∈ L) →
  (∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
  ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
  p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
  ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
  line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
  line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
  line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R3
