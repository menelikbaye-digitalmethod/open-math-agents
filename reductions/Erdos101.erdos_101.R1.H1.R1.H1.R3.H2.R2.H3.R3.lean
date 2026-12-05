import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R3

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
  ∀ W B U1 U2 U3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ∀ A2 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
  (U2.filter (fun p => p ∈ L)).Nonempty ∧
  (U3.filter (fun p => p ∈ L)).Nonempty) →
  (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧
  ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
  p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
  ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
  ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
  ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
  line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
  line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
  line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R3
