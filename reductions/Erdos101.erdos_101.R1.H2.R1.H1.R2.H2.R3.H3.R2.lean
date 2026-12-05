import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

def H2 : Prop :=
  ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card

def H3 : Prop :=
  ∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1

def H4 : Prop :=
  (∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card) →
  (∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card) →
  (∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1) →
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
  ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
  line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
  z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d M : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S A B C D Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S → Z ⊆ S →
  Pairwise (Function.onFun Disjoint ![A, B, C, D, Z]) →
  (c / 16) * (n : ℝ) ≤ (A.card : ℝ) → (c / 16) * (n : ℝ) ≤ (B.card : ℝ) →
  (c / 16) * (n : ℝ) ≤ (C.card : ℝ) → (c / 16) * (n : ℝ) ≤ (D.card : ℝ) →
  (c / 16) * (n : ℝ) ≤ (Z.card : ℝ) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ B ×ˢ D →
  (∀ v ∈ Good,
  (Good.filter (fun v' =>
  M < ((A ×ˢ C).filter (fun u => Q Z u v ∧ Q Z u v')).card)).card ≤ M) →
  ((∑ v ∈ Good, ((A ×ˢ C).filter (fun u => Q Z u v)).card : ℕ) : ℝ) ≤ c * (n : ℝ) ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R2
