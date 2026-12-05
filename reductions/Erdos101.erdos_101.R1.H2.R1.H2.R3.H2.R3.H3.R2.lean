import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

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
  ∀ z₀ ∈ W,
  (((U ×ˢ V).filter (fun xy => z₀ ≠ xy.1 ∧ z₀ ≠ xy.2 ∧ z₀ ∈ line[ℝ, xy.1, xy.2])).card : ℝ) ^ 2 ≤
  η * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H3_R2
