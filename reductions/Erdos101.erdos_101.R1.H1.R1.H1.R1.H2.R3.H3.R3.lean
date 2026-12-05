import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ W1 W2 W3 : Finset ℝ², 1 ≤ (W1 ∪ W2 ∪ W3).card →
    ∀ T : Finset (ℝ² × ℝ² × ℝ²), η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T.card →
      (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3) →
      1 ≤ W1.card ∧ 1 ≤ W2.card ∧ 1 ≤ W3.card

def H2 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ²,
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ∀ T : Finset (ℝ² × ℝ² × ℝ²),
      (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
      (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
      ∀ q ∈ W2, (T.filter (fun e => e.2.1 = q)).card ≤ W1.card ∧
        (T.filter (fun e => e.2.1 = q)).card ≤ W3.card

def H3 : Prop :=
  ∀ T : Finset (ℝ² × ℝ² × ℝ²),
    (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
    (T.image (fun e => line[ℝ, e.1, e.2.1])).card = T.card

def H4 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  N ≤ (W1 ∪ W2 ∪ W3).card →
  NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
  ∀ T : Finset (ℝ² × ℝ² × ℝ²),
  η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T.card →
  (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
  (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
  1 ≤ W1.card ∧ 1 ≤ W2.card ∧ 1 ≤ W3.card →
  (∀ q ∈ W2, (T.filter (fun e => e.2.1 = q)).card ≤ W1.card ∧
    (T.filter (fun e => e.2.1 = q)).card ≤ W3.card) →
  (T.image (fun e => line[ℝ, e.1, e.2.1])).card = T.card →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
  ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4 _ _ η hη
  obtain ⟨d, c, hc, N, hN⟩ := h4 η hη
  refine ⟨d, c, hc, max N 1, fun W1 W2 W3 d12 d13 d23 hcard h5 T hTcard hT hinj => ?_⟩
  exact hN W1 W2 W3 d12 d13 d23 (le_trans (le_max_left N 1) hcard) h5 T hTcard hT hinj
    (h1 η hη W1 W2 W3 (le_trans (le_max_right N 1) hcard) T hTcard (fun e he => ⟨(hT e he).1, (hT e he).2.1, (hT e he).2.2.1⟩))
    (h2 W1 W2 W3 d12 d13 d23 T hT hinj)
    (h3 T hinj)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3
