import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2

open scoped Classical

def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ X XT : Finset ℝ, ∀ f : ℝ → ℝ, XT ⊆ X →
      τ * (X.card : ℝ) ≤ (XT.card : ℝ) →
      (∀ x ∈ XT, ∃ M : Finset (ℝ × ℝ), τ * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          4 ≤ (X.filter (fun u => f u = mb.1 * u + mb.2)).card) →
      ∃ color : ℝ → Fin 3, ∃ T ⊆ XT, (τ / 9) * (X.card : ℝ) ≤ (T.card : ℝ) ∧
      (∀ x ∈ T, ∃ M : Finset (ℝ × ℝ), (τ / 9) * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          ∀ i : Fin 3, ∃ u ∈ X, u ≠ x ∧ color u = i ∧ f u = mb.1 * u + mb.2)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 2 ≤ d ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ X T : Finset ℝ, ∀ f : ℝ → ℝ, ∀ color : ℝ → Fin 3, N ≤ X.card → T ⊆ X →
      δ * (X.card : ℝ) ≤ (T.card : ℝ) →
      (∀ m b : ℝ, (X.filter (fun x => f x = m * x + b)).card ≤ 4) →
      (∀ x ∈ T, ∃ M : Finset (ℝ × ℝ), δ * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          ∀ i : Fin 3, ∃ u ∈ X, u ≠ x ∧ color u = i ∧ f u = mb.1 * u + mb.2) →
      ∃ Q R P : Polynomial ℝ, (Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0) ∧
        Q.natDegree + 2 ≤ d ∧ R.natDegree + 1 ≤ d ∧ P.natDegree ≤ d ∧
        c * (X.card : ℝ) ≤
          (T.filter (fun x => Q.eval x * (f x) ^ 2 + R.eval x * f x + P.eval x = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1.H2 := by
  intro extract capture τ hτ
  obtain ⟨d, hd, c, hc, N, h⟩ := capture (τ / 9) (by positivity)
  refine ⟨d, hd, c, hc, N, ?_⟩
  intro X XT f hN hsub hsize hlines hstars
  obtain ⟨color, T, hT, hmany, hcross⟩ := extract τ hτ X XT f hsub hsize hstars
  obtain ⟨Q, R, P, hn, hQ, hR, hP, hcount⟩ :=
    h X T f color hN (hT.trans hsub) hmany hlines hcross
  refine ⟨Q, R, P, hn, hQ, hR, hP, hcount.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hT)

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2
