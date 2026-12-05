import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R1 of step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3
-- Credit: @itsrainingmani

/-! Extract a minimum-degree core before applying the inverse incidence theorem. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Delete low-degree vertices from a dense finite triple system. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
  ∀ (S : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)), S.Nonempty →
  (∀ e ∈ T, e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S) →
  η * (S.card : ℝ)^2 ≤ T.card →
  ∃ U ⊆ T, U.Nonempty ∧
    ∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
      τ * S.card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card

/-- Inverse incidence theorem on a triple system of positive minimum degree. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  N ≤ (W1 ∪ W2 ∪ W3).card →
  NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
  ∀ U : Finset (ℝ² × ℝ² × ℝ²), U.Nonempty →
  (∀ e ∈ U, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
  (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
  (∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
    τ * (W1 ∪ W2 ∪ W3).card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
  ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3.H3 := by
  intro peel inverse _ _ η hη
  obtain ⟨τ, hτ, core⟩ := peel η hη
  obtain ⟨d, c, hc, N, curve⟩ := inverse τ hτ
  refine ⟨d, c, hc, max 1 N, ?_⟩
  intro A B C hAB hAC hBC hn hcol T hdense hpos hline
  have hS : (A ∪ B ∪ C).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨U, hUT, hU, hdeg⟩ := core (A ∪ B ∪ C) T hS (by
    intro e he
    obtain ⟨ha, hb, hc', _⟩ := hpos e he
    simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl ha), Or.inl (Or.inr hb), Or.inr hc'⟩) hdense
  exact curve A B C hAB hAC hBC (by omega) hcol U hU
    (fun e he => hpos e (hUT he)) (hline.mono hUT) hdeg

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1
