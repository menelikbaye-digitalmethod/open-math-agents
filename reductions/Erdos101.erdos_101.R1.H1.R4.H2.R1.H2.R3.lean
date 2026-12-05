import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

-- Find a large subset on which no small sample determines all degree-d coefficients.
def H1 : Prop :=
  ∀ η' : ℝ, 0 < η' → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ Tstar U : Finset ℝ², N ≤ Tstar.card → U ⊆ Tstar →
      η' * (Tstar.card : ℝ) ≤ (U.card : ℝ) →
      (∀ q ∈ Tstar, q 0 ≠ 0 ∧ q 1 ≠ 0) →
      (∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        (Tstar.filter (fun q => q 0 * q 1 = a * q 1 + b * q 0)).card ≤ 4) →
      (∀ q ∈ U, ∃ H : Finset (ℝ × ℝ), η' * (Tstar.card : ℝ) ≤ (H.card : ℝ) ∧
        ∀ ab ∈ H, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧
          q 0 * q 1 = ab.1 * q 1 + ab.2 * q 0 ∧
          4 ≤ (Tstar.filter (fun r => r 0 * r 1 = ab.1 * r 1 + ab.2 * r 0)).card) →
      ∃ V ⊆ U, c * (Tstar.card : ℝ) ≤ V.card ∧
        ∀ W ⊆ V, W.card ≤ (d + 1) ^ 2 →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
            ∀ q ∈ W, eval (fun i => q i) P = 0

-- A basis selected from the point evaluations has at most (d + 1)^2 members.
def H2 : Prop :=
  ∀ (d : ℕ) (V : Finset ℝ²),
    (∀ W ⊆ V, W.card ≤ (d + 1) ^ 2 →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        ∀ q ∈ W, eval (fun i => q i) P = 0) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
      ∀ q ∈ V, eval (fun i => q i) G = 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1.H2 := by
  intro extract interpolate η hη
  obtain ⟨d, c, hc, N, h⟩ := extract η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro T U hN hU hsize hcoords hcap hrich
  obtain ⟨V, hVU, hV, hsamples⟩ := h T U hN hU hsize hcoords hcap hrich
  obtain ⟨G, hG, hd, hzero⟩ := interpolate d V hsamples
  refine ⟨G, hG, hd, hV.trans ?_⟩
  exact_mod_cast Finset.card_le_card (show V ⊆ U.filter (fun q => eval (fun i => q i) G = 0)
    from fun q hq => Finset.mem_filter.mpr ⟨hVU hq, hzero q hq⟩)

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R3
