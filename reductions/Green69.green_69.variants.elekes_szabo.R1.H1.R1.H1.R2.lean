import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1

/-! Separate irreducible quartics from higher degrees. The cubic and lower cases follow by taking a ten-point subset. -/
namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2
open Green69 MvPolynomial
open scoped Finset

theorem ten_on_cubic_of_irreducible_low_degree
    (d : ℕ) (hd : d ≤ 3) (B : Finset (ℝ × ℝ)) (hB : 10 ≤ B.card)
    (contained : ∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ G.totalDegree ≤ d ∧
      ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) :
    ∃ S ⊆ B, S.card = 10 ∧ OnCubic S := by
  obtain ⟨G, hG, degree, zeros⟩ := contained
  obtain ⟨S, sub, size⟩ := Finset.exists_subset_card_eq hB
  exact ⟨S, sub, size, G, hG.ne_zero, degree.trans hd, fun a ha => zeros a (sub ha)⟩


def H1 : Prop := ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ G.totalDegree = 4 ∧
      ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →
    c * (#B : ℝ) ^ 2 ≤ (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S

def H2 : Prop := ∀ d : ℕ, 5 ≤ d → ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ 5 ≤ G.totalDegree ∧ G.totalDegree ≤ d ∧
      ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →
    c * (#B : ℝ) ^ 2 ≤ (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S

theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1.H1 := by
  intro quartic high d c hc
  obtain ⟨N₄, quarticCase⟩ := quartic c hc
  have hd : 5 ≤ max 5 d := le_max_left _ _
  obtain ⟨N₅, highCase⟩ := high (max 5 d) hd c hc
  refine ⟨max 9 (max N₄ N₅), ?_⟩
  intro B hB lineBound contained density
  obtain ⟨G, irred, degree, zeros⟩ := contained
  by_cases small : G.totalDegree ≤ 3
  · exact ten_on_cubic_of_irreducible_low_degree _ small B
      (by omega) ⟨G, irred, le_rfl, zeros⟩
  by_cases four : G.totalDegree = 4
  · exact quarticCase B (by omega) lineBound ⟨G, irred, four, zeros⟩ density
  · exact highCase B (by omega) lineBound
      ⟨G, irred, by omega, degree.trans (le_max_right _ _), zeros⟩ density

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2
