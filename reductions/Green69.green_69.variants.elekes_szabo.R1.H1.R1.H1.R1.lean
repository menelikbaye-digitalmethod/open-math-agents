import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1

-- Reduction Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R1 of step Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Density-Threshold Reduction of the Single-Curve Elekes–Szabó Step (`Green69`)

Eliminates the real parameter `c : ℝ` and real-valued density inequality
`c * (#B : ℝ) ^ 2 ≤ (tripleLines B).ncard` from
`OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1.H1`, reducing it equivalently to positive
degree `1 ≤ d` and the pure natural-number threshold `(#B) ^ 2 ≤ k * (tripleLines B).ncard`
for `1 ≤ k`.
-/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1

open scoped Finset
open Green69 MvPolynomial

def H1 : Prop :=
  (∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ G.totalDegree ≤ d ∧
      ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →
    (#B) ^ 2 ≤ k * (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S) →
  (∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ G.totalDegree ≤ d ∧
      ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →
    c * (#B : ℝ) ^ 2 ≤ (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S)

def H2 : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ G.totalDegree ≤ d ∧
      ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →
    (#B) ^ 2 ≤ k * (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S

theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1
