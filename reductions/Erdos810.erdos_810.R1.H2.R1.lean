import OMAReductions.R_Erdos810_erdos_810_R1

-- Reduction Erdos810.erdos_810.R1.H2.R1 of step Erdos810.erdos_810.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of Erdős Problem 810 (`R1.H2.R1`)

Reduces `OMA.R_Erdos810_erdos_810_R1.H2` (power-of-two dense `C_4`-rainbow graphs) completely out
of `∃ ε > 0`, `ℝ`, and `Filter.atTop` into the pure-`ℕ` multiplicative bound
`2 ^ (2 * k) ≤ C * G.edgeSet.ncard` for all sufficiently large `k`.
-/

namespace OMA.R_Erdos810_erdos_810_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k →
    ∃ (G : SimpleGraph (Fin (2 ^ k))) (color : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k)),
      2 ^ (2 * k) ≤ C * G.edgeSet.ncard ∧ Erdos810.C4RainbowColoring G color) →
  (
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
      ∃ (G : SimpleGraph (Fin (2 ^ k))) (color : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k)),
        ε * ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧ Erdos810.C4RainbowColoring G color
  )

def H2 : Prop :=
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k →
    ∃ (G : SimpleGraph (Fin (2 ^ k))) (color : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k)),
      2 ^ (2 * k) ≤ C * G.edgeSet.ncard ∧ Erdos810.C4RainbowColoring G color

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos810_erdos_810_R1_H2_R1
