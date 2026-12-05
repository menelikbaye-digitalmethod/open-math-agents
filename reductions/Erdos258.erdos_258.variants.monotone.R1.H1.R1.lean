import OMAReductions.R_Erdos258_erdos_258_variants_monotone_R1
import Mathlib

-- Reduction of Erdos258.erdos_258.variants.monotone.R1.H1
-- Credit: @vantawhiteout
-- Splits the choice of L: L = 2 or L >= 3.

namespace OMA.R_Erdos258_erdos_258_variants_monotone_R1_H1_R1

def H1 : Prop :=
  ∃ᶠ N : ℕ in Filter.atTop, ∀ j : ℕ, 2 ^ j ≤ N →
    (N + j + 1).divisors.card ≤ 2 ^ (j + 1)

def H2 : Prop :=
  ∃ L : ℕ, 3 ≤ L ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ j : ℕ, 2 ^ j ≤ N →
    (N + j + 1).divisors.card ≤ L ^ (j + 1)

theorem main : H1 → H2 → OMA.R_Erdos258_erdos_258_variants_monotone_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨L, hL, h2L⟩
  by_cases h : L = 2
  · subst L
    exact ⟨2, le_rfl, h1⟩
  · exact ⟨L, by omega, h2L⟩

end OMA.R_Erdos258_erdos_258_variants_monotone_R1_H1_R1
