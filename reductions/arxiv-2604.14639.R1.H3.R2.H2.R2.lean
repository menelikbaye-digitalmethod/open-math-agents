import OMAReductions.R_arxiv_2604_14639_R1_H3_R2
import Mathlib

/-! Split the strict window maximum into the rows m = 2, 3, 4 and all later rows.
The small-row branch retains every positive integral exponent and weight. -/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → m ≤ 4 →
  ∃ r : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
    r ≤ (a * m + a + 2) / (2 * a + 1) + 1 ∧
    ∀ s : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ s + 1 →
      s ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
      s ≠ r → x m l a s < x m l a r

def H2 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 5 ≤ m →
  ∃ r : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
    r ≤ (a * m + a + 2) / (2 * a + 1) + 1 ∧
    ∀ s : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ s + 1 →
      s ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
      s ≠ r → x m l a s < x m l a r

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2.H2 := by
  intro h1 h2 l a m hl ha hm
  by_cases h : m ≤ 4
  · exact h1 l a m hl ha hm h
  · exact h2 l a m hl ha (by omega)

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2
