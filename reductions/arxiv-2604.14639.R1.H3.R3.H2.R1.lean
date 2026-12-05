import OMAReductions.R_arxiv_2604_14639_R1_H3_R3

/-!
Split the exact interior-maximum step at m = 4.
H1 covers all positive integral weights and exponents in the proved range.
H2 retains all rows m >= 5.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 4 ≤ m → m ≤ 4 →
  ∃ r : ℕ, 0 < r ∧ r < m ∧
    (∀ s : ℕ, 0 < s → s < m → s ≠ r → x m l a s < x m l a r) ∧
    (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
    r ≤ (a * m + a + 2) / (2 * a + 1) + 1

def H2 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 5 ≤ m →
  ∃ r : ℕ, 0 < r ∧ r < m ∧
    (∀ s : ℕ, 0 < s → s < m → s ≠ r → x m l a s < x m l a r) ∧
    (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
    r ≤ (a * m + a + 2) / (2 * a + 1) + 1

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R3.H2 := by
  intro hsmall hlarge l a m hl ha hm
  by_cases h : m ≤ 4
  · exact hsmall l a m hl ha hm h
  · exact hlarge l a m hl ha (by omega)

end OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1
