import OMAReductions.R_arxiv_2604_14639_R1

open OMA.S_arxiv_2604_14639

namespace OMA.R_arxiv_2604_14639_R1_H3_R4

/-- The unique maximum and its three-index window for powers at least the cubic cutoff. -/
def H1 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → (m + 1) ^ 3 ≤ l →
  ∃ r ≤ m, (∀ s ≤ m, s ≠ r → x m l a s < x m l a r) ∧
    (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
      r ≤ (a * m + a + 2) / (2 * a + 1) + 1

/-- The same conclusion for the complementary positive powers below the cubic cutoff. -/
def H2 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → l < (m + 1) ^ 3 →
  ∃ r ≤ m, (∀ s ≤ m, s ≠ r → x m l a s < x m l a r) ∧
    (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧
      r ≤ (a * m + a + 2) / (2 * a + 1) + 1

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1.H3 := by
  intro hlarge hsmall l a m hl ha hm
  by_cases hcut : (m + 1) ^ 3 ≤ l
  · exact hlarge l a m hl ha hm hcut
  · exact hsmall l a m hl ha hm (Nat.lt_of_not_ge hcut)

end OMA.R_arxiv_2604_14639_R1_H3_R4
