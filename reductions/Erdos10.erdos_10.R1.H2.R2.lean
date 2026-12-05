import OMAReductions.R_Erdos10_erdos_10_R1
import Mathlib

-- Reduction 2 of Erdos10.erdos_10.R1.H2
-- Credit: @vantawhiteout
-- Splits the odd n into a bounded range and the remaining large range.

namespace OMA.R_Erdos10_erdos_10_R1_H2_R2

def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≤ 1000 → Odd n →
    ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ 10 ∧ n = p + ∑ e ∈ S, 2 ^ e

def H2 : Prop :=
  ∃ N k : ℕ, ∀ n : ℕ, N ≤ n → 1000 < n → Odd n →
    ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ k ∧ n = p + ∑ e ∈ S, 2 ^ e

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1.H2 := by
  rintro ⟨N1, h1⟩ ⟨N2, k2, h2⟩
  refine ⟨max 10 k2, max N1 N2, ?_⟩
  intro n hn hodd
  by_cases h : n ≤ 1000
  · obtain ⟨p, hp, S, hScard, hn_eq⟩ := h1 n (le_trans (le_max_left N1 N2) hn) h hodd
    exact ⟨p, hp, S, by omega, hn_eq⟩
  · obtain ⟨p, hp, S, hScard, hn_eq⟩ := h2 n (le_trans (le_max_right N1 N2) hn) (by omega) hodd
    exact ⟨p, hp, S, le_trans hScard (le_max_right 10 k2), hn_eq⟩

end OMA.R_Erdos10_erdos_10_R1_H2_R2
