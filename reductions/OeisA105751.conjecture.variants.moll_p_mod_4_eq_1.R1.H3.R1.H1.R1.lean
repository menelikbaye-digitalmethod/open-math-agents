import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1
import Mathlib

-- Reduction of OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H1
-- Credit: @vantawhiteout
-- Splits the bound on n into the small range n <= 1000 and the remaining range.

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, n ≤ 1000 →
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, 1000 < n →
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

theorem main : H1 → H2 →
    OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1.H1 := by
  intro h1 h2 p hp hmod n
  by_cases h : n ≤ 1000
  · exact h1 p hp hmod n h
  · exact h2 p hp hmod n (by omega)

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1
