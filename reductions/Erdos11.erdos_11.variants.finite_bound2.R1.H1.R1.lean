import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1
import Mathlib

-- Reduction of Erdos11.erdos_11.variants.finite_bound2.R1.H1
-- Credit: @vantawhiteout
-- Splits the finite range for n at 2^30.

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 13 < n → n ≤ 2 ^ 30 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 30 < n → n < 2 ^ 50 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1.H1 := by
  intro h1 h2 n hodd hlo hhi h3 p hinj hp
  by_cases h : n ≤ 2 ^ 30
  · exact h1 n hodd hlo h h3 p hinj hp
  · exact h2 n hodd (by omega) hhi h3 p hinj hp

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1
