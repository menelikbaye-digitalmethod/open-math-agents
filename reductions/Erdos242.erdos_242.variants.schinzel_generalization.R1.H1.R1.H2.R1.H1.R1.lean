import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1
import Mathlib

-- Reduction of Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1
-- Credit: @vantawhiteout
-- Splits the four admissible residues mod 420 into two pairs.

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    (p % 420 = 1 ∨ p % 420 = 121) →
    (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    (p % 420 = 181 ∨ p % 420 = 361) →
    (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 →
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with p hp1 hp2
  intro hp hres hq
  rcases hres with h | h | h | h
  · exact hp1 hp (Or.inl h) hq
  · exact hp1 hp (Or.inr h) hq
  · exact hp2 hp (Or.inl h) hq
  · exact hp2 hp (Or.inr h) hq

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1
