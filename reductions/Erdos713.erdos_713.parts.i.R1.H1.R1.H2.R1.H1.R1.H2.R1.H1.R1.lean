import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction of Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @vantawhiteout
-- Splits the modulus m at 100.

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ p : ℕ → ℕ,
  (∀ᶠ k in Filter.atTop, (p k).Prime ∧ p k ≤ k ∧ m ∣ p k - 1) ∧
    Filter.Tendsto (fun k : ℕ => (p k : ℝ) / k) Filter.atTop (nhds 1)

def H2 : Prop := ∀ m : ℕ, 100 < m → ∃ p : ℕ → ℕ,
  (∀ᶠ k in Filter.atTop, (p k).Prime ∧ p k ≤ k ∧ m ∣ p k - 1) ∧
    Filter.Tendsto (fun k : ℕ => (p k : ℝ) / k) Filter.atTop (nhds 1)

theorem main : H1 → H2 →
    OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hm
  by_cases h : m ≤ 100
  · exact h1 m hm h
  · exact h2 m (by omega)

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
