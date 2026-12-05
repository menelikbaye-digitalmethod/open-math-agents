import OMAReductions.R_Bugeaud01_waldschmidt_R1

-- Reduction Bugeaud01.waldschmidt.R1.H1.R1 of step Bugeaud01.waldschmidt.R1.H1
-- Credit: @Oceanswave

/-!
# Positive Integer-Exponent Reduction of Waldschmidt's Conjecture (`Bugeaud01.waldschmidt`)

Eliminates the real exponent `c : ℝ`, negative `Real.rpow`, and `∀ᶠ` from
`OMA.R_Bugeaud01_waldschmidt_R1.H1`, reducing `(n : ℝ) ^ (-c) < distToNearestInt (Real.exp n)`
to the multiplicative integer-power inequality `1 < (n : ℝ) ^ k * distToNearestInt (Real.exp n)`
for a positive integer `k ≥ 1`.
-/

namespace OMA.R_Bugeaud01_waldschmidt_R1_H1_R1

open Filter

def H1 : Prop :=
  (∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → 1 < (n : ℝ) ^ k * distToNearestInt (Real.exp n)) →
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-c) < distToNearestInt (Real.exp n))

def H2 : Prop :=
  ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n → 1 < (n : ℝ) ^ k * distToNearestInt (Real.exp n)

theorem main : H1 → H2 → OMA.R_Bugeaud01_waldschmidt_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Bugeaud01_waldschmidt_R1_H1_R1
