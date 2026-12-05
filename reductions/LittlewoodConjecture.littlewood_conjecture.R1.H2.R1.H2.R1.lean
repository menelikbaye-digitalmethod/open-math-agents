import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1

-- Reduction LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R1 of step LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Explicit Integer-Threshold Reduction of the Littlewood Conjecture (`LittlewoodConjecture`)

Eliminates `atTop.liminf`, `∀ᶠ`, and `ε > 0` from the 2nd-level step
`OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1.H2`, reducing the badly-approximable
case of Littlewood's conjecture to explicit integer thresholds `m₁, m₂, k, N : ℕ` with
`(k : ℝ) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) < 1`.
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  (∀ α β : ℝ, Irrational α → Irrational β →
    (∃ m₁ N₁ : ℕ, 1 ≤ m₁ ∧ ∀ n : ℕ, N₁ ≤ n → 1 ≤ (m₁ : ℝ) * ((n : ℝ) * distToNearestInt (n * α))) →
    (∃ m₂ N₂ : ℕ, 1 ≤ m₂ ∧ ∀ n : ℕ, N₂ ≤ n → 1 ≤ (m₂ : ℝ) * ((n : ℝ) * distToNearestInt (n * β))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) < 1) →
  (∀ α β : ℝ, Irrational α → Irrational β →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * α)) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * β)) →
    atTop.liminf (fun (n : ℕ) ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0)

def H2 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β →
    (∃ m₁ N₁ : ℕ, 1 ≤ m₁ ∧ ∀ n : ℕ, N₁ ≤ n → 1 ≤ (m₁ : ℝ) * ((n : ℝ) * distToNearestInt (n * α))) →
    (∃ m₂ N₂ : ℕ, 1 ≤ m₂ ∧ ∀ n : ℕ, N₂ ≤ n → 1 ≤ (m₂ : ℝ) * ((n : ℝ) * distToNearestInt (n * β))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) < 1

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1
