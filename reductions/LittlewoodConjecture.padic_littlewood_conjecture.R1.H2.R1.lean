import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1

-- Reduction LittlewoodConjecture.padic_littlewood_conjecture.R1.H2.R1 of step LittlewoodConjecture.padic_littlewood_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Explicit Valuation-Power Reduction of the p-adic Littlewood Conjecture (`LittlewoodConjecture`)

Eliminates `atTop.liminf`, `padicNorm`, `∀ᶠ`, and `ε > 0` from
`OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1.H2`, reducing the `p`-adic Littlewood
conjecture for badly approximable `α` to the explicit multiplicative inequality
`(k : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) < (p : ℝ) ^ padicValNat p n` for arbitrarily large `n ≥ N`.
-/

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

open Filter

def H1 : Prop :=
  (∀ (α : ℝ) (p : ℕ), p.Prime →
    (∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n → 1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) < (p : ℝ) ^ (padicValNat p n)) →
  (∀ (α : ℝ) (p : ℕ), p.Prime →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * α)) →
    atTop.liminf (fun (n : ℕ) ↦ n * padicNorm p n * distToNearestInt (n * α)) = 0)

def H2 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    (∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n → 1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) < (p : ℝ) ^ (padicValNat p n)

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1
