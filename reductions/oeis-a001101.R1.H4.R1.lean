import OMAReductions.R_oeis_a001101_R1

-- Reduction oeis-a001101.R1.H4.R1 of step oeis-a001101.R1.H4
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Counting Lower-Bound Reduction for Moran Numbers (`oeis-a001101`)

Eliminates `ℝ`, `c > 0`, `Real.log`, division, and `∀ᶠ` from `OMA.R_oeis_a001101_R1.H4`,
reducing the positive lower bound `c ≤ Nat.count IsMoran x * Real.log x ^ 2 / x` to the exact
natural-number inequality `x ≤ k * Nat.count IsMoran x * (Nat.log 2 x) ^ 2` for an integer `k ≥ 1`.
-/

namespace OMA.R_oeis_a001101_R1_H4_R1

open Filter OMA.S_oeis_a001101
open scoped Classical

def H1 : Prop :=
  (∃ k N : ℕ, 1 ≤ k ∧ ∀ x : ℕ, N ≤ x → x ≤ k * Nat.count IsMoran x * (Nat.log 2 x) ^ 2) →
  (∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℕ in atTop, c ≤ (Nat.count IsMoran x : ℝ) * Real.log x ^ 2 / x)

def H2 : Prop :=
  ∃ k N : ℕ, 1 ≤ k ∧ ∀ x : ℕ, N ≤ x → x ≤ k * Nat.count IsMoran x * (Nat.log 2 x) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a001101_R1.H4 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a001101_R1_H4_R1
