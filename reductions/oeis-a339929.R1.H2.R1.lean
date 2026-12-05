import OMAReductions.R_oeis_a339929_R1

-- Reduction oeis-a339929.R1.H2.R1 of step oeis-a339929.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Ratio-Free Reduction for Consecutive Tree Depths in OEIS A339929 (`oeis-a339929`)

Eliminates `ℝ`, `ε > 0`, division, subtraction, and absolute values from
`OMA.R_oeis_a339929_R1.H2`, reducing `|a(n + 1) / a(n) - 1| ≤ ε` to the pure natural-number
two-sided inequality `k * a (n + 1) ≤ (k + 1) * a n ∧ k * a n ≤ (k + 1) * a (n + 1)`.
-/

namespace OMA.R_oeis_a339929_R1_H2_R1

open OMA.S_oeis_a339929

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) →
    k * a (n + 1) ≤ (k + 1) * a n ∧ k * a n ≤ (k + 1) * a (n + 1)) →
  (∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) →
    |(a (n + 1) : ℝ) / a n - 1| ≤ ε)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) →
    k * a (n + 1) ≤ (k + 1) * a n ∧ k * a n ≤ (k + 1) * a (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a339929_R1_H2_R1
