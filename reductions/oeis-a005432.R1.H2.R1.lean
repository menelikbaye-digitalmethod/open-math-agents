import OMAReductions.R_oeis_a005432_R1

-- Reduction oeis-a005432.R1.H2.R1 of step oeis-a005432.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Exponential-Power Reduction for Subgroup Counts of `S_n` (`oeis-a005432`)

Eliminates `Real.log`, `ℝ`, division, and `∀ᶠ` from `OMA.R_oeis_a005432_R1.H2`, reducing the
asymptotic upper bound `Real.log (a n) / n ^ 2 < b` (for every `b > Real.log 2 / 16`) to the
pure natural-number power inequality `a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2)`.
-/

namespace OMA.R_oeis_a005432_R1_H2_R1

open Filter OMA.S_oeis_a005432

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2)) →
  (∀ b : ℝ, Real.log 2 / 16 < b →
    ∀ᶠ n : ℕ in atTop, Real.log (a n) / (n : ℝ) ^ 2 < b)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a005432_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a005432_R1_H2_R1
