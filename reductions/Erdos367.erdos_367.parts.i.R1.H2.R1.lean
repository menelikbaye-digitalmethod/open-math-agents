import OMAReductions.R_Erdos367_erdos_367_parts_i_R1

-- Reduction Erdos367.erdos_367.parts.i.R1.H2.R1 of step Erdos367.erdos_367.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 367 part (i) (`R1.H2.R1`)

Reduces `OMA.R_Erdos367_erdos_367_parts_i_R1.H2` completely out of `∃ e : ℕ → ℝ`, `=o[atTop]`,
`Filter.atTop`, `ℝ`, and `Real.rpow` into the pure-`ℕ` integer-power bound
`(∏ m ∈ Finset.Ico n (n + k), B 2 m) ^ r ≤ n ^ (2 * r + 1)` for every `k ≥ 3` and `r ≥ 1`,
lifting back via the explicit `o(1)` exponent excess
`e n = max 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)`.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1

open Asymptotics Filter Erdos367

def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∏ m ∈ Finset.Ico n (n + k), B 2 m) ^ r ≤ n ^ (2 * r + 1)) →
  (
    ∀ k : ℕ, 3 ≤ k →
      ∃ e : ℕ → ℝ,
        e =o[atTop] (1 : ℕ → ℝ) ∧
        ∀ᶠ n in atTop,
          ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)
  )

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∏ m ∈ Finset.Ico n (n + k), B 2 m) ^ r ≤ n ^ (2 * r + 1)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1
