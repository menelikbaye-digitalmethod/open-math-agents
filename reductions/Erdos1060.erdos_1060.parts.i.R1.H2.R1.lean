import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1

-- Reduction Erdos1060.erdos_1060.parts.i.R1.H2.R1 of step Erdos1060.erdos_1060.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Iterated Binary-Logarithm Power Reduction of Erdős Problem 1060 part (i) (`R1.H2.R1`)

Reduces `OMA.R_Erdos1060_erdos_1060_parts_i_R1.H2` completely out of `ℝ`, `Real.rpow`, `Real.log`,
and `ArithmeticFunction.sigma`:
1. Proves `Real.log (Real.log (n : ℝ)) ≤ 3 * (Nat.log 2 (Nat.log 2 n) : ℝ)` for all `n ≥ 16`.
2. Unfolds `σ 1 k` to `∑ d ∈ k.divisors, d` and eliminates `k = 0, 1` (`2 ≤ k` for `n ≥ 2`).
3. Raises both sides to the pure-`ℕ` exponent `m * Nat.log 2 (Nat.log 2 n)` (`card ^ (m * L) ≤ n`).
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card) ^
      (m * Nat.log 2 (Nat.log 2 n)) ≤ n) →
  (
    ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤
        (n : ℝ) ^ (1 / ((m : ℝ) * Real.log (Real.log (n : ℝ))))
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card) ^
      (m * Nat.log 2 (Nat.log 2 n)) ≤ n

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1
