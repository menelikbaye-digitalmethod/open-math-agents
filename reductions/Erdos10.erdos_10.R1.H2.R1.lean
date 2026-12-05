import OMAReductions.R_Erdos10_erdos_10_R1

-- Reduction Erdos10.erdos_10.R1.H2.R1 of step Erdos10.erdos_10.R1.H2
-- Credit: @Oceanswave

/-!
# Odd-Prime Parity-Collapse & Bounded-Exponent Binary-Weight Reduction of Erdős Problem 10 (`R1.H2.R1`)

Reduces `OMA.R_Erdos10_erdos_10_R1.H2` by:
1. eliminating `Odd n` via direct parametrization `n = 2 * m + 1`;
2. eliminating `p = 2` and `0 ∈ S` completely (`2 + 2^0 = 3` parity collapse for odd `n`,
   forcing every representation to use an odd prime `3 ≤ p` and exponents `e ≥ 1`, factored out
   as `2 * ∑ e ∈ S, 2 ^ e`);
3. bounding the exponent set cleanly inside `Finset.range (Nat.log 2 m + 1)`.
-/

namespace OMA.R_Erdos10_erdos_10_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      ∃ S : Finset ℕ, S ⊆ Finset.range (Nat.log 2 m + 1) ∧ S.card ≤ k ∧
        2 * m + 1 = p + 2 * ∑ e ∈ S, 2 ^ e) →
  (
    ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ k ∧ n = p + ∑ e ∈ S, 2 ^ e
  )

def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      ∃ S : Finset ℕ, S ⊆ Finset.range (Nat.log 2 m + 1) ∧ S.card ≤ k ∧
        2 * m + 1 = p + 2 * ∑ e ∈ S, 2 ^ e

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos10_erdos_10_R1_H2_R1
