import OMAReductions.R_Erdos18_erdos_18b_R1

-- Reduction Erdos18.erdos_18b.R1.H2.R1 of step Erdos18.erdos_18b.R1.H2
-- Credit: @Oceanswave

/-!
# Half-Range Divisor-Duality & Boundary Discharge Reduction of Erdős Problem 18b (`R1.H2.R1`)

Reduces `OMA.R_Erdos18_erdos_18b_R1.H2` by:
1. discharging every `1 ≤ m ≤ n` (`m ∣ n!`, singleton `{m}`), `m = n! / 2`, and `m = n!` directly;
2. reflecting the upper half `n! / 2 < m < n!` to `m' = m - n! / 2 < n! / 2` by inserting the divisor
   `n! / 2` (disjoint from any divisor representation of `m' < n! / 2`) and absorbing the `+ 1`
   cardinality increment via the lossless exponent shift `k ↦ k + 1` (`2 ^ (k * (k + 1)) ≤ n`);
3. restricting every divisor in `B` to `d < n! / 2`.
-/

namespace OMA.R_Erdos18_erdos_18b_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, n < m → m < n.factorial / 2 →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial ∧ d < n.factorial / 2) ∧
      ∑ d ∈ B, d = m ∧ B.card ^ k < n) →
  (
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
      ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ^ k < n
  )

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, n < m → m < n.factorial / 2 →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial ∧ d < n.factorial / 2) ∧
      ∑ d ∈ B, d = m ∧ B.card ^ k < n

theorem main : H1 → H2 → OMA.R_Erdos18_erdos_18b_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos18_erdos_18b_R1_H2_R1
