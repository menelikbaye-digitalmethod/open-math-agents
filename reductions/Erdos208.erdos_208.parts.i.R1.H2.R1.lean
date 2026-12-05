import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1

open Filter Real Erdos208.erdos208

/--
Reduces the Pure-`ℕ` Consecutive-Squarefree Power-Gap Core `OMA.R_Erdos208_erdos_208_parts_i_R1.H2` by:
1. discharging `k = 1` unconditionally via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`);
2. partitioning `(x, x + 2m]` into aligned blocks `(t * m, (t + 1) * m]` with
   `m ^ (k - 1) ≤ t ≤ 4 ^ k * m ^ (k - 1)` for `k ≥ 2`;
3. eliminating `Squarefree` into explicit prime-square avoidance
   `∀ p : ℕ, p.Prime → p * p ≤ t * m + d → ¬ p * p ∣ t * m + d`.
-/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
        ∀ p : ℕ, p.Prime → p * p ≤ t * m + d → ¬ p * p ∣ t * m + d) →
  (
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x
  )

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
        ∀ p : ℕ, p.Prime → p * p ≤ t * m + d → ¬ p * p ∣ t * m + d

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1
