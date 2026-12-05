import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2

open Finset

def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1

def H2 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n

def H3 : Prop :=
  ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

def H4 : Prop :=
  (∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1) →
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n) →
  (∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)) →
  (∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
    E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
    ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
    ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
    ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3.H2
  first | exact h4 h1 h2 h3 | convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2
