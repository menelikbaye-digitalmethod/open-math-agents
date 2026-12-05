import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2
import Mathlib

/-!
The window length is even or odd.
Each parity gets its own bound on the prime factors of the progression.
-/

open Finset

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R5

private theorem mod2_cover (k : ℕ) : k % 2 = 0 ∨ k % 2 = 1 := by
  have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
  omega

/-- Even window lengths have a prime bound. -/
def H1 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, k % 2 = 0 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)

/-- Odd window lengths have a prime bound. -/
def H2 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, k % 2 = 1 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2.H3 := by
  intro hEven hOdd hA hB k
  rcases mod2_cover k with h | h
  · exact hEven hA hB k h
  · exact hOdd hA hB k h

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R5
