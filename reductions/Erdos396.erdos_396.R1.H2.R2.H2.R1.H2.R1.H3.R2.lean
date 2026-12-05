import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2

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
  ((∀ n p : ℕ, p.Prime → 1 ≤ n →
 ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
 ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
 (∀ n p : ℕ, p.Prime → 1 ≤ n →
 ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
 ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card) →
 (∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
 (∀ p : ℕ, p.Prime → p ≤ k + 1 →
 (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
 ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
 (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
 (n - i).factorization p ≤
 ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
 (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
 (n - i).factorization p ≤
 ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
 (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2
