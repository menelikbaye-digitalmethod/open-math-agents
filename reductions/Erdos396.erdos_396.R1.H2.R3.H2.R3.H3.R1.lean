import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1
open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3 k hk5
  obtain ⟨n, hnk, hsmall, hlarge⟩ := h3 k hk5
  have hn1 : 1 ≤ n := by omega
  exact ⟨n, hnk, hsmall, fun p hp hkp i hik hdvd =>
    (hlarge p hp hkp i hik hdvd).trans ((h2 n p hp hn1).trans (h1 p n hp))⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1
