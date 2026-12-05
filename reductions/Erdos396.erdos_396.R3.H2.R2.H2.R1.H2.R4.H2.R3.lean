import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Cofactor Legendre Lifting & Central-Binomial Reduction (`R3`) for `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2`
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R3

open Finset

def H1 : Prop :=
  ∀ k n p : ℕ, k < n → (k + 1).factorial ^ 2 ∣ n + 1 → p.Prime → p ≤ k + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H2 : Prop :=
  ∀ p n i : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    let q := (n - i) / p
    ∑ j ∈ Icc 1 (Nat.log p (2 * q)), ((2 * q) / p ^ j - 2 * (q / p ^ j)) ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H3 : Prop :=
  ∀ p q : ℕ, p.Prime →
    (Nat.centralBinom q).factorization p ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * q)), ((2 * q) / p ^ j - 2 * (q / p ^ j))

def H4 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤ (Nat.centralBinom ((n - i) / p)).factorization p

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 K
  obtain ⟨k, hK, n, hkn, hfac, hlarge⟩ := h4 K
  refine ⟨k, hK, n, hkn, fun p hp hpk => h1 k n p hkn hfac hp hpk, fun p hp hkp i hik => ?_⟩
  by_cases hpdvd : p ∣ n - i
  · exact (hlarge p hp hkp i hik hpdvd).trans
      ((h3 p ((n - i) / p) hp).trans (h2 p n i hp (by omega) (by omega) hpdvd))
  · rw [padicValNat.eq_zero_of_not_dvd hpdvd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R3
