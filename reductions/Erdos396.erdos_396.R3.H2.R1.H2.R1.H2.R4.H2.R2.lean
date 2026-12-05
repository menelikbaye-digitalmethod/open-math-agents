import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
import Mathlib

/-! # Factorial-Square Stability, Unique-Hit Collapse & Upper-Half Digits (`R2`) for `Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H2` -/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2
open Finset

def H1 : Prop :=
  ∀ k n p : ℕ, k < n → (k + 1).factorial ^ 2 ∣ n + 1 → p.Prime → p ≤ k + 1 →
    p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 ∧
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (k + 1).factorial + 1

def H2 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

def H3 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H4 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 K
  obtain ⟨k, hK, n, hkn, hfac, hlarge⟩ := h4 K
  refine ⟨k, hK, k + 1, n, hkn, fun p => padicValNat p (k + 1).factorial + 1,
    fun p hp hpk => h1 k n p hkn hfac hp hpk, fun p hp hkp => ?_⟩
  exact h2 k n p _ hp hkn hkp (fun i hik => (hlarge p hp hkp i hik).trans (h3 p n hp))

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2
