import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k t p : ℕ, p.Prime → 0 < t → p ≤ k + 1 → p ^ (k + 1) ∣ t * (k + 1).factorial ^ (k + 1)

def H2 : Prop :=
  ∀ k n p : ℕ, p.Prime → k < n → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1

def H3 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, p ∣ n - i → padicValNat p (n - i) ≤ m) →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m

def H4 : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, 0 < t ∧
    let n := t * (k + 1).factorial ^ (k + 1) - 1
    k < n ∧ ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2.H3 := by
  intro h1 h2 h3 h4 _ _ _ _ k
  obtain ⟨t, ht, hkn, hlarge⟩ := h4 k
  set n := t * (k + 1).factorial ^ (k + 1) - 1
  have hn1 : n + 1 = t * (k + 1).factorial ^ (k + 1) := by
    have hpos : 0 < t * (k + 1).factorial ^ (k + 1) :=
      Nat.mul_pos ht (pow_pos (Nat.factorial_pos (k + 1)) (k + 1))
    omega
  refine ⟨k + 1, n, hkn, fun _ => k + 1, ?_, ?_⟩
  · intro p hp hpk
    have hdvd : p ^ (k + 1) ∣ n + 1 := by rw [hn1]; exact h1 k t p hp ht hpk
    exact ⟨hdvd, h2 k n p hp hkn hpk hdvd⟩
  · intro p hp hkp
    exact h3 k n p _ hp hkn hkp (hlarge p hp hkp)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3
