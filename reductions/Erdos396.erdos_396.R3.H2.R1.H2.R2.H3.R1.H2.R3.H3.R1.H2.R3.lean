import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

def H3 : Prop :=
  ∀ p m : ℕ, p.Prime → ¬ p ∣ m → padicValNat p m = 0

def H4 : Prop :=
  ∀ k : ℕ, ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨t, n, hn, hkn, hlarge⟩ := h4 k
  refine ⟨t, n, hn, hkn, ?_⟩
  intro p hp hkp _ i hi
  by_cases hd : p ∣ n - i
  · rw [h2 p (n - i) hp]
    exact (hlarge p hp hkp i hi hd).trans (h1 p n hp)
  · rw [h3 p (n - i) hp hd]; exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3
