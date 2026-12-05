import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → ¬ p ∣ m → m.factorization p = 0

def H3 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

def H4 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p → p ∣ a + j →
        padicValNat p (a + j) ≤ ((Finset.Icc 1 (Nat.log p (2 * (a + j)))).filter fun r =>
          p ≤ 2 * (((a + j) / p ^ (r - 1)) % p)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 k hk hex
  obtain ⟨a, hadvd, hprop⟩ := h4 k hk hex
  refine ⟨a, hadvd, fun j hj1 hj2 p hp hkp => ?_⟩
  by_cases hd : p ∣ a + j
  · rw [← h3 p (a + j) hp]
    exact (hprop j hj1 hj2 p hp hkp hd).trans (h1 p (a + j) hp)
  · rw [h2 p (a + j) hp hd]; exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3
