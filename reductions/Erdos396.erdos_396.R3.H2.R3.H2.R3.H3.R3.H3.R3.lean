import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k n p : ℕ, p.Prime → k < n → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1

def H2 : Prop :=
  ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ∑ j ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H3 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, p ∣ n - i → padicValNat p (n - i) ≤ m) →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m

def H4 : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, 0 < t ∧
    let n := t * (k + 1).factorial ^ (k + 1) - 1
    k < n ∧ ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤ ∑ j ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3.H3 := by
  intro h1 h2 h3 h4 _ _ _ _ k
  obtain ⟨t, ht, hkn, hlarge⟩ := h4 k
  set n := t * (k + 1).factorial ^ (k + 1) - 1
  have hn1 : n + 1 = t * (k + 1).factorial ^ (k + 1) := by
    have hpos : 0 < t * (k + 1).factorial ^ (k + 1) :=
      Nat.mul_pos ht (pow_pos (Nat.factorial_pos (k + 1)) (k + 1))
    omega
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hpk : p ≤ k + 1
  · have hdvd : p ^ (k + 1) ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) (k + 1)) t
    exact (h1 k n p hp hkn hpk hdvd).trans (h2 n p (k + 1) hp (by omega) hdvd)
  · exact h3 k n p _ hp hkn (by omega) (hlarge p hp (by omega))

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3
