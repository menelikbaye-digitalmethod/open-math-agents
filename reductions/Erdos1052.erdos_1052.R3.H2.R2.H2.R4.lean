import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2
import Mathlib

/-!
Every unitary perfect number is even, so modulo 4 it is 0 or 2.
Each residue gets its own bound on the number of distinct prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4

private theorem mod4_of_mod2 {n : ℕ} (h : n % 2 = 0) : n % 4 = 0 ∨ n % 4 = 2 := by
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hdvd : 2 ∣ 4 := by decide
  have hmod : (n % 4) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd n hdvd, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n % 2 = 0

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n % 4 = 0 → n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n % 4 = 2 → n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2.H2 := by
  intro hEven h0 h2
  obtain ⟨K0, hk0⟩ := h0
  obtain ⟨K2, hk2⟩ := h2
  refine ⟨K0 + K2, ?_⟩
  intro n hn
  have hs := le_sum K0 K2
  have hpar : n % 2 = 0 := hEven n hn
  rcases mod4_of_mod2 hpar with h | h
  · exact (hk0 n hn h).trans hs.1
  · exact (hk2 n hn h).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4
