import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3
import Mathlib

/-!
The exponent a is even. It is then a multiple of 4, or twice an odd number.
Each case gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3_H2_R1

private theorem mod4_of_even {a : ℕ} (h : a % 2 = 0) : a % 4 = 0 ∨ a % 4 = 2 := by
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hd : 2 ∣ 4 := by decide
  have hmod : (a % 4) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd a hd, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 0 → a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 → a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3.H2 := by
  intro h0 h2
  intro c hc hpow
  obtain ⟨A0, k0⟩ := h0 c hc hpow
  obtain ⟨A2, k2⟩ := h2 c hc hpow
  refine ⟨A0 + A2, ?_⟩
  intro a S b u ha hv hcard hsub hprime heq
  have hs := le_sum A0 A2
  have hdiv : 2 ∣ a :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega : a ≠ 0)).mpr hv
  have hmod2 : a % 2 = 0 := (Nat.dvd_iff_mod_eq_zero).mp hdiv
  rcases mod4_of_even hmod2 with h4 | h4
  · exact (k0 a S ha hv hcard hsub hprime heq h4).trans hs.1
  · exact (k2 a S ha hv hcard hsub hprime heq h4).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3_H2_R1
