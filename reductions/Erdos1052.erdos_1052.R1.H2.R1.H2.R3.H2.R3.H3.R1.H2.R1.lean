import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1
import Mathlib

/-!
The 2-valuation is a multiple of 4, so it is 0 or 4 mod 8.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1

private theorem mod8_of_dvd4 {a : ℕ} (h : 4 ∣ a) : a % 8 = 0 ∨ a % 8 = 4 := by
  have hlt : a % 8 < 8 := Nat.mod_lt a (by decide)
  have hd : 4 ∣ 8 := by decide
  have hmod : (a % 8) % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd a hd]
    exact (Nat.dvd_iff_mod_eq_zero).mp h
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z)) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    3 * 2 ^ (padicValNat 2 n).factorization 2 ≤ padicValNat 2 n →
    (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n % 8 = 0 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z)) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    3 * 2 ^ (padicValNat 2 n).factorization 2 ≤ padicValNat 2 n →
    (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro h0 h4
  obtain ⟨A0, k0⟩ := h0
  obtain ⟨A4, k4⟩ := h4
  refine ⟨A0 + A4, ?_⟩
  intro n hn hpos hdvd hsq S hS hbig hprod hge hdiv4 hord hodd hf3 hfermat hz hab hthree hsub
  have hs := le_sum A0 A4
  rcases mod8_of_dvd4 hdiv4 with h8 | h8
  · exact (k0 n hn hpos hdvd hsq S hS hbig hprod hge hdiv4 hord hodd hf3 hfermat hz hab hthree
      hsub h8).trans hs.1
  · exact (k4 n hn hpos hdvd hsq S hS hbig hprod hge hdiv4 hord hodd hf3 hfermat hz hab hthree
      hsub h8).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1
