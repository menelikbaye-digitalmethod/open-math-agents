import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H1_R1
import Mathlib

/-!
The 2-valuation is 1 mod 6, so it is 1 or 7 mod 12.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H1_R1_H2_R1

private theorem mod12_of_mod6 {n : ℕ} (h : n % 6 = 1) : n % 12 = 1 ∨ n % 12 = 7 := by
  have hlt : n % 12 < 12 := Nat.mod_lt n (by decide)
  have hd : 6 ∣ 12 := by decide
  have hmod : (n % 12) % 6 = 1 := by
    rw [Nat.mod_mod_of_dvd n hd, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    29 / 28 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    padicValNat 2 n % 12 = 1 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    29 / 28 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    1 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∉ S → n.factorization 3 = 1 →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ∉ S → q % 3 = 1) →
    padicValNat 2 n % 12 = 7 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H1_R1.H2 := by
  intro h1 h7
  obtain ⟨A1, k1⟩ := h1
  obtain ⟨A7, k7⟩ := h7
  refine ⟨A1 + A7, ?_⟩
  intro n hn S hS hcard hbig hprod hv h6 hsum h3pow hn3 h5 hnotS hf3 hno hres
  have hs := le_sum A1 A7
  rcases mod12_of_mod6 h6 with h12 | h12
  · exact (k1 n hn S hS hcard hbig hprod hv h6 hsum h3pow hn3 h5 hnotS hf3 hno hres
      h12).trans hs.1
  · exact (k7 n hn S hS hcard hbig hprod hv h6 hsum h3pow hn3 h5 hnotS hf3 hno hres
      h12).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H1_R1_H2_R1
