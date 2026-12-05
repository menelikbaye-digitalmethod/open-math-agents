import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R3

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

def H4 : Prop :=
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) →
  (
    ∀ k₀ j : ℕ, 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
        (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
          ((8388608 : ℚ) / 5803245) *
            min (((3 : ℚ) / 2) ^ (j - 1))
              (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
        ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
          k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
          Squarefree (ordCompl[3] (2 ^ a + 1)) →
          1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
          (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
          ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
          (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
          S'.card ≤ M
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R3
