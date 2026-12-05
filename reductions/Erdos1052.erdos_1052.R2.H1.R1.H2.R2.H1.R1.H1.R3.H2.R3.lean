import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3
import Mathlib

/-!
# Structural 4-way reduction for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R3.H2`

Splits the open unitary-perfect bound by discharging three independent structural theorems:
1. `H1`: Parity (`2 ∣ n`) and multiplicative unitary divisor product formula `∏ (1 + p ^ e) = 2 * n`.
2. `H2`: Exact `2`-adic budget identity on odd prime factors and all-odd-prime `ℓ`-adic modular count bound.
3. `H3`: Odd-part Fermat divisibility `2 ^ v₂(n) + 1 ∣ n / 2 ^ v₂(n)` and strict odd-component product bound.
4. `H4`: Open target equipped with all three structural constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      (n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1)).card ≤ n.factorization ℓ)

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) ∧
    (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) <
      2 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∣ n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      (n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1)).card ≤ n.factorization ℓ) →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) <
      2 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card → n.factorization 2 ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨B, hB⟩ := h4
  refine ⟨B, fun n hn => ?_⟩
  have ⟨h2d, hpr⟩ := h1 n hn
  have ⟨hv2, hmod⟩ := h2 n hn.2 hpr
  have ⟨hferm, hlt⟩ := h3 n hn.2 h2d hpr
  exact hB n hn h2d hpr hv2 hmod hferm hlt

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R3
