import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1
import Mathlib

/-!
# Unitary-Divisor Sum, Non-Prime-Power, and Dyadic-Divisibility Decomposition (R3) for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H4`

We reformulate `Erdos1052.IsUnitaryPerfect n` via three load-bearing arithmetic theorems:
1. `H1`: Full unitary-divisor sum identity on `n.divisors`: `∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n`.
2. `H2`: At least two distinct prime factors (`2 ≤ n.primeFactors.card`) and compositeness (`¬ n.Prime`).
3. `H3`: Evenness (`Even n`) and dyadic power divisibility `2 ^ (n.primeFactors.erase 2).card ∣ 2 * n`.
4. `H4`: The target bound restated directly in terms of these unitary-divisor and prime-factor constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d) = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.primeFactors.card ∧ ¬ n.Prime

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Even n ∧ 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d) = 2 * n → 2 ≤ n.primeFactors.card → ¬ n.Prime → Even n → 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    (p^k).sqrt ≤ ((n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1)).card →
    p % 24 = 19 → p^k ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨B, hB⟩ := h4
  refine ⟨B, fun n hup => ?_⟩
  have h1' := h1 n hup
  have h2' := h2 n hup
  have h3' := h3 n hup
  exact hB n h1'.1 h1'.2 h2'.1 h2'.2 h3'.1 h3'.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3
