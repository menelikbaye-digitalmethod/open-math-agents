import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1
import Mathlib

/-!
# Euler-Product, Parity, and Subbarao 2-Adic Decomposition (R1) for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3`

We reformulate `Erdos1052.IsUnitaryPerfect n` via three load-bearing number-theoretic theorems:
1. `H1`: Multiplicative Euler-product identity `∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n`.
2. `H2`: Wall parity and non-prime-power theorem (`2 ∣ n` and `n` has an odd prime factor).
3. `H3`: Subbarao's 2-adic prime-count inequality `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`.
4. `H4`: The target bound restated directly in terms of the multiplicative equation and 2-adic bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∣ n ∧ ∃ p ∈ n.primeFactors, p ≠ 2

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n → 2 ∣ n → (∃ p ∈ n.primeFactors, p ≠ 2) → ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n → (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    (p^k).sqrt ≤ ((n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1)).card →
    p % 24 = 13 → p^k ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨B, hB⟩ := h4
  refine ⟨B, fun n hup => ?_⟩
  have h1' := h1 n hup
  have h2' := h2 n hup
  exact hB n h1'.1 h2'.1 h2'.2 h1'.2 (h3 n hup)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1
