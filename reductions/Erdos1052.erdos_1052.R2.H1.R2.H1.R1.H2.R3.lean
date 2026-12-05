import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Simultaneous 2-Adic Congruence Obstruction and Fermat Reduction for Erdős 1052 (`R2.H1.R2.H1.R1.H2.R3`)

If an odd prime `p` divides both `1 + q ^ e` and `1 + r ^ f`, then the multiplicative orders
of `q` and `r` modulo `p` force both `2 ^ (padicValNat 2 e + 1) ∣ p - 1` and
`2 ^ (padicValNat 2 f + 1) ∣ p - 1`, hence `2 ^ (max (padicValNat 2 e) (padicValNat 2 f) + 1) ∣ p - 1`.
Moreover, by Fermat's Little Theorem, the exponents reduce modulo `p - 1` to
`p ∣ 1 + q ^ (e % (p - 1))` and `p ∣ 1 + r ^ (f % (p - 1))`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H2` into:
1. `H1`: simultaneous 2-adic congruence obstruction and Fermat-reduced divisibilities.
2. `H2`: the common-prime-divisor upper bound strengthened with these local arithmetic obstructions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3

/-- Simultaneous 2-adic congruence obstruction and Fermat exponent reduction for common divisors. -/
def H1 : Prop :=
  ∀ p q r e f : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ e → p ∣ 1 + r ^ f →
    2 ^ (max (padicValNat 2 e) (padicValNat 2 f) + 1) ∣ p - 1 ∧
      p ∣ 1 + q ^ (e % (p - 1)) ∧ p ∣ 1 + r ^ (f % (p - 1))

/-- Odd common-divisor bound equipped with the 2-adic congruence and Fermat-reduced exponents. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
      2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 →
      p ∣ 1 + q ^ (n.factorization q % (p - 1)) →
      p ∣ 1 + r ^ (n.factorization r % (p - 1)) → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hq_dvd hr_dvd => ?_⟩
  obtain ⟨h2adic, hqf, hrf⟩ := h1 p q r (n.factorization q) (n.factorization r) hp hodd hq_dvd hr_dvd
  exact hB n hn hcard p hp hodd q hq r hr hqr hq_dvd hr_dvd h2adic hqf hrf

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
