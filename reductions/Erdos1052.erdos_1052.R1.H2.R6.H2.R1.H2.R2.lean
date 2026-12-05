import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2

/-- Half the multiplicative order gives the first exponent reaching minus one
modulo the prime square. All exponents reaching minus one are odd multiples. -/
def H1 : Prop :=
  ∀ q r e : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ e →
    r ^ (q - 1) ≡ 1 [MOD q ^ 2] →
    ∃ d k : ℕ, e = d * (2 * k + 1) ∧ 2 * d ∣ q - 1 ∧ q ^ 2 ∣ 1 + r ^ d

/-- Bound the two-adic valuation when a component exponent has an odd quotient
by a divisor d whose component sum already contains the prime square. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r ∈ n.primeFactors, ∀ q d k : ℕ, q.Prime → q ≠ 2 →
      n.factorization r = d * (2 * k + 1) → 2 * d ∣ q - 1 →
      q ^ 2 ∣ 1 + r ^ d → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.H2 := by
  rintro hlift ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn hc q hq hodd r hr hd hw
  obtain ⟨d, k, he, ho, hs⟩ := hlift q r _ hq hodd hd hw
  exact hA n hn hc r hr q d k hq hodd he ho hs

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2
