import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1

-- The odd exponent supplies a divisor of the unitary sum. After removing
-- the factor two, this divisor is coprime to the entire q-component.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors →
    q ≠ 2 → Odd (n.factorization q) →
    (q + 1) / 2 * q ^ n.factorization q ∣ n

-- Write q as 12k+1. The simultaneous divisors 6k+1 and (12k+1)^3
-- give a sieve expressed solely in terms of divisibility.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((Finset.range (n + 1)).filter fun k =>
      (12 * k + 1).Prime ∧ (6 * k + 1) * (12 * k + 1) ^ 3 ∣ n).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3.H3 := by
  rintro hdiv ⟨B, hB⟩
  refine ⟨B, fun n hn => le_trans ?_ (hB n hn)⟩
  apply Finset.card_le_card_of_injOn (fun q => q / 12)
  · intro q hq
    obtain ⟨hm, hmod, h13, he, ho, _⟩ := Finset.mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hm
    have hqn := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hm)
    have hqeq : 12 * (q / 12) + 1 = q := by omega
    have hhalf : 6 * (q / 12) + 1 = (q + 1) / 2 := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by change q / 12 < n + 1; omega), ?_⟩
    rw [hqeq, hhalf]
    exact ⟨hp, dvd_trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow q he))
      (hdiv n q hn hm (by omega) ho)⟩
  · intro q hq r hr heq
    have hqmod := (Finset.mem_filter.mp hq).2.1
    have hrmod := (Finset.mem_filter.mp hr).2.1
    change q / 12 = r / 12 at heq
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1
