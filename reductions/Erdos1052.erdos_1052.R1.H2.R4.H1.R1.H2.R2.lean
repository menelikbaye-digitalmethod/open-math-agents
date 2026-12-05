import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2

/-- A prime congruent to three modulo four must receive a factor from
a component with odd exponent, since minus one is a quadratic nonresidue. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors,
    4 ∣ 1 + p → ∃ q ∈ n.primeFactors, Odd (n.factorization q) ∧
      p ∣ 1 + q ^ n.factorization q

/-- Bound the two-part of the shifted simple primes supplied by components
of odd exponent in the unitary divisor sum. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, Odd (n.factorization q) →
    ∀ p ∈ (1 + q ^ n.factorization q).primeFactors, n.factorization p = 1 →
      ¬ 2 ^ d ∣ 1 + p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1.H2 := by
  intro hsource ⟨d, hbound⟩
  refine ⟨d + 2, ?_⟩
  intro n hn hs p hp _ he hd
  have hfour : 4 ∣ 1 + p := by
    apply dvd_trans _ hd
    rw [pow_add]
    exact dvd_mul_left _ _
  obtain ⟨q, hq, ho, hqp⟩ := hsource n hn p hp hfour
  have hmem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, hqp, by positivity⟩
  apply hbound n hn hs q hq ho p hmem he
  exact dvd_trans (pow_dvd_pow 2 (by omega : d ≤ d + 2)) hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2
