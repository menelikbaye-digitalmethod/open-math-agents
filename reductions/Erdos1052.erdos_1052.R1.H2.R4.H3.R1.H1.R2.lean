import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2

/-- The primitive divisor at index twice an odd exponent gives a prime
that first divides a plus power at precisely that exponent. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    ∃ p : ℕ, p.Prime ∧ p ∣ q ^ e + 1 ∧
      ∀ j : ℕ, 0 < j → j < e → ¬ p ∣ q ^ j + 1

/-- Odd primes dividing a local unitary divisor sum divide the number. -/
def H2 : Prop :=
  ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors →
    p.Prime → p ≠ 2 → p ∣ q ^ (n.factorization q) + 1 → p ∈ n.primeFactors

/-- Bound the number of source primes of internal divisibility relations
whose first plus power has odd index greater than one and whose local
unitary divisor sum contains the same prime. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    S ⊆ n.primeFactors → (∀ q ∈ S, q ≠ 2 ∧
      ∃ p ∈ n.primeFactors, p ∣ q ^ (n.factorization q) + 1 ∧
        ∃ d : ℕ, Odd d ∧ 1 < d ∧ p ∣ q ^ d + 1 ∧
          ∀ j : ℕ, 0 < j → j < d → ¬ p ∣ q ^ j + 1) → S.card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1.H1 := by
  rintro hprim hclosed ⟨C, hC⟩
  refine ⟨C, fun n hn => hC n hn _ (Finset.filter_subset _ _) ?_⟩
  intro q hq
  obtain ⟨hqmem, hne, hthree, hodd⟩ := Finset.mem_filter.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hqmem
  obtain ⟨p, hp, hdvd, hfirst⟩ := hprim q _ hprime hne hthree hodd
  have hpne : p ≠ 2 := by
    rintro rfl
    apply hfirst 1 (by decide) (by omega)
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hne
    simp only [pow_one]
    omega
  exact ⟨hne, p, hclosed n q p hn hqmem hp hpne hdvd, hdvd,
    n.factorization q, hodd, by omega, hdvd, hfirst⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2
