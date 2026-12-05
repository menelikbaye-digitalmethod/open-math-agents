import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4

-- Reduction Erdos1052.erdos_1052.R5.H2.R4.H2.R2 of step Erdos1052.erdos_1052.R5.H2.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2

-- The entire q-primary part is supplied by the shifts of the other primes.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    q ^ n.factorization q ∣ (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p))

-- Bound the support size of configurations satisfying both incoming and outgoing constraints.
def H2 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      (1 + q ^ n.factorization q).factorization 2 + C < padicValNat 2 n →
      (1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ((n.factorization q = 1 ∧
        ((1 + q).factorization 2).Prime ∧
        q = 2 ^ (1 + q).factorization 2 - 1 ∧
        q % 4 = 3 ∧
        2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
       (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q)) →
      q ^ n.factorization q ∣ (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p)) →
      n.primeFactors.card ≤ K

-- Fixed-support-size finiteness gives a uniform valuation bound for each size cutoff.
def H3 : Prop :=
  ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R4.H2 := by
  intro supply support bound
  obtain ⟨C, K, hK⟩ := support
  obtain ⟨A, hA⟩ := bound K
  refine ⟨C, A, ?_⟩
  intro n hn ha q hq hlarge hdef hbudget hshift
  have hin := supply n hn q (Finset.mem_of_mem_erase hq)
  exact (Nat.not_le_of_lt ha) (hA n hn (hK n hn q hq hlarge hdef hbudget hshift hin))

end OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2
