import FormalConjectures.ErdosProblems.«141»

namespace OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1

/--
Reduces Erdős Problem 141 (`infinite_general_case`), asking whether for every `k ≥ 3` there
are infinitely many arithmetic progressions of `k` consecutive primes, to proving that for every
`k ≥ 3` and every `N`, there exist a prime `p ≥ N` (`p > k`) and a positive multiple
`m * ∏_{q ≤ k prime} q` of the `k`-primorial whose `k` consecutive terms are prime with no primes
strictly between consecutive terms.
-/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ N : ℕ, ∃ p m : ℕ, N ≤ p ∧ k < p ∧ 0 < m ∧
    (∀ i < k, Nat.Prime (p + i * (m * ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q))) ∧
    (∀ i < k - 1, ∀ r : ℕ,
      p + i * (m * ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q) < r →
      r < p + (i + 1) * (m * ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q) →
      ¬ Nat.Prime r)) →
  ∀ k ≥ 3, (Erdos141.consecutivePrimeArithmeticProgressions k).Infinite

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ N : ℕ, ∃ p m : ℕ, N ≤ p ∧ k < p ∧ 0 < m ∧
    (∀ i < k, Nat.Prime (p + i * (m * ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q))) ∧
    (∀ i < k - 1, ∀ r : ℕ,
      p + i * (m * ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q) < r →
      r < p + (i + 1) * (m * ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q) →
      ¬ Nat.Prime r)

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141.variants.infinite_general_case :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1
