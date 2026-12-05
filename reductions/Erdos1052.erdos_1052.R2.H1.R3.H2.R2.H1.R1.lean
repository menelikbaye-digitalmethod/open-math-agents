import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1 of Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1
-- Credit: @Salofe

/-!
# Erdős 1052: dyadic simple primes and the 2-adic budget

The step bounds the number of simple odd primes q of a unitary perfect number n
with 4 dividing q + 1 whose odd part of q + 1 is 1 or another simple odd prime.

* `H1` (an exact valuation identity): if n = 2^a m with m odd is unitary perfect,
  then the 2-adic valuations of the factors 1 + p^(a_p) over the odd primes p of n
  add up to exactly a + 1. Indeed the product of 1 + p^(a_p) over all primes of n
  is 2 n, and the factor 1 + 2^a of the prime 2 is odd. Each odd prime uses at least
  one unit of this budget and each prime with 4 dividing 1 + p^(a_p) uses two, so the
  2-adic excess a + 1 - (number of odd primes of n) bounds every dyadic count.
* `H2` (the open core): the step restricted to the solutions whose 2-adic excess
  exceeds the bound A. For a fixed retained product c, solutions with a large
  power of 2 and few odd primes must still have few dyadic simple primes.

By `H1`, a solution with excess at most A has at most A dyadic simple primes, so the
bound A of `H2` works for every solution. `H2` is the step restricted to a subfamily
of solutions, so it is not stronger than the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1

-- The 2-adic valuations of the unitary factors 1 + p^(a_p) over the odd primes of a
-- unitary perfect number n add up to exactly the 2-adic valuation of 2 n.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1

-- The open core: the step for the solutions whose 2-adic excess
-- n.factorization 2 + 1 - (number of odd primes of n) exceeds A.
def H2 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    A + (n.primeFactors.filter (fun p => p ≠ 2)).card < n.factorization 2 + 1 →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧
        (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A

-- An odd prime p contributes at least 1 to the 2-adic budget, and at least 2 when
-- 4 divides 1 + p^e.
theorem budget_term {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    1 + (if 4 ∣ 1 + p ^ e then 1 else 0) ≤ (1 + p ^ e).factorization 2 := by
  have hne : 1 + p ^ e ≠ 0 := by omega
  have heven : 2 ∣ 1 + p ^ e := by
    rw [← even_iff_two_dvd, add_comm]
    exact (hp.odd_of_ne_two h2).pow.add_one
  split_ifs with h4
  · have h : 2 ^ 2 ∣ 1 + p ^ e := by simpa using h4
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h
  · have h : 2 ^ 1 ∣ 1 + p ^ e := by simpa using heven
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h

-- Summing the budget terms: the odd primes plus those with 4 dividing 1 + p^(a_p)
-- number at most the total 2-adic budget.
theorem budget_count (n : ℕ) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card +
      ((n.primeFactors.filter (fun p => p ≠ 2)).filter
        (fun p => 4 ∣ 1 + p ^ n.factorization p)).card ≤
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p).factorization 2 := by
  have hcount := Finset.card_filter (fun p => 4 ∣ 1 + p ^ n.factorization p)
    (n.primeFactors.filter (fun p => p ≠ 2))
  have hsum : ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
      (1 + (if 4 ∣ 1 + p ^ n.factorization p then 1 else 0)) ≤
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p).factorization 2 := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpf, hp2⟩ := Finset.mem_filter.mp hp
    exact budget_term (Nat.prime_of_mem_primeFactors hpf) hp2
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hcount] at hsum
  exact hsum

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.H1 := by
  intro hval hcore c
  obtain ⟨A, hA⟩ := hcore c
  refine ⟨A, ?_⟩
  intro n hn
  by_cases hE : A + (n.primeFactors.filter (fun p => p ≠ 2)).card < n.factorization 2 + 1
  · exact hA n hn hE
  · dsimp only
    intro _ U _ _ _ _ _
    have hb := budget_count n
    rw [hval n hn] at hb
    have hsub : (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).filter
        (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨
          ordCompl[2] (q+1) ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1))) ⊆
        (n.primeFactors.filter (fun p => p ≠ 2)).filter
          (fun p => 4 ∣ 1 + p ^ n.factorization p) := by
      intro q hq
      obtain ⟨hqP, h4, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqn, hq2, hq1⟩ := Finset.mem_filter.mp hqP
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqn, hq2⟩, ?_⟩
      rw [hq1, pow_one, add_comm]
      exact h4
    have hc := Finset.card_le_card hsub
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1
-- Re-run after the statement or reduction merged upstream.
