import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H2

Split the odd prime factors into exponent-one primes `S` and repeated primes `R`, so
`n = 2 ^ a ∏_R q ^ e_q ∏_S p`. Substituting into `∏_{p ∣ n} (1 + p ^ e_p) = 2 n` (`prod_eq_two_mul`
of reduction Erdos1052.erdos_1052.R1) gives the displayed identity. `|S| + |R|` is the number of odd
prime factors, at most `a + 1` by `card_odd_primeFactors_le`, and `4 ∣ a`, `a ≥ 1` give `a ≥ 4`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R1
-- Credit: @SulkBash

namespace Erdos1052OddSplit

open Finset

/-- The odd prime factors split into exponent-one primes `S` and repeated primes `R`. -/
lemma split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma prod_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors.erase 2, f p =
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [split n, prod_union (disj n), mul_comm]

lemma sum_split (n : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors.erase 2, f p =
      (∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) +
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [split n, sum_union (disj n), add_comm]

lemma prod_S_pow (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma prod_S_one_add (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ padicValNat 2 n) : 2 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
  by_contra h
  rw [padicValNat.eq_zero_of_not_dvd h] at ha
  omega

/-- `n = 2 ^ a * ((∏_R q ^ e_q) * ∏_S p)` (via `prod_primeFactors_pow_self` of reduction R1). -/
lemma n_eq {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ padicValNat 2 n *
      ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, prod_split, prod_S_pow, Nat.factorization_def n Nat.prime_two] at h
  exact h.symm

/-- `∏_{p ∣ n} (1 + p ^ e_p) = (1 + 2 ^ a) * ∏_R (1 + q ^ e_q) * ∏_S (1 + p)`. -/
lemma prod_eq {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ padicValNat 2 n) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) := by
  rw [← mul_prod_erase _ _ h2, prod_split, prod_S_one_add, Nat.factorization_def n Nat.prime_two,
    mul_assoc]

end Erdos1052OddSplit

open Finset Erdos1052OddSplit in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H2 := by
  intro n hn ha h4
  dsimp only
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_mem hn0 ha
  refine ⟨by omega, ?_, ?_⟩
  · rw [← prod_eq h2, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    conv_lhs => rw [n_eq hn0 h2]
    ring
  · have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [filter_ne', split n, card_union_of_disjoint (disj n)] at hcard
    exact hcard
