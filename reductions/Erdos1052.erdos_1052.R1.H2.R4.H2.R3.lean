import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! The parity of each odd prime exponent in the unitary divisor sum product
is determined by its incidence in the squarefree kernels of the factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3

/-- Bound the odd prime divisors absorbed entirely in the square parts of the
individual factors in the unitary divisor sum product. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ((n.primeFactors.erase 2).filter fun q =>
      ∀ p ∈ n.primeFactors, Even ((1 + p ^ n.factorization p).factorization q)).card ≤ B

/-- Bound the odd primes occurring in a positive even number of the squarefree
kernels of the shifted prime powers. Each such prime occurs in at least two kernels. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ((n.primeFactors.erase 2).filter fun q =>
      let k := (n.primeFactors.filter fun p =>
        Odd ((1 + p ^ n.factorization p).factorization q)).card
      2 ≤ k ∧ Even k).card ≤ C

lemma parity_of_kernel_count {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ≠ 2) :
    Even (n.factorization q) ↔ Even ((n.primeFactors.filter fun p =>
      Odd ((1 + p ^ n.factorization p).factorization q)).card) := by
  have h := congrArg (fun m : ℕ => m.factorization q)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun p (_ : p ∈ n.primeFactors) =>
    (by positivity : 1 + p ^ n.factorization p ≠ 0)), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hq), zero_add] at h
  rw [← h]
  exact Finset.even_sum_iff_even_card_odd _

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, fun n hn hs => ?_⟩
  let K := fun q => n.primeFactors.filter fun p =>
    Odd ((1 + p ^ n.factorization p).factorization q)
  let U := (n.primeFactors.erase 2).filter fun q =>
    ∀ p ∈ n.primeFactors, Even ((1 + p ^ n.factorization p).factorization q)
  let V := (n.primeFactors.erase 2).filter fun q => 2 ≤ (K q).card ∧ Even (K q).card
  apply (Finset.card_le_card (t := U ∪ V) ?_).trans
    ((Finset.card_union_le U V).trans (Nat.add_le_add (hB n hn hs) (hC n hn hs)))
  intro q hq
  obtain ⟨hp, hne, _, he⟩ := Finset.mem_filter.mp hq
  have hbase := Finset.mem_erase.mpr ⟨hne, hp⟩
  by_cases hz : (K q).card = 0
  · apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hbase, fun p hp' => ?_⟩
    by_contra h
    have hm : p ∈ K q := Finset.mem_filter.mpr ⟨hp', Nat.not_even_iff_odd.mp h⟩
    have := Finset.card_pos.mpr ⟨p, hm⟩
    omega
  · apply Finset.mem_union_right
    have hk : Even (K q).card := (parity_of_kernel_count hn hne).mp he
    refine Finset.mem_filter.mpr ⟨hbase, ?_, hk⟩
    obtain ⟨k, hk⟩ := hk
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3
