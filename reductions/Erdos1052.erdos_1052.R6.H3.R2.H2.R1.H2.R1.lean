import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1

/-! Count prime divisors using the five-adic valuation of the Euler product. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H2_R1

-- A single odd supplier accounts for all but boundedly many factors of five.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Even (padicValNat 2 n) → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 30 = 19) →
    ∃ q ∈ n.primeFactors.erase 2, q ^ n.factorization q % 30 = 19 ∧
      n.factorization 5 ≤ (1 + q ^ n.factorization q).factorization 5 + B

-- Bound the complementary primes whose Euler factors are units modulo five.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Even (padicValNat 2 n) → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 30 = 19) →
    (n.primeFactors.filter fun p => ¬ 5 ∣ 1 + p ^ n.factorization p).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + 1, ?_⟩
  intro n hn he ha hm hd ht hw
  obtain ⟨q, hq, _, hbudget⟩ := hA n hn he ha hm hd ht hw
  have hunits := hB n hn he ha hm hd ht hw
  have hmem := (Finset.mem_erase.mp hq).2
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let t := n.primeFactors.erase q
  have hsum := congrArg (fun m : ℕ => m.factorization 5)
    (OMA.R_Erdos1052_erdos_1052_R6_H3_R2.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply] at hsum
  have hz : (2 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [hz, zero_add, ← Finset.add_sum_erase _ _ hmem] at hsum
  change (f q).factorization 5 + (∑ p ∈ t, (f p).factorization 5) = _ at hsum
  change n.factorization 5 ≤ (f q).factorization 5 + A at hbudget
  have hcount : (t.filter fun p => 5 ∣ f p).card ≤ ∑ p ∈ t, (f p).factorization 5 := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p hp
    split_ifs with h
    · exact (Nat.prime_five.dvd_iff_one_le_factorization (by dsimp [f]; positivity)).mp h
    · exact Nat.zero_le _
  have hsub : (t.filter fun p => ¬ 5 ∣ f p) ⊆
      n.primeFactors.filter fun p => ¬ 5 ∣ f p :=
    Finset.filter_subset_filter _ (Finset.erase_subset _ _)
  have hsmall := (Finset.card_le_card hsub).trans hunits
  have hsplit := Finset.card_filter_add_card_filter_not (s := t) (fun p => 5 ∣ f p)
  have hcard : t.card + 1 = n.primeFactors.card := Finset.card_erase_add_one hmem
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H2_R1
