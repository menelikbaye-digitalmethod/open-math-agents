import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3

-- Credit: @KeyJayY
-- Count the prime factors that remain after the 3-adic valuation of the
-- unitary divisor sum pays for all primes that are 2 modulo 3 and occur
-- to an odd exponent. The two remaining counts can depend on the bound
-- for the ternary exponent. The simple-prime count can also depend on
-- the bound for the remaining repeated primes.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

-- Bound only the exponent of 3 in this branch.
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    n.factorization 3 ≤ E

-- At bounded ternary exponent, bound just the repeated primes outside
-- the ternary valuation count, omitting the two distinguished primes.
def H2 : Prop :=
  ∀ E : ℕ, ∃ R : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
      ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R

-- With both previous parameters bounded, bound the simple prime factors
-- congruent to 1 modulo 3. No other simple odd prime needs its own bound.
def H3 : Prop :=
  ∀ E R : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
      ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ C

-- The argument is Graham's ternary valuation count, following @Carson1903
-- in the merged Erdos1052.erdos_1052.R6.H2.R2 reduction.
theorem three_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
  let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have h3dvd : ∀ p ∈ S, 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨_, hmod, hodd⟩ := Finset.mem_filter.mp hp
    have hd1 : p + 1 ∣ p ^ n.factorization p + 1 := by
      simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow p 1
    have hd2 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    simpa only [Nat.add_comm 1] using hd2.trans hd1
  have hpow : 3 ^ S.card ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h3dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hcop : Nat.Coprime (3 ^ S.card) 2 := (by decide : Nat.Coprime 3 2).pow_left S.card
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
    (hcop.dvd_of_dvd_mul_left hpow)

theorem support_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ 2 +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
        ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card +
      (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card +
      n.factorization 3 := by
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
    ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
  let C := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
  let T := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have cover : n.primeFactors ⊆ (({2, 3} : Finset ℕ) ∪ R ∪ C) ∪ T := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, R, C, T,
      Finset.mem_filter]
    by_cases h2 : p = 2
    · exact Or.inl (Or.inl (Or.inl (Or.inl h2)))
    by_cases h3 : p = 3
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    by_cases ht : p % 3 = 2 ∧ Odd (n.factorization p)
    · exact Or.inr ⟨hp, ht⟩
    have prime := Nat.prime_of_mem_primeFactors hp
    have epos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_cases he : n.factorization p = 1
    · have pmod : p % 3 ≠ 0 := by
        intro h
        exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
          (Nat.dvd_of_mod_eq_zero h)).symm
      have hodd : Odd (n.factorization p) := by rw [he]; decide
      have pnot : p % 3 ≠ 2 := fun h => ht ⟨h, hodd⟩
      exact Or.inl (Or.inr ⟨hp, by omega, he⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h2, h3, by omega, ht⟩))
  have hcover := Finset.card_le_card cover
  have hpair : ({2, 3} : Finset ℕ).card = 2 := by decide
  have hR := Finset.card_union_le ({2, 3} : Finset ℕ) R
  have hC := Finset.card_union_le (({2, 3} : Finset ℕ) ∪ R) C
  have hT := Finset.card_union_le (({2, 3} : Finset ℕ) ∪ R ∪ C) T
  have hthree : T.card ≤ n.factorization 3 := three_count hn
  change n.primeFactors.card ≤ 2 + R.card + C.card + n.factorization 3
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H2 := by
  rintro ⟨E, boundThree⟩ boundRepeated boundSimple
  obtain ⟨R, repeated⟩ := boundRepeated E
  obtain ⟨C, simple⟩ := boundSimple E R
  let K := 2 + R + C + E
  have finiteSupport := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, upper⟩ := (finiteSupport.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn S hS hcard _ h3 _ _ _ _ _ _ _ _ ha hthree _ _
  have h9 : 9 ∣ n := ((hS 3).mp h3).2.2
  obtain ⟨s, hs, hne⟩ := Finset.exists_mem_ne hcard 3
  obtain ⟨hsp, hs2, hsq⟩ := (hS s).mp hs
  have hrep : ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n :=
    ⟨s, hsp, hs2, hne, hsq⟩
  have he := boundThree n hn h9 hrep ha hthree
  have hr := repeated n hn h9 hrep ha hthree he
  have hc := simple n hn h9 hrep ha hthree he hr
  have htotal := support_bound hn
  apply upper
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) ?_ ⟨hn, rfl⟩, rfl⟩
  change n.primeFactors.card ≤ 2 + R + C + E
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2
