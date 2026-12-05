import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1 hiding H1 H2 main

-- Bound the simple primes whose shift has no simple odd prime divisor.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => (T.filter fun p => p ∣ 1 + q).card = 0).card ≤ A

-- Bound the simple primes whose shift has exactly one simple odd prime divisor.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => (T.filter fun p => p ∣ 1 + q).card = 1).card ≤ A

-- A rational product inequality bounds the remaining (repeated) odd primes.
def H3 : Prop := ∀ S : Finset ℕ,
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20

theorem child_disjoint {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    let T := n.primeFactors \ insert 2 S
    (T : Set ℕ).PairwiseDisjoint (fun q => T.filter fun p => p ∣ 1+q) := by
  classical
  let T := n.primeFactors \ insert 2 S
  have info {q : ℕ} (hq : q ∈ T) :
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ ¬q^2 ∣ n ∧ n.factorization q = 1 := by
    obtain ⟨hm, hout⟩ := Finset.mem_sdiff.mp hq
    have hq2 : q ≠ 2 := fun he => hout (he ▸ Finset.mem_insert_self _ _)
    have hp := Nat.prime_of_mem_primeFactors hm
    have hsq : ¬q^2 ∣ n := fun hd => hout (Finset.mem_insert_of_mem ((hs q).2 ⟨hp,hq2,hd⟩))
    have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm)
    have hlt : ¬2 ≤ n.factorization q := fun he => hsq ((hp.pow_dvd_iff_le_factorization hn0).2 he)
    exact ⟨hm,hq2,hsq,by omega⟩
  change (T : Set ℕ).PairwiseDisjoint (fun q => T.filter fun p => p ∣ 1+q)
  intro q hq r hr hne
  apply Finset.disjoint_left.mpr
  intro p hpq hpr
  obtain ⟨hp, hdp⟩ := Finset.mem_filter.mp hpq
  have hdr := (Finset.mem_filter.mp hpr).2
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hdq : p ∣ f q := by simpa [f, (info hq).2.2.2] using hdp
  have hdrr : p ∣ f r := by simpa [f, (info hr).2.2.2] using hdr
  have hr' := Finset.mem_erase.mpr ⟨hne.symm,(info hr).1⟩
  have hd : p^2 ∣ ∏ x ∈ n.primeFactors, f x := by
    rw [← Finset.mul_prod_erase _ f (info hq).1, pow_two]
    exact mul_dvd_mul hdq (hdrr.trans (Finset.dvd_prod_of_mem f hr'))
  change p^2 ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) at hd
  rw [prod_eq_two_mul hn] at hd
  have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (info hp).1)
    Nat.prime_two).2 (info hp).2.1
  exact (info hp).2.2.1 ((cop.pow_left 2).dvd_of_dvd_mul_left hd)

theorem sparse_children (T : Finset ℕ) (f : ℕ → Finset ℕ)
    (hsub : ∀ q ∈ T, f q ⊆ T) (hd : (T : Set ℕ).PairwiseDisjoint f) :
    T.card ≤ 2 * (T.filter fun q => (f q).card = 0).card +
      2 * (T.filter fun q => (f q).card = 1).card := by
  classical
  let B := T.filter fun q => 2 ≤ (f q).card
  have hT : B ⊆ T := Finset.filter_subset _ _
  have hd' : (B : Set ℕ).PairwiseDisjoint f := fun _ hq _ hr => hd (hT hq) (hT hr)
  have hsum : 2 * B.card ≤ T.card := calc
    _ = ∑ _q ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ B, (f q).card := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
    _ = (B.biUnion f).card := (Finset.card_biUnion hd').symm
    _ ≤ _ := Finset.card_le_card (by intro x hx; obtain ⟨q,hq,hx⟩ := Finset.mem_biUnion.mp hx; exact hsub q (hT hq) hx)
  let L := T.filter fun q => (f q).card = 0
  let U := T.filter fun q => (f q).card = 1
  have cover : T ⊆ (L ∪ U) ∪ B := by
    intro q hq
    simp only [L, U, B, Finset.mem_union, Finset.mem_filter, hq, true_and]
    omega
  have hc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hu := Finset.card_union_le L U
  change T.card ≤ 2 * L.card + 2 * U.card
  omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  rintro ⟨L, hL⟩ ⟨U, hU⟩ hK
  let K := 2*L + 2*U + 21
  have fin := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hns S hs hadm hu h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 ht hcard ha hfix
  let T := n.primeFactors \ insert 2 S
  let f := fun q => T.filter fun p => p ∣ 1 + q
  have hl := hL n hn hns S hs hadm hu h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 ht hcard ha hfix
  have hu' := hU n hn hns S hs hadm hu h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 ht hcard ha hfix
  change (T.filter fun q => (f q).card = 0).card ≤ L at hl
  change (T.filter fun q => (f q).card = 1).card ≤ U at hu'
  have hc := sparse_children T f (fun _ _ => Finset.filter_subset _ _) (child_disjoint hn S hs)
  have hk := hK S (fun z hz => (hadm z hz).2) hu ht
  have hcov : n.primeFactors.card ≤ T.card + (insert 2 S).card := Finset.card_le_card_sdiff_add_card
  have hi := Finset.card_insert_le 2 S
  have hnK : n.primeFactors.card ≤ K := calc
    _ ≤ T.card + (insert 2 S).card := hcov
    _ ≤ (2*L + 2*U) + (20+1) := Nat.add_le_add
      (hc.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hl) (Nat.mul_le_mul_left 2 hu')))
      (hi.trans (Nat.add_le_add_right hk 1))
    _ = K := rfl
  apply hA
  refine ⟨n, ?_, rfl⟩
  exact Set.mem_iUnion.mpr ⟨n.primeFactors.card, Set.mem_iUnion.mpr ⟨hnK, hn, rfl⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3
