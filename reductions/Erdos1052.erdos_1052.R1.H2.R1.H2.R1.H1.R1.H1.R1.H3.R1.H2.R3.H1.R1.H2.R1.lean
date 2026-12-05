import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1

/-! Leaf charging. Every simple prime q with no simple successor whose shift 1+q is not a power
of two has an odd prime factor of 1+q among the repeated odd primes S (it divides the balance
product 2n and is not simple). Summing z-adic valuations of the shifts against the balance
product 2n bounds the number of such q by the exponent mass of S. The step therefore splits
into a bound on the number of repeated odd primes (H1) and a bound on their exponents (H2). -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R1.H2
-- Credit: @EmmettOsborne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1

/-- The number of repeated odd primes is bounded in this case. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    S.card ≤ K

/-- The exponents of the repeated odd primes are bounded in this case. -/
def H2 : Prop := ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    ∀ z ∈ S, n.factorization z ≤ E

open Finset

/-- Leaf charging: the simple primes with no simple successor whose shift is not a power
of two number at most the total exponent mass of the repeated odd primes. -/
theorem leaf_card_le_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    ((n.primeFactors \ insert 2 S).filter fun q =>
      ((n.primeFactors \ insert 2 S).filter fun p => p ∣ 1+q).card=0 ∧
      1+q ≠ 2^(1+q).factorization 2).card ≤ ∑ z ∈ S, n.factorization z := by
  set T := n.primeFactors \ insert 2 S with hT
  set L := T.filter fun q => (T.filter fun p => p ∣ 1+q).card=0 ∧
      1+q ≠ 2^(1+q).factorization 2 with hL
  have hpos : 0 < n := h.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have hLT : L ⊆ T := filter_subset _ _
  have hTpf : T ⊆ n.primeFactors := sdiff_subset
  have hexp : ∀ q ∈ T, n.factorization q = 1 := by
    intro q hq
    obtain ⟨hqpf, hqn⟩ := mem_sdiff.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqpf
    have hq2 : q ≠ 2 := fun e => hqn (by simp [e])
    have hnotS : q ∉ S := fun hs => hqn (mem_insert_of_mem hs)
    have hnsq : ¬ q ^ 2 ∣ n := fun hd => hnotS ((hS q).mpr ⟨hqp, hq2, hd⟩)
    have h1 : 1 ≤ n.factorization q :=
      (hqp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hqpf)
    have h2 : n.factorization q < 2 := by
      by_contra hc
      push Not at hc
      exact hnsq ((hqp.pow_dvd_iff_le_factorization hpos.ne').mpr hc)
    omega
  have hdvd : ∏ q ∈ L, (1 + q) ∣ 2 * n := by
    rw [← hbal]
    have e : ∏ q ∈ L, (1 + q) = ∏ q ∈ L, (1 + q ^ n.factorization q) := by
      refine prod_congr rfl fun q hq => ?_
      rw [hexp q (hLT hq), pow_one]
    rw [e]
    exact prod_dvd_prod_of_subset _ _ _ (hLT.trans hTpf)
  have h2n : 2 * n ≠ 0 := by omega
  have hprod0 : ∏ q ∈ L, (1 + q) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro q _; omega
  have hz : ∀ z ∈ S, ∑ q ∈ L, (1 + q).factorization z ≤ n.factorization z := by
    intro z hzS
    obtain ⟨hzp, hz2, -⟩ := (hS z).mp hzS
    have hle := (Nat.factorization_le_iff_dvd hprod0 h2n).mpr hdvd z
    rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply] at hle
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hz2), zero_add] at hle
    exact hle
  have hone : ∀ q ∈ L, 1 ≤ ∑ z ∈ S, (1 + q).factorization z := by
    intro q hq
    obtain ⟨hqT, hnone, hnot2⟩ := mem_filter.mp hq
    have hex : ∃ r, r.Prime ∧ r ∣ 1 + q ∧ r ≠ 2 := by
      by_contra hc
      push Not at hc
      have he := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : 1 + q ≠ 0)
        (fun hd hdq => hc _ hd hdq)
      apply hnot2
      rw [he, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    obtain ⟨r, hr, hrq, hr2⟩ := hex
    have hrn : r ∣ n := by
      have h2' : r ∣ 2 * n := hrq.trans ((dvd_prod_of_mem _ hq).trans hdvd)
      exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left h2'
    have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩
    have hrS : r ∈ S := by
      by_contra hrS
      have hrT : r ∈ T := mem_sdiff.mpr ⟨hrpf, by simp [hr2, hrS]⟩
      have hmem : r ∈ T.filter fun p => p ∣ 1 + q := mem_filter.mpr ⟨hrT, hrq⟩
      rw [card_eq_zero] at hnone
      rw [hnone] at hmem
      exact absurd hmem (notMem_empty r)
    calc 1 ≤ (1 + q).factorization r := (hr.dvd_iff_one_le_factorization (by omega)).mp hrq
      _ ≤ ∑ z ∈ S, (1 + q).factorization z :=
        single_le_sum (f := fun z => (1 + q).factorization z) (fun _ _ => Nat.zero_le _) hrS
  calc L.card = ∑ q ∈ L, 1 := by simp
    _ ≤ ∑ q ∈ L, ∑ z ∈ S, (1 + q).factorization z := sum_le_sum hone
    _ = ∑ z ∈ S, ∑ q ∈ L, (1 + q).factorization z := sum_comm
    _ ≤ ∑ z ∈ S, n.factorization z := sum_le_sum hz


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨K, hK⟩ ⟨E, hE⟩
  refine ⟨K * E, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen
    hSixtyFour h31 hSmall h223 h991 h1783 hFortyEight hMass hCard hOneTwentyEight hRepeated
  have hc := hK n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen
    hSixtyFour h31 hSmall h223 h991 h1783 hFortyEight hMass hCard hOneTwentyEight hRepeated
  have he := hE n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen
    hSixtyFour h31 hSmall h223 h991 h1783 hFortyEight hMass hCard hOneTwentyEight hRepeated
  calc _ ≤ ∑ z ∈ S, n.factorization z := leaf_card_le_mass hn S hS
    _ ≤ ∑ _z ∈ S, E := sum_le_sum he
    _ = S.card * E := by rw [sum_const, smul_eq_mul]
    _ ≤ K * E := Nat.mul_le_mul_right _ hc

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1
