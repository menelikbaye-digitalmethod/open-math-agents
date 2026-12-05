import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3

/-! Realize a prime factor of the odd index as a multiplicative order at a
prime divisor of the binary component, then use its multiplicity in n. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3 (odd_add_dvd quotient_valuation shared_factors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)

/-- Bound the repeated binary divisors at which the negative base has prime order
absent from the binary component. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    S.card ≤ 518 →
    ∀ q ∈ S, q ∣ 2 ^ padicValNat 2 n + 1 → q % 256 = 1 →
      let k := orderOf (-(2 : ZMod q) ^ 64)
      k.Prime → ¬ k ∣ 2 ^ padicValNat 2 n + 1 → q ≤ C

/-- Bound the odd divisors d with a simple binary divisor q = 2d - 1
of the indicated prime order. The congruence restricts d to one progression. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    S.card ≤ 518 →
    ∀ d q : ℕ, d ∣ n → d % 384 = 1 → q + 1 = 2 * d →
      q.Prime → n.factorization q = 1 → q ∣ 2 ^ padicValNat 2 n + 1 →
      let k := orderOf (-(2 : ZMod q) ^ 64)
      k.Prime → ¬ k ∣ 2 ^ padicValNat 2 n + 1 → d ≤ C

/-- Every eligible index prime occurs as the exact order at a divisor of its
own layer. An old divisor of the base plus one could enter the quotient
only through the index, by lifting the exponent. -/
lemma prime_order_witness {a p : ℕ} (ha : a % 128 = 64)
    (hm : p ∈ (a / 64).primeFactors) (miss : ¬ p ∣ 2^a + 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^a+1 ∧ q % 256 = 1 ∧
      orderOf (-(2 : ZMod q) ^ 64) = p ∧ p ∣ q-1 := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hm
  have : Fact p.Prime := ⟨hp⟩
  have ht : Odd (a / 64) := ⟨a / 128, by omega⟩
  obtain ⟨u, hu⟩ := hd
  have huodd : Odd u := Odd.of_dvd_nat ht ⟨p, hu.trans (Nat.mul_comm _ _)⟩
  have hpodd : Odd p := Odd.of_dvd_nat ht ⟨u, hu⟩
  let b : ℕ := 2^64
  have hba : (b^p)^u = 2^a := by
    change ((2^64)^p)^u = (2:ℕ)^a
    rw [← pow_mul, ← pow_mul, ← hu]
    congr 1
    omega
  have layer : b^p + 1 ∣ 2^a+1 := hba ▸ odd_add_dvd (x := b^p) huodd
  obtain ⟨c, hc⟩ := odd_add_dvd (x := b) hpodd
  have hb : 1 < b := by decide
  have hlt : b < b^p := by
    simpa using (pow_lt_pow_right₀ hb hp.one_lt : b^1 < b^p)
  have hcgt : 1 < c := by
    by_contra! small
    have := Nat.mul_le_mul_left (b+1) small
    simp only [mul_one] at this
    omega
  let q := c.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have hqc : q ∣ c := Nat.minFac_dvd c
  have hqpow : q ∣ b^p+1 := hc ▸ hqc.trans (dvd_mul_left _ _)
  have hqa := hqpow.trans layer
  have hq2 : q ≠ 2 := by
    rintro eq
    have two : 2 ∣ b^p := (by decide : 2 ∣ b).trans (dvd_pow_self b hp.ne_zero)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right two).mp (eq ▸ hqpow))
  have hnew : ¬ q ∣ b+1 := by
    intro old
    have val := quotient_valuation hq (hq.odd_of_ne_two hq2) hpodd old hc.symm
    have pos := one_le_padicValNat_of_dvd (by omega : c ≠ 0) hqc
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (dvd_of_one_le_padicValNat (show 1 ≤ padicValNat q p by omega))
    exact miss (eq ▸ hqa)
  let x := (b : ZMod q)
  have hv : x^p = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hqpow
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hone : (-x)^p = 1 := by rw [hpodd.neg_pow, hv, neg_neg]
  have ord : orderOf (-x) = p := by
    apply orderOf_eq_prime hone
    intro he
    apply hnew
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change x + 1 = 0
    rw [← he, add_neg_cancel]
  have hnz : -x ≠ 0 := by
    intro eq
    rw [eq, zero_pow hp.ne_zero] at hone
    exact zero_ne_one hone
  have he : a = 2^6 * (a/64) := by omega
  have h256 := seed_prime_dvd_sub_one (t := 6) hq hq2 (by decide) (he ▸ hqa)
  change 256 ∣ q - 1 at h256
  have hqpos := hq.pos
  refine ⟨q, hq, hqa, by omega, ?_, ord ▸ ZMod.orderOf_dvd_card_sub_one hnz⟩
  simpa [x, b] using ord

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3.H1 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max C (2*D), ?_⟩
  intro n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid fixed p pm miss
  obtain ⟨q, hq, bin, modq, ord, div⟩ := prime_order_witness mid pm miss
  have cap := (shared_factors hn mem size upper h5 mid fixed).1
  have pp := Nat.prime_of_mem_primeFactors pm
  have qpos := hq.two_le
  have ple := Nat.le_of_dvd (show 0 < q-1 by clear * - qpos; omega) div
  by_cases rep : q ∈ S
  · have bd := hC n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223
      mid fixed cap q rep bin modq
    rw [ord] at bd
    exact (ple.trans (Nat.sub_le q 1)).trans ((bd pp miss).trans (le_max_left ..))
  · have two : 2 ∣ n := dvd_of_one_le_padicValNat (by clear * - mid; omega)
    obtain ⟨_, minS, K, K', P, hP, hK, _, balance, hmem⟩ := core_setup hn mem size upper two
    obtain ⟨_, seed, uniqueP, _⟩ := facts hP hK balance
    have qP := seed q hq (by clear * - modq; omega) rep bin
    have five := (hmem 5).mpr ⟨by decide, by decide, h5, big_notMem minS (by decide)⟩
    have res3 : q % 3 = 1 := by
      have n3 : ¬ 3 ∣ q := by
        intro hd
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
        clear * - eq modq
        omega
      by_contra bad
      have eq := uniqueP 3 Nat.prime_three (by decide) (big_notMem minS (by decide))
        q qP 5 five (by clear * - n3 bad; omega) (by decide)
      clear * - eq modq
      omega
    have qn := ((hmem q).mp qP).2.2.1
    have simple : n.factorization q = 1 := by
      have pos := hq.factorization_pos_of_dvd hn.2.ne' qn
      have no : ¬ 2 ≤ n.factorization q := fun h => rep ((mem q).mpr
        ⟨hq, by clear * - modq; omega, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
      clear * - pos no
      omega
    let d := (q+1)/2
    have eqd : q+1 = 2*d := by clear * - modq; dsimp [d]; omega
    have dm : d % 384 = 1 := by
      clear * - modq res3 eqd
      have h : 256 * 3 ∣ q-1 := (by decide : Nat.Coprime 256 3).mul_dvd_of_dvd_of_dvd
        (by omega) (by omega)
      omega
    have qm := Nat.mem_primeFactors.mpr ⟨hq, qn, hn.2.ne'⟩
    have fac := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) qm
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, simple, pow_one, add_comm, eqd] at fac
    have dn : d ∣ n := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)) fac
    have bd := hD n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223
      mid fixed cap d q dn dm eqd hq simple bin
    rw [ord] at bd
    have bound := bd pp miss
    apply le_trans _ (le_max_right ..)
    clear * - bound eqd ple
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1
