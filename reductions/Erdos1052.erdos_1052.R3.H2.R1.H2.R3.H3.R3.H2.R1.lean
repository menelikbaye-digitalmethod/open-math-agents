import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3

-- Nontrivial 3-stage structural reduction of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2
-- Credit: @tsik2011-dev
-- Proves unconditionally the multiplicative unitary-divisor product equation, forced evenness
-- and stripped odd-part balance for >= 10 distinct prime factors, and reduces the target to:
--   H1: Exact 2-adic shift-valuation sum and 3-mod-4 odd-exponent double-budget bound (implying v_2(n) >= 8).
--   H2: Odd-part divisibility by 2^a + 1, Fermat factor divisibility, and 2-adic order congruence on seed primes.
--   H3: Enriched >= 10-prime-factor core carrying all derived invariants on n.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1

open scoped BigOperators

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem odd_part_balance_of_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) = n / 2 ^ padicValNat 2 n ∧
    2 ^ padicValNat 2 n ∣ n ∧
    (2 ^ padicValNat 2 n + 1) *
        (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) =
      2 ^ (padicValNat 2 n + 1) *
        (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hprod := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase _ _ h2mem, ha_eq] at hprod hself
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := ⟨_, hself.symm⟩
  have hdiv : (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) = n / 2 ^ padicValNat 2 n := by
    refine (Nat.div_eq_of_eq_mul_right (by positivity : 0 < 2 ^ padicValNat 2 n) ?_).symm
    linarith
  refine ⟨hdiv, h2pow_dvd, ?_⟩
  rw [pow_succ', mul_assoc, hself, ← hprod]
  ring

theorem odd_part_balance_of_card_ge_ten {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : 10 ≤ n.primeFactors.card) :
    1 ≤ padicValNat 2 n ∧
    9 ≤ (n.primeFactors.erase 2).card ∧
    (2 ^ padicValNat 2 n + 1) *
        (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) =
      2 ^ (padicValNat 2 n + 1) *
        (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2not
    have h2ndvd : ¬ 2 ∣ n := fun hd2 => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hn0⟩)
    have hdvd_prod : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const 2]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun e => h2not (e ▸ hp)
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    rw [hprod] at hdvd_prod
    have h4 : 2 * 2 ∣ 2 * n :=
      (show 2 * 2 = 2 ^ 2 by norm_num) ▸ (pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans hdvd_prod
    exact h2ndvd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4)
  have ha_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hpos_fac : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2mem)
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hcard9 : 9 ≤ (n.primeFactors.erase 2).card := by
    have := Finset.card_erase_add_one h2mem
    omega
  exact ⟨ha1, hcard9, (odd_part_balance_of_pos hn ha1).2.2⟩

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1) ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter
        (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 ∧
    ∀ r : ℕ, r.Prime → r ∣ 2 ^ padicValNat 2 n + 1 →
      r ∈ n.primeFactors.erase 2 ∧
      2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    10 ≤ n.primeFactors.card →
    8 ≤ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1) *
        (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) =
      2 ^ (padicValNat 2 n + 1) *
        (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card +
        ((n.primeFactors.erase 2).filter
          (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ r : ℕ, r.Prime → r ∣ 2 ^ padicValNat 2 n + 1 →
      r ∈ n.primeFactors.erase 2 ∧
      2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1) →
    padicValNat 2 n ≤ B

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, fun n hn hc => ?_⟩
  obtain ⟨ha1, hcard9, hbal⟩ := odd_part_balance_of_card_ge_ten hn hc
  obtain ⟨hsum2, hmod4⟩ := h1 n hn ha1
  have ha8 : 8 ≤ padicValNat 2 n := by omega
  obtain ⟨hdvd_odd, hfermat, hseed⟩ := h2 n hn ha1
  exact hB n hn hc ha8 hbal hsum2 hmod4 hdvd_odd hfermat hseed

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1
