import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R41.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R3.H3.R41
-- Credit: @Hankyone
--
-- A unitary perfect number n prime to 3 has an even exponent a >= 50 of 2, and all its odd
-- prime powers are 1 modulo 3 (a weak form of a theorem of Frei, 1978).
--   * a is even: for odd a, 3 divides 2^a + 1, which divides n.
--   * an odd prime power q of n is not 2 modulo 3: otherwise 3 divides 1 + q, a factor of
--     prod (1 + q) = 2 n.
--   * a >= 50: the odd prime powers of n are at most a + 1 distinct numbers congruent to 1
--     modulo 6 and at least 7, so the product of 1 + 1/q over them is at most the product over
--     7, 13, 19, ... with as many terms.  It must equal 2^(a+1) / (2^a + 1).  Twelve terms stay
--     below 8/5 (so a >= 12) and fifty terms stay below 2^13 / (2^12 + 1) (so a >= 50).
--
-- The lemmas from mem_udiv to card_odd_primeFactors_le are copied from the merged reduction
-- reductions/Erdos1052.erdos_1052.R1.lean by @adammcarter, and one_le_padicValNat_two from the
-- merged reduction reductions/Erdos1052.erdos_1052.R1.H2.R3.lean by @DPS0340.  The rest is new.

namespace OMA.E1052R6H1

-- Membership in the set of all unitary divisors of n (n itself included).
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

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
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

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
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

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

-- A unitary perfect n has at most v_2(n) + 1 odd prime factors.
theorem card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

/-- Subbarao–Warren (1966), Theorem 1: every unitary perfect number is even. -/
theorem one_le_padicValNat_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra hlt
  have ha0 : padicValNat 2 n = 0 := by omega
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot2 : ¬ 2 ∣ n := by
    rcases (padicValNat.eq_zero_iff (p := 2) (n := n)).mp ha0 with h21 | h0 | hnd
    · norm_num at h21
    · exact absurd h0 hn0
    · exact hnd
  have h2notmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    rintro hp rfl
    exact h2notmem hp
  have hcard : n.primeFactors.card ≤ 1 := by
    have hc := card_odd_primeFactors_le h
    rw [hfilt, ha0] at hc
    exact hc
  have hbal := prod_eq_two_mul h
  interval_cases hkc : n.primeFactors.card
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hkc
    rw [hemp, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hkc
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hkc

/-- Subbarao and Warren: `2 ^ a + 1` divides a unitary perfect number whose exponent of `2` is
`a`. -/
lemma two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have hpos : 0 < n := hn.2
  have ha1 := one_le_padicValNat_two hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, add_comm]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  exact (Nat.Coprime.symm (Nat.coprime_two_left.mpr hodd)).dvd_of_dvd_mul_left hdvd

lemma two_pow_mod_three_of_odd {a : ℕ} (h : Odd a) : 2 ^ a % 3 = 2 := by
  obtain ⟨k, rfl⟩ := h
  have h4 : (2 ^ 2) ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [pow_succ, pow_mul, Nat.mul_mod, h4]

/-- Distinct numbers `≡ 1 (mod 6)`, all at least `7`, are termwise at least `7, 13, 19, ...`. -/
lemma prod_le_prod_range (T : Finset ℕ) (hT : ∀ q ∈ T, q % 6 = 1 ∧ 7 ≤ q) :
    ∏ q ∈ T, (1 + 1 / (q : ℚ)) ≤
      ∏ i ∈ Finset.range T.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha_notin : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨ha6, ha7⟩ := hT a (Finset.mem_insert_self a s)
    have hcard : s.card ≤ (Finset.range ((a - 7) / 6)).card := by
      apply Finset.card_le_card_of_injOn (fun q => (q - 7) / 6)
      · intro q hq
        have hq' := hs q hq
        have hqa := hlt q hq
        simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range]
        omega
      · intro q hq q' hq' heq
        have h1 := hs q hq
        have h2 := hs q' hq'
        have heq' : (q - 7) / 6 = (q' - 7) / 6 := heq
        omega
    rw [Finset.card_range] at hcard
    have hale : 6 * s.card + 7 ≤ a := by omega
    rw [Finset.prod_insert ha_notin, Finset.card_insert_of_notMem ha_notin,
      Finset.prod_range_succ]
    have h1 : (1 : ℚ) + 1 / (a : ℚ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < ((6 * s.card + 7 : ℕ) : ℚ) := by positivity
      have hle : ((6 * s.card + 7 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast hale
      have := one_div_le_one_div_of_le hpos hle
      linarith
    have h0 : (0 : ℚ) ≤ ∏ q ∈ s, (1 + 1 / (q : ℚ)) :=
      Finset.prod_nonneg fun q _ => by positivity
    calc (1 + 1 / (a : ℚ)) * ∏ q ∈ s, (1 + 1 / (q : ℚ))
        ≤ (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) *
            ∏ i ∈ Finset.range s.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) :=
          mul_le_mul h1 (ih hs) h0 (by positivity)
      _ = _ := mul_comm _ _

lemma prod_range_mono {k K : ℕ} (h : k ≤ K) :
    ∏ i ∈ Finset.range k, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) ≤
      ∏ i ∈ Finset.range K, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h)
  · intro i _
    positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / ((6 * i + 7 : ℕ) : ℚ) := by positivity
    linarith

lemma prod_twelve :
    ∏ i ∈ Finset.range 12, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) < 8 / 5 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

lemma prod_fifty :
    ∏ i ∈ Finset.range 50, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ)) < 8192 / 4097 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- The abundancy identity for the odd prime powers of a unitary perfect number. -/
lemma odd_abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
  have hpos : 0 < n := hn.2
  have ha1 := one_le_padicValNat_two hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hself
  have hB : (0 : ℚ) < ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
    exact_mod_cast this
  have hterm : ∀ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      (((1 + p ^ n.factorization p : ℕ)) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hp0 : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
      have : 0 < p ^ n.factorization p :=
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
      exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hp0.ne', add_comm]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  have hx : (0 : ℚ) < 1 + (2 : ℚ) ^ padicValNat 2 n := by positivity
  rw [div_eq_div_iff hB.ne' hx.ne']
  have e1 : ((1 + 2 ^ padicValNat 2 n : ℕ) : ℚ) *
      ((∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast hbal
  have e2 : ((2 ^ padicValNat 2 n : ℕ) : ℚ) *
      ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast hself
  push_cast at e1 e2 ⊢
  linear_combination e1 - 2 * e2

end OMA.E1052R6H1

open OMA.E1052R6H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R41.H1 := by
  intro n hn h3
  have hpos : 0 < n := hn.2
  have hbal := prod_eq_two_mul hn
  have ha1 := one_le_padicValNat_two hn
  have hseed := two_pow_add_one_dvd hn
  have heven : Even (padicValNat 2 n) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h := two_pow_mod_three_of_odd hodd
    exact h3 ((Nat.dvd_of_mod_eq_zero (by omega)).trans hseed)
  have h3n : ¬ 3 ∣ 2 * n := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · omega
    · exact h3 h
  have hcomp : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
    intro p hp hp2
    have hdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hbal]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rcases (show p ^ n.factorization p % 3 = 0 ∨ p ^ n.factorization p % 3 = 1 ∨
        p ^ n.factorization p % 3 = 2 by omega) with h | h | h
    · exfalso
      have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Nat.dvd_of_mod_eq_zero h)
      exact h3 (h3p.trans (Nat.dvd_of_mem_primeFactors hp))
    · exact h
    · exfalso
      exact h3n ((Nat.dvd_of_mod_eq_zero (by omega)).trans hdvd)
  refine ⟨heven, ?_, hcomp⟩
  by_contra hlt
  have ha49 : padicValNat 2 n ≤ 49 := by omega
  have ha2 : 2 ≤ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := heven
    omega
  -- the odd prime powers of n, as a set of distinct numbers congruent to 1 modulo 6
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors.erase 2 : Finset ℕ) := by
    intro p hp p' hp' heq
    have hpm := Finset.mem_of_mem_erase (Finset.mem_coe.mp hp)
    have hpm' := Finset.mem_of_mem_erase (Finset.mem_coe.mp hp')
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpp' := Nat.prime_of_mem_primeFactors hpm'
    have he : n.factorization p ≠ 0 :=
      (hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne'
    have hd : p ∣ p' ^ n.factorization p' := by
      have h : p ∣ p ^ n.factorization p := dvd_pow_self p he
      have heq' : p ^ n.factorization p = p' ^ n.factorization p' := heq
      rwa [heq'] at h
    exact (Nat.prime_dvd_prime_iff_eq hpp hpp').mp (hpp.dvd_of_dvd_pow hd)
  have hT : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      q % 6 = 1 ∧ 7 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hmod3 := hcomp p hpm hp2
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    obtain ⟨j, hj⟩ := hodd
    have hge : 2 ≤ p ^ n.factorization p := by
      have he : n.factorization p ≠ 0 :=
        (hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne'
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos (by omega)
    show p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p
    constructor <;> omega
  have hcardT : ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ≤
      padicValNat 2 n + 1 := by
    rw [Finset.card_image_of_injOn hinj, ← Finset.filter_ne']
    exact card_odd_primeFactors_le hn
  have hprodT : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
      (1 + 1 / (q : ℚ)) =
      2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
    rw [Finset.prod_image hinj]
    exact odd_abundancy hn
  have hbound := prod_le_prod_range _ hT
  rw [hprodT] at hbound
  have hx : (0 : ℚ) < 1 + (2 : ℚ) ^ padicValNat 2 n := by positivity
  rcases Nat.lt_or_ge (padicValNat 2 n) 12 with hsmall | hbig
  · have h12 := (prod_range_mono (show ((n.primeFactors.erase 2).image
        (fun p => p ^ n.factorization p)).card ≤ 12 by omega)).trans_lt prod_twelve
    have hx4 : (4 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n :=
      calc (4 : ℚ) = 2 ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) ha2
    have hlow : (8 : ℚ) / 5 ≤ 2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
      rw [div_le_div_iff₀ (by norm_num) hx]
      nlinarith
    linarith
  · have h50 := (prod_range_mono (show ((n.primeFactors.erase 2).image
        (fun p => p ^ n.factorization p)).card ≤ 50 by omega)).trans_lt prod_fifty
    have hx12 : (4096 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n :=
      calc (4096 : ℚ) = 2 ^ 12 := by norm_num
        _ ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) hbig
    have hlow : (8192 : ℚ) / 4097 ≤
        2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
      rw [div_le_div_iff₀ (by norm_num) hx]
      nlinarith
    linarith

