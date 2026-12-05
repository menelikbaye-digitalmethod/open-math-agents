import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R3.H2 (credit there: @cristian-frunze, PR #65498); same statement.
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R3.H2 (H2 of #62966; same statement as H2 of #62868)
-- Ported from desk-6's accepted proof of the identical step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R3.H2.
-- For unitary perfect n with a = v2(n): a >= 1, some odd prime factor of n divides 2^a + 1, and every
-- prime q dividing 2^a + 1 has 2^(v2(a)+1) dividing q - 1 (the order of 2^t mod q is 2^(s+1), a = 2^s t).
-- Engines: prod_eq_two_mul and two_dvd_of_isUnitaryPerfect from the merged reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1 (reached through the import chain); the order argument adapts
-- two_pow_succ_dvd_pred by ChristFollower873461 (merged
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H1.lean).


-- Unitary-divisor lemmas inlined from the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1 (not an ancestor of this node).
namespace T4Pre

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

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

end T4Pre

namespace OMA.P_Erdos1052_OrderTwoPowAddOne

/-- An odd prime `q ∣ 2 ^ a + 1` with `a = 2 ^ s * t`, `t` odd, has `2 ^ (s + 1) ∣ q - 1`:
the order of `2 ^ t` modulo `q` is `2 ^ (s + 1)`. The case `t = 1` is `two_pow_succ_dvd_pred` of
ChristFollower873461 (merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R2.H1.lean);
this is that argument with `2` replaced by `2 ^ t`. -/
theorem two_pow_succ_dvd_pred_gen {q s t : ℕ} (hq : q.Prime) (ht : t ≠ 0)
    (h : q ∣ 2 ^ (2 ^ s * t) + 1) : 2 ^ (s + 1) ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have ht0 : 2 ^ s * t ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) ht
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 ht0)).mp h) (by norm_num)
  have h1 : ((2 : ZMod q) ^ t) ^ 2 ^ s = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ s * t) + 1) q).mpr h
    push_cast at h0
    rw [← pow_mul, mul_comm]
    exact eq_neg_of_add_eq_zero_left h0
  have hne2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h0'))
  have hne0 : (2 : ZMod q) ^ t ≠ 0 := pow_ne_zero _ hne2
  have hnot : ¬ ((2 : ZMod q) ^ t) ^ 2 ^ s = 1 := by
    rw [h1]
    intro h11
    apply hne2
    linear_combination (-1 : ZMod q) * h11
  have hfin : ((2 : ZMod q) ^ t) ^ 2 ^ (s + 1) = 1 := by
    rw [pow_succ, pow_mul, h1]
    norm_num
  have hord : orderOf ((2 : ZMod q) ^ t) = 2 ^ (s + 1) := orderOf_eq_prime_pow hnot hfin
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hne0

theorem order_bound {q a : ℕ} (hq : q.Prime) (ha : a ≠ 0) (h : q ∣ 2 ^ a + 1) :
    2 ^ (padicValNat 2 a + 1) ∣ q - 1 ∧ 2 ^ (padicValNat 2 a + 1) + 1 ≤ q := by
  obtain ⟨s, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have ht0 : t ≠ 0 := by rintro rfl; exact absurd ht (by decide)
  have hv : padicValNat 2 (2 ^ s * t) = s := by
    rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) ht0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun h2 => (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h2)),
      add_zero]
  rw [hv]
  have hd := two_pow_succ_dvd_pred_gen hq ht0 h
  refine ⟨hd, ?_⟩
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have := Nat.le_of_dvd hq1 hd
  omega

end OMA.P_Erdos1052_OrderTwoPowAddOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R3.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := T4Pre.two_dvd_of_isUnitaryPerfect hn
  have ha : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn0 h2n
  refine ⟨ha, ?_, fun q hq hqd => OMA.P_Erdos1052_OrderTwoPowAddOne.order_bound hq (by omega) hqd⟩
  have hne1 : 2 ^ padicValNat 2 n + 1 ≠ 1 := by
    have := Nat.one_le_two_pow (n := padicValNat 2 n)
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hqd) (by norm_num)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfac : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← T4Pre.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2mem
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hfac
  have hq2n : q ∣ 2 * n := hqd.trans hfac
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).mp hq2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  exact ⟨q, Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩, hqd⟩

