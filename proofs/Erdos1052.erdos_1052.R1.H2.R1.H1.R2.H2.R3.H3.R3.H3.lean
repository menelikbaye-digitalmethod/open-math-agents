-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R3.H3
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R2.H3.R3.H3)

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R3.H3 (credit there: @cristian-frunze, PR #68592); same statement.
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R2.H3.R3.H3 (reduction head 6106dbf358): for a unitary
-- perfect n whose odd part is not squarefree, with P the odd primes of exponent 1 and Q the odd primes of
-- exponent at least 2: the odd prime count splits as |P| + |Q|, is at most v2(n) + 1, Q is nonempty, and
-- each q^e with q in Q divides (1 + 2^v2(n)) * prod over Q minus q of (1 + r^e_r) * prod over P of (1 + p).
-- The split is a filter partition, the bound is card_odd_primeFactors_le of the R1 reduction, a prime
-- square in the odd part gives an element of Q, and the last claim comes from the balance equation
-- prod (1 + p^e) = 2n (prod_eq_two_mul of the R1 reduction) since q^e is coprime to 1 + q^e.
-- Same proof as our fleet's accepted file for the identical H3 of the R2.H1.R3 reduction (PR 68158).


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

namespace QDiv1052

theorem core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hcard : (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1)
    (h2 : 2 ∣ n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.erase 2).card = P.card + Q.card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧
    (∀ q ∈ Q, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ P, (1 + p))) := by
  intro P Q
  have hn0 : n ≠ 0 := hn.2.ne'
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hE : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) :=
    (Finset.filter_ne' _ _).symm
  have hP : P = (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hQ : Q = (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1) := by
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_erase]
    tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP, hQ]
    exact (Finset.card_filter_add_card_filter_not _).symm
  · rw [hE]
    exact hcard
  · rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨q, hq, hqq⟩ := hnsq
    have hmdvd : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd pow_padicValNat_dvd
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ n / 2 ^ padicValNat 2 n := (Dvd.intro 2 rfl).trans hqq
      rw [← hf2] at h2m
      exact Nat.not_dvd_ordCompl Nat.prime_two hn0 h2m
    have hqn : q ^ 2 ∣ n := by
      rw [sq]
      exact hqq.trans hmdvd
    have hle : 2 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn0).mp hqn
    have hqmem : q ∈ Q := by
      simp only [Q, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hq, (dvd_pow_self q two_ne_zero).trans hqn, hn0⟩, hq2, by omega⟩
    exact Finset.card_pos.mpr ⟨q, hqmem⟩
  · intro q hqQ
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
    have hsplit1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [← Finset.mul_prod_erase _ _ h2mem, hf2]
    have hsplit2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        (∏ p ∈ P, (1 + p)) * ∏ p ∈ Q, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2)
        (fun p => n.factorization p = 1), ← hP, ← hQ]
      congr 1
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp1 : n.factorization p = 1 := by
        simp only [P, Finset.mem_filter] at hp
        exact hp.2.2
      rw [hp1, pow_one]
    have hsplit3 : ∏ p ∈ Q, (1 + p ^ n.factorization p) =
        (1 + q ^ n.factorization q) * ∏ r ∈ Q.erase q, (1 + r ^ n.factorization r) :=
      (Finset.mul_prod_erase _ _ hqQ).symm
    have heq : 2 * n = (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) *
          (∏ p ∈ P, (1 + p))) := by
      rw [← hprod, hsplit1, hsplit2, hsplit3]
      ring
    have hdvd : q ^ n.factorization q ∣ 2 * n :=
      (Nat.ordProj_dvd n q).trans (Dvd.intro_left 2 rfl)
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [Nat.coprime_add_self_right]
      exact Nat.coprime_one_right _
    rw [heq] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd

end QDiv1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3.H3 := by
  intro n hn hnsq
  exact QDiv1052.core n hn (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)
    (T4Pre.two_dvd_of_isUnitaryPerfect hn) hnsq
