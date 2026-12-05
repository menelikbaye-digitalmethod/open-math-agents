import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1_H2_R2

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R2.H3 (credit there: @cristian-frunze, PR #68640); same statement.
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3.R1.H2.R2.H3: for a unitary perfect n whose odd part is not
-- squarefree, split the odd primes of n into P (exponent 1) and Q (exponent at least 2).
-- Card bound: the 2-adic valuation of prod (1 + p^(a_p)) = 2n gives
--   sum over P of v2(p + 1) + sum over Q of v2(1 + q^e) = v2(n) + 1,
-- and v2(p + 1) >= 1 + [p = 3 mod 4] + [p = 7 mod 8], v2(1 + q^e) >= 1.
-- Product bound: (1 + 2^a) * X * prod_P (p + 1) = 2 * 2^a * Y * prod_P p with X = prod_Q (1 + q^e) >= Y = prod_Q q^e,
-- so prod_P (p + 1) >= 2 prod_P p would make the left side exceed the right.
-- Ported from desk-3 (our fleet lane, Cristian Frunze account) accepted proof of the identical H3 of the sibling
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2 (file proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H3.lean,
-- PR 68418); only the reduction name changes. Its valuation split is adapted from the merged
-- proofs/Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H1.lean (DPS0340). Engines: prod_eq_two_mul,
-- two_dvd_of_isUnitaryPerfect and prod_primeFactors_pow_self of reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean.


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

namespace Desk2R62953H3

open T4Pre
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect prod_primeFactors_pow_self)

theorem v2_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + (if p % 4 = 3 then 1 else 0) + (if p % 8 = 7 then 1 else 0) ≤ (p + 1).factorization 2 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have key : ∀ k, 2 ^ k ∣ p + 1 → k ≤ (p + 1).factorization 2 := fun k hk =>
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hk
  by_cases h8 : p % 8 = 7
  · have h4 : p % 4 = 3 := by omega
    rw [if_pos h4, if_pos h8]
    exact key 3 (Nat.dvd_of_mod_eq_zero (by norm_num; omega))
  · rw [if_neg h8]
    by_cases h4 : p % 4 = 3
    · rw [if_pos h4]; exact key 2 (Nat.dvd_of_mod_eq_zero (by norm_num; omega))
    · rw [if_neg h4]; exact key 1 (Nat.dvd_of_mod_eq_zero (by norm_num; omega))

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1_H2_R2.H3 := by
  intro n hn hnsq
  dsimp only
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hPdef
  set Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hQdef
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp (two_dvd_of_isUnitaryPerfect hn)
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = Q ∪ P := by
    ext p
    simp only [P, Q, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Q P := Finset.disjoint_left.mpr fun p hpQ hpP =>
    (Finset.mem_filter.mp hpQ).2.2 (Finset.mem_filter.mp hpP).2.2
  refine ⟨?_, ?_⟩
  · have hv := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul hn)
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hv
    have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
    rw [hodd2, zero_add, hodd_part, Finset.sum_union hdisj] at hv
    have hP_eq : ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ P, (p + 1).factorization 2 :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
    rw [hP_eq] at hv
    have hPb : (P.filter (fun p => p % 8 = 7)).card + (P.filter (fun p => p % 4 = 3)).card +
        P.card ≤ ∑ p ∈ P, (p + 1).factorization 2 := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      have := v2_lower (Nat.prime_of_mem_primeFactors hpf) hp2
      omega
    have hQb : Q.card ≤ ∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hpf, hq2, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hq2).pow
        (n := n.factorization q)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    omega
  · have hprod := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisj] at hprod
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisj] at hself
    have hP1 : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
    have hP2 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hP1] at hprod
    rw [hP2] at hself
    have hQle : ∏ q ∈ Q, q ^ n.factorization q ≤ ∏ q ∈ Q, (1 + q ^ n.factorization q) :=
      Finset.prod_le_prod' fun q _ => by omega
    have hBpos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hYpos : 0 < ∏ q ∈ Q, q ^ n.factorization q := Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
    set A := ∏ p ∈ P, (p + 1)
    set B := ∏ p ∈ P, p
    set X := ∏ q ∈ Q, (1 + q ^ n.factorization q)
    set Y := ∏ q ∈ Q, q ^ n.factorization q
    set t := 2 ^ n.factorization 2
    by_contra hge
    rw [not_lt] at hge
    have h1 : (1 + t) * X * (2 * B) ≤ (1 + t) * X * A := Nat.mul_le_mul_left _ hge
    have h2 : (1 + t) * Y * (2 * B) ≤ (1 + t) * X * (2 * B) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQle)
    have h3 : (1 + t) * Y * (2 * B) = 2 * (t * (Y * B)) + 2 * (Y * B) := by ring
    have h4 : (1 + t) * X * A = (1 + t) * (X * A) := by ring
    have h5 : 0 < Y * B := Nat.mul_pos hYpos hBpos
    omega

end Desk2R62953H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1_H2_R2.H3 :=
  Desk2R62953H3.h3
