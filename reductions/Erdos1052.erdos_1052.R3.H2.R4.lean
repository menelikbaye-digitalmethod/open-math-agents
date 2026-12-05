import OMAReductions.R_Erdos1052_erdos_1052_R3
import Mathlib

/-!
# Fermat-Factor Divisibility and 2-Adic Multiplicative Order Obstruction for Unitary Perfect Numbers

Reduces `Erdos1052.erdos_1052.R3.H2` (boundedness of `padicValNat 2 n` on unitary perfect
numbers) via three unconditional number-theoretic theorems proved in `main`, completely
independent of small-prime-count classification (`R1`), prime-count tradeoff (`R2`), and
mod-4 exponent splitting (`R3`):

1. **Unitary Euler product (`unitary_euler_product`)**: For every positive integer `n`, the
   sum of all unitary divisors of `n` equals `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)`.
   Hence every unitary perfect number satisfies `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
2. **Parity of unitary perfect numbers (`unitary_perfect_even`)**: Every unitary perfect
   number `n` is even (`1 ≤ padicValNat 2 n`, equivalently `2 ∈ n.primeFactors`).
3. **Fermat-factor divisibility (`fermat_factor_dvd_unitary_perfect`)**: Setting
   `a = padicValNat 2 n ≥ 1`, the odd Fermat-type factor `1 + 2 ^ a` divides `n`, and every
   prime factor `q ∈ (1 + 2 ^ a).primeFactors` is an odd prime dividing `n`.

This splits `Erdos1052.erdos_1052.R3.H2` cleanly into:
- `H1`: The exact Fermat-factor multiplicative-order congruence theorem: for every `a ≥ 1`
  and every prime `q ∣ 1 + 2 ^ a`, `2 ^ (a.factorization 2 + 1) ∣ q - 1`.
- `H2`: Boundedness of `padicValNat 2 n` among even unitary perfect numbers `n` carrying
  the odd Fermat factor `1 + 2 ^ a ∣ n` and the prime-factor congruence
  `2 ^ (a.factorization 2 + 1) ∣ q - 1` for every `q ∈ (1 + 2 ^ a).primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4

open Finset
open scoped BigOperators

/-- Fermat-factor multiplicative-order congruence theorem: for every `a ≥ 1` and every prime
`q` dividing `1 + 2 ^ a`, we have `2 ^ (a.factorization 2 + 1) ∣ q - 1`. -/
def H1 : Prop :=
  ∀ (a q : ℕ), 1 ≤ a → q.Prime → q ∣ 1 + 2 ^ a →
    2 ^ (a.factorization 2 + 1) ∣ q - 1

/-- Uniform bound on `padicValNat 2 n` among unitary perfect numbers equipped with their
Fermat-factor divisibility `1 + 2 ^ a ∣ n` and order congruence `2 ^ (v_2(a) + 1) ∣ q - 1`
on every prime factor `q ∣ 1 + 2 ^ a`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    1 ≤ a → 1 + 2 ^ a ∣ n →
    (∀ q ∈ (1 + 2 ^ a).primeFactors,
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ 2 ^ (a.factorization 2 + 1) ∣ q - 1) →
    a ≤ A

/-- Multiplicativity of the unitary divisor sum on coprime factors `u` and `v`. -/
lemma unitary_sum_mul_of_coprime {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v) :
    ∑ d ∈ (Finset.Icc 1 (u * v)).filter (fun d => d ∣ u * v ∧ d.Coprime (u * v / d)), d =
      (∑ a ∈ (Finset.Icc 1 u).filter (fun a => a ∣ u ∧ a.Coprime (u / a)), a) *
      (∑ b ∈ (Finset.Icc 1 v).filter (fun b => b ∣ v ∧ b.Coprime (v / b)), b) := by
  let Su := (Finset.Icc 1 u).filter (fun a => a ∣ u ∧ a.Coprime (u / a))
  let Sv := (Finset.Icc 1 v).filter (fun b => b ∣ v ∧ b.Coprime (v / b))
  let Suv := (Finset.Icc 1 (u * v)).filter (fun d => d ∣ u * v ∧ d.Coprime (u * v / d))
  change ∑ d ∈ Suv, d = (∑ a ∈ Su, a) * (∑ b ∈ Sv, b)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨haI, ha_dvd, ha_cop⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hb_dvd, hb_cop⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha1, hau⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hb1, hbv⟩ := Finset.mem_Icc.mp hbI
    have hab_dvd : a * b ∣ u * v := mul_dvd_mul ha_dvd hb_dvd
    have hdiv_eq : u * v / (a * b) = (u / a) * (v / b) := by
      have ha' : a * (u / a) = u := Nat.mul_div_cancel' ha_dvd
      have hb' : b * (v / b) = v := Nat.mul_div_cancel' hb_dvd
      have hmul : (a * b) * ((u / a) * (v / b)) = u * v := by
        calc
          (a * b) * ((u / a) * (v / b)) = (a * (u / a)) * (b * (v / b)) := by ring
          _ = u * v := by rw [ha', hb']
      rw [← hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))]
    have hcop_ab : (a * b).Coprime ((u / a) * (v / b)) := by
      have hcop_avb : a.Coprime (v / b) :=
        hcop.coprime_dvd_left ha_dvd |>.coprime_dvd_right (Nat.div_dvd_of_dvd hb_dvd)
      have hcop_bua : b.Coprime (u / a) :=
        hcop.symm.coprime_dvd_left hb_dvd |>.coprime_dvd_right (Nat.div_dvd_of_dvd ha_dvd)
      exact (ha_cop.mul_right hcop_avb).mul_left (hcop_bua.mul_right hb_cop)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega),
      Nat.mul_le_mul hau hbv⟩, hab_dvd, hdiv_eq ▸ hcop_ab⟩
  · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp h1
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp h2
    have hd1 : a1 ∣ u := (Finset.mem_filter.mp ha1).2.1
    have hd2 : a2 ∣ u := (Finset.mem_filter.mp ha2).2.1
    have hdb1 : b1 ∣ v := (Finset.mem_filter.mp hb1).2.1
    have hdb2 : b2 ∣ v := (Finset.mem_filter.mp hb2).2.1
    have h12 : a1 ∣ a2 := (hcop.coprime_dvd_left hd1 |>.coprime_dvd_right hdb2).dvd_of_dvd_mul_right
      ⟨b1, by linarith⟩
    have h21 : a2 ∣ a1 := (hcop.coprime_dvd_left hd2 |>.coprime_dvd_right hdb1).dvd_of_dvd_mul_right
      ⟨b2, by linarith⟩
    have ha_eq : a1 = a2 := Nat.dvd_antisymm h12 h21
    have ha1_pos : 0 < a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).1
    have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos (by rw [← ha_eq] at heq; exact heq)
    exact Prod.ext ha_eq hb_eq
  · intro d hd
    obtain ⟨hdI, hd_dvd, hd_cop⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hdI
    let a := Nat.gcd d u
    let b := Nat.gcd d v
    have hab_eq : a * b = d := by
      have h1 : Nat.gcd d (u * v) = a * b := Nat.Coprime.gcd_mul d hcop
      rw [Nat.gcd_eq_left hd_dvd] at h1
      exact h1.symm
    have ha_dvd : a ∣ u := Nat.gcd_dvd_right d u
    have hb_dvd : b ∣ v := Nat.gcd_dvd_right d v
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d u) (by omega)
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d v) (by omega)
    have hdiv_eq : u * v / d = (u / a) * (v / b) := by
      have ha' : a * (u / a) = u := Nat.mul_div_cancel' ha_dvd
      have hb' : b * (v / b) = v := Nat.mul_div_cancel' hb_dvd
      have hmul : d * ((u / a) * (v / b)) = u * v := by
        calc
          d * ((u / a) * (v / b)) = (a * b) * ((u / a) * (v / b)) := by rw [hab_eq]
          _ = (a * (u / a)) * (b * (v / b)) := by ring
          _ = u * v := by rw [ha', hb']
      rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv_eq, ← hab_eq] at hd_cop
    have ha_cop : a.Coprime (u / a) :=
      (hd_cop.coprime_dvd_left (dvd_mul_right a b)).coprime_dvd_right (dvd_mul_right (u / a) (v / b))
    have hb_cop : b.Coprime (v / b) :=
      (hd_cop.coprime_dvd_left (dvd_mul_left b a)).coprime_dvd_right (dvd_mul_left (v / b) (u / a))
    refine ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, hab_eq⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_of_dvd hu ha_dvd⟩, ha_dvd, ha_cop⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, Nat.le_of_dvd hv hb_dvd⟩, hb_dvd, hb_cop⟩

/-- Unitary divisor sum of a prime power `p ^ e` (`e ≥ 1`) equals `1 + p ^ e`. -/
lemma unitary_sum_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ∑ d ∈ (Finset.Icc 1 (p ^ e)).filter (fun d => d ∣ p ^ e ∧ d.Coprime (p ^ e / d)), d =
      1 + p ^ e := by
  have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hset : (Finset.Icc 1 (p ^ e)).filter (fun d => d ∣ p ^ e ∧ d.Coprime (p ^ e / d)) =
      {1, p ^ e} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, hdvd, hcop⟩
      obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      by_cases hk0 : k = 0
      · left; simp [hk0]
      · by_cases hke : k = e
        · right; simp [hke]
        · exfalso
          have hdiv : p ^ e / p ^ k = p ^ (e - k) := Nat.pow_div hk_le hp.pos
          rw [hdiv] at hcop
          have hp1 : p ∣ p ^ k := dvd_pow_self p hk0
          have hp2 : p ∣ p ^ (e - k) := dvd_pow_self p (by omega)
          have h1 : p ∣ 1 := by
            have := Nat.dvd_gcd hp1 hp2
            rwa [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one h1
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, hpe_gt1.le⟩, one_dvd _, Nat.coprime_one_left _⟩
      · refine ⟨⟨hpe_gt1.le, le_rfl⟩, dvd_refl _, ?_⟩
        rw [Nat.div_self (pow_pos hp.pos e)]
        exact Nat.coprime_one_right _
  rw [hset, Finset.sum_pair (ne_of_lt hpe_gt1)]

/-- Unitary Euler product identity: for every `n > 0`, the sum of all unitary divisors of `n`
equals `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)`. -/
theorem unitary_euler_product : ∀ n : ℕ, 0 < n →
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      have hset : (Finset.Icc 1 1).filter (fun d => d ∣ 1 ∧ d.Coprime (1 / d)) = {1} := by decide
      rw [hset]
      simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      let e := n.factorization p
      have he : 1 ≤ e := by
        have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem))
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ e
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hn_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hn_eq
        omega
      have hp_not_dvd_m : ¬ (p ∣ m) := by
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [← hn_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpm
        have hle := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpe1
        dsimp only [e] at hle
        omega
      have hcop : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left e
      have hm_lt : m < n := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc
          m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm_pos
          _ = n := hn_eq
      rw [← hn_eq, unitary_sum_mul_of_coprime hpe_pos hm_pos hcop,
        unitary_sum_prime_pow hp he, ih m hm_lt hm_pos]
      have hpf : (p ^ e * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hpe_pos.ne' hm_pos.ne', Nat.primeFactors_pow p (by omega),
          hp.primeFactors, Finset.singleton_union]
      have hp_not_m : p ∉ m.primeFactors := fun h =>
        hp_not_dvd_m (Nat.mem_primeFactors.mp h).2.1
      rw [hpf, Finset.prod_insert hp_not_m]
      have hfac_p : (p ^ e * m).factorization p = e := by rw [hn_eq]
      rw [hfac_p]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun h => hp_not_m (h ▸ hq)
      have hqP : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hqfac : (p ^ e * m).factorization q = m.factorization q := by
        have hq_not_p : ¬ (q ∣ p) := fun hdvd => hqp ((Nat.prime_dvd_prime_iff_eq hqP hp).mp hdvd)
        rw [Nat.factorization_mul hpe_pos.ne' hm_pos.ne', Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hq_not_p, mul_zero, zero_add]
      rw [hqfac]

/-- Balance equation for every unitary perfect number:
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. -/
theorem unitary_perfect_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hunion :
      (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, hle⟩, hdvd, hcop⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨h1, by omega⟩, hdvd, hcop⟩
    · rintro (hdn | ⟨⟨h1, hlt⟩, hdvd, hcop⟩)
      · subst hdn
        refine ⟨⟨hpos, le_rfl⟩, dvd_refl _, ?_⟩
        rw [Nat.div_self hpos]
        exact Nat.coprime_one_right _
      · exact ⟨⟨h1, le_of_lt hlt⟩, hdvd, hcop⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [← unitary_euler_product n hpos, hunion, Finset.sum_insert hnot, hn.1]
  ring

/-- Every unitary perfect number is even (`1 ≤ padicValNat 2 n`). -/
theorem unitary_perfect_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal := unitary_perfect_balance hn
  by_contra h0
  have hv0 : padicValNat 2 n = 0 := by omega
  have h2ndvd : ¬ (2 ∣ n) := by
    intro h2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := one_le_padicValNat_of_dvd hpos.ne' h2
    omega
  have hall_even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have hp_odd : Odd p := hpP.odd_of_ne_two hp2
    have hpow_odd : Odd (p ^ n.factorization p) := hp_odd.pow
    obtain ⟨t, ht⟩ := hpow_odd
    exact ⟨t + 1, by omega⟩
  have h2pow : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
            Finset.prod_dvd_prod_of_dvd _ _ hall_even
  rw [hbal] at h2pow
  have hcard_le1 : n.primeFactors.card ≤ 1 := by
    by_contra hge2
    have h4 : 4 ∣ 2 * n := by
      have : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
      exact this.trans h2pow
    obtain ⟨k, hk⟩ := h4
    exact h2ndvd ⟨k, by omega⟩
  interval_cases hc : n.primeFactors.card
  · have hEmpty : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc
    rw [hEmpty, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
    have hpmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
    have h2le : 2 ≤ n := hpP.two_le.trans (Nat.le_of_dvd hpos (Nat.mem_primeFactors.mp hpmem).2.1)
    have hpe_le : p ^ n.factorization p ≤ n := Nat.le_of_dvd hpos (Nat.ordProj_dvd n p)
    rw [hp_eq, Finset.prod_singleton] at hbal
    omega

/-- Fermat-factor divisibility: for every unitary perfect `n`, `1 + 2 ^ padicValNat 2 n ∣ n`,
and every prime factor of `1 + 2 ^ padicValNat 2 n` is an odd prime factor of `n`. -/
theorem fermat_factor_dvd_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let a := padicValNat 2 n
    1 + 2 ^ a ∣ n ∧ ∀ q ∈ (1 + 2 ^ a).primeFactors, q ∈ n.primeFactors ∧ q ≠ 2 := by
  intro a
  have ha : 1 ≤ a := unitary_perfect_even hn
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_contra hndvd
    have : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    dsimp only [a] at ha
    omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hbal := unitary_perfect_balance hn
  have hdvd2n : 1 + 2 ^ a ∣ 2 * n := by
    rw [← hbal, ← hfac2]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hcop2 : (1 + 2 ^ a).Coprime 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro h2
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ (1 + 2 ^ a) - 2 ^ a := Nat.dvd_sub h2 hpow
    simp at h1
  have hdvdn : 1 + 2 ^ a ∣ n := hcop2.dvd_of_dvd_mul_left hdvd2n
  refine ⟨hdvdn, fun q hq => ?_⟩
  obtain ⟨hqP, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
  refine ⟨Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd.trans hdvdn, hpos.ne'⟩, ?_⟩
  intro hq2
  subst hq2
  have h1 : 2 ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl 2) hq_dvd
    rw [Nat.gcd_comm, hcop2.gcd_eq_one] at this
    exact this
  omega

/-- Main reduction: Fermat-factor multiplicative-order congruence (`H1`) and Fermat-obstructed
2-adic boundedness (`H2`) imply `OMA.R_Erdos1052_erdos_1052_R3.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn => ?_⟩
  have ha := unitary_perfect_even hn
  obtain ⟨hdvd, hprimes⟩ := fermat_factor_dvd_unitary_perfect hn
  refine hA n hn ha hdvd fun q hq => ?_
  obtain ⟨hqn, hq2⟩ := hprimes q hq
  obtain ⟨hqP, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨hqn, hq2, h1 (padicValNat 2 n) q ha hqP hq_dvd⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4
