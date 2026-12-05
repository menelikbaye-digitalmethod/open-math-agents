import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.Fermat

-- Credit: @Rexarrior

/-! Prime-seed contraction for the exponent-eleven case of Erdős Problem 1052. -/

namespace E1052PrimeSeed

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

/-- Remove the simple prime `p = 2^a + 1` and lower the exponent of two by one.
Every other prime exponent is unchanged. -/
theorem contract {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 < padicValNat 2 n) (hp : p.Prime)
    (hseed : p = 2 ^ padicValNat 2 n + 1) (hp1 : n.factorization p = 1) :
    let m := n / (2 * p)
    Erdos1052.IsUnitaryPerfect m ∧
      padicValNat 2 m = padicValNat 2 n - 1 ∧
      m.factorization p = 0 ∧
      (∀ r, r ≠ 2 → r ≠ p → m.factorization r = n.factorization r) := by
  let a := padicValNat 2 n
  let m := n / (2 * p)
  change Erdos1052.IsUnitaryPerfect m ∧ padicValNat 2 m = a - 1 ∧
    m.factorization p = 0 ∧
    (∀ r, r ≠ 2 → r ≠ p → m.factorization r = n.factorization r)
  change p = 2 ^ a + 1 at hseed
  have ha2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h4 : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ a from ha)
  have hp2 : p ≠ 2 := by omega
  have hn0 := h.2.ne'
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hd : 2 * p ∣ n :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).mul_dvd_of_dvd_of_dvd h2n hpn
  have hmul : 2 * p * m = n := Nat.mul_div_cancel' hd
  have hm0 : m ≠ 0 := by
    intro hz
    apply hn0
    simpa [hz] using hmul.symm
  have hd0 : 2 * p ≠ 0 := Nat.mul_ne_zero (by decide) hp.ne_zero
  have hfac (r : ℕ) :
      n.factorization r =
        (if 2 = r then 1 else 0) + (if p = r then 1 else 0) + m.factorization r := by
    rw [← hmul, Nat.factorization_mul hd0 hm0,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hp.ne_zero,
      Nat.prime_two.factorization, hp.factorization]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
  have hm2 : m.factorization 2 = a - 1 := by
    have hf := hfac 2
    simp [hp2] at hf
    omega
  have hmp : m.factorization p = 0 := by
    have hf := hfac p
    simp [hp2.symm] at hf
    omega
  have hsame (r : ℕ) (hr2 : r ≠ 2) (hrp : r ≠ p) :
      m.factorization r = n.factorization r := by
    simpa [hr2.symm, hrp.symm] using (hfac r).symm
  have h2mem : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hm0⟩
  have hpmem : p ∉ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hmp]
    simp
  have hprimes : n.primeFactors = insert p m.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul hd0 hm0,
      Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hp.ne_zero,
      Nat.prime_two.primeFactors, hp.primeFactors, Finset.union_assoc]
    simp only [Finset.singleton_union]
    rw [Finset.insert_comm 2 p, Finset.insert_eq_of_mem h2mem]
  have herase :
      (∏ r ∈ m.primeFactors.erase 2, (1 + r ^ n.factorization r)) =
        ∏ r ∈ m.primeFactors.erase 2, (1 + r ^ m.factorization r) := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [hsame r (Finset.mem_erase.mp hr).1
      (fun he => hpmem (he ▸ Finset.mem_of_mem_erase hr))]
  let R := ∏ r ∈ m.primeFactors.erase 2, (1 + r ^ m.factorization r)
  have hbalance := prod_eq_two_mul h
  rw [hprimes, Finset.prod_insert hpmem, hp1, pow_one,
    ← Finset.mul_prod_erase m.primeFactors _ h2mem, ha2, herase] at hbalance
  change (1 + p) * ((1 + 2 ^ a) * R) = 2 * n at hbalance
  have hstep : a - 1 + 1 = a := by omega
  have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by
    calc
      2 ^ a = 2 ^ (a - 1 + 1) := by rw [hstep]
      _ = _ := pow_succ _ _
  have hid : (1 + p) * ((1 + 2 ^ a) * R) =
      (2 * p) * ((1 + 2 ^ (a - 1)) * R) := by
    rw [hseed, hpow]
    ring
  rw [hid, ← hmul] at hbalance
  have hcancel : (2 * p) * ((1 + 2 ^ (a - 1)) * R) = (2 * p) * (2 * m) := by
    exact hbalance.trans (mul_left_comm 2 (2 * p) m)
  have hprod : (∏ r ∈ m.primeFactors, (1 + r ^ m.factorization r)) = 2 * m := by
    rw [← Finset.mul_prod_erase m.primeFactors _ h2mem, hm2]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) hcancel
  have hs : (∑ r ∈ Erdos1052.properUnitaryDivisors m, r) + m = 2 * m := by
    rw [← sum_udiv_eq_sum_proper_add hm0, sum_udiv_eq_prod hm0]
    exact hprod
  refine ⟨⟨by omega, Nat.pos_of_ne_zero hm0⟩, ?_, hmp, hsame⟩
  rw [← Nat.factorization_def m Nat.prime_two, hm2]

/-- The seed is automatically a simple factor in the exact repeated-prime profile
from the parent reduction. The quotient retains that profile and exponent eleven. -/
theorem contract_three_eleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hthree : n.factorization 3 = 11) (ha : 1 < padicValNat 2 n)
    (hp : (2 ^ padicValNat 2 n + 1).Prime) :
    let m := n / (2 * (2 ^ padicValNat 2 n + 1))
    Erdos1052.IsUnitaryPerfect m ∧
      (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ m ↔ q = 3) ∧
      m.factorization 3 = 11 ∧ padicValNat 2 m = padicValNat 2 n - 1 ∧ m.factorization (2^padicValNat 2 n+1) = 0 := by
  let a := padicValNat 2 n
  let p := 2 ^ a + 1
  let m := n / (2 * p)
  change Erdos1052.IsUnitaryPerfect m ∧
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ m ↔ q = 3) ∧
    m.factorization 3 = 11 ∧ padicValNat 2 m = a - 1 ∧ m.factorization p = 0
  have hp' : p.Prime := hp
  have h4 : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ a from ha)
  have hp2 : p ≠ 2 := by dsimp [p]; omega
  have hp3 : p ≠ 3 := by dsimp [p]; omega
  have hn0 := h.2.ne'
  have h2n : 2 ∣ n :=
    Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def n Nat.prime_two]; omega)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hpd : p ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact dvd_trans (show p ∣ 1 + 2 ^ n.factorization 2 by
      rw [Nat.factorization_def n Nat.prime_two, add_comm])
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2mem)
  have hpn : p ∣ n := ((hp'.dvd_mul.mp hpd).resolve_left fun hd => hp2
    ((Nat.prime_two.dvd_iff_eq hp'.ne_one).mp hd).symm)
  have hpos := hp'.factorization_pos_of_dvd hn0 hpn
  have hp1 : n.factorization p = 1 := by
    by_contra hne
    have hd := (hp'.pow_dvd_iff_le_factorization hn0).2 (show 2 ≤ n.factorization p by omega)
    exact hp3 ((hunique p).mp ⟨hp', hp2, hd⟩)
  obtain ⟨hm, hv, hpGone, hsame⟩ := contract h ha hp' rfl hp1
  have hm3 : m.factorization 3 = 11 :=
    (hsame 3 (by decide) hp3.symm).trans hthree
  have hdm : m ∣ n := Nat.div_dvd_of_dvd
    (((Nat.coprime_primes Nat.prime_two hp').mpr hp2.symm).mul_dvd_of_dvd_of_dvd h2n hpn)
  refine ⟨hm, ?_, hm3, hv, hpGone⟩
  intro q
  constructor
  · rintro ⟨hq, hq2, hd⟩
    exact (hunique q).mp ⟨hq, hq2, hd.trans hdm⟩
  · rintro rfl
    exact ⟨Nat.prime_three, by decide,
      (Nat.prime_three.pow_dvd_iff_le_factorization hm.2.ne').mpr (show 2 ≤ m.factorization 3 by rw [hm3]; decide)⟩

end E1052PrimeSeed

namespace E1052Index
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (odd_mul_two_general three_two_adic_residues)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 (new_e11)

private theorem index_obstruction {j d k b : ℕ}
    (hpos : 0 < k) (hzero : b+1=2^k) (hodd : Odd b)
    (horder : 2^j ≡ 1 [MOD d]) (hbad : b % (2*d) ≠ d) : ¬ j ∣ k := by
  rintro ⟨t,rfl⟩
  have hpow := horder.pow t
  rw [one_pow, ← pow_mul, ← hzero] at hpow
  have hdiv : d ∣ b := by
    simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ b+1)).mp hpow.symm
  obtain ⟨u,hu⟩ := hdiv
  have huodd : Odd u := (Nat.odd_mul.mp (hu ▸ hodd)).2
  obtain ⟨v,hv⟩ := huodd
  have he : b = d + 2*d*v := by rw [hu,hv]; ring
  have hdpos : 0 < d := by
    by_contra! h
    have : d=0 := by omega
    simp [this] at hu
    simp [hu] at hodd
  apply hbad
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem index_restrictions {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (hk : 0<k)
    (hb : padicValNat 2 n + 1 = 2^k) :
    ∀ j ∈ ({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443} : Finset ℕ), ¬ j ∣ k := by
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hi =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hi⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  have ha := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP,E⟩ := kernel_balance_one h h3pf (by decide) hs
  rw [he,ha] at E
  have h0 := odd_mul_two_general (three_two_adic_residues h h3n hs)
  rw [ha] at h0
  have h2 := new_e11 hP E
  have h3 := E1052NewSieve.all_certified hP E
  have ho : Odd (padicValNat 2 n) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ] at hb
    exact Nat.odd_iff.mpr (by omega)
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact index_obstruction hk hb ho (d:=15) (by decide +kernel) (h2 15 (by decide))
  · exact index_obstruction hk hb ho (d:=63) (by decide +kernel) (h0 63 (by decide))
  · exact index_obstruction hk hb ho (d:=33) (by decide +kernel) (h0 33 (by decide))
  · exact index_obstruction hk hb ho (d:=381) (by decide +kernel) (h2 381 (by decide))
  · exact index_obstruction hk hb ho (d:=337) (by decide +kernel) (h2 337 (by decide))
  · exact index_obstruction hk hb ho (d:=69) (by decide +kernel) (h0 69 (by decide))
  · exact index_obstruction hk hb ho (d:=233) (by decide +kernel) (h2 233 (by decide))
  · exact index_obstruction hk hb ho (d:=141) (by decide +kernel) (h0 141 (by decide))
  · exact index_obstruction hk hb ho (d:=881) (by decide +kernel) (h3 881 (by decide))
  · exact index_obstruction hk hb ho (d:=329) (by decide +kernel) (h2 329 (by decide))
  · exact index_obstruction hk hb ho (d:=83) (by decide +kernel) (h0 83 (by decide))
  · exact index_obstruction hk hb ho (d:=911) (by decide +kernel) (h3 911 (by decide))
  · exact index_obstruction hk hb ho (d:=283) (by decide +kernel) (h2 283 (by decide))
  · exact index_obstruction hk hb ho (d:=107) (by decide +kernel) (h2 107 (by decide))
  · exact index_obstruction hk hb ho (d:=937) (by decide +kernel) (h3 937 (by decide))
  · exact index_obstruction hk hb ho (d:=239) (by decide +kernel) (h2 239 (by decide))
  · exact index_obstruction hk hb ho (d:=727) (by decide +kernel) (h3 727 (by decide))
  · exact index_obstruction hk hb ho (d:=263) (by decide +kernel) (h2 263 (by decide))
  · exact index_obstruction hk hb ho (d:=499) (by decide +kernel) (h3 499 (by decide))
  · exact index_obstruction hk hb ho (d:=367) (by decide +kernel) (h2 367 (by decide))
  · exact index_obstruction hk hb ho (d:=971) (by decide +kernel) (h3 971 (by decide))
  · exact index_obstruction hk hb ho (d:=227) (by decide +kernel) (h2 227 (by decide))
  · exact index_obstruction hk hb ho (d:=607) (by decide +kernel) (h3 607 (by decide))
  · exact index_obstruction hk hb ho (d:=751) (by decide +kernel) (h3 751 (by decide))
  · exact index_obstruction hk hb ho (d:=823) (by decide +kernel) (h3 823 (by decide))
  · exact index_obstruction hk hb ho (d:=887) (by decide +kernel) (h3 887 (by decide))
end E1052Index

/- Cancel a distinguished prime factor in the composite even-exponent balance. -/

namespace E1052EvenComposite

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 kernel_balance_one prime_dvd_prime_pow)

theorem composite_of_stripped_balance {a : ℕ} {S : Finset ℕ}
    (ha : 2 ≤ a) (ha_even : a % 2 = 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 8192 * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * 6561 * ∏ p ∈ S, p)
    (hcomp : ¬ (2 ^ a + 1).Prime) :
    ∃ q r, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧ q ∈ S ∧
      q * r = 2 ^ a + 1 ∧ r = (2 ^ a + 1) / q ∧
      1 < r ∧ r % 3 = 1 ∧ r % 4 = 1 ∧ q.Coprime r ∧
      (r ∣ ∏ p ∈ S.erase q, p) ∧
      (2 ^ (a - 1) + (r + 1) / 2) * 8192 * ∏ p ∈ S.erase q, (p + 1) =
        2 ^ ((a - 1) + 1) * 6561 * ∏ p ∈ S.erase q, p := by
  have ha_split : a = a / 2 * 2 := by omega
  have hpow3 : (2 ^ a : ℕ) % 3 = 1 := by
    calc
      (2 ^ a : ℕ) % 3 = (4 ^ (a / 2)) % 3 := by
        conv_lhs => rw [show a = 2 * (a / 2) by omega, pow_mul]
        norm_num
      _ = 1 := by rw [Nat.pow_mod]; norm_num
  have hD3 : (2 ^ a + 1 : ℕ) % 3 = 2 := by
    rw [Nat.add_mod, hpow3]
  have hpow4 : 4 ∣ (2 ^ a : ℕ) := Nat.pow_dvd_pow 2 ha
  have hD4 : (2 ^ a + 1 : ℕ) % 4 = 1 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpow4]
  have hD2 : (2 ^ a + 1 : ℕ) % 2 = 1 := by omega
  obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3 _ hD3
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hqN : q ∉ ({3} : Finset ℕ) := by simp; omega
  have hK : ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := 8) Nat.prime_three
  obtain ⟨_, hseed, _, _, hsquare, _, _, _⟩ := facts hS hK E
  have hqS := hseed q hq hq2 hqN hqd
  let r := (2 ^ a + 1) / q
  have hr : q * r = 2 ^ a + 1 := Nat.mul_div_cancel' hqd
  have hrd : r ∣ (2 ^ a + 1 : ℕ) := ⟨q, hr.symm.trans (mul_comm _ _)⟩
  have hr1 : 1 < r := by
    have hr0 : r ≠ 0 := by
      intro e
      rw [e, mul_zero] at hr
      omega
    have hr_ne_one : r ≠ 1 := by
      intro e
      rw [e, mul_one] at hr
      exact hcomp (hr ▸ hq)
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero hr0) hr_ne_one.symm
  have hr3 : r % 3 = 1 := by
    have hm := congrArg (fun x : ℕ => x % 3) hr
    change (q * r) % 3 = (2 ^ a + 1) % 3 at hm
    rw [Nat.mul_mod, hq3, hD3] at hm
    omega
  have hq4 : q % 4 = 1 := by
    have hd : q ∣ ((2 ^ (a / 2)) ^ (2 ^ 1) + 1 : ℕ) := by
      rw [← pow_mul]
      simpa only [show (2 : ℕ) ^ 1 = 2 by decide, ← ha_split] using hqd
    obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd
    rw [hk]
    omega
  have hr4 : r % 4 = 1 := by
    have hm := congrArg (fun x : ℕ => x % 4) hr
    change (q * r) % 4 = (2 ^ a + 1) % 4 at hm
    rwa [Nat.mul_mod, hq4, hD4, one_mul, Nat.mod_mod] at hm
  have hcop : q.Coprime r := hq.coprime_iff_not_dvd.mpr (by
    intro hd
    apply hsquare q hq hq2 hqN
    rw [← hr]
    exact mul_dvd_mul_left q hd)
  have hc2 : r.Coprime 2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega) |>.symm
  have hc3 : r.Coprime 3 := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega) |>.symm
  have hc : r.Coprime (2 ^ (a + 1) * 6561) :=
    (hc2.pow_right _).mul_right (hc3.pow_right 8)
  rw [← mul_prod_erase S (fun p => p + 1) hqS, ← mul_prod_erase S (fun p => p) hqS] at E
  have hprod : r ∣ ∏ p ∈ S.erase q, p := by
    have hdiv := (hrd.mul_right 8192).mul_right ((q + 1) * ∏ p ∈ S.erase q, (p + 1))
    rw [E] at hdiv
    exact hcop.symm.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left hdiv)
  refine ⟨q, r, hq, hq5, hq3, hqS, hr, rfl, hr1, hr3, hr4, hcop, hprod, ?_⟩
  have hcancel :
      r * (q + 1) * 8192 * ∏ p ∈ S.erase q, (p + 1) =
        2 ^ (a + 1) * 6561 * ∏ p ∈ S.erase q, p := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = (q * r) * 8192 * ((q + 1) * ∏ p ∈ S.erase q, (p + 1)) := by ring
      _ = _ := by rw [hr, E]; ring
  have ha_sub : a - 1 + 1 = a := by omega
  have hpow : (2 : ℕ) ^ a = 2 * 2 ^ (a - 1) := by
    calc
      _ = 2 ^ (a - 1 + 1) := by rw [ha_sub]
      _ = _ := by rw [pow_succ, mul_comm]
  have hshift : r * (q + 1) = 2 * (2 ^ (a - 1) + (r + 1) / 2) := by
    calc
      _ = q * r + r := by ring
      _ = _ := by rw [hr, hpow]; omega
  have hpow' : (2 : ℕ) ^ (a + 1) = 2 * 2 ^ (a - 1 + 1) := by
    rw [ha_sub, pow_succ, mul_comm]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    _ = r * (q + 1) * 8192 * ∏ p ∈ S.erase q, (p + 1) := by rw [hshift]; ring
    _ = _ := by rw [hcancel, hpow']; ring

theorem composite_of_unitary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (ha : 2 ≤ padicValNat 2 n) (ha_even : padicValNat 2 n % 2 = 0)
    (hcomp : ¬ (2 ^ padicValNat 2 n + 1).Prime) :
    let a := padicValNat 2 n
    let S := ((n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))) \
      {7, 17, 67, 83, 331, 661}
    ∃ q r, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧ q ∈ S ∧
      n.factorization q = 1 ∧ q * r = 2 ^ a + 1 ∧ r = (2 ^ a + 1) / q ∧
      1 < r ∧ r % 3 = 1 ∧ r % 4 = 1 ∧ q.Coprime r ∧
      (r ∣ ∏ p ∈ S.erase q, p) ∧
      (2 ^ (a - 1) + (r + 1) / 2) * 8192 * ∏ p ∈ S.erase q, (p + 1) =
        2 ^ ((a - 1) + 1) * 6561 * ∏ p ∈ S.erase q, p := by
  intro a S
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hnot : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hiff p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by decide) hs
  rw [he, ha_eq] at E
  obtain ⟨hstep, _, _, _, _, _, hcore, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  have hF := E1052Strip.forced_fixed hstep hcore
  have E' := E1052Strip.strip_eleven hF E
  obtain ⟨q, r, hq, hq5, hq3, hqS, hr, hrdiv, hr1, hr3, hr4, hcop, hprod, hbal⟩ :=
    composite_of_stripped_balance ha ha_even (S := S)
      (fun p hp => hP p (sdiff_subset hp)) E' hcomp
  have hq' : q ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ)) :=
    sdiff_subset hqS
  have hm := Finset.mem_filter.mp hq'
  have hsimple := hs q (mem_of_mem_erase hm.1) (ne_of_mem_erase hm.1)
    (fun e => hm.2 (by simp [e]))
  exact ⟨q, r, hq, hq5, hq3, hqS, hsimple, hr, hrdiv, hr1, hr3, hr4, hcop, hprod, hbal⟩

end E1052EvenComposite

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3
open Finset

/-- Bound the indices of Fermat primes that can lift an odd-exponent predecessor. -/
def H1 : Prop := ∃ K : ℕ, ∀ k m : ℕ,
    59 < k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p=3) →
    m.factorization 3 = 11 → m.factorization (2^(2^k)+1) = 0 → padicValNat 2 m + 1 = 2^k →
    (∀ j ∈ ({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443} : Finset ℕ), ¬ j ∣ k) →
    k ≤ K

/-- Composite seeds give an odd-exponent equation with a positive cofactor offset. -/
def H2 : Prop := ∃ B : ℕ, ∀ b q r : ℕ, ∀ T : Finset ℕ,
    Odd b → 1000^6 ≤ b → q.Prime → 5 ≤ q → q % 3 = 2 →
    q*r = 2^(b+1)+1 → 1 < r → r % 12 = 1 → q.Coprime r →
    q ∉ ({7,17,67,83,331,661} : Finset ℕ) → q ∉ T → (∀ p ∈ T, p.Prime ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ)) →
    5 ∈ insert q T → (r ∣ ∏ p ∈ T, p) →
    (2^b + (r+1)/2)*8192*∏ p ∈ T, (p+1) = 2^(b+1)*6561*∏ p ∈ T, p →
    b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨K,hK⟩ ⟨B,hB⟩
  refine ⟨max (2^K) (B+1), ?_⟩
  intro n hn hu he _ _ _ hfive hbig _ heven
  let a := padicValNat 2 n
  have ha : 1000^6 < a := hbig
  have hap : 1 < a := by omega
  by_cases hp : (2^a+1).Prime
  · obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega : a ≠ 0) hp
    have hk59 : 59 < k := by
      by_contra! h
      have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [hk] at ha
      omega
    let m := n / (2*(2^a+1))
    obtain ⟨hm,hum,hem,hbm,hgone⟩ := E1052PrimeSeed.contract_three_eleven hn hu he hap hp
    have hpred : padicValNat 2 m + 1 = 2^k := by
      change padicValNat 2 m = a-1 at hbm
      omega
    have hind := E1052Index.index_restrictions hm hum hem (by omega : 0 < k) hpred
    have hbound := hK k m hk59 (hk ▸ hp) hm hum hem (hk ▸ hgone) hpred hind
    exact hk.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) hbound).trans (le_max_left _ _))
  · let S := ((n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))) \
        {7,17,67,83,331,661}
    obtain ⟨q,r,hq,hq5,hq3,hqS,_,hr,_,hr1,hr3,hr4,hcop,hprod,hbal⟩ :=
      E1052EvenComposite.composite_of_unitary hn hu he (by omega : 2 ≤ a) heven hp
    change q ∈ S at hqS
    let T := S.erase q
    have ha' : a-1+1=a := by omega
    have hb : Odd (a-1) := Nat.odd_iff.mpr (by change a % 2 = 0 at heven; omega)
    have hT : ∀ p ∈ T, p.Prime ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ) := by
      intro p hpT
      obtain ⟨hmem,hfixed⟩ := Finset.mem_sdiff.mp (Finset.mem_erase.mp hpT).2
      obtain ⟨hmem,hn3⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hn2,hpf⟩ := Finset.mem_erase.mp hmem
      refine ⟨Nat.prime_of_mem_primeFactors hpf, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfixed hn3 ⊢
      tauto
    have h5S : 5 ∈ S := by
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,hfive,hn.2.ne'⟩⟩, by decide⟩, by decide⟩
    have h5T : 5 ∈ insert q T := by simpa [T,Finset.insert_erase hqS] using h5S
    have hbound := hB (a-1) q r T hb (by omega) hq hq5 hq3 (by simpa only [ha'] using hr)
      hr1 (by omega) hcop (Finset.mem_sdiff.mp hqS).2 (Finset.notMem_erase _ _) hT h5T hprod hbal
    exact (show a ≤ B+1 by omega).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3
