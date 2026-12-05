import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2
import Mathlib

/-!
# Certified repeated-exponent layers for 17 and 257

An odd prime in the class 2 modulo 3 would supply a second copy of the
simple prime 3 after the contribution from 5. Exact modular certificates
force such a prime in the listed layers. The 17 phase also excludes
divisibility of the binary exponent by 17.
-/

-- Credit: @cfopuser
-- Uses: #249233, #40529, #100272

open scoped BigOperators

namespace OMA.Sole257Valuations

theorem odd_valuation_budget {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n) :
    (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p) = n.factorization p := by
  have hnone : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hprod (s : Finset ℕ) :
      (∏ q ∈ s, (1 + q ^ n.factorization q)).factorization p =
        ∑ q ∈ s, (1 + q ^ n.factorization q).factorization p := by
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro q s hq ih
      have hq0 : 1 + q ^ n.factorization q ≠ 0 := by positivity
      have hs0 : ∏ r ∈ s, (1 + r ^ n.factorization r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
      rw [Finset.prod_insert hq, Finset.sum_insert hq, Nat.factorization_mul hq0 hs0,
        Finsupp.add_apply, ih]
  rw [← hprod, hbalance, Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnone, zero_add]

theorem no_two_simple_sources {n p q r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hbalance : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2 * n)
    (he : n.factorization p = 1) (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hqd : p ∣ 1 + q ^ n.factorization q) (hrd : p ∣ 1 + r ^ n.factorization r) : q = r := by
  by_contra hne
  have hsmall : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hq
    · exact hr
  have hsum : ∑ s ∈ ({q, r} : Finset ℕ), (1 + s ^ n.factorization s).factorization p ≤
      ∑ s ∈ n.primeFactors, (1 + s ^ n.factorization s).factorization p :=
    Finset.sum_le_sum_of_subset hsmall
  rw [Finset.sum_pair hne, odd_valuation_budget hn hp hp2 hbalance, he] at hsum
  have hqpos := hp.factorization_pos_of_dvd (by positivity) hqd
  have hrpos := hp.factorization_pos_of_dvd (by positivity) hrd
  omega

theorem odd_source_mem {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hbalance : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2 * n)
    (hq : q ∈ n.primeFactors) (hd : p ∣ 1 + q ^ n.factorization q) : p ∈ n.primeFactors := by
  have hle : (1 + q ^ n.factorization q).factorization p ≤
      ∑ s ∈ n.primeFactors, (1 + s ^ n.factorization s).factorization p :=
    Finset.single_le_sum (f := fun s => (1 + s ^ n.factorization s).factorization p)
      (fun s _ => Nat.zero_le _) hq
  rw [odd_valuation_budget hn hp hp2 hbalance] at hle
  have hv := hp.factorization_pos_of_dvd (by positivity) hd
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hn).mpr (by omega), hn⟩

end OMA.Sole257Valuations

open scoped BigOperators

namespace OMA.SoleRepeatedLayers

open OMA.Sole257Valuations (no_two_simple_sources odd_source_mem)

theorem simple_except_repeated {n z p : ℕ} (hn : n ≠ 0)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hv := hp.factorization_pos_of_dvd hn hpn
  have hlt : ¬ 2 ≤ n.factorization p := by
    intro h
    exact hpz ((hS p).mp ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

theorem five_forces_three {n z : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (h5 : 5 ∣ n) :
    3 ∣ n ∧ n.factorization 3 = 1 := by
  have h5f := simple_except_repeated hn hS (by decide : Nat.Prime 5) (by decide) hz5.symm h5
  have h5m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn⟩
  have h5s : 3 ∣ 1 + 5 ^ n.factorization 5 := by rw [h5f]; decide
  have h3m := odd_source_mem hn Nat.prime_three (by decide) hbalance h5m h5s
  have h3 := Nat.dvd_of_mem_primeFactors h3m
  exact ⟨h3, simple_except_repeated hn hS Nat.prime_three (by decide) hz3.symm h3⟩

theorem simple_not_two_mod_three {n z p : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (h5 : 5 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpz : p ≠ z) (hpn : p ∣ n) :
    p % 3 ≠ 2 := by
  intro hr
  have hf3 := (five_forces_three hn hbalance hS hz3 hz5 h5).2
  have hf5 := simple_except_repeated hn hS (by decide : Nat.Prime 5) (by decide) hz5.symm h5
  have hfp := simple_except_repeated hn hS hp hp2 hpz hpn
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have h5m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn⟩
  have hpd : 3 ∣ 1 + p ^ n.factorization p := by rw [hfp, pow_one]; omega
  have h5d : 3 ∣ 1 + 5 ^ n.factorization 5 := by rw [hf5]; decide
  exact hp5 (no_two_simple_sources hn Nat.prime_three (by decide) hbalance hf3 hpm h5m hpd h5d)

theorem simple_residue_one {n z p : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (h5 : 5 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hpz : p ≠ z) (hpn : p ∣ n) :
    p % 3 = 1 := by
  have hnot2 := simple_not_two_mod_three hn hbalance hS hz3 hz5 h5 hp hp2 hp5 hpz hpn
  have hnot0 : p % 3 ≠ 0 := fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  omega

/-- A seed factor outside 2, 5 and the repeated prime cannot be a forbidden
residue, nor can it have a forbidden simple successor. -/
theorem excludes_shift_of_witness {n z u p : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (h5 : 5 ∣ n) (hu : u ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpz : p ≠ z)
    (hseed : p ∣ 1 + u ^ n.factorization u)
    (hbad : p % 3 = 2 ∨ ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ z ∧ q % 3 = 2 ∧ q ∣ p + 1) :
    False := by
  have hpm := odd_source_mem hn hp hp2 hbalance hu hseed
  have hpn := Nat.dvd_of_mem_primeFactors hpm
  rcases hbad with h | ⟨q, hq, hq2, hq5, hqz, hq3, hqp⟩
  · exact simple_not_two_mod_three hn hbalance hS hz3 hz5 h5 hp hp2 hp5 hpz hpn h
  · have hfp := simple_except_repeated hn hS hp hp2 hpz hpn
    have hqd : q ∣ 1 + p ^ n.factorization p := by
      rw [hfp, pow_one, add_comm]
      exact hqp
    have hqm := odd_source_mem hn hq hq2 hbalance hpm hqd
    exact simple_not_two_mod_three hn hbalance hS hz3 hz5 h5 hq hq2 hq5 hqz
      (Nat.dvd_of_mem_primeFactors hqm) hq3

theorem excludes_odd_multiple_of_witness {n z u p d b : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (h5 : 5 ∣ n) (hu : u ∈ n.primeFactors)
    (he : n.factorization u = d * b) (hb : Odd b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpz : p ≠ z)
    (hseed : p ∣ u ^ d + 1)
    (hbad : p % 3 = 2 ∨ ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ z ∧ q % 3 = 2 ∧ q ∣ p + 1) :
    False := by
  have hmul : u ^ d + 1 ∣ (u ^ d) ^ b + 1 := by
    simpa only [one_pow] using hb.nat_add_dvd_pow_add_pow (u ^ d) 1
  have hdiv : p ∣ 1 + u ^ n.factorization u := by
    rw [he, pow_mul, add_comm]
    exact hseed.trans hmul
  exact excludes_shift_of_witness hn hbalance hS hz3 hz5 h5 hu hp hp2 hp5 hpz hdiv hbad

theorem excludes_repeated_layer_of_witness {n z t p : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (h5 : 5 ∣ n)
    (ht : (n.factorization z).factorization 2 = t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpz : p ≠ z)
    (hseed : p ∣ z ^ (2 ^ t) + 1)
    (hbad : p % 3 = 2 ∨ ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ z ∧ q % 3 = 2 ∧ q ∣ p + 1) :
    False := by
  let e := n.factorization z
  let b := e / 2 ^ t
  change e.factorization 2 = t at ht
  have hz := (hS z).mpr rfl
  have hzn : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hz.2.2
  have hzm := Nat.mem_primeFactors.mpr ⟨hz.1, hzn, hn⟩
  have he : e ≠ 0 := (hz.1.factorization_pos_of_dvd hn hzn).ne'
  have hs : 2 ^ t * b = e := by
    change 2 ^ t * (e / 2 ^ t) = e
    rw [← ht]
    exact Nat.ordProj_mul_ordCompl_eq_self e 2
  have hb2 : ¬ 2 ∣ b := by
    rw [show b = e / 2 ^ t from rfl, ← ht]
    exact Nat.not_dvd_ordCompl Nat.prime_two he
  have hb : Odd b := Nat.odd_iff.mpr (by omega)
  exact excludes_odd_multiple_of_witness hn hbalance hS hz3 hz5 h5 hzm hs.symm hb
    hp hp2 hp5 hpz hseed hbad

theorem excludes_binary_odd_multiple_of_witness {n z p d b : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (hz5 : z ≠ 5) (h5 : 5 ∣ n)
    (ha : padicValNat 2 n = d * b) (hd : 0 < d) (hb : Odd b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpz : p ≠ z)
    (hseed : p ∣ 2 ^ d + 1)
    (hbad : p % 3 = 2 ∨ ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ z ∧ q % 3 = 2 ∧ q ∣ p + 1) :
    False := by
  have hfac : n.factorization 2 = d * b := (Nat.factorization_def n Nat.prime_two).trans ha
  have hbPos : 0 < b := by have := Nat.odd_iff.mp hb; omega
  have hn2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (by
    rw [hfac]
    exact Nat.mul_pos hd hbPos)
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, hn⟩
  exact excludes_odd_multiple_of_witness hn hbalance hS hz3 hz5 h5 hmem hfac hb
    hp hp2 hp5 hpz hseed hbad

end OMA.SoleRepeatedLayers

-- Prior layer exclusions credited to MechaNuggan, desk note #249233.
namespace OMA.FermatLayerWitnesses

private theorem fold_mod_pow (p b : ℕ) (bits : List Bool) (k r : ℕ)
    (hr : b ^ k % p = r) :
    b ^ (bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) k) % p =
      bits.foldl (fun a bit => (a ^ 2 * (if bit then b else 1)) % p) r := by
  induction bits generalizing k r with
  | nil => exact hr
  | cons bit bits ih =>
    simp only [List.foldl_cons]
    apply ih
    have hmod : b ^ k ≡ r [MOD p] := by
      show b ^ k % p = r % p
      rw [← hr, Nat.mod_mod]
    rw [pow_add, pow_mul]
    exact (hmod.pow 2).mul (by cases bit <;> simp [Nat.ModEq])

private theorem mod_pow_certificate {p b k r : ℕ} (bits : List Bool)
    (hn : bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = k)
    (hr : bits.foldl (fun a bit => (a ^ 2 * (if bit then b else 1)) % p) (1 % p) = r) :
    b ^ k % p = r := by
  have h := fold_mod_pow p b bits 0 (1 % p) (by rw [pow_zero])
  rwa [hn, hr] at h

private theorem prime_of_modular_lucas {p g : ℕ} (hg : g ^ (p - 1) % p = 1 % p)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → g ^ ((p - 1) / q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · have h := (ZMod.natCast_eq_natCast_iff' (g ^ (p - 1)) 1 p).mpr hg
    push_cast at h
    exact h
  · intro q hq hqp h
    apply hd q hq hqp
    apply (ZMod.natCast_eq_natCast_iff' (g ^ ((p - 1) / q)) 1 p).mp
    push_cast
    exact h

private theorem layer_dvd {base p t : ℕ} (hp : 1 < p)
    (h : base ^ (2 ^ t) % p = p - 1) : p ∣ base ^ (2 ^ t) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h, Nat.mod_eq_of_lt hp,
    show p - 1 + 1 = p by omega, Nat.mod_self]

private theorem prime138497 : Nat.Prime 138497 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (138497 : ℕ) - 1 = 2 ^ 8 * (541) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((138497 - 1) / 2) % 138497 = 138496 :=
        mod_pow_certificate [true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 541 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((138497 - 1) / 541) % 138497 = 49383 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime3329 : Nat.Prime 3329 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (3329 : ℕ) - 1 = 2 ^ 8 * (13) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((3329 - 1) / 2) % 3329 = 3328 :=
        mod_pow_certificate [true, true, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((3329 - 1) / 13) % 3329 = 2970 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime4169729 : Nat.Prime 4169729 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, true, true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (4169729 : ℕ) - 1 = 2 ^ 13 * (509) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((4169729 - 1) / 2) % 4169729 = 4169728 :=
        mod_pow_certificate [true, true, true, true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 509 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((4169729 - 1) / 509) % 4169729 = 1460828 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime65537 : Nat.Prime 65537 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (65537 : ℕ) - 1 = 2 ^ 16 by decide] at hd
    have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    have hm : (3 : ℕ) ^ ((65537 - 1) / 2) % 65537 = 65536 :=
      mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    rw [hm]
    decide

private theorem prime330301441 : Nat.Prime 330301441 := by
  apply prime_of_modular_lucas (g := 22)
  · exact
      mod_pow_certificate [true, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (330301441 : ℕ) - 1 = 2 ^ 20 * (3 ^ 2 * (5 * (7))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (22 : ℕ) ^ ((330301441 - 1) / 2) % 330301441 = 330301440 :=
        mod_pow_certificate [true, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (22 : ℕ) ^ ((330301441 - 1) / 3) % 330301441 = 237065193 :=
        mod_pow_certificate [true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (22 : ℕ) ^ ((330301441 - 1) / 5) % 330301441 = 161934030 :=
        mod_pow_certificate [true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (22 : ℕ) ^ ((330301441 - 1) / 7) % 330301441 = 241000771 :=
        mod_pow_certificate [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime167772161 : Nat.Prime 167772161 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (167772161 : ℕ) - 1 = 2 ^ 25 * (5) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((167772161 - 1) / 2) % 167772161 = 167772160 :=
        mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((167772161 - 1) / 5) % 167772161 = 124765 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime2131914391553 : Nat.Prime 2131914391553 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, true, true, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (2131914391553 : ℕ) - 1 = 2 ^ 29 * (11 * (19 ^ 2)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((2131914391553 - 1) / 2) % 2131914391553 = 2131914391552 :=
        mod_pow_certificate [true, true, true, true, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((2131914391553 - 1) / 11) % 2131914391553 = 1746869219185 :=
        mod_pow_certificate [true, false, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((2131914391553 - 1) / 19) % 2131914391553 = 303964625956 :=
        mod_pow_certificate [true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

/-- Modular witnesses for the indicated layers of the power of 17. -/
theorem certified_layer17 {t : ℕ} (ht : t ∈ ({6, 7, 12, 13, 17, 24, 26} : Finset ℕ)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 17 ∧ p ∣ 17 ^ (2 ^ t) + 1 ∧
      (p % 3 = 2 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 ∧
        q % 3 = 2 ∧ q ∣ p + 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨138497, prime138497, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨3329, prime3329, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨4169729, prime4169729, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨65537, prime65537, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨330301441, prime330301441, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inr ⟨251, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨167772161, prime167772161, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨2131914391553, prime2131914391553, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)

private theorem prime769 : Nat.Prime 769 := by
  apply prime_of_modular_lucas (g := 11)
  · exact
      mod_pow_certificate [true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (769 : ℕ) - 1 = 2 ^ 8 * (3) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (11 : ℕ) ^ ((769 - 1) / 2) % 769 = 768 :=
        mod_pow_certificate [true, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (11 : ℕ) ^ ((769 - 1) / 3) % 769 = 360 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime7681 : Nat.Prime 7681 := by
  apply prime_of_modular_lucas (g := 17)
  · exact
      mod_pow_certificate [true, true, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (7681 : ℕ) - 1 = 2 ^ 9 * (3 * (5)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (17 : ℕ) ^ ((7681 - 1) / 2) % 7681 = 7680 :=
        mod_pow_certificate [true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (17 : ℕ) ^ ((7681 - 1) / 3) % 7681 = 684 :=
        mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (17 : ℕ) ^ ((7681 - 1) / 5) % 7681 = 5095 :=
        mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime25601 : Nat.Prime 25601 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, false, false, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (25601 : ℕ) - 1 = 2 ^ 10 * (5 ^ 2) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((25601 - 1) / 2) % 25601 = 25600 :=
        mod_pow_certificate [true, true, false, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((25601 - 1) / 5) % 25601 = 18991 :=
        mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime40961 : Nat.Prime 40961 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (40961 : ℕ) - 1 = 2 ^ 13 * (5) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((40961 - 1) / 2) % 40961 = 40960 :=
        mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((40961 - 1) / 5) % 40961 = 19878 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime10410262529 : Nat.Prime 10410262529 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (10410262529 : ℕ) - 1 = 2 ^ 23 * (17 * (73)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((10410262529 - 1) / 2) % 10410262529 = 10410262528 :=
        mod_pow_certificate [true, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((10410262529 - 1) / 17) % 10410262529 = 4489174303 :=
        mod_pow_certificate [true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((10410262529 - 1) / 73) % 10410262529 = 5424597550 :=
        mod_pow_certificate [true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

/-- Modular witnesses for the indicated layers of the power of 257. -/
theorem certified_layer257 {t : ℕ} (ht : t ∈ ({6, 7, 8, 9, 21} : Finset ℕ)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 257 ∧ p ∣ 257 ^ (2 ^ t) + 1 ∧
      (p % 3 = 2 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 257 ∧
        q % 3 = 2 ∧ q ∣ p + 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · refine ⟨769, prime769, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inr ⟨11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨7681, prime7681, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inr ⟨23, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨25601, prime25601, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨40961, prime40961, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨10410262529, prime10410262529, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)

private theorem prime114689 : Nat.Prime 114689 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (114689 : ℕ) - 1 = 2 ^ 14 * (7) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((114689 - 1) / 2) % 114689 = 114688 :=
        mod_pow_certificate [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((114689 - 1) / 7) % 114689 = 72185 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime319489 : Nat.Prime 319489 := by
  apply prime_of_modular_lucas (g := 23)
  · exact
      mod_pow_certificate [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (319489 : ℕ) - 1 = 2 ^ 13 * (3 * (13)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (23 : ℕ) ^ ((319489 - 1) / 2) % 319489 = 319488 :=
        mod_pow_certificate [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (23 : ℕ) ^ ((319489 - 1) / 3) % 319489 = 288206 :=
        mod_pow_certificate [true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (23 : ℕ) ^ ((319489 - 1) / 13) % 319489 = 26620 :=
        mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime124665857 : Nat.Prime 124665857 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, true, false, true, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (124665857 : ℕ) - 1 = 2 ^ 14 * (7 * (1087)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((124665857 - 1) / 2) % 124665857 = 124665856 :=
        mod_pow_certificate [true, true, true, false, true, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((124665857 - 1) / 7) % 124665857 = 65880119 :=
        mod_pow_certificate [true, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 1087 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((124665857 - 1) / 1087) % 124665857 = 115601097 :=
        mod_pow_certificate [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime163841 : Nat.Prime 163841 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (163841 : ℕ) - 1 = 2 ^ 15 * (5) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((163841 - 1) / 2) % 163841 = 163840 :=
        mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((163841 - 1) / 5) % 163841 = 74102 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime11272193 : Nat.Prime 11272193 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (11272193 : ℕ) - 1 = 2 ^ 18 * (43) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((11272193 - 1) / 2) % 11272193 = 11272192 :=
        mod_pow_certificate [true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((11272193 - 1) / 43) % 11272193 = 4413854 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime786433 : Nat.Prime 786433 := by
  apply prime_of_modular_lucas (g := 10)
  · exact
      mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (786433 : ℕ) - 1 = 2 ^ 18 * (3) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (10 : ℕ) ^ ((786433 - 1) / 2) % 786433 = 786432 :=
        mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (10 : ℕ) ^ ((786433 - 1) / 3) % 786433 = 392448 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime409993217 : Nat.Prime 409993217 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (409993217 : ℕ) - 1 = 2 ^ 20 * (17 * (23)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((409993217 - 1) / 2) % 409993217 = 409993216 :=
        mod_pow_certificate [true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((409993217 - 1) / 17) % 409993217 = 117500253 :=
        mod_pow_certificate [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((409993217 - 1) / 23) % 409993217 = 260109733 :=
        mod_pow_certificate [true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime26214401 : Nat.Prime 26214401 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (26214401 : ℕ) - 1 = 2 ^ 20 * (5 ^ 2) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((26214401 - 1) / 2) % 26214401 = 26214400 :=
        mod_pow_certificate [true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((26214401 - 1) / 5) % 26214401 = 23393502 :=
        mod_pow_certificate [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime715128833 : Nat.Prime 715128833 := by
  apply prime_of_modular_lucas (g := 3)
  · exact
      mod_pow_certificate [true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (715128833 : ℕ) - 1 = 2 ^ 21 * (11 * (31)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (3 : ℕ) ^ ((715128833 - 1) / 2) % 715128833 = 715128832 :=
        mod_pow_certificate [true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((715128833 - 1) / 11) % 715128833 = 169511282 :=
        mod_pow_certificate [true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (3 : ℕ) ^ ((715128833 - 1) / 31) % 715128833 = 463938621 :=
        mod_pow_certificate [true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

private theorem prime2717908993 : Nat.Prime 2717908993 := by
  apply prime_of_modular_lucas (g := 5)
  · exact
      mod_pow_certificate [true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (2717908993 : ℕ) - 1 = 2 ^ 25 * (3 ^ 4) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (5 : ℕ) ^ ((2717908993 - 1) / 2) % 2717908993 = 2717908992 :=
        mod_pow_certificate [true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (5 : ℕ) ^ ((2717908993 - 1) / 3) % 2717908993 = 863931983 :=
        mod_pow_certificate [true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

/-- Modular witnesses excluding the indicated layers of the power of 257. -/
theorem certified_layer {t : ℕ} (ht : t ∈ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 24} : Finset ℕ)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 257 ∧ p ∣ 257 ^ (2 ^ t) + 1 ∧
      (p % 3 = 2 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 257 ∧
        q % 3 = 2 ∧ q ∣ p + 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨114689, prime114689, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨319489, prime319489, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inr ⟨743, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨124665857, prime124665857, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨163841, prime163841, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨11272193, prime11272193, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨786433, prime786433, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inr ⟨11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨409993217, prime409993217, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨26214401, prime26214401, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨715128833, prime715128833, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inl (by decide)
  · refine ⟨2717908993, prime2717908993, by decide, by decide, by decide, ?_, ?_⟩
    · apply layer_dvd (by decide)
      exact mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · exact Or.inr ⟨281, by norm_num, by decide, by decide, by decide, by decide, by decide⟩

theorem prime354689 : Nat.Prime 354689 := by
  apply prime_of_modular_lucas (g := 3)
  · exact mod_pow_certificate
      [true,false,true,false,true,true,false,true,false,false,true,true,false,false,false,false,false,false,false]
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (354689 : ℕ) - 1 = 2 ^ 7 * (17 * 163) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h | h | h
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      subst q
      have hm : (3 : ℕ) ^ ((354689 - 1) / 2) % 354689 = 354688 :=
        mod_pow_certificate
          [true,false,true,false,true,true,false,true,false,false,true,true,false,false,false,false,false,false]
          (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
      subst q
      have hm : (3 : ℕ) ^ ((354689 - 1) / 17) % 354689 = 325818 :=
        mod_pow_certificate [true,false,true,false,false,false,true,true,false,false,false,false,false,false,false]
          (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 163 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
      subst q
      have hm : (3 : ℕ) ^ ((354689 - 1) / 163) % 354689 = 145093 :=
        mod_pow_certificate [true,false,false,false,true,false,false,false,false,false,false,false]
          (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem binary_seed_354689 : (354689 : ℕ) ∣ 2 ^ 68 + 1 := by
  have hm : (2 : ℕ) ^ 68 % 354689 = 354688 :=
    mod_pow_certificate [true,false,false,false,true,false,false] (by decide +kernel) (by decide +kernel)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm] <;> decide

end OMA.FermatLayerWitnesses

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H3_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 8 = 4 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 → 3 ∣ n → 5 ∣ n → 7 ∣ n →
    64 ≤ padicValNat 2 n →
    let t := (n.factorization 17).factorization 2
    8 ≤ t → t ∉ ({12, 13, 17, 24, 26} : Finset ℕ) → ¬17 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 16 = 8 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 64 = 0 → 3 ∣ n → 5 ∣ n → 7 ∣ n →
    64 ≤ padicValNat 2 n →
    let t := (n.factorization 257).factorization 2
    (t = 10 ∨ (19 ≤ t ∧ t ∉ ({20, 21, 24} : Finset ℕ))) → padicValNat 2 n ≤ A

open OMA.SoleRepeatedLayers (excludes_repeated_layer_of_witness excludes_binary_odd_multiple_of_witness)
open OMA.FermatLayerWitnesses
  (certified_layer17 certified_layer257 certified_layer prime354689 binary_seed_354689)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem at_least_six {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 64 = 0) : 6 ≤ (n.factorization z).factorization 2 := by
  have h := (hS z).mpr rfl
  have hz : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans h.2.2
  have hpos := h.1.factorization_pos_of_dvd hn hz
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mp (Nat.dvd_iff_mod_eq_zero.mpr he)

private theorem seventeen_range {t : ℕ} (hlo : 6 ≤ t)
    (hav : t ∉ ({6, 7, 12, 13, 17, 24, 26} : Finset ℕ)) :
    8 ≤ t ∧ t ∉ ({12, 13, 17, 24, 26} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hav ⊢
  omega

private theorem two_fifty_seven_range {t : ℕ} (hlo : 6 ≤ t)
    (hfirst : t ∉ ({6, 7, 8, 9, 21} : Finset ℕ))
    (hlater : t ∉ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 24} : Finset ℕ)) :
    t = 10 ∨ (19 ≤ t ∧ t ∉ ({20, 21, 24} : Finset ℕ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfirst hlater ⊢
  omega

private theorem seventeen_not_dvd_a {n : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (h5 : 5 ∣ n) (hm : padicValNat 2 n % 8 = 4) : ¬ 17 ∣ padicValNat 2 n := by
  intro hz
  obtain ⟨m, h4⟩ : 4 ∣ padicValNat 2 n := by omega
  have h17m : 17 ∣ m := by
    rw [h4] at hz
    exact ((by decide : Nat.Prime 17).dvd_mul.mp hz).resolve_left (by decide)
  obtain ⟨b, h17⟩ := h17m
  have ha : padicValNat 2 n = 68 * b := by rw [h4, h17, ← Nat.mul_assoc]
  have hb : Odd b := Nat.odd_iff.mpr (by omega)
  exact excludes_binary_odd_multiple_of_witness (z := 17) (p := 354689)
    hn hbalance hS (by decide) (by decide) h5 ha (by decide) hb
    prime354689 (by decide) (by decide) (by decide)
    binary_seed_354689 (Or.inl (by decide))

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 63 (max A B), ?_⟩
  intro n hn z _ hcase hS he h3 h5 h7
  by_cases ha : 64 ≤ padicValNat 2 n
  · have hbal := prod_eq_two_mul hn
    have h6 := at_least_six hn.2.ne' hS he
    rcases hcase with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · let t := (n.factorization 17).factorization 2
      have ht : t ∉ ({6, 7, 12, 13, 17, 24, 26} : Finset ℕ) := by
        intro ht'
        obtain ⟨p, hp, hp2, hp5, hpz, hseed, hbad⟩ := certified_layer17 ht'
        exact excludes_repeated_layer_of_witness hn.2.ne' hbal hS (by decide) (by decide) h5
          rfl hp hp2 hp5 hpz hseed hbad
      obtain ⟨h8, hav⟩ := seventeen_range h6 ht
      have hIndex := seventeen_not_dvd_a hn.2.ne' hbal hS h5 hm
      exact (hA n hn hm hS he h3 h5 h7 ha h8 hav hIndex).trans
        ((le_max_left A B).trans (le_max_right 63 (max A B)))
    · let t := (n.factorization 257).factorization 2
      have ht : t ∉ ({6, 7, 8, 9, 21} : Finset ℕ) := by
        intro ht'
        obtain ⟨p, hp, hp2, hp5, hpz, hseed, hbad⟩ := certified_layer257 ht'
        exact excludes_repeated_layer_of_witness hn.2.ne' hbal hS (by decide) (by decide) h5
          rfl hp hp2 hp5 hpz hseed hbad
      have ht' : t ∉ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 24} : Finset ℕ) := by
        intro hm'
        obtain ⟨p, hp, hp2, hp5, hpz, hseed, hbad⟩ := certified_layer hm'
        exact excludes_repeated_layer_of_witness hn.2.ne' hbal hS (by decide) (by decide) h5
          rfl hp hp2 hp5 hpz hseed hbad
      exact (hB n hn hm hS he h3 h5 h7 ha (two_fifty_seven_range h6 ht ht')).trans
        ((le_max_right A B).trans (le_max_right 63 (max A B)))
  · exact (show padicValNat 2 n ≤ 63 by omega).trans (le_max_left 63 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H3_R1
