import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2
import Mathlib

/-!
# Excluding ten dyadic layers of the repeated exponent of 257

Since 5 is simple, its shift supplies the one copy of simple 3. Every
other odd prime congruent to 2 modulo 3 is therefore excluded unless it
is the repeated prime 257. Each certified layer of the shift of 257 forces
such an excluded prime, either directly or through one simple successor.
-/

-- Credit: @cfopuser
-- Uses: #97078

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

namespace OMA.Sole257Layers

open OMA.Sole257Valuations (no_two_simple_sources odd_source_mem)

private theorem simple_except_257 {n p : ℕ} (hn : n ≠ 0)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 257)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp257 : p ≠ 257) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hv := hp.factorization_pos_of_dvd hn hpn
  have hn2 : ¬ 2 ≤ n.factorization p := by
    intro h
    exact hp257 ((hS p).mp ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem extra_two_mod_three_impossible {n p : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 257)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) (hp257 : p ≠ 257) (hr : p % 3 = 2) (hpn : p ∣ n) : False := by
  have he3 := simple_except_257 hn hS (by decide : Nat.Prime 3) (by decide) (by decide) h3
  have he5 := simple_except_257 hn hS (by decide : Nat.Prime 5) (by decide) (by decide) h5
  have hep := simple_except_257 hn hS hp hp2 hp257 hpn
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have h5m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn⟩
  have hd : 3 ∣ 1 + p ^ n.factorization p := by rw [hep, pow_one]; omega
  have h5d : 3 ∣ 1 + 5 ^ n.factorization 5 := by rw [he5]; decide
  exact hp5 (no_two_simple_sources hn (by decide) (by decide) hbalance he3 hpm h5m hd h5d)

theorem excludes_layer_of_witness {n t p : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 257)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (ht : (n.factorization 257).factorization 2 = t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp257 : p ≠ 257)
    (hseed : p ∣ 257 ^ (2 ^ t) + 1)
    (hbad : p % 3 = 2 ∨ ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 257 ∧ q % 3 = 2 ∧ q ∣ p + 1) :
    False := by
  let e := n.factorization 257
  let b := e / 2 ^ t
  change e.factorization 2 = t at ht
  have hz := (hS 257).mpr rfl
  have hzN : 257 ∣ n := (dvd_pow_self 257 (by decide : 2 ≠ 0)).trans hz.2.2
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz.1, hzN, hn⟩
  have he0 : e ≠ 0 := (hz.1.factorization_pos_of_dvd hn hzN).ne'
  have hsplit : 2 ^ t * b = e := by
    change 2 ^ t * (e / 2 ^ t) = e
    rw [← ht]
    exact Nat.ordProj_mul_ordCompl_eq_self e 2
  have hb2 : ¬ 2 ∣ b := by
    rw [show b = e / 2 ^ t from rfl, ← ht]
    exact Nat.not_dvd_ordCompl Nat.prime_two he0
  have hb : Odd b := Nat.odd_iff.mpr (by omega)
  have hbase : 257 ^ (2 ^ t) + 1 ∣ 257 ^ (2 ^ t * b) + 1 := by
    rw [pow_mul]
    simpa using hb.nat_add_dvd_pow_add_pow (257 ^ (2 ^ t)) 1
  have hdiv : p ∣ 1 + 257 ^ n.factorization 257 := by
    have h := hseed.trans hbase
    rw [hsplit] at h
    simpa only [e, add_comm] using h
  have hpm := odd_source_mem hn hp hp2 hbalance hzmem hdiv
  have hpn := Nat.dvd_of_mem_primeFactors hpm
  rcases hbad with h | ⟨q, hq, hq2, hq5, hq257, hq3, hqp⟩
  · exact extra_two_mod_three_impossible hn hbalance hS h3 h5 hp hp2 hp5 hp257 h hpn
  · have hep := simple_except_257 hn hS hp hp2 hp257 hpn
    have hqd : q ∣ 1 + p ^ n.factorization p := by
      rw [hep, pow_one, add_comm]
      exact hqp
    have hqm := odd_source_mem hn hq hq2 hbalance hpm hqd
    exact extra_two_mod_three_impossible hn hbalance hS h3 h5 hq hq2 hq5 hq257 hq3
      (Nat.dvd_of_mem_primeFactors hqm)

end OMA.Sole257Layers

namespace OMA.Layer257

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

private theorem layer_dvd {p t : ℕ} (hp : 1 < p)
    (h : (257 : ℕ) ^ (2 ^ t) % p = p - 1) : p ∣ (257 : ℕ) ^ (2 ^ t) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h, Nat.mod_eq_of_lt hp,
    show p - 1 + 1 = p by omega, Nat.mod_self]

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

end OMA.Layer257

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → (19 ∣ n ∨ 31 ∣ n) →
    64 ≤ padicValNat 2 n → (n.factorization 257).factorization 2 ≤ 10 →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → (19 ∣ n ∨ 31 ∣ n) →
    64 ≤ padicValNat 2 n →
    let t := (n.factorization 257).factorization 2
    19 ≤ t → t ≠ 20 → t ≠ 24 → padicValNat 2 n ≤ A

open OMA.Sole257Layers (excludes_layer_of_witness)
open OMA.Layer257 (certified_layer)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem remaining_layer {t : ℕ} (hlo : ¬ t ≤ 10)
    (havoid : t ∉ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 24} : Finset ℕ)) :
    19 ≤ t ∧ t ≠ 20 ∧ t ≠ 24 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at havoid
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 63 (max A B), ?_⟩
  intro n hn hS he hm h3 h5 h7 h13 halt
  let t := (n.factorization 257).factorization 2
  by_cases ha : 64 ≤ padicValNat 2 n
  · by_cases ht : t ≤ 10
    · exact (hA n hn hS he hm h3 h5 h7 h13 halt ha ht).trans
        ((le_max_left A B).trans (le_max_right 63 (max A B)))
    · have hav : t ∉ ({11, 12, 13, 14, 15, 16, 17, 18, 20, 24} : Finset ℕ) := by
        intro ht'
        obtain ⟨p, hp, hp2, hp5, hp257, hseed, hbad⟩ := certified_layer ht'
        exact excludes_layer_of_witness hn.2.ne' (prod_eq_two_mul hn) hS h3 h5 rfl
          hp hp2 hp5 hp257 hseed hbad
      obtain ⟨h19, h20, h24⟩ := remaining_layer ht hav
      exact (hB n hn hS he hm h3 h5 h7 h13 halt ha h19 h20 h24).trans
        ((le_max_right A B).trans (le_max_right 63 (max A B)))
  · exact (show padicValNat 2 n ≤ 63 by omega).trans (le_max_left 63 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R1
