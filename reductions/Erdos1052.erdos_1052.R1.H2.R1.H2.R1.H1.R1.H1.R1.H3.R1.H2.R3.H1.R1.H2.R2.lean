import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R1.H2
-- Credit: @Nutcasey

/-!
# Repeated-support size and remaining leaf capacity at the Fermat-six phase

The product cap forces every repeated prime `z` to satisfy
`2097 * (S.card + 3) + 4 * (S.card + 2) ≤ 4 * z`.
The large Fermat-six factor `Q = 67280421310721` is repeated.
Alongside either required repeated factor `r` from the 274177 chain,
the lower product bound forces a third prime `z < 13760 * (S.card - 2)`.

If there are three repeated primes, the small prime lies in
`[3151,13759]` and seven modular witnesses or successor paths force
`256 ∣ v_Q(n)`. When there are four to twenty repeated primes, it
suffices to bound the residual repeated valuations after deducting
the contributions from the binary seed and repeated shifts.

EmmettOsborne's merged leaf charging (#61138) motivates this deduction.
The reciprocal power bound is from eltociear (#70262).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have ht := Nat.div_add_mod e (2 * e0)
    rw [h] at ht
    linarith only [ht]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa only [add_comm] using hd

private theorem support_floor {S : Finset ℕ} (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) : 2097 * (S.card + 3) + 4 * (S.card + 2) ≤ 4 * z := by
  have hpos (p : ℕ) (hp : p ∈ S) : (0 : ℚ) < p - 2 - (S.card : ℚ) := by
    have hp' : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hbig p hp
    linarith
  have hge (p : ℕ) (hp : p ∈ S) : (1 : ℚ) ≤ ((p : ℚ) + 1) / (p - 2 - (S.card : ℚ)) := by
    rw [le_div_iff₀ (hpos p hp)]
    have := Nat.cast_nonneg (α := ℚ) S.card
    linarith
  have hb := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
    (f := fun p : ℕ => ((p : ℚ) + 1) / (p - 2 - (S.card : ℚ)))
    (fun p hm => zero_le_one.trans (hge p (Finset.singleton_subset_iff.mpr hz hm)))
    (fun p hp _ => hge p hp)
  rw [Finset.prod_singleton] at hb
  have h := (div_le_iff₀ (hpos z hz)).mp (hb.trans cap)
  have h' : (2097 : ℚ) * ((S.card : ℚ) + 3) + 4 * ((S.card : ℚ) + 2) ≤ 4 * (z : ℚ) := by
    linarith
  exact_mod_cast h'

private theorem exponent_one {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hout : p ∉ S) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpos := hpr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  by_contra he
  exact hout ((hS p).mpr ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)

private theorem odd_valuation_balance {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz2 : z ≠ 2) :
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization z) = n.factorization z := by
  have h := congrArg (fun t : ℕ => t.factorization z) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne hz2, zero_add] at h
  exact h

private theorem successor_mem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  have h := hd.trans (dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp)
  rw [prod_eq_two_mul hn] at h
  exact Nat.mem_primeFactors.mpr ⟨hq,
    (hq.dvd_mul.mp h).resolve_left
      (fun hq' => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq')),hn.2.ne'⟩

private theorem three_saturated {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hp : p ∈ n.primeFactors) (hp5 : p ≠ 5) :
    ¬3 ∣ 1 + p ^ n.factorization p := by
  intro hd
  have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,
    (show Nat.Prime 5 by norm_num).dvd_iff_one_le_factorization hn.2.ne' |>.mpr (by omega),
    hn.2.ne'⟩
  have hsubset : ({p,5} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset hp (singleton_subset_iff.mpr h5m)
  have h := sum_le_sum_of_subset (f := fun r => (1 + r ^ n.factorization r).factorization 3) hsubset
  rw [sum_pair hp5, h5, pow_one, odd_valuation_balance hn (by decide : 3 ≠ 2), h3] at h
  have hv := (Nat.prime_three.dvd_iff_one_le_factorization
    (by positivity : 1 + p ^ n.factorization p ≠ 0)).mp hd
  have hv5 := (Nat.prime_three.dvd_iff_one_le_factorization (by decide : 1 + 5 ≠ 0)).mp
    (by decide : 3 ∣ 1 + 5)
  omega

-- The base-3 Lucas residues are also used in the merged Fermat-six reduction.
set_option maxRecDepth 30000 in
private theorem fermat_large_prime : Nat.Prime 67280421310721 := by
  refine lucas_primality _ (3 : ZMod 67280421310721) (by reduce_mod_char) ?_
  intro r rp h
  have f : 67280421310721-1 = ([2^8,5,47,373,2998279] : List ℕ).prod := by decide
  rw [f] at h
  obtain ⟨x, xm, xd⟩ := (Prime.dvd_prod_iff rp.prime).mp h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at xm
  rcases xm with rfl | rfl | rfl | rfl | rfl
  · have r2 := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow xd)
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide

private theorem fermat_six_repeats {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hfloor : ∀ z ∈ S, 2626 ≤ z) (ha : padicValNat 2 n % 128 = 64) :
    67280421310721 ∈ S := by
  have ha' : n.factorization 2 % 128 = 64 := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  have ht : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩
  have hd : 67280421310721 ∣ 1 + 2 ^ n.factorization 2 :=
    (by decide +kernel : 67280421310721 ∣ 1 + 2 ^ 64).trans
      (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 64) ha')
  have hQ := successor_mem hn ht fermat_large_prime (by decide) hd
  have hx3 : n.factorization 3 = 1 := exponent_one hn.2.ne' hS
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.2.ne'⟩) (by decide)
    (fun h => by have := hfloor 3 h; omega)
  have hx5 : n.factorization 5 = 1 := exponent_one hn.2.ne' hS
    (Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩) (by decide)
    (fun h => by have := hfloor 5 h; omega)
  by_contra hout
  have hQe := exponent_one hn.2.ne' hS hQ (by decide) hout
  exact three_saturated hn hx3 hx5 hQ (by decide) (by rw [hQe,pow_one]; decide)

-- Reciprocal Bernoulli bound from eltociear’s merged cardinality proof (#70262).
private lemma reciprocal_power (z : ℚ) (hz : 0 < z) (k : ℕ) :
    (1 + 1 / z) ^ k * (z - k) ≤ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (1 + 1 / z) * (z - (k + 1 : ℕ)) ≤ z - k := by
      push_cast
      field_simp
      nlinarith only [show (0 : ℚ) ≤ k by positivity]
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left step (by positivity)).trans ih

private theorem another_small_repeat {S : Finset ℕ} {r : ℕ}
    (hQ : 67280421310721 ∈ S) (hr : r ∈ S) (hrQ : r ≠ 67280421310721)
    (hrlow : 137089 ≤ r)
    (lo : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ r ∧ z < 13760 * (S.card - 2) := by
  classical
  by_contra! hnot
  let D := (S.erase 67280421310721).erase r
  let f (z : ℕ) : ℚ := 1 + 5 / (z : ℚ)
  let k := D.card
  have hr' : r ∈ S.erase 67280421310721 := mem_erase.mpr ⟨hrQ,hr⟩
  have hk : k = S.card - 2 := by
    dsimp [k,D]
    rw [card_erase_of_mem hr', card_erase_of_mem hQ]
    omega
  have hsplit : (∏ z ∈ S, f z) = f 67280421310721 * f r * ∏ z ∈ D, f z := by
    rw [← mul_prod_erase S f hQ, ← mul_prod_erase (S.erase 67280421310721) f hr']
    ring
  have hbound : (∏ z ∈ D, f z) ≤ (2752 / 2751 : ℚ) := by
    by_cases hk0 : k = 0
    · rw [card_eq_zero.mp hk0, prod_empty]
      norm_num
    let x : ℚ := 2752 * (k : ℚ)
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hx : 0 < x := by dsimp [x]; positivity
    have hm : 0 < x - (k : ℚ) := by dsimp [x]; linarith
    have hp := (le_div_iff₀ hm).mpr (reciprocal_power x hx k)
    have hratio : x / (x - k) = (2752 / 2751 : ℚ) := by
      apply (div_eq_iff hm.ne').mpr
      dsimp [x]
      ring
    rw [hratio] at hp
    calc
      _ ≤ ∏ _ ∈ D, (1 + 1 / x) := by
        refine prod_le_prod (fun p _ => by dsimp [f]; positivity) (fun p hp => ?_)
        obtain ⟨hp1,hpr⟩ := mem_erase.mp hp
        obtain ⟨hpQ,hpS⟩ := mem_erase.mp hpr
        have hfloor := hnot p hpS hpQ hp1
        rw [← hk] at hfloor
        have hfloorq : (13760 : ℚ) * (k : ℚ) ≤ (p : ℚ) := by exact_mod_cast hfloor
        have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
        have hfrac : (5 : ℚ) / (p : ℚ) ≤ 1 / x := by
          apply (div_le_div_iff₀ hp0 hx).mpr
          dsimp [x]
          linarith
        simpa only [f, add_comm] using add_le_add_left hfrac 1
      _ = (1 + 1 / x) ^ k := prod_const _
      _ ≤ _ := hp
  have hrbound : f r ≤ 1 + (5 : ℚ) / 137089 := by
    have hlow : (137089 : ℚ) ≤ r := by exact_mod_cast hrlow
    have hfrac : (5 : ℚ) / (r : ℚ) ≤ 5 / (137089 : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlow
    simpa only [f, add_comm] using add_le_add_left hfrac 1
  change 2501 / 2500 < ∏ z ∈ S, f z at lo
  rw [hsplit] at lo
  have hf : 0 ≤ f 67280421310721 := by dsimp [f]; positivity
  have hp : 0 ≤ ∏ z ∈ D, f z := prod_nonneg (fun z _ => by dsimp [f]; positivity)
  have hhi := mul_le_mul (mul_le_mul_of_nonneg_left hrbound hf) hbound hp (by dsimp [f]; positivity)
  have hbad := lo.trans_le hhi
  norm_num [f] at hbad

private theorem numeric_seed {b d q : ℕ} (h : (b : ZMod q) ^ d + 1 = 0) :
    q ∣ 1 + b ^ d := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  simpa only [add_comm] using h

set_option maxHeartbeats 3000000 in
private theorem three_support_phase {n r z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hQ : 67280421310721 ∈ S) (hr : r ∈ S) (hr0 : r = 137089 ∨ r = 274177)
    (hz : z ∈ S) (hz0 : z < 13760) (hc : S.card = 3)
    (hfloor : ∀ w ∈ S, 2626 ≤ w) (heven : Even (n.factorization 67280421310721))
    (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    n.factorization 67280421310721 % 256 = 0 := by
  let e := n.factorization 67280421310721
  have hrQ : r ≠ 67280421310721 := by omega
  have hzQ : z ≠ 67280421310721 := by omega
  have hzr : z ≠ r := by omega
  have hcover : ({67280421310721, r, z} : Finset ℕ) = S := by
    have hrout : r ∉ ({z} : Finset ℕ) := by simpa only [mem_singleton] using hzr.symm
    have hQout : 67280421310721 ∉ ({r,z} : Finset ℕ) := by simp [hrQ.symm, hzQ.symm]
    refine eq_of_subset_of_card_le (insert_subset hQ (insert_subset hr (singleton_subset_iff.mpr hz))) ?_
    rw [hc, card_insert_of_notMem hQout, card_insert_of_notMem hrout, card_singleton]
  have out (p : ℕ) (hp : 13760 ≤ p) (hpQ : p ≠ 67280421310721)
      (hpr1 : p ≠ 137089) (hpr2 : p ≠ 274177) : p ∉ S := by
    rw [← hcover]
    simp only [mem_insert, mem_singleton]
    omega
  have hx3 : n.factorization 3 = 1 := exponent_one hn.2.ne' hS
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.2.ne'⟩) (by decide)
    (fun h => by have := hfloor 3 h; omega)
  have hx5 : n.factorization 5 = 1 := exponent_one hn.2.ne' hS
    (Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩) (by decide)
    (fun h => by have := hfloor 5 h; omega)
  have hQm : 67280421310721 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨fermat_large_prime,
    (dvd_pow_self _ (by decide)).trans ((hS _).mp hQ).2.2, hn.2.ne'⟩
  have phase {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hd : p ∣ 1 + 67280421310721 ^ d) (h : e % (2 * d) = d) : p ∈ n.primeFactors :=
    successor_mem hn hQm hp hp2 (hd.trans (one_add_pow_dvd_of_odd_mul (z := 67280421310721) h))
  have noSmall {p : ℕ} (hp : p.Prime) (hpl : p < 1899) (hpm : p ∈ n.primeFactors) :
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783 :=
    hsmall p hp (Nat.dvd_of_mem_primeFactors hpm) hpl
  have h2 : e % 4 ≠ 2 := by
    intro h
    have hbad := noSmall (p := 13) (by norm_num) (by decide)
      (phase (d := 2) (by norm_num) (by decide) (numeric_seed (by reduce_mod_char)) h)
    norm_num at hbad
  have h4 : e % 8 ≠ 4 := by
    intro h
    have hbad := noSmall (p := 17) (by norm_num) (by decide)
      (phase (d := 4) (by norm_num) (by decide) (numeric_seed (by reduce_mod_char)) h)
    norm_num at hbad
  have h8 : e % 16 ≠ 8 := by
    intro h
    have h0 : 476401 ∈ n.primeFactors :=
      phase (d := 8) (by norm_num) (by decide) (numeric_seed (by reduce_mod_char)) h
    have hu := exponent_one hn.2.ne' hS h0 (by decide)
      (out 476401 (by decide) (by decide) (by decide) (by decide))
    have h1 : 238201 ∈ n.primeFactors := successor_mem hn h0 (by norm_num) (by decide)
      (by rw [hu,pow_one]; decide)
    have hv := exponent_one hn.2.ne' hS h1 (by decide)
      (out 238201 (by decide) (by decide) (by decide) (by decide))
    have h2 : 119101 ∈ n.primeFactors := successor_mem hn h1 (by norm_num) (by decide)
      (by rw [hv,pow_one]; decide)
    have hw := exponent_one hn.2.ne' hS h2 (by decide)
      (out 119101 (by decide) (by decide) (by decide) (by decide))
    have hbad := noSmall (p := 113) (by norm_num) (by decide)
      (successor_mem hn h2 (by norm_num) (by decide) (by rw [hw,pow_one]; decide))
    norm_num at hbad
  have h16 : e % 32 ≠ 16 := by
    intro h
    have hbad := noSmall (p := 449) (by norm_num) (by decide)
      (phase (d := 16) (by norm_num) (by decide) (numeric_seed (by reduce_mod_char)) h)
    norm_num at hbad
  have h32 : e % 64 ≠ 32 := by
    intro h
    have h1 : 310081 ∈ n.primeFactors :=
      phase (d := 32) (by norm_num) (by decide) (numeric_seed (by reduce_mod_char)) h
    have hu := exponent_one hn.2.ne' hS h1 (by decide)
      (out 310081 (by decide) (by decide) (by decide) (by decide))
    have hbad := noSmall (p := 227) (by norm_num) (by decide)
      (successor_mem hn h1 (by norm_num) (by decide) (by rw [hu,pow_one]; decide))
    norm_num at hbad
  have h64 : e % 128 ≠ 64 := by
    intro h
    have hbad := noSmall (p := 257) (by norm_num) (by decide)
      (phase (d := 64) (by norm_num) (by decide) (numeric_seed (by reduce_mod_char)) h)
    norm_num at hbad
  have h128 : e % 256 ≠ 128 := by
    intro h
    have h1 : 28225793 ∈ n.primeFactors :=
      phase (d := 128) (by norm_num) (by decide) (numeric_seed (by reduce_mod_char)) h
    have hu := exponent_one hn.2.ne' hS h1 (by decide)
      (out 28225793 (by decide) (by decide) (by decide) (by decide))
    exact three_saturated hn hx3 hx5 h1 (by decide) (by rw [hu,pow_one]; decide)
  rw [Nat.even_iff] at heven
  change e % 2 = 0 at heven
  change e % 256 = 0
  omega

/-- Subtract the seed and repeated-shift contributions before charging simple leaves. -/
private theorem leaf_card_le_residual {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h2 : 2 ∈ n.primeFactors) :
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => (T.filter fun p => p ∣ 1 + q).card = 0 ∧
      1 + q ≠ 2 ^ (1 + q).factorization 2).card ≤
      ∑ z ∈ S, (n.factorization z -
        ∑ p ∈ insert 2 S, (1 + p ^ n.factorization p).factorization z) := by
  intro T
  let L := T.filter fun q => (T.filter fun p => p ∣ 1 + q).card = 0 ∧
    1 + q ≠ 2 ^ (1 + q).factorization 2
  change L.card ≤ _
  have hRoot : insert 2 S ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact h2
    · obtain ⟨hpr,_,hd⟩ := (hS p).mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpr,(dvd_pow_self _ (by decide)).trans hd,hn.2.ne'⟩
  have hOne (p : ℕ) (hp : p ∈ T) : n.factorization p = 1 := by
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
    exact exponent_one hn.2.ne' hS hm
      (fun h => ho (h ▸ mem_insert_self 2 S)) (fun h => ho (mem_insert_of_mem h))
  have hleaf (q : ℕ) (hq : q ∈ L) : 1 ≤ ∑ z ∈ S, (1 + q).factorization z := by
    obtain ⟨hqT,hnone,hn2⟩ := mem_filter.mp hq
    have hodd : ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + q := by
      by_contra! h
      have he := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : 1 + q ≠ 0)
        (fun hpr hd => by by_contra hh; exact h _ hpr hh hd)
      apply hn2
      rw [he, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    obtain ⟨r,hpr,hr2,hd⟩ := hodd
    have hrn : r ∈ n.primeFactors := successor_mem hn (mem_sdiff.mp hqT).1 hpr hr2
      (by simpa only [hOne q hqT, pow_one] using hd)
    have hr : r ∈ S := by
      by_contra hout
      have hrT : r ∈ T := mem_sdiff.mpr ⟨hrn,by simp [hr2,hout]⟩
      have hh : r ∈ T.filter (fun p => p ∣ 1 + q) := mem_filter.mpr ⟨hrT,hd⟩
      rw [card_eq_zero.mp hnone] at hh
      exact notMem_empty _ hh
    exact ((hpr.dvd_iff_one_le_factorization (by omega : 1 + q ≠ 0)).mp hd).trans
      (single_le_sum (f := fun z => (1 + q).factorization z) (fun _ _ => Nat.zero_le _) hr)
  have hcap (z : ℕ) (hz : z ∈ S) :
      (∑ q ∈ L, (1 + q).factorization z) ≤
        n.factorization z - ∑ p ∈ insert 2 S, (1 + p ^ n.factorization p).factorization z := by
    let f (p : ℕ) := (1 + p ^ n.factorization p).factorization z
    have hsum : (∑ p ∈ T, f p) + ∑ p ∈ insert 2 S, f p = n.factorization z := by
      rw [Finset.sum_sdiff hRoot]
      exact odd_valuation_balance hn ((hS z).mp hz).2.1
    have hsame : (∑ q ∈ L, (1 + q).factorization z) = ∑ q ∈ L, f q :=
      sum_congr rfl fun q hq => by
        dsimp [f]
        rw [hOne q (mem_filter.mp hq).1, pow_one]
    rw [hsame]
    have hle : (∑ q ∈ L, f q) ≤ ∑ q ∈ T, f q :=
      sum_le_sum_of_subset (filter_subset _ _ : L ⊆ T)
    change _ ≤ n.factorization z - ∑ p ∈ insert 2 S, f p
    omega
  calc
    L.card = ∑ q ∈ L, 1 := by simp
    _ ≤ ∑ q ∈ L, ∑ z ∈ S, (1 + q).factorization z := sum_le_sum hleaf
    _ = ∑ z ∈ S, ∑ q ∈ L, (1 + q).factorization z := sum_comm
    _ ≤ _ := sum_le_sum hcap

private theorem support_floor_at_least_two {m z : ℕ} (hm : 2 ≤ m)
    (hz : 2097 * (m + 3) + 4 * (m + 2) ≤ 4 * z) : 2626 ≤ z := by omega

private theorem support_floor_exactly_three {m z : ℕ} (hm : m = 3)
    (hz : 2097 * (m + 3) + 4 * (m + 2) ≤ 4 * z) : 3151 ≤ z := by omega

private theorem support_at_least_three {m z : ℕ} (hz : z < 13760 * (m - 2)) :
    3 ≤ m := by omega

private theorem two_member_phase {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 128 = 64) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩

/-- Exactly three repeated primes, with the small third prime and strengthened exponent phase. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    (∀ z ∈ S, 2097 * (S.card + 3) + 4 * (S.card + 2) ≤ 4 * z) →
    S.card = 3 → (∃ z ∈ S, 3151 ≤ z ∧ z < 13760) →
    n.factorization 67280421310721 % 256 = 0 →
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => (T.filter fun p => p ∣ 1+q).card=0 ∧
      1+q ≠ 2^(1+q).factorization 2).card ≤ A

/-- Residual capacity bound for four or more repeated primes. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    (∀ z ∈ S, 2097 * (S.card + 3) + 4 * (S.card + 2) ≤ 4 * z) →
    4 ≤ S.card →
    (∃ r ∈ S, (r = 137089 ∨ r = 274177) ∧
      ∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ r ∧ z < 13760 * (S.card - 2)) →
    (∑ z ∈ S, (n.factorization z -
      ∑ p ∈ insert 2 S, (1 + p ^ n.factorization p).factorization z)) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hnsq S hS hlarge cap hd4 h3 h5 h7 h19 hN hd16 hno32 h31 hsmall
    h223 h991 h1783 h48 lo hcard ha hrepeat
  have floor (z : ℕ) (hz : z ∈ S) :
      2097 * (S.card + 3) + 4 * (S.card + 2) ≤ 4 * z :=
    support_floor (fun w hw => (hlarge w hw).2) cap hz
  have floor' (z : ℕ) (hz : z ∈ S) : 2626 ≤ z :=
    support_floor_at_least_two hcard (floor z hz)
  have hQ := fermat_six_repeats hn hS h3 h5 floor' ha
  have hN' := hN S (Subset.refl _)
    (fun z hz => ⟨((hS z).mp hz).1, hlarge z hz⟩) cap
  have hEven := hN'.2 _ hQ (by decide)
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ S, r = 137089 ∨ r = 274177 := by
    rcases hrepeat with h | h
    · exact ⟨274177, (hS _).mpr ⟨by norm_num, by decide, h⟩, Or.inr rfl⟩
    · exact ⟨137089, (hS _).mpr ⟨by norm_num, by decide, h⟩, Or.inl rfl⟩
  obtain ⟨z, hz, hzQ, hzr, hzsmall⟩ :=
    another_small_repeat hQ hr (by rcases hr0 with rfl | rfl <;> decide)
      (by rcases hr0 with rfl | rfl <;> decide) lo
  have h3card := support_at_least_three hzsmall
  by_cases hEq : S.card = 3
  · have hz' : z < 13760 := by simpa only [hEq, show 3 - 2 = 1 by decide, mul_one] using hzsmall
    have hzlo := support_floor_exactly_three hEq (floor z hz)
    have hphase := three_support_phase hn hS hQ hr hr0 hz hz' hEq floor' hEven h3 h5 hsmall
    intro T
    exact (hA n hn hnsq S hS hlarge cap hd4 h3 h5 h7 h19 hN hd16 hno32 h31 hsmall
      h223 h991 h1783 h48 lo hcard ha hrepeat hQ hEven floor hEq ⟨z,hz,hzlo,hz'⟩ hphase).trans
      (le_max_left _ _)
  · have ha' : n.factorization 2 % 128 = 64 := by
      simpa only [Nat.factorization_def _ Nat.prime_two] using ha
    have hb := two_member_phase hn ha'
    have h4card : 4 ≤ S.card := lt_of_le_of_ne h3card (Ne.symm hEq)
    intro T
    exact (leaf_card_le_residual hn hS hb).trans
      ((hB n hn hnsq S hS hlarge cap hd4 h3 h5 h7 h19 hN hd16 hno32 h31 hsmall
        h223 h991 h1783 h48 lo hcard ha hrepeat hQ hEven floor h4card
        ⟨r,hr,hr0,z,hz,hzQ,hzr,hzsmall⟩).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R2
