import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1

/-!
# Repeated supplier of 8191 in the repeated-3967 branch

Proves the uniform bound `padicValNat 2 n ≤ 20` for this supplier case.
Adapted from KevinBigham's PR #56893, immutable revision
9f74fa9e2e7d3289b965eaab4ffaeb138a2706a9, implementing his proposed
transfer in note #268826. Target reduction: proxical's PR #55068.

The extra case b=63487 has b+1=2^11*31. Its odd exponent consumes the
simple 31 valuation, excluding all other simple 31 suppliers. The
sharpened rational cap then falls below 2, so no quadratic-nonresidue
assumption modulo 3967 is needed. All arithmetic is kernel checked.

Ancestor machinery: adammcarter, connoranderson, Rexarrior; supplier
restrictions: jaredwilder. Extension formalized by 7fff-zip.
-/

namespace Erdos1052H2R2H2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open Repeated3967 HeavyLeaves Caps

/- ### Part 1: Fermat-factor lower bound `∃ zF ∈ S, zF % 3 = 2 ∧ 65537 ≤ zF` -/

private def sqPowMod : ℕ → ℕ → ℕ
  | 0, m => 2 % m
  | k + 1, m =>
    let x := sqPowMod k m
    (x * x) % m

private lemma sqPowMod_eq (k m : ℕ) : sqPowMod k m = 2 ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [sqPowMod]
  | succ k ih =>
    simp only [sqPowMod, ih]
    rw [pow_succ, pow_mul, pow_two, ← Nat.mul_mod]

private lemma not_dvd_fermat_of_sqPowMod {k q : ℕ} (hq1 : 1 < q)
    (h : sqPowMod k q ≠ q - 1) : ¬ q ∣ 2 ^ (2 ^ k) + 1 := by
  intro hd
  have hmod : (2 ^ (2 ^ k) + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hd
  have hlt : 2 ^ (2 ^ k) % q < q := Nat.mod_lt _ (by omega)
  have hadd : (2 ^ (2 ^ k) % q + 1) % q = 0 := by
    rw [← Nat.add_mod_left] at hmod
    simpa [Nat.mod_eq_of_lt hq1] using hmod
  have heq : 2 ^ (2 ^ k) % q = q - 1 := by
    by_cases h1 : 2 ^ (2 ^ k) % q + 1 < q
    · rw [Nat.mod_eq_of_lt h1] at hadd; omega
    · omega
  exact h ((sqPowMod_eq k q).trans heq)

private lemma fermat_check_6 :
    (List.range 170).all (fun t => decide (sqPowMod 6 (257 + 384 * t) ≠ 256 + 384 * t)) = true := by
  decide

private lemma fermat_check_7 :
    (List.range 85).all (fun t => decide (sqPowMod 7 (257 + 768 * t) ≠ 256 + 768 * t)) = true := by
  decide

private lemma fermat_check_8 :
    (List.range 42).all (fun t => decide (sqPowMod 8 (1025 + 1536 * t) ≠ 1024 + 1536 * t)) = true := by
  decide

private lemma fermat_check_9 :
    (List.range 21).all (fun t => decide (sqPowMod 9 (1025 + 3072 * t) ≠ 1024 + 3072 * t)) = true := by
  decide

private lemma fermat_check_10 :
    (List.range 10).all (fun t => decide (sqPowMod 10 (4097 + 6144 * t) ≠ 4096 + 6144 * t)) = true := by
  decide

private lemma fermat_prime_order_dvd {k q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ (2 ^ k) + 1) : 2 ^ (k + 1) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : ((2 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2dvd)
  have hcast : ((2 : ZMod q) ^ (2 ^ k)) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ k) + 1) q).mpr hd
    simpa [Nat.cast_add, Nat.cast_pow] using this
  have hneg : (2 : ZMod q) ^ (2 ^ k) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hsq : (2 : ZMod q) ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]; norm_num
  have hne1 : (2 : ZMod q) ^ (2 ^ k) ≠ 1 := by
    rw [hneg]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        have := congrArg (fun x : ZMod q => x + 1) heq.symm
        simpa using this
      simpa [one_add_one_eq_two] using this
    exact h2ne (by simpa using h2z)
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne
  have hu_pow : u ^ (2 ^ (k + 1)) = 1 := by
    ext; simpa [u] using hsq
  have hu_half : u ^ (2 ^ k) ≠ 1 := by
    intro h1
    exact hne1 (by simpa [u] using congrArg Units.val h1)
  have hord_dvd : orderOf u ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hu_pow
  obtain ⟨j, hjle, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hjeq : j = k + 1 := by
    by_contra hne
    have hjk : j ≤ k := by omega
    have hpow : u ^ (2 ^ k) = 1 := by
      have hdv : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
      rw [← hord] at hdv
      exact orderOf_dvd_iff_pow_eq_one.mp hdv
    exact hu_half hpow
  have hcard : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq, hord, hjeq] at hcard
  exact hcard

private lemma fermat_prime_ge_65537 {k q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    (hk6 : 6 ≤ k) (hk11 : k ≠ 11) (hk12 : k ≠ 12) (hd : q ∣ 2 ^ (2 ^ k) + 1) :
    65537 ≤ q := by
  have hq2 : q ≠ 2 := by
    intro h; subst h
    have hpow : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    omega
  have hdv : 2 ^ (k + 1) ∣ q - 1 := fermat_prime_order_dvd hq hq2 hd
  by_contra hlt
  push Not at hlt
  have hq1 : 1 < q := hq.one_lt
  have hk15 : k < 15 := by
    by_contra hkge
    push Not at hkge
    have hpow : 65536 ≤ 2 ^ (k + 1) := by
      calc (65536 : ℕ) = 2 ^ 16 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 2 ^ (k + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) hdv
    omega
  interval_cases k
  · -- k = 6: 128 | q - 1, q % 3 = 2 => q = 257 + 384 * t, t < 170
    have hmod : q % 384 = 257 := by omega
    let t := q / 384
    have hqt : q = 257 + 384 * t := by omega
    have ht : t < 170 := by omega
    have hchk := (List.all_eq_true.mp fermat_check_6) t (List.mem_range.mpr ht)
    simp only [decide_eq_true_eq] at hchk
    exact not_dvd_fermat_of_sqPowMod hq1 (by rw [hqt]; simpa [show 257 + 384 * t - 1 = 256 + 384 * t by omega] using hchk) hd
  · -- k = 7: 256 | q - 1, q % 3 = 2 => q = 257 + 768 * t, t < 85
    have hmod : q % 768 = 257 := by omega
    let t := q / 768
    have hqt : q = 257 + 768 * t := by omega
    have ht : t < 85 := by omega
    have hchk := (List.all_eq_true.mp fermat_check_7) t (List.mem_range.mpr ht)
    simp only [decide_eq_true_eq] at hchk
    exact not_dvd_fermat_of_sqPowMod hq1 (by rw [hqt]; simpa [show 257 + 768 * t - 1 = 256 + 768 * t by omega] using hchk) hd
  · -- k = 8: 512 | q - 1, q % 3 = 2 => q = 1025 + 1536 * t, t < 42
    have hmod : q % 1536 = 1025 := by omega
    let t := q / 1536
    have hqt : q = 1025 + 1536 * t := by omega
    have ht : t < 42 := by omega
    have hchk := (List.all_eq_true.mp fermat_check_8) t (List.mem_range.mpr ht)
    simp only [decide_eq_true_eq] at hchk
    exact not_dvd_fermat_of_sqPowMod hq1 (by rw [hqt]; simpa [show 1025 + 1536 * t - 1 = 1024 + 1536 * t by omega] using hchk) hd
  · -- k = 9: 1024 | q - 1, q % 3 = 2 => q = 1025 + 3072 * t, t < 21
    have hmod : q % 3072 = 1025 := by omega
    let t := q / 3072
    have hqt : q = 1025 + 3072 * t := by omega
    have ht : t < 21 := by omega
    have hchk := (List.all_eq_true.mp fermat_check_9) t (List.mem_range.mpr ht)
    simp only [decide_eq_true_eq] at hchk
    exact not_dvd_fermat_of_sqPowMod hq1 (by rw [hqt]; simpa [show 1025 + 3072 * t - 1 = 1024 + 3072 * t by omega] using hchk) hd
  · -- k = 10: 2048 | q - 1, q % 3 = 2 => q = 4097 + 6144 * t, t < 10
    have hmod : q % 6144 = 4097 := by omega
    let t := q / 6144
    have hqt : q = 4097 + 6144 * t := by omega
    have ht : t < 10 := by omega
    have hchk := (List.all_eq_true.mp fermat_check_10) t (List.mem_range.mpr ht)
    simp only [decide_eq_true_eq] at hchk
    exact not_dvd_fermat_of_sqPowMod hq1 (by rw [hqt]; simpa [show 4097 + 6144 * t - 1 = 4096 + 6144 * t by omega] using hchk) hd
  · exact hk11 rfl
  · exact hk12 rfl
  · -- k = 13: 16384 | q - 1 and q % 3 = 2 and q < 65537 => q = 16385 (div by 5)
    have hqeq : q = 16385 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m := 5) (n := 16385) (by decide) (by decide) (by decide) hq
  · -- k = 14: 32768 | q - 1 and q % 3 = 2 and q < 65537 => impossible (32769 % 3 = 0)
    omega

private lemma exists_prime_mod3_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hm0 : m ≠ 0 := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpd : p ∣ m := Nat.minFac_dvd m
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ m := (Nat.dvd_of_mod_eq_zero h0).trans hpd
      omega
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp2⟩
    · have hp1 : p % 3 = 1 := by omega
      let q := m / p
      have hmq : m = p * q := (Nat.mul_div_cancel' hpd).symm
      have hqlt : q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hq3 : q % 3 = 2 := by
        have : (p * q) % 3 = 2 := hmq ▸ hm
        rw [Nat.mul_mod, hp1] at this
        omega
      obtain ⟨r, hrp, hrd, hr2⟩ := ih q hqlt hq3
      exact ⟨r, hrp, hrd.trans ⟨p, by rw [hmq, mul_comm]⟩, hr2⟩

private lemma exists_fermat_seed {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (_h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hcase : 64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧
        128 ∣ n.factorization 65537))
    (ha1 : padicValNat 2 n % 4096 ≠ 2048) (ha2 : padicValNat 2 n % 8192 ≠ 4096)
    (hm : 20 ≤ padicValNat 2 n) :
    ∃ zF ∈ S, zF % 3 = 2 ∧ 65537 ≤ zF := by
  rcases hcase with h64 | ⟨_, h65d, h65pos, h65_128⟩
  · let a := padicValNat 2 n
    have ha0 : a ≠ 0 := by omega
    obtain ⟨k, m, hmo, ham⟩ := Nat.exists_eq_two_pow_mul_odd ha0
    have hk6 : 6 ≤ k := by
      by_contra hlt
      push Not at hlt
      have h2k : ¬ 64 ∣ 2 ^ k * m := by
        intro hd
        have hcop : Nat.Coprime 64 m := by
          have : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
            (fun h2 => (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr h2))
          simpa [show (64 : ℕ) = 2 ^ 6 by norm_num] using this.pow_left 6
        have h64k : 64 ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right hd
        have hle : 64 ≤ 2 ^ k := Nat.le_of_dvd (by positivity) h64k
        have hlt2 : 2 ^ k < 2 ^ 6 := Nat.pow_lt_pow_right (by norm_num) hlt
        norm_num at hlt2; omega
      exact h2k (ham ▸ h64)
    have hk11 : k ≠ 11 := by
      intro h11; subst h11
      obtain ⟨j, rfl⟩ := hmo
      have : a % 4096 = 2048 := by
        have : a = 2048 + 4096 * j := by rw [ham]; ring
        omega
      exact ha1 this
    have hk12 : k ≠ 12 := by
      intro h12; subst h12
      obtain ⟨j, rfl⟩ := hmo
      have : a % 8192 = 4096 := by
        have : a = 4096 + 8192 * j := by rw [ham]; ring
        omega
      exact ha2 this
    have hFdvd : 2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
      have ht := hmo.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1
      rw [one_pow, ← pow_mul, ← ham] at ht
      exact ht
    have hF3 : (2 ^ (2 ^ k) + 1) % 3 = 2 := by
      have hev : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      obtain ⟨r, hr⟩ := hev
      have hpow : 2 ^ (2 ^ k) % 3 = 1 := by
        rw [hr, show r + r = 2 * r by omega, pow_mul, Nat.pow_mod]
        norm_num
      omega
    obtain ⟨zF, hzFp, hzFd, hzF3⟩ := exists_prime_mod3_two _ hF3
    have hzFge : 65537 ≤ zF := fermat_prime_ge_65537 hzFp hzF3 hk6 hk11 hk12 hzFd
    have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, h.2.ne'⟩
    have h2fac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    have hzF2n : zF ∣ 2 * n := by
      have hs := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2mem
      rw [prod_eq_two_mul h, h2fac, add_comm] at hs
      exact hzFd.trans (hFdvd.trans hs)
    have hzFn : zF ∣ n :=
      (hzFp.coprime_iff_not_dvd.mpr (fun h2 => by have := Nat.le_of_dvd (by decide) h2; omega)).dvd_of_dvd_mul_left hzF2n
    have hzFS : zF ∈ S := by
      by_contra hnotS
      have hpos := hzFp.factorization_pos_of_dvd h.2.ne' hzFn
      have hlt2 : ¬ 2 ≤ n.factorization zF := fun h2 =>
        hnotS ((hS zF).mpr ⟨hzFp, by omega, (hzFp.pow_dvd_iff_le_factorization h.2.ne').mpr h2⟩)
      have hf1 : n.factorization zF = 1 := by omega
      have h3S : 3 ∉ S := fun hh => by have := (adm 3 hh).1; omega
      have h5S : 5 ∉ S := fun hh => by have := (adm 5 hh).1; omega
      have h5pos := (show Nat.Prime 5 by norm_num).factorization_pos_of_dvd h.2.ne' h5
      have h5f1 : n.factorization 5 = 1 := by
        by_contra hne
        exact h5S ((hS 5).mpr ⟨by norm_num, by decide,
          ((show Nat.Prime 5 by norm_num).pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
      have hsub : ({5, zF} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, h.2.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨hzFp, hzFn, h.2.ne'⟩
      have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
      rw [prod_eq_two_mul h, Finset.prod_insert (by simp; omega), Finset.prod_singleton, h5f1, hf1] at hprod
      have h9 : 9 ∣ 2 * n := (mul_dvd_mul (by decide : 3 ∣ 1 + 5 ^ 1)
        (Nat.dvd_of_mod_eq_zero (by rw [pow_one]; omega) : 3 ∣ 1 + zF ^ 1)).trans hprod
      have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9
      exact h3S ((hS 3).mpr ⟨Nat.prime_three, by decide, h9n⟩)
    exact ⟨zF, hzFS, hzF3, hzFge⟩
  · have hge2 : 2 ≤ n.factorization 65537 := by
      have : 128 ≤ n.factorization 65537 := Nat.le_of_dvd h65pos h65_128
      omega
    have h65p : Nat.Prime 65537 := by norm_num
    have h65S : 65537 ∈ S :=
      (hS 65537).mpr ⟨h65p, by decide, (h65p.pow_dvd_iff_le_factorization h.2.ne').mpr hge2⟩
    exact ⟨65537, h65S, by decide, le_rfl⟩

/- ### Part 2: Sharpened child cutoffs and Mersenne root bound through `2^31 - 1` -/

private lemma shift_cutoff_local {p c X k t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1)
    (hbig : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = c ∨ t ≤ r)
    (ht : X < 2 * c * t) (hk : X < 2 * c * 2 ^ k) (hpx : p < X) :
    ∃ e, e < k ∧ p + 1 = 2 * c * 2 ^ e := by
  obtain ⟨e, m, hm, he⟩ := split_odd hp hp2 hc hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · rw [hm1, mul_one] at he
    refine ⟨e, ?_, he⟩
    by_contra! hke
    have hpow : 2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hke
    have hle := Nat.mul_le_mul_left (2 * c) hpow
    omega
  · obtain ⟨r, j, hr, hr2, rfl, hj⟩ := odd_prime_factor hm hm1
    have hrd : r ∣ p + 1 := ⟨2 * c * 2 ^ e * j, by rw [he]; ring⟩
    rcases hbig r hr hr2 hrd with rfl | hr
    · exact (hsq ⟨2 * 2 ^ e * j, by rw [he]; ring⟩).elim
    · have hle : t ≤ 2 ^ e * (r * j) :=
        hr.trans ((Nat.le_mul_of_pos_right r hj).trans (Nat.le_mul_of_pos_left _ he0))
      have hle' := Nat.mul_le_mul_left (2 * c) hle
      omega

private lemma not_prime_wit {p d : ℕ} (h1 : 1 < d) (h2 : d < p) (h3 : d ∣ p) : ¬ p.Prime :=
  Nat.not_prime_of_dvd_of_lt h3 (by omega) h2

private lemma T223sharp {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1) (hsq : ¬ 223 * 223 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 223 ∨ r = 607 ∨ 2100 ≤ r)
    (h1783 : p ≠ 1783) : 936599 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 12 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 12 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 223 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact h1783 rfl | exact not_prime_wit (d := 17) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 13) (by decide) (by decide) (by decide) hp
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 223 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with rfl | rfl | hge
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · have hj' : p + 1 = 2 * 223 * 607 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 4 := by omega
      obtain rfl : p = 2 * 223 * 607 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h1783
      interval_cases t
      · exact not_prime_wit (d := 11) (by decide) (by decide) (by decide) hp
      · exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp
      · exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

private lemma T31sharp2 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r)
    (h61 : p ≠ 61) (h991 : p ≠ 991) (h3967 : p ≠ 3967) (h37633 : p ≠ 37633) (h63487 : p ≠ 63487) :
    130199 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 12 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 12 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 31 * 2 ^ e - 1 := by omega
    clear hj hd hsq h3 hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    all_goals first | exact h61 rfl | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 13) (by decide) (by decide) (by decide) hp | exact h991 rfl | exact h3967 rfl | exact not_prime_wit (d := 59) (by decide) (by decide) (by decide) hp | exact h63487 rfl
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 31 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with rfl | rfl | rfl | hge
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · have hj' : p + 1 = 2 * 31 * 223 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 10 := by omega
      obtain rfl : p = 2 * 31 * 223 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h61 h991 h3967 h37633 h63487
      interval_cases t
      all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 19) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 29) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 17) (by decide) (by decide) (by decide) hp | exact h3 (by decide)
    · have hj' : p + 1 = 2 * 31 * 607 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 4 := by omega
      obtain rfl : p = 2 * 31 * 607 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h61 h991 h3967 h63487
      interval_cases t
      · exact h37633 rfl
      · exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp
      · exact h3 (by decide)
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

private lemma T607sharp_loc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 607 ∣ p + 1) (hsq : ¬ 607 * 607 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 607 ≤ r)
    (hn1213 : p ≠ 1213) (hn19423 : p ≠ 19423) : 310783 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 8) (t := 608) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => by have := hmin r hr hr2 hrd; omega) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 607 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact hn1213 rfl | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact hn19423 rfl

private lemma T19423sharp2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 19423 ∣ p + 1) (hsq : ¬ 19423 * 19423 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
    (hn155383 : p ≠ 155383) : 81576599 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 12) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 19423 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact hn155383 rfl | exact not_prime_wit (d := 11) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 2693) (by decide) (by decide) (by decide) hp

private lemma T7933sharp2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 7933 ∣ p + 1) (hsq : ¬ 7933 * 7933 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
    (hn63463 : p ≠ 63463) : 1015423 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 6) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 7933 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact hn63463 rfl

private lemma T8191sharp_loc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 8191 ∣ p + 1) (hsq : ¬ 8191 * 8191 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
    (hn16381 : p ≠ 16381) : 262111 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 4) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 8191 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact hn16381 rfl | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 7) (by decide) (by decide) (by decide) hp

private lemma T16381sharp_loc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 16381 ∣ p + 1) (hsq : ¬ 16381 * 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 33548287 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 10) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 16381 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 181) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 7) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 19) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 233) (by decide) (by decide) (by decide) hp

private lemma T37633sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 37633 ∣ p + 1) (hsq : ¬ 37633 * 37633 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 158058599 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 12) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 37633 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 7) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 223) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 43) (by decide) (by decide) (by decide) hp

private lemma T63463sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 63463 ∣ p + 1) (hsq : ¬ 63463 * 63463 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 266544599 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 12) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 63463 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 7) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 17) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 373) (by decide) (by decide) (by decide) hp

private lemma T63487sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 63487 ∣ p + 1) (hsq : ¬ 63487 * 63487 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 266645399 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 12) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 63487 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 7) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 1051) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 13) (by decide) (by decide) (by decide) hp

private lemma T155383sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 155383 ∣ p + 1) (hsq : ¬ 155383 * 155383 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 652608599 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 12) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 155383 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 89) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 7) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 37) (by decide) (by decide) (by decide) hp

private lemma T126943sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 126943 ∣ p + 1) (hsq : ¬ 126943 * 126943 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 16248703 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 6) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 126943 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 211) (by decide) (by decide) (by decide) hp

private lemma T131071sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 131071 ∣ p + 1) (hsq : ¬ 131071 * 131071 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 4194271 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 4) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 131071 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 11) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 13) (by decide) (by decide) (by decide) hp

private lemma T524287sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 524287 ∣ p + 1) (hsq : ¬ 524287 * 524287 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
    (hn1048573 : p ≠ 1048573) : 16777183 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 4) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 524287 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact hn1048573 rfl | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp

private lemma T1048573sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1048573 ∣ p + 1) (hsq : ¬ 1048573 * 1048573 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 2147477503 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff_local (k := 10) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 1048573 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e
  all_goals first | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 7) (by decide) (by decide) (by decide) hp | exact not_prime_wit (d := 13) (by decide) (by decide) (by decide) hp

private lemma mersenne_lt_31 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k)
    (hge : 131071 ≤ q) (hlt : q < 2147483647) : q = 131071 ∨ q = 524287 := by
  have hk17 : 17 ≤ k := by
    by_contra h
    have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  obtain rfl : q = 2 ^ k - 1 := by omega
  clear hk hge hlt
  interval_cases k
  all_goals first | exact Or.inl rfl | exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hq).elim | exact Or.inr rfl | exact (not_prime_wit (d := 7) (by decide) (by decide) (by decide) hq).elim | exact (not_prime_wit (d := 47) (by decide) (by decide) (by decide) hq).elim | exact (not_prime_wit (d := 31) (by decide) (by decide) (by decide) hq).elim | exact (not_prime_wit (d := 233) (by decide) (by decide) (by decide) hq).elim

private lemma mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hlow : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤
      (β 3 * β 7 * β 31 * β 127) * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2
        · exact h8)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  let Lhi := L.filter (fun q => ¬ q < 131071)
  have hmemHi : ∀ q ∈ Lhi, q ∈ L ∧ 131071 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq; exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not Lhi (fun q => q < 2147483647) β
  have hmid : ∏ q ∈ Lhi.filter (fun q => q < 2147483647), β q ≤ β 131071 * β 524287 := by
    have hsub : Lhi.filter (fun q => q < 2147483647) ⊆ ({131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqHi, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemHi q hqHi
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_lt_31 (hLp q hqL) hk hge hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemHi i (Finset.mem_filter.mp hi).1).1).1.le) (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h17
        · exact h19)
    have e : ∏ q ∈ ({131071, 524287} : Finset ℕ), β q = β 131071 * β 524287 := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    rwa [e] at h
  have htail : ∏ q ∈ Lhi.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hmemT : ∀ q ∈ Lhi.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq; exact ⟨(hmemHi q h1).1, by omega⟩
    have hle : ∏ q ∈ Lhi.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ Lhi.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this; omega)
    exact hle.trans (htb.trans (by norm_num))
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ Lhi.filter (fun q => q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemHi q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ Lhi.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemHi q (Finset.mem_filter.mp hq).1).1).1.le
  have hhi : ∏ q ∈ Lhi, β q ≤ β 131071 * β 524287 * (536870912 / 536870911) := by
    rw [← hsplit2]
    exact mul_le_mul hmid htail hnnB (by nlinarith)
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * β 8191 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h80 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hprod : ∏ q ∈ L, β q ≤
      ((β 3 * β 7 * β 31 * β 127) * β 8191) * (β 131071 * β 524287 * (536870912 / 536870911)) := by
    rw [← hsplit]
    exact mul_le_mul hlow hhi (by rw [← hsplit2]; exact mul_nonneg hnnA hnnB) hM0
  exact hprod.trans_eq (by ring)

/- ### Part 3: Sharpened leaf bounds for `S.card = 4` and `S.card = 3` -/

private lemma heavyFiber_ge9_lb {q k : ℕ} (hqP : q.Prime) (hn7 : q ≠ 7933) (hn126 : q ≠ 126943)
    (hk1 : 1 ≤ k) (hk : q + 1 = 2 ^ k * 3967) : 2031104 ≤ q + 1 := by
  by_contra hlt
  have hk9 : k < 9 := by
    by_contra hkge
    have hpow : 512 ≤ 2 ^ k := by
      calc (512 : ℕ) = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have := Nat.mul_le_mul_right 3967 hpow
    omega
  obtain rfl : q = 2 ^ k * 3967 - 1 := by omega
  clear hk hlt
  interval_cases k
  all_goals first | exact hn7 rfl | exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hqP | exact not_prime_wit (d := 5) (by decide) (by decide) (by decide) hqP | exact hn126 rfl

private lemma heavyFiber_ge9 (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 7933 ∧ q ≠ 126943 ∧ (q + 1) % 3 = 2 ∧
      ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 3967) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * 2031104 / (3 * 2031104 - 8) := by
  have hge : ∀ q ∈ Q, 2031104 ≤ q + 1 := fun q hq => by
    obtain ⟨hqP, hn7, hn126, _, k, hk1, hk⟩ := hQ q hq
    exact heavyFiber_ge9_lb hqP hn7 hn126 hk1 hk
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨_, _, _, h3, k, _, he⟩ := hQ q hq
    obtain ⟨_, _, _, h3', k', _, he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have hpow : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have := Nat.mul_le_mul_right 3967 hpow
      omega
    by_cases h1 : k' = k + 1
    · subst h1; rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have hpow : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hmul : 2 ^ (k + 2) * 3967 ≤ 2 ^ k' * 3967 := Nat.mul_le_mul_right 3967 hpow
      have h4eq : 4 * (q + 1) = 2 ^ (k + 2) * 3967 := by rw [he, pow_add]; ring
      linarith
  exact (quad_tail Q.card Q 2031104 rfl (by norm_num) hge hq4).trans (by norm_num)

private lemma fiber_16381 (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 16381) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + 4 / (12 * 16381 - 4) := by
  have hge : ∀ q ∈ Q, 131048 ≤ q + 1 := by
    intro q hq
    obtain ⟨hqP, h3, k, hk1, hk⟩ := hQ q hq
    by_contra hlt
    have hk3 : k < 3 := by
      by_contra hkge
      have hpow : 8 ≤ 2 ^ k := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have := Nat.mul_le_mul_right 16381 hpow
      omega
    obtain rfl : q = 2 ^ k * 16381 - 1 := by omega
    clear hk h3 hlt
    interval_cases k
    · exact not_prime_wit (d := 181) (by decide) (by decide) (by decide) hqP
    · exact not_prime_wit (d := 3) (by decide) (by decide) (by decide) hqP
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨_, h3, k, _, he⟩ := hQ q hq
    obtain ⟨_, h3', k', _, he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have hpow : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have := Nat.mul_le_mul_right 16381 hpow
      omega
    by_cases h1 : k' = k + 1
    · subst h1; rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have hpow : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have := Nat.mul_le_mul_right 16381 hpow
      rw [pow_add] at this; omega
  exact (quad_tail Q.card Q 131048 rfl (by norm_num) hge hq4).trans (by norm_num)

private lemma leaf_split_bound {S P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hN : ∀ z ∈ S, z.Prime ∧ 2100 ≤ z)
    (b7933_val b126943_val Dother : ℚ)
    (hb7 : 1 ≤ b7933_val) (hb126 : 1 ≤ b126943_val)
    (_hD0 : 0 ≤ Dother) (hD1 : Dother < 1)
    (uWeight : ℕ → ℚ)
    (huNonneg : ∀ u, 3 ≤ u → 0 ≤ uWeight u)
    (huFiber : ∀ u, 3 ≤ u → u % 3 ≠ 0 → u ≠ 3967 →
      ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) →
        ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + uWeight u)
    (hSum : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 3967 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
      ∑ u ∈ U, uWeight u ≤ Dother)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, q ∈ P ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) :
    ∏ q ∈ L, (if q = 7933 then b7933_val else if q = 126943 then b126943_val else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      b7933_val * b126943_val * (3 * 2031104 / (3 * 2031104 - 8)) * (1 / (1 - Dother)) := by
  let w (q : ℕ) : ℚ :=
    if q = 7933 then b7933_val else if q = 126943 then b126943_val else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  change (∏ q ∈ L, w q) ≤ _
  let L' := (L.erase 7933).erase 126943
  have hL'_sub : L' ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hL'_w : ∏ q ∈ L', w q = ∏ q ∈ L', (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hn126 : q ≠ 126943 := Finset.ne_of_mem_erase hq
    have hn7 : q ≠ 7933 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    simp [w, hn7, hn126]
  have hL'_nn : 0 ≤ ∏ q ∈ L', w q := by
    rw [hL'_w]
    refine Finset.prod_nonneg fun q hq => ?_
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hL q (hL'_sub hq)).1).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  -- Split L' by u = oddPart(q+1) into u = 3967 and u ≠ 3967
  let g (q : ℕ) : ℕ := (q + 1) / 2 ^ (q + 1).factorization 2
  have hu : ∀ q ∈ L', g q ≠ 0 ∧ ¬ 2 ∣ g q ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * g q := fun q hq => by
    have hqp := hP q (hL q (hL'_sub hq)).1
    have h2 : 2 ∣ q + 1 := by
      obtain ⟨k, hk⟩ := hqp.1.odd_of_ne_two hqp.2; omega
    have hN0 : q + 1 ≠ 0 := by omega
    exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
      Nat.prime_two.factorization_pos_of_dvd hN0 h2,
      (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  have hsplit3967 := Finset.prod_filter_mul_prod_filter_not L' (fun q => g q = 3967)
    (fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have h3967_bd : ∏ q ∈ L'.filter (fun q => g q = 3967), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      3 * 2031104 / (3 * 2031104 - 8) := by
    apply heavyFiber_ge9
    intro q hq
    obtain ⟨hqL', hgq⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, _, hk1, hhe⟩ := hu q hqL'
    refine ⟨(hP q (hL q (hL'_sub hqL')).1).1, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hqL'),
      Finset.ne_of_mem_erase hqL', (hL q (hL'_sub hqL')).2.1, _, hk1, ?_⟩
    rwa [hgq] at hhe
  let Lrest := L'.filter (fun q => ¬ g q = 3967)
  have hrest_bd : ∏ q ∈ Lrest, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - Dother) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Lrest.image g)
      (fun x hx => Finset.mem_image_of_mem g hx)]
    let U := Lrest.image g
    have hUprop : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 3967 ∧
        ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
      intro u huU
      obtain ⟨q, hqR, rfl⟩ := Finset.mem_image.mp huU
      obtain ⟨hqL', hne3967⟩ := Finset.mem_filter.mp hqR
      obtain ⟨hg0, hgodd, _, _⟩ := hu q hqL'
      have hqL := hL q (hL'_sub hqL')
      have hdvd : g q ∣ q + 1 := Nat.ordCompl_dvd (q + 1) 2
      have hrS : ∀ r : ℕ, r.Prime → r ∣ g q → r ∈ S := fun r hr hrd =>
        hqL.2.2.2 r hr (fun h2 => hgodd (h2 ▸ hrd)) (hrd.trans hdvd)
      have hg1 : g q ≠ 1 := hqL.2.2.1
      have hg2 : g q ≠ 2 := fun h2 => hgodd (by rw [h2])
      refine ⟨by omega, fun h30 => ?_, hg0, hg1, hne3967, hrS⟩
      have := (hN 3 (hrS 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero h30))).2
      omega
    have h1 : ∏ u ∈ U, ∏ x ∈ Lrest.filter (fun x => g x = u), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ∏ u ∈ U, (1 + uWeight u) := by
      refine Finset.prod_le_prod (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u huU => ?_)
      · have hq2 : (2 : ℚ) ≤ x := by
          exact_mod_cast (hP x (hL x (hL'_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1).1.two_le
        exact div_nonneg (by linarith) (by linarith)
      · obtain ⟨hu3, hu3n, _, _, hu3967, _⟩ := hUprop u huU
        apply huFiber u hu3 hu3n hu3967
        intro q hq
        obtain ⟨hqR, hgu⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqL', _⟩ := Finset.mem_filter.mp hqR
        obtain ⟨_, _, hk1, hhe⟩ := hu q hqL'
        exact ⟨(hP q (hL q (hL'_sub hqL')).1).1, (hL q (hL'_sub hqL')).2.1, _, hk1, by rwa [hgu] at hhe⟩
    have hsumU := hSum U (fun u huU => (hUprop u huU).2.2)
    have hnnU : ∀ u ∈ U, 0 ≤ uWeight u := fun u huU => huNonneg u (hUprop u huU).1
    have hprod0 : 0 ≤ ∏ u ∈ U, (1 + uWeight u) :=
      Finset.prod_nonneg fun u huU => by linarith [hnnU u huU]
    have hL1 := one_sub_sum_mul_prod_le U uWeight hnnU
    have h2 : ∏ u ∈ U, (1 + uWeight u) ≤ 1 / (1 - Dother) := by
      rw [le_div_iff₀ (by linarith)]
      have hcmp : 1 - Dother ≤ 1 - ∑ u ∈ U, uWeight u := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hcmp hprod0]
    exact h1.trans h2
  have hL'_bd : ∏ q ∈ L', w q ≤ (3 * 2031104 / (3 * 2031104 - 8)) * (1 / (1 - Dother)) := by
    rw [hL'_w, ← hsplit3967]
    have hnnR : 0 ≤ ∏ q ∈ Lrest, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => by
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hL q (hL'_sub (Finset.mem_filter.mp hq).1)).1).1.two_le
        exact div_nonneg (by linarith) (by linarith)
    exact mul_le_mul h3967_bd hrest_bd hnnR (by norm_num)
  have hL_step1 : ∏ q ∈ L.erase 7933, w q ≤ b126943_val * ∏ q ∈ L', w q := by
    by_cases h126 : 126943 ∈ L.erase 7933
    · rw [← Finset.mul_prod_erase (L.erase 7933) w h126]
      have hw126 : w 126943 = b126943_val := by simp [w]
      rw [hw126]
    · have : L' = L.erase 7933 := Finset.erase_eq_of_notMem h126
      rw [this]
      exact le_mul_of_one_le_left (by rwa [← this]) hb126
  have hL_step2 : ∏ q ∈ L, w q ≤ b7933_val * ∏ q ∈ L.erase 7933, w q := by
    by_cases h7 : 7933 ∈ L
    · rw [← Finset.mul_prod_erase L w h7]
      have hw7 : w 7933 = b7933_val := by simp [w]
      rw [hw7]
    · rw [Finset.erase_eq_of_notMem h7]
      exact le_mul_of_one_le_left (by
        rw [← Finset.erase_eq_of_notMem h7]
        by_cases h126 : 126943 ∈ L.erase 7933
        · rw [← Finset.mul_prod_erase (L.erase 7933) w h126]
          have : w 126943 = b126943_val := by simp [w]
          rw [this]; exact mul_nonneg (by linarith) hL'_nn
        · rwa [← Finset.erase_eq_of_notMem h126]) hb7
  calc ∏ q ∈ L, w q
      ≤ b7933_val * ∏ q ∈ L.erase 7933, w q := hL_step2
    _ ≤ b7933_val * (b126943_val * ∏ q ∈ L', w q) := mul_le_mul_of_nonneg_left hL_step1 (by linarith)
    _ ≤ b7933_val * (b126943_val * ((3 * 2031104 / (3 * 2031104 - 8)) * (1 / (1 - Dother)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL'_bd (by linarith)) (by linarith)
    _ = b7933_val * b126943_val * (3 * 2031104 / (3 * 2031104 - 8)) * (1 / (1 - Dother)) := by ring

private lemma card4_member_ge {S : Finset ℕ} (hs : 3967 ∈ S) (hcard : S.card = 4)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) (hne : z ≠ 3967) : 50003 ≤ z := by
  have lower (q : ℕ) (hq : q ∈ S) : 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) := by
    have hq' : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hsize q hq
    rw [le_div_iff₀ (by linarith)]; linarith
  have hsub : ({3967, z} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have H := (Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun q hq => zero_le_one.trans (lower q (hsub hq))) (fun q hq _ => lower q hq)).trans hbudget
  rw [Finset.prod_insert (by simp [Ne.symm hne]), Finset.prod_singleton, hcard] at H
  have hz7 : (7 : ℚ) ≤ z := by have := hsize z hz; rw [hcard] at this; exact_mod_cast this
  norm_num at H
  rw [show (z : ℚ) - 2 - 4 = (z : ℚ) - 6 by ring] at H
  have h1 : ((z : ℚ) + 1) / ((z : ℚ) - 6) ≤ (2101 / 2097 : ℚ) * (3961 / 3968) := by linarith
  rw [div_le_iff₀ (by linarith)] at h1
  have h50002 : 50002 < z := by exact_mod_cast (show (50002 : ℚ) < z by linarith)
  omega

private lemma card3_member_ge {S : Finset ℕ} (hs : 3967 ∈ S) (hcard : S.card = 3)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) (hne : z ≠ 3967) : 15292 ≤ z := by
  have lower (q : ℕ) (hq : q ∈ S) : 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) := by
    have hq' : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hsize q hq
    rw [le_div_iff₀ (by linarith)]; linarith
  have hsub : ({3967, z} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have H := (Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun q hq => zero_le_one.trans (lower q (hsub hq))) (fun q hq _ => lower q hq)).trans hbudget
  rw [Finset.prod_insert (by simp [Ne.symm hne]), Finset.prod_singleton, hcard] at H
  have hz6 : (6 : ℚ) ≤ z := by have := hsize z hz; rw [hcard] at this; exact_mod_cast this
  norm_num at H
  rw [show (z : ℚ) - 2 - 3 = (z : ℚ) - 5 by ring] at H
  have h1 : ((z : ℚ) + 1) / ((z : ℚ) - 5) ≤ (2101 / 2097 : ℚ) * (3962 / 3968) := by linarith
  rw [div_le_iff₀ (by linarith)] at h1
  have h15291 : 15291 < z := by exact_mod_cast (show (15291 : ℚ) < z by linarith)
  omega

private lemma card4_smooth_weight {S : Finset ℕ} (hs : 3967 ∈ S) (hcard : S.card = 4)
    (hp : ∀ z ∈ S, z.Prime) (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 3967 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    ∑ u ∈ U, (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      26762 / 1000000000 := by
  -- Every u ∈ U satisfies 50000 ≤ u
  have hu50k : ∀ u ∈ U, 50000 ≤ u := by
    intro u hu
    obtain ⟨hu0, hu1, hu3967, hfac⟩ := hU u hu
    by_cases hother : ∃ r, r.Prime ∧ r ∣ u ∧ r ≠ 3967
    · obtain ⟨r, hrp, hrd, hrne⟩ := hother
      have h50 := card4_member_ge hs hcard hsize hbudget (hfac r hrp hrd) hrne
      exact (by omega : 50000 ≤ 50003).trans (h50.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hrd))
    · push Not at hother
      have h3967d : 3967 ∣ u := by
        have hmin := Nat.minFac_dvd u
        have hminp := Nat.minFac_prime hu1
        rwa [hother _ hminp hmin] at hmin
      obtain ⟨k, hk⟩ := h3967d
      have hk1 : k ≠ 1 := by rintro rfl; exact hu3967 (by omega)
      have hk0 : k ≠ 0 := by rintro rfl; exact hu0 (by omega)
      have h3967k : 3967 ∣ k := by
        have hmin := Nat.minFac_dvd k
        have hminp := Nat.minFac_prime hk1
        have hminu : k.minFac ∣ u := hmin.trans ⟨3967, by rw [hk, mul_comm]⟩
        rwa [hother _ hminp hminu] at hmin
      have hle : 3967 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h3967k
      nlinarith
  -- Step 1: pointwise weight <= (133337 / 100000) * (1 / u)
  have hpt : ∀ u ∈ U,
      (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        (133337 / 100000 : ℚ) * (1 / (u : ℚ)) := by
    intro u hu
    have huq : (50000 : ℚ) ≤ u := by exact_mod_cast hu50k u hu
    simp only [← mul_div_assoc, mul_one]
    split
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  -- Step 2: Euler product bound on T = S.erase 3967 with k = 4
  let T := S.erase 3967
  let f (z : ℕ) : ℚ := 7 / ((z : ℚ) - 6)
  have hden (z : ℕ) (hz : z ∈ S) : (0 : ℚ) < (z : ℚ) - 6 := by
    have : (7 : ℚ) ≤ z := by have := hsize z hz; rw [hcard] at this; exact_mod_cast this
    linarith
  have hf (z : ℕ) (hz : z ∈ S) : 0 ≤ f z := div_nonneg (by norm_num) (hden z hz).le
  have hterm (z : ℕ) (hz : z ∈ S) : 1 + f z = ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    rw [hcard]; push_cast
    rw [show (z : ℚ) - 2 - 4 = (z : ℚ) - 6 by ring]
    dsimp [f]; field_simp [(hden z hz).ne']; ring
  have hprod : ∏ z ∈ S, (1 + f z) ≤ 2101 / 2097 :=
    (Finset.prod_congr rfl hterm).trans_le hbudget
  have hTprod : ∏ z ∈ T, (1 + f z) ≤ (2101 / 2097 : ℚ) * (3961 / 3968) := by
    have h1 := hprod
    rw [← Finset.mul_prod_erase S (fun z => 1 + f z) hs] at h1
    have h3967f : 1 + f 3967 = 3968 / 3961 := by norm_num [f]
    rw [h3967f] at h1
    linarith
  have hEulerT : ∏ z ∈ T, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      1 + (1 / 7 : ℚ) * ((2101 / 2097) * (3961 / 3968) - 1) := by
    calc ∏ z ∈ T, ((z : ℚ) / ((z : ℚ) - 1))
        ≤ ∏ z ∈ T, (1 + (1 / 7 : ℚ) * f z) := by
          refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
          · have hd := hden z (Finset.mem_of_mem_erase hz)
            exact div_nonneg (Nat.cast_nonneg z) (by linarith)
          · have hd := hden z (Finset.mem_of_mem_erase hz)
            have he : (z : ℚ) / ((z : ℚ) - 1) = 1 + 1 / ((z : ℚ) - 1) := by
              field_simp [(show (z : ℚ) - 1 ≠ 0 by linarith)]; ring
            have hcmp : 1 / ((z : ℚ) - 1) ≤ (1 / 7 : ℚ) * f z := by
              dsimp [f]
              rw [show (1 / 7 : ℚ) * (7 / ((z : ℚ) - 6)) = 1 / ((z : ℚ) - 6) by ring]
              exact div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
            linarith
      _ ≤ 1 + (1 / 7 : ℚ) * ((∏ z ∈ T, (1 + f z)) - 1) :=
          prod_one_add_mul_le T f (1 / 7) (by norm_num) (by norm_num)
            (fun z hz => hf z (Finset.mem_of_mem_erase hz))
      _ ≤ 1 + (1 / 7 : ℚ) * ((2101 / 2097) * (3961 / 3968) - 1) := by linarith
  have hEulerS : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      (3967 / 3966 : ℚ) * (1 + (1 / 7 : ℚ) * ((2101 / 2097) * (3961 / 3968) - 1)) := by
    rw [← Finset.mul_prod_erase S (fun z : ℕ => (z : ℚ) / ((z : ℚ) - 1)) hs]
    have h := mul_le_mul_of_nonneg_left hEulerT (by norm_num : (0 : ℚ) ≤ 3967 / 3966)
    norm_num at h ⊢; exact h
  have hsmooth : ∀ u ∈ insert 1 (insert 3967 U), u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨by decide, fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · refine ⟨by decide, fun r hr hd => ?_⟩
        rw [(Nat.prime_dvd_prime_iff_eq hr (hp _ hs)).mp hd]; exact hs
      · exact ⟨(hU u hu).1, (hU u hu).2.2.2⟩
  have hrec := (smooth_recip S hp _ hsmooth).trans hEulerS
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have h3U : 3967 ∉ U := fun h => (hU 3967 h).2.2.1 rfl
  rw [Finset.sum_insert (by simp [h1U]), Finset.sum_insert h3U] at hrec
  have hsum_rec : ∑ u ∈ U, 1 / (u : ℚ) ≤ 20070 / 1000000000 := by
    norm_num at hrec ⊢; linarith
  calc ∑ u ∈ U, (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      ≤ ∑ u ∈ U, (133337 / 100000 : ℚ) * (1 / (u : ℚ)) := Finset.sum_le_sum hpt
    _ = (133337 / 100000 : ℚ) * ∑ u ∈ U, 1 / (u : ℚ) := by rw [Finset.mul_sum]
    _ ≤ (133337 / 100000 : ℚ) * (20070 / 1000000000) :=
        mul_le_mul_of_nonneg_left hsum_rec (by norm_num)
    _ ≤ 26762 / 1000000000 := by norm_num

private lemma three_repeater_tail {zF b : ℕ} (hzFp : zF.Prime) (hbp : b.Prime)
    (hzFge : 65537 ≤ zF) (hbge : 15292 ≤ b)
    (h12 : zF ≠ 3967) (h13 : b ≠ 3967) (h23 : b ≠ zF)
    (V : Finset ℕ)
    (hV : ∀ u ∈ V, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967, zF, b} : Finset ℕ))
    (h1 : 1 ∉ V) (h3967 : 3967 ∉ V) (hzFV : zF ∉ V) (hbV : b ∉ V) :
    ∑ u ∈ V, 1 / (u : ℚ) ≤ 1 / 10000000 := by
  have hp3967 : Nat.Prime 3967 := by norm_num
  have hP : ∀ x ∈ ({3967, zF, b} : Finset ℕ), x.Prime := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsmooth : ∀ u ∈ insert 1 (insert 3967 (insert zF (insert b V))),
      u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967, zF, b} : Finset ℕ) := by
    intro u hu
    simp only [mem_insert] at hu
    rcases hu with rfl | rfl | rfl | rfl | hu
    · exact ⟨by decide, fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · exact ⟨by decide, fun r hr hd => by rw [(Nat.prime_dvd_prime_iff_eq hr hp3967).mp hd]; simp⟩
    · exact ⟨hzFp.ne_zero, fun r hr hd => by rw [(Nat.prime_dvd_prime_iff_eq hr hzFp).mp hd]; simp⟩
    · exact ⟨hbp.ne_zero, fun r hr hd => by rw [(Nat.prime_dvd_prime_iff_eq hr hbp).mp hd]; simp⟩
    · exact hV u hu
  have h := smooth_recip _ hP _ hsmooth
  have h1' : 1 ∉ insert 3967 (insert zF (insert b V)) := by simp [h1]; omega
  have h3967' : 3967 ∉ insert zF (insert b V) := by simp [Ne.symm h12, Ne.symm h13, h3967]
  have hzF' : zF ∉ insert b V := by simp [Ne.symm h23, hzFV]
  rw [Finset.sum_insert h1', Finset.sum_insert h3967', Finset.sum_insert hzF', Finset.sum_insert hbV,
    Finset.prod_insert (by simp [Ne.symm h12, Ne.symm h13]),
    Finset.prod_insert (by simp [Ne.symm h23]), Finset.prod_singleton] at h
  have hy : (65537 : ℚ) ≤ zF := by exact_mod_cast hzFge
  have hz : (15292 : ℚ) ≤ b := by exact_mod_cast hbge
  have hid : (3967 / 3966 : ℚ) * ((zF : ℚ) / ((zF : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) -
      1 - 1 / 3967 - 1 / (zF : ℚ) - 1 / (b : ℚ) =
      1 / (3966 * 3967) + 1 / ((zF : ℚ) * ((zF : ℚ) - 1)) + 1 / ((b : ℚ) * ((b : ℚ) - 1)) +
      1 / (3966 * ((zF : ℚ) - 1)) + 1 / (3966 * ((b : ℚ) - 1)) +
      1 / (((zF : ℚ) - 1) * ((b : ℚ) - 1)) + 1 / (3966 * ((zF : ℚ) - 1) * ((b : ℚ) - 1)) := by
    field_simp [(show (zF : ℚ) ≠ 0 by linarith), (show (zF : ℚ) - 1 ≠ 0 by linarith),
      (show (b : ℚ) ≠ 0 by linarith), (show (b : ℚ) - 1 ≠ 0 by linarith)]
    ring
  have t1 : (1 : ℚ) / ((zF : ℚ) * ((zF : ℚ) - 1)) ≤ 1 / (65537 * 65536) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul hy (by linarith) (by norm_num) (by linarith))
  have t2 : (1 : ℚ) / ((b : ℚ) * ((b : ℚ) - 1)) ≤ 1 / (15292 * 15291) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul hz (by linarith) (by norm_num) (by linarith))
  have t3 : (1 : ℚ) / (3966 * ((zF : ℚ) - 1)) ≤ 1 / (3966 * 65536) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have t4 : (1 : ℚ) / (3966 * ((b : ℚ) - 1)) ≤ 1 / (3966 * 15291) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have t5 : (1 : ℚ) / (((zF : ℚ) - 1) * ((b : ℚ) - 1)) ≤ 1 / (65536 * 15291) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
  have t6 : (1 : ℚ) / (3966 * ((zF : ℚ) - 1) * ((b : ℚ) - 1)) ≤ 1 / (3966 * 65536 * 15291) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul (by linarith : (3966 * 65536 : ℚ) ≤ 3966 * ((zF : ℚ) - 1)) (by linarith) (by norm_num) (by linarith))
  have hbound : (3967 / 3966 : ℚ) * ((zF : ℚ) / ((zF : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) -
      1 - 1 / 3967 - 1 / (zF : ℚ) - 1 / (b : ℚ) ≤ 1 / 10000000 := by
    rw [hid]
    have hsum : (1 : ℚ) / (3966 * 3967) + 1 / (65537 * 65536) + 1 / (15292 * 15291) +
        1 / (3966 * 65536) + 1 / (3966 * 15291) + 1 / (65536 * 15291) +
        1 / (3966 * 65536 * 15291) ≤ 1 / 10000000 := by norm_num
    linarith
  have h' : ∑ u ∈ V, 1 / (u : ℚ) ≤
      (3967 / 3966 : ℚ) * ((zF : ℚ) / ((zF : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) -
      1 - 1 / 3967 - 1 / (zF : ℚ) - 1 / (b : ℚ) := by
    norm_num at h ⊢; linarith
  exact h'.trans hbound

private lemma card3_smooth_weight {S : Finset ℕ} {zF b : ℕ}
    (hSeq : S = {3967, zF, b}) (hzFp : zF.Prime) (hbp : b.Prime)
    (hzF3 : zF % 3 = 2) (hb3 : b % 3 = 1)
    (hzFge : 65537 ≤ zF) (hbge : 15292 ≤ b) (hbne : b ≠ 3967)
    (wb : ℚ) (hwb0 : 0 ≤ wb)
    (uWeight : ℕ → ℚ)
    (hu_b : uWeight b ≤ wb)
    (hu_other : ∀ u, u ≠ b → 128 ≤ u →
      uWeight u = (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 3967 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    ∑ u ∈ U, uWeight u ≤ 2 / (3 * 65537 - 2) + wb + 15 / 100000000 := by
  have h12 : zF ≠ 3967 := by rintro rfl; norm_num at hzF3
  have h23 : b ≠ zF := by intro heq; rw [heq] at hb3; omega
  have hu128 : ∀ u ∈ U, 128 ≤ u := by
    intro u hu
    obtain ⟨hu0, hu1, _, hfac⟩ := hU u hu
    have hmin := hfac _ (Nat.minFac_prime hu1) (Nat.minFac_dvd u)
    rw [hSeq] at hmin; simp only [mem_insert, mem_singleton] at hmin
    have hle : u.minFac ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (Nat.minFac_dvd u)
    rcases hmin with h | h | h <;> omega
  let V := (U.erase zF).erase b
  have hVsub : V ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hVtail : ∑ u ∈ V, uWeight u ≤ 15 / 100000000 := by
    have hpt : ∀ u ∈ V, uWeight u ≤ (27 / 20 : ℚ) * (1 / (u : ℚ)) := by
      intro u hu
      have hneB : u ≠ b := Finset.ne_of_mem_erase hu
      have h128 := hu128 u (hVsub hu)
      rw [hu_other u hneB h128]
      have huq : (128 : ℚ) ≤ u := by exact_mod_cast h128
      simp only [← mul_div_assoc, mul_one]
      split
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hrec := three_repeater_tail hzFp hbp hzFge hbge h12 hbne h23 V
      (fun u hu => ⟨(hU u (hVsub hu)).1, fun r hr hd => by rw [← hSeq]; exact (hU u (hVsub hu)).2.2.2 r hr hd⟩)
      (fun h => (hU 1 (hVsub h)).2.1 rfl)
      (fun h => (hU 3967 (hVsub h)).2.2.1 rfl)
      (fun h => Finset.notMem_erase zF U (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase b _)
    calc ∑ u ∈ V, uWeight u
        ≤ ∑ u ∈ V, (27 / 20 : ℚ) * (1 / (u : ℚ)) := Finset.sum_le_sum hpt
      _ = (27 / 20 : ℚ) * ∑ u ∈ V, 1 / (u : ℚ) := by rw [Finset.mul_sum]
      _ ≤ (27 / 20 : ℚ) * (1 / 10000000) := mul_le_mul_of_nonneg_left hrec (by norm_num)
      _ ≤ 15 / 100000000 := by norm_num
  have hzF_le : uWeight zF ≤ 2 / (3 * 65537 - 2) := by
    rw [hu_other zF (Ne.symm h23) (by omega), if_neg (by omega)]
    have hzFq : (65537 : ℚ) ≤ zF := by exact_mod_cast hzFge
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hstep1 : ∑ u ∈ U.erase zF, uWeight u ≤ wb + ∑ u ∈ V, uWeight u := by
    by_cases hbU : b ∈ U.erase zF
    · rw [← Finset.add_sum_erase (U.erase zF) uWeight hbU]; linarith
    · rw [show V = U.erase zF from Finset.erase_eq_of_notMem hbU]; linarith
  have hstep2 : ∑ u ∈ U, uWeight u ≤ 2 / (3 * 65537 - 2) + ∑ u ∈ U.erase zF, uWeight u := by
    by_cases hzU : zF ∈ U
    · rw [← Finset.add_sum_erase U uWeight hzU]; linarith
    · rw [Finset.erase_eq_of_notMem hzU]; linarith [show (0 : ℚ) ≤ 2 / (3 * 65537 - 2) by norm_num]
  linarith

/- ### Part 4: Parameterized sharpened `masterWeighted` contradiction -/

private def v155383 : ℚ := (155384 / 155383) * (652608600 / 652608598)
private def v19423 : ℚ := (19424 / 19423) * v155383
private def v37633 : ℚ := (37634 / 37633) * (158058600 / 158058598)
private def v63487 : ℚ := (63488 / 63487) * (266645400 / 266645398)
private def v16381 : ℚ := (16382 / 16381) * (33548288 / 33548286)
private def v63463 : ℚ := (63464 / 63463) * (266544600 / 266544598)
private def v126943 : ℚ := (126944 / 126943) * (16248704 / 16248702)
private def v131071 : ℚ := (131072 / 131071) * (4194272 / 4194270)
private def v1048573 : ℚ := (1048574 / 1048573) * (2147477504 / 2147477502)
private def v524287 : ℚ := (524288 / 524287) * v1048573

private def a607_fn (f607 has37 : Bool) : ℚ := if f607 then (if has37 then 1 else v19423) else 1
private def a31_fn (f31 has37 : Bool) : ℚ := if f31 then (if has37 then v37633 else v63487) else 1
private def a8191_fn (f8191 : Bool) : ℚ := (8192 / 8191) * (if f8191 then v16381 else 1)
private def a7933_fn (f7933 : Bool) : ℚ := (7934 / 7933) * (if f7933 then v63463 else 1)

private def βfn (f607 f31 f8191 f7933 has37 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * a607_fn f607 has37))) else
  if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * a607_fn f607 has37)) else
  if p = 19 then 20 / 19 * (608 / 607 * a607_fn f607 has37) else
  if p = 607 then 608 / 607 * a607_fn f607 has37 else
  if p = 7 then 8 / 7 * (224 / 223 * (936600 / 936598)) else
  if p = 223 then 224 / 223 * (936600 / 936598) else
  if p = 31 then 32 / 31 * a31_fn f31 has37 else
  if p = 19423 then v19423 else
  if p = 155383 then v155383 else
  if p = 37633 then v37633 else
  if p = 63487 then v63487 else
  if p = 8191 then a8191_fn f8191 else
  if p = 16381 then v16381 else
  if p = 7933 then a7933_fn f7933 else
  if p = 63463 then v63463 else
  if p = 126943 then v126943 else
  if p = 131071 then v131071 else
  if p = 524287 then v524287 else
  if p = 1048573 then v1048573 else
  if p = 127 then 1 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def masterRHS (f607 f31 f8191 f7933 has37 : Bool) (Dother : ℚ) : ℚ :=
  (1048577 / 1048576 : ℚ) * (1 + 1 / (2097 * 2100)) *
  (4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * a607_fn f607 has37)))) *
  (8 / 7 * (224 / 223 * (936600 / 936598))) *
  (32 / 31 * a31_fn f31 has37) * a8191_fn f8191 * v131071 * v524287 *
  (536870912 / 536870911) * a7933_fn f7933 * v126943 *
  (3 * 2031104 / (3 * 2031104 - 8)) * (1 / (1 - Dother))

private lemma βfn_bounds_small (f607 f31 f8191 f7933 has37 : Bool) (p : ℕ)
    (hp : p = 3 ∨ p = 5 ∨ p = 19 ∨ p = 607 ∨ p = 7 ∨ p = 223 ∨ p = 31) :
    1 + 1 / (p : ℚ) ≤ βfn f607 f31 f8191 f7933 has37 p ∧
      βfn f607 f31 f8191 f7933 has37 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases f607 <;> cases has37 <;> norm_num [βfn, a607_fn, v19423, v155383]
  · cases f607 <;> cases has37 <;> norm_num [βfn, a607_fn, v19423, v155383]
  · cases f607 <;> cases has37 <;> norm_num [βfn, a607_fn, v19423, v155383]
  · cases f607 <;> cases has37 <;> norm_num [βfn, a607_fn, v19423, v155383]
  · norm_num [βfn]
  · norm_num [βfn]
  · cases f31 <;> cases has37 <;> norm_num [βfn, a31_fn, v37633, v63487]

private lemma βfn_bounds_large (f607 f31 f8191 f7933 has37 : Bool) (p : ℕ)
    (hp : p = 19423 ∨ p = 155383 ∨ p = 37633 ∨ p = 63487 ∨ p = 8191 ∨ p = 16381 ∨
      p = 7933 ∨ p = 63463 ∨ p = 126943 ∨ p = 131071 ∨ p = 524287 ∨ p = 1048573) :
    1 + 1 / (p : ℚ) ≤ βfn f607 f31 f8191 f7933 has37 p ∧
      βfn f607 f31 f8191 f7933 has37 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [βfn, v19423, v155383]
  · norm_num [βfn, v155383]
  · norm_num [βfn, v37633]
  · norm_num [βfn, v63487]
  · cases f8191 <;> norm_num [βfn, a8191_fn, v16381]
  · norm_num [βfn, v16381]
  · cases f7933 <;> norm_num [βfn, a7933_fn, v63463]
  · norm_num [βfn, v63463]
  · norm_num [βfn, v126943]
  · norm_num [βfn, v131071]
  · norm_num [βfn, v524287, v1048573]
  · norm_num [βfn, v1048573]

private lemma βfn_bounds (f607 f31 f8191 f7933 has37 : Bool) {p : ℕ} (hp2 : 2 ≤ p) (hp127 : p ≠ 127) :
    1 + 1 / (p : ℚ) ≤ βfn f607 f31 f8191 f7933 has37 p ∧
      βfn f607 f31 f8191 f7933 has37 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h1 : p = 3 ∨ p = 5 ∨ p = 19 ∨ p = 607 ∨ p = 7 ∨ p = 223 ∨ p = 31
  · exact βfn_bounds_small f607 f31 f8191 f7933 has37 p h1
  by_cases h2 : p = 19423 ∨ p = 155383 ∨ p = 37633 ∨ p = 63487 ∨ p = 8191 ∨ p = 16381 ∨
      p = 7933 ∨ p = 63463 ∨ p = 126943 ∨ p = 131071 ∨ p = 524287 ∨ p = 1048573
  · exact βfn_bounds_large f607 f31 f8191 f7933 has37 p h2
  push Not at h1 h2
  obtain ⟨e3, e5, e19, e607, e7, e223, e31⟩ := h1
  obtain ⟨e19423, e155383, e37633, e63487, e8191, e16381, e7933, e63463, e126943, e131071, e524287, e1048573⟩ := h2
  simp only [βfn, e3, e5, e19, e607, e7, e223, e31, e19423, e155383, e37633, e63487,
    e8191, e16381, e7933, e63463, e126943, e131071, e524287, e1048573, hp127, if_false]
  exact ⟨one_add_le_B hp2, le_rfl⟩

private lemma βfn_ge_one (f607 f31 f8191 f7933 has37 : Bool) :
    (1 ≤ βfn f607 f31 f8191 f7933 has37 3 ∧ 1 ≤ βfn f607 f31 f8191 f7933 has37 7 ∧
      1 ≤ βfn f607 f31 f8191 f7933 has37 31 ∧ 1 ≤ βfn f607 f31 f8191 f7933 has37 127) ∧
    1 ≤ βfn f607 f31 f8191 f7933 has37 8191 ∧
    1 ≤ βfn f607 f31 f8191 f7933 has37 131071 ∧
    1 ≤ βfn f607 f31 f8191 f7933 has37 524287 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · cases f607 <;> cases has37 <;> norm_num [βfn, a607_fn, v19423, v155383]
  · norm_num [βfn]
  · cases f31 <;> cases has37 <;> norm_num [βfn, a31_fn, v37633, v63487]
  · norm_num [βfn]
  · cases f8191 <;> norm_num [βfn, a8191_fn, v16381]
  · norm_num [βfn, v131071]
  · norm_num [βfn, v524287, v1048573]

private lemma bound_card4 (has37 : Bool) (_ : true = false → has37 = false) :
    masterRHS true true true true has37 (26762 / 1000000000) < 2 := by
  cases has37 <;> norm_num [masterRHS, a607_fn, a31_fn, a8191_fn, a7933_fn,
    v19423, v155383, v37633, v63487, v16381, v63463, v126943, v131071, v524287, v1048573]

private lemma bound_card3_ge85 (has37 : Bool) (_ : true = false → has37 = false) :
    masterRHS true true true true has37 (2 / (3 * 65537 - 2) + 4 / (3 * 85000 - 4) + 15 / 100000000) < 2 := by
  cases has37 <;> norm_num [masterRHS, a607_fn, a31_fn, a8191_fn, a7933_fn,
    v19423, v155383, v37633, v63487, v16381, v63463, v126943, v131071, v524287, v1048573]

private lemma bound_b16381 (has37 : Bool) (_ : true = false → has37 = false) :
    masterRHS true true false true has37 (2 / (3 * 65537 - 2) + 4 / (12 * 16381 - 4) + 15 / 100000000) < 2 := by
  cases has37 <;> norm_num [masterRHS, a607_fn, a31_fn, a8191_fn, a7933_fn,
    v19423, v155383, v37633, v63487, v16381, v63463, v126943, v131071, v524287, v1048573]

private lemma bound_b19423 (has37 : Bool) (h37 : false = false → has37 = false) :
    masterRHS false true true true has37 (2 / (3 * 65537 - 2) + 4 / (3 * 19423 - 4) + 15 / 100000000) < 2 := by
  rw [h37 rfl]
  norm_num [masterRHS, a607_fn, a31_fn, a8191_fn, a7933_fn,
    v19423, v155383, v37633, v63487, v16381, v63463, v126943, v131071, v524287, v1048573]

private lemma bound_b37633 (has37 : Bool) (h37 : false = false → has37 = false) :
    masterRHS false false true true has37 (2 / (3 * 65537 - 2) + 4 / (3 * 37633 - 4) + 15 / 100000000) < 2 := by
  rw [h37 rfl]
  norm_num [masterRHS, a607_fn, a31_fn, a8191_fn, a7933_fn,
    v19423, v155383, v37633, v63487, v16381, v63463, v126943, v131071, v524287, v1048573]

private lemma bound_b63463 (has37 : Bool) (_ : true = false → has37 = false) :
    masterRHS true true true false has37 (2 / (3 * 65537 - 2) + 4 / (3 * 63463 - 4) + 15 / 100000000) < 2 := by
  cases has37 <;> norm_num [masterRHS, a607_fn, a31_fn, a8191_fn, a7933_fn,
    v19423, v155383, v37633, v63487, v16381, v63463, v126943, v131071, v524287, v1048573]

private lemma bound_b63487 (has37 : Bool) (_ : true = false → has37 = false) :
    masterRHS true false true true has37 (2 / (3 * 65537 - 2) + 4 / (3 * 63487 - 4) + 15 / 100000000) < 2 := by
  cases has37 <;> norm_num [masterRHS, a607_fn, a31_fn, a8191_fn, a7933_fn,
    v19423, v155383, v37633, v63487, v16381, v63463, v126943, v131071, v524287, v1048573]

private theorem master_contradiction {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hPN : ∀ c ∈ P, c ∉ N)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P)
    (f607 f31 f8191 f7933 : Bool)
    (hno607 : f607 = false → ∀ p ∈ P, ¬ 607 ∣ p + 1)
    (hno31 : f31 = false → ∀ p ∈ P, ¬ 31 ∣ p + 1)
    (hno8191 : f8191 = false → ∀ p ∈ P, ¬ 8191 ∣ p + 1)
    (hno7933 : f7933 = false → ∀ p ∈ P, ¬ 7933 ∣ p + 1)
    (Dother : ℚ) (hD0 : 0 ≤ Dother) (hD1 : Dother < 1)
    (uWeight : ℕ → ℚ)
    (huNonneg : ∀ u, 3 ≤ u → 0 ≤ uWeight u)
    (huFiber : ∀ u, 3 ≤ u → u % 3 ≠ 0 → u ≠ 3967 →
      ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) →
        ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + uWeight u)
    (hSum : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 3967 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, uWeight u ≤ Dother)
    (hDbound : ∀ has37 : Bool, (f607 = false → has37 = false) → masterRHS f607 f31 f8191 f7933 has37 Dother < 2) :
    False := by
  classical
  obtain ⟨S1, _, S2, _, _, S4b, _, _⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by have := hs 127 h (by norm_num); omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h; omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right; refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  let has37 : Bool := if 37633 ∈ P then true else false
  let β : ℕ → ℚ := βfn f607 f31 f8191 f7933 has37
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * a607_fn f607 has37))) := by simp [β, βfn]
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * a607_fn f607 has37)) := by simp [β, βfn]
  have b19 : β 19 = 20 / 19 * (608 / 607 * a607_fn f607 has37) := by simp [β, βfn]
  have b607 : β 607 = 608 / 607 * a607_fn f607 has37 := by simp [β, βfn]
  have b7 : β 7 = 8 / 7 * (224 / 223 * (936600 / 936598)) := by simp [β, βfn]
  have b223 : β 223 = 224 / 223 * (936600 / 936598) := by simp [β, βfn]
  have b31 : β 31 = 32 / 31 * a31_fn f31 has37 := by simp [β, βfn]
  have b19423 : β 19423 = v19423 := by simp [β, βfn]
  have b155383 : β 155383 = v155383 := by simp [β, βfn]
  have b37633 : β 37633 = v37633 := by simp [β, βfn]
  have b63487 : β 63487 = v63487 := by simp [β, βfn]
  have b8191 : β 8191 = a8191_fn f8191 := by simp [β, βfn]
  have b16381 : β 16381 = v16381 := by simp [β, βfn]
  have b7933 : β 7933 = a7933_fn f7933 := by simp [β, βfn]
  have b63463 : β 63463 = v63463 := by simp [β, βfn]
  have b126943 : β 126943 = v126943 := by simp [β, βfn]
  have b131071 : β 131071 = v131071 := by simp [β, βfn]
  have b524287 : β 524287 = v524287 := by simp [β, βfn]
  have b1048573 : β 1048573 = v1048573 := by simp [β, βfn]
  have b127 : β 127 = 1 := by simp [β, βfn]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => βfn_bounds f607 f31 f8191 f7933 has37 (hP p hp).1.two_le (fun h => h127 (h ▸ hp))
  let w (q : ℕ) : ℚ :=
    if q = 7933 then a7933_fn f7933 else if q = 126943 then v126943 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hLeafCap : ∀ q ∈ P, β q ≤ w q := by
    intro q hq
    by_cases h7 : q = 7933
    · subst q; rw [b7933]; simp [w]
    · by_cases h126 : q = 126943
      · subst q; rw [b126943]; simp [w]
      · simp only [w, h7, h126, if_false]; exact (hB q hq).2
  let Kleaf : ℚ := a7933_fn f7933 * v126943 * (3 * 2031104 / (3 * 2031104 - 8))
  have ha7933_ge1 : 1 ≤ a7933_fn f7933 := by cases f7933 <;> norm_num [a7933_fn, v63463]
  have hv126_ge1 : 1 ≤ v126943 := by norm_num [v126943]
  have hKleaf_pos : 0 < Kleaf :=
    mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one ha7933_ge1) (lt_of_lt_of_le zero_lt_one hv126_ge1)) (by norm_num)
  let Dtot : ℚ := 1 - (1 - Dother) / Kleaf
  have hDtot1 : Dtot < 1 := sub_lt_self 1 (div_pos (sub_pos.mpr hD1) hKleaf_pos)
  have hDtot_eq : 1 / (1 - Dtot) = Kleaf * (1 / (1 - Dother)) := by
    dsimp [Dtot]; field_simp [hKleaf_pos.ne', (sub_pos.mpr hD1).ne']; ring
  have hLeaf : ∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, w q ≤ 1 / (1 - Dtot) := by
    intro L hL
    rw [hDtot_eq]
    exact leaf_split_bound hP (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) (a7933_fn f7933) v126943 Dother
      ha7933_ge1 hv126_ge1 hD0 hD1 uWeight huNonneg huFiber hSum L hL
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun _ _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  have sq (p c : ℕ) (hp : p ∈ P) (hc : c ∈ P) (hcN : c ∉ N) : ¬ c * c ∣ p + 1 :=
    S4b c (hP c hc).1 (hP c hc).2 hcN p hp
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst c; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst c; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst c; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst c
      cases hf607 : f607 with
      | false => exact (hno607 hf607 p hp hd).elim
      | true =>
        have hn607 := big_notMem hNb (by decide : 607 < 2100)
        by_cases h37 : 37633 ∈ P
        · have he : p = 37633 := S2 607 (by norm_num) (by decide) hn607 p hp 37633 h37 hd (by decide)
          subst p
          have := hmin 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) (by decide)
          omega
        · have hhas : has37 = false := if_neg h37
          have hp1213 : p ≠ 1213 := fun hh => by
            have := gap 1213 (hh ▸ hp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            omega
          by_cases hp19 : p = 19423
          · subst p; rw [b607, b19423]; simp [a607_fn, hf607, hhas]; norm_num [v19423, v155383]
          · have hge := T607sharp_loc (hP p hp).1 (hP p hp).2 hd (sq p 607 hp hc hn607)
              (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega else hmin r hr hr2 hrN hrd)
              hp1213 hp19
            rw [b607]; simp only [a607_fn, hf607, hhas, ↓reduceIte, Bool.false_eq_true]
            exact step_ge (t := 310783) (by decide) hge (hB p hp).2 (by norm_num [v19423, v155383])
    by_cases e7 : c = 7
    · subst c; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst c
      have hge := T223sharp (hP p hp).1 hd (sq p 223 hp hc (big_notMem hNb (by decide)))
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          omega)
      rw [b223]; exact step_ge (t := 936599) (by decide) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst c
      cases hf31 : f31 with
      | false => exact (hno31 hf31 p hp hd).elim
      | true =>
        have hsq := sq p 31 hp hc (big_notMem hNb (by decide))
        have h3nd : ¬ 3 ∣ p + 1 := fun h3d => by
          have := T3 p hp h3d; subst p; norm_num at hd
        have hgap31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r :=
          fun r hr hr2 hrd => by
            rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
            · omega
            · have := hmin r hr hr2 hrN hrd; omega
        have h61 : p ≠ 61 := fun h => by have := hs 61 (h ▸ hp) (by decide); omega
        have h991 : p ≠ 991 := fun h => by
          have := gap 991 (h ▸ hp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          omega
        by_cases h37 : 37633 ∈ P
        · have hhas : has37 = true := if_pos h37
          have hpeq : p = 37633 :=
            S2 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 37633 h37 hd (by decide)
          subst p; rw [b31, b37633]; simp [a31_fn, hf31, hhas]; norm_num [v37633]
        · have hhas : has37 = false := if_neg h37
          by_cases h63 : p = 63487
          · subst p; rw [b31, b63487]; simp [a31_fn, hf31, hhas]; norm_num [v63487]
          · have hge := T31sharp2 (hP p hp).1 hd hsq h3nd hgap31 h61 h991
              (fun h => h3967 (h ▸ hp)) (fun h => h37 (h ▸ hp)) h63
            rw [b31]; simp only [a31_fn, hf31, hhas, ↓reduceIte, Bool.false_eq_true]
            exact step_ge (t := 130199) (by decide) hge (hB p hp).2 (by norm_num [v63487])
    by_cases e19423 : c = 19423
    · subst c
      by_cases hp155 : p = 155383
      · subst p; rw [b19423, b155383]; norm_num [v19423, v155383]
      · have hge := T19423sharp2 (hP p hp).1 (hP p hp).2 hd (sq p 19423 hp hc (hPN 19423 hc))
          (hmin2100 p hp 19423 (by decide) hmin) hp155
        rw [b19423]; exact step_ge (t := 81576599) (by decide) hge (hB p hp).2 (by norm_num [v19423, v155383])
    by_cases e155383 : c = 155383
    · subst c
      have hge := T155383sharp (hP p hp).1 (hP p hp).2 hd (sq p 155383 hp hc (hPN 155383 hc))
        (hmin2100 p hp 155383 (by decide) hmin)
      rw [b155383]; exact step_ge (t := 652608599) (by decide) hge (hB p hp).2 (by norm_num [v155383])
    by_cases e37633 : c = 37633
    · subst c
      have hge := T37633sharp (hP p hp).1 (hP p hp).2 hd (sq p 37633 hp hc (hPN 37633 hc))
        (hmin2100 p hp 37633 (by decide) hmin)
      rw [b37633]; exact step_ge (t := 158058599) (by decide) hge (hB p hp).2 (by norm_num [v37633])
    by_cases e63487 : c = 63487
    · subst c
      have hge := T63487sharp (hP p hp).1 (hP p hp).2 hd (sq p 63487 hp hc (hPN 63487 hc))
        (hmin2100 p hp 63487 (by decide) hmin)
      rw [b63487]; exact step_ge (t := 266645399) (by decide) hge (hB p hp).2 (by norm_num [v63487])
    by_cases e8191 : c = 8191
    · subst c
      cases hf8191 : f8191 with
      | false => exact (hno8191 hf8191 p hp hd).elim
      | true =>
        by_cases h16 : p = 16381
        · subst p; rw [b8191, b16381]; simp [a8191_fn, hf8191]; norm_num [v16381]
        · have hge := T8191sharp_loc (hP p hp).1 (hP p hp).2 hd (sq p 8191 hp hc (hPN 8191 hc))
            (hmin2100 p hp 8191 (by decide) hmin) h16
          rw [b8191]; simp only [a8191_fn, hf8191, ↓reduceIte]
          exact step_ge (t := 262111) (by decide) hge (hB p hp).2 (by norm_num [v16381])
    by_cases e16381 : c = 16381
    · subst c
      have hge := T16381sharp_loc (hP p hp).1 (hP p hp).2 hd (sq p 16381 hp hc (hPN 16381 hc))
        (hmin2100 p hp 16381 (by decide) hmin)
      rw [b16381]; exact step_ge (t := 33548287) (by decide) hge (hB p hp).2 (by norm_num [v16381])
    by_cases e7933 : c = 7933
    · subst c
      cases hf7933 : f7933 with
      | false => exact (hno7933 hf7933 p hp hd).elim
      | true =>
        by_cases h63 : p = 63463
        · subst p; rw [b7933, b63463]; simp [a7933_fn, hf7933]; norm_num [v63463]
        · have hge := T7933sharp2 (hP p hp).1 (hP p hp).2 hd (sq p 7933 hp hc (hPN 7933 hc))
            (hmin2100 p hp 7933 (by decide) hmin) h63
          rw [b7933]; simp only [a7933_fn, hf7933, ↓reduceIte]
          exact step_ge (t := 1015423) (by decide) hge (hB p hp).2 (by norm_num [v63463])
    by_cases e63463 : c = 63463
    · subst c
      have hge := T63463sharp (hP p hp).1 (hP p hp).2 hd (sq p 63463 hp hc (hPN 63463 hc))
        (hmin2100 p hp 63463 (by decide) hmin)
      rw [b63463]; exact step_ge (t := 266544599) (by decide) hge (hB p hp).2 (by norm_num [v63463])
    by_cases e126943 : c = 126943
    · subst c
      have hge := T126943sharp (hP p hp).1 (hP p hp).2 hd (sq p 126943 hp hc (hPN 126943 hc))
        (hmin2100 p hp 126943 (by decide) hmin)
      rw [b126943]; exact step_ge (t := 16248703) (by decide) hge (hB p hp).2 (by norm_num [v126943])
    by_cases e131071 : c = 131071
    · subst c
      have hge := T131071sharp (hP p hp).1 (hP p hp).2 hd (sq p 131071 hp hc (hPN 131071 hc))
        (hmin2100 p hp 131071 (by decide) hmin)
      rw [b131071]; exact step_ge (t := 4194271) (by decide) hge (hB p hp).2 (by norm_num [v131071])
    by_cases e524287 : c = 524287
    · subst c
      by_cases h104 : p = 1048573
      · subst p; rw [b524287, b1048573]; norm_num [v524287, v1048573]
      · have hge := T524287sharp (hP p hp).1 (hP p hp).2 hd (sq p 524287 hp hc (hPN 524287 hc))
          (hmin2100 p hp 524287 (by decide) hmin) h104
        rw [b524287]; exact step_ge (t := 16777183) (by decide) hge (hB p hp).2 (by norm_num [v524287, v1048573])
    by_cases e1048573 : c = 1048573
    · subst c
      have hge := T1048573sharp (hP p hp).1 (hP p hp).2 hd (sq p 1048573 hp hc (hPN 1048573 hc))
        (hmin2100 p hp 1048573 (by decide) hmin)
      rw [b1048573]; exact step_ge (t := 2147477503) (by decide) hge (hB p hp).2 (by norm_num [v1048573])
    by_cases e127 : c = 127
    · subst c; exact absurd hc h127
    exact (hne (by simp [β, βfn, e3, e5, e19, e607, e7, e223, e31, e19423, e155383, e37633, e63487,
      e8191, e16381, e7933, e63463, e126943, e131071, e524287, e1048573, e127])).elim
  obtain ⟨h1, h8, h17, h19⟩ := βfn_ge_one f607 f31 f8191 f7933 has37
  have hprof := masterWeighted hP hN hK hKr hNb Dtot hDtot1 w hLeaf E hm T3 β hB hLeafCap h4
    ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))
    (fun L hL => mersenne_bound19 β L (fun q hq => (hP q (hL q hq).1).1) (fun q hq => (hL q hq).2)
      (fun q hq => ⟨lt_of_lt_of_le (by positivity) (hB q (hL q hq).1).1, (hB q (hL q hq).1).2⟩)
      h1 h8 h17 h19)
  rw [b3, b7, b31, b127, b8191, b131071, b524287, hDtot_eq] at hprof
  have heq : (1048577 / 1048576 : ℚ) *
      ((4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * a607_fn f607 has37))) * (8 / 7 * (224 / 223 * (936600 / 936598))) *
        (32 / 31 * a31_fn f31 has37) * 1) * (a8191_fn f8191 * v131071 * v524287 * (536870912 / 536870911))) *
      ((1 + 1 / (2097 * 2100)) * (Kleaf * (1 / (1 - Dother)))) =
      masterRHS f607 f31 f8191 f7933 has37 Dother := by
    dsimp [Kleaf, masterRHS]; ring
  rw [heq] at hprof
  have hhas37_607 : f607 = false → has37 = false := fun hf =>
    if_neg (fun h37 => hno607 hf 37633 h37 (by decide))
  exact (not_lt_of_ge hprof (hDbound has37 hhas37_607)).elim

/- ### Part 5: Strong-induction classification of valid primes `< 85000` -/

private lemma odd_part_classify {m : ℕ} (hm0 : m ≠ 0) (_hodd : ¬ 2 ∣ m) (hmle : m ≤ 42500)
    (hfac : ∀ r : ℕ, r.Prime → r ∣ m → r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨ 2223 ≤ r)
    (h31sq : ¬ 31 * 31 ∣ m) (h223sq : ¬ 223 * 223 ∣ m) (h607sq : ¬ 607 * 607 ∣ m) :
    m = 1 ∨ m = 31 ∨ m = 223 ∨ m = 607 ∨ m = 3967 ∨ m = 6913 ∨ m = 18817 ∨
      (m.Prime ∧ 2223 ≤ m) := by
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  have h1 : ∀ p : ℕ, p.Prime → p ∣ m → 2223 ≤ p → m = p := by
    intro p hp hpd hge
    obtain ⟨k, hk⟩ := hpd
    by_cases hk1 : k = 1
    · subst hk1; simp [hk]
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hm0 hk
      let r := k.minFac
      have hrp : r.Prime := Nat.minFac_prime hk1
      have hrd : r ∣ m := (Nat.minFac_dvd k).trans ⟨p, by rw [hk, mul_comm]⟩
      have hrle : r ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.minFac_dvd k)
      have hr31 : 31 ≤ r := by rcases hfac r hrp hrd with h | h | h | h | h <;> linarith
      have hmul : 2223 * 31 ≤ p * k := Nat.mul_le_mul hge (hr31.trans hrle)
      rw [← hk] at hmul
      linarith
  by_cases hbig : ∃ p, p.Prime ∧ p ∣ m ∧ 2223 ≤ p
  · obtain ⟨p, hp, hpd, hge⟩ := hbig
    have rflp := h1 p hp hpd hge
    subst rflp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hge⟩))))))
  · push Not at hbig
    have hsmall : ∀ r : ℕ, r.Prime → r ∣ m → r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 := fun r hr hrd => by
      have hlt := hbig r hr hrd
      rcases hfac r hr hrd with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · linarith
    have h3967sq : ¬ 3967 * 3967 ∣ m := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd; linarith
    have hsub : m.primeFactors ⊆ ({31, 223, 607, 3967} : Finset ℕ) := by
      intro r hr
      simp only [mem_insert, mem_singleton]
      exact hsmall r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    have hval (p : ℕ) (hp : p.Prime) (hsq : ¬ p * p ∣ m) : m.factorization p ≤ 1 := by
      by_contra h2
      exact hsq (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hm0).mpr (by linarith : 2 ≤ m.factorization p))
    have hf31 := hval 31 (by norm_num) h31sq
    have hf223 := hval 223 (by norm_num) h223sq
    have hf607 := hval 607 (by norm_num) h607sq
    have hf3967 := hval 3967 (by norm_num) h3967sq
    have hprod_eq : m = 31 ^ m.factorization 31 * 223 ^ m.factorization 223 *
        607 ^ m.factorization 607 * 3967 ^ m.factorization 3967 := by
      have hf := (Nat.prod_factorization_pow_eq_self hm0).symm
      rw [Finsupp.prod] at hf
      have hsup : m.factorization.support ⊆ ({31, 223, 607, 3967} : Finset ℕ) := by
        simpa [Nat.support_factorization] using hsub
      have hfin := Finset.prod_subset (f := fun r => r ^ m.factorization r) hsup (fun r _ hr => by
        have h0 : m.factorization r = 0 := Finsupp.notMem_support_iff.mp hr
        simp [h0])
      rw [hfin, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton] at hf
      exact hf.trans (by ring)
    clear _hodd hfac h31sq h223sq h607sq h1 hbig hsmall h3967sq hsub hval hm0 hm1
    generalize m.factorization 31 = a1 at hf31 hprod_eq
    generalize m.factorization 223 = a2 at hf223 hprod_eq
    generalize m.factorization 607 = a3 at hf607 hprod_eq
    generalize m.factorization 3967 = a4 at hf3967 hprod_eq
    interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> interval_cases a4 <;>
      norm_num at hprod_eq <;> omega

private lemma prime_tree_small_m {x e m : ℕ} (hxP : x.Prime) (hxLo : 2223 ≤ x) (hxHi : x < 85000)
    (he1 : 1 ≤ e) (hxm : x + 1 = 2 ^ e * m)
    (hm : m = 1 ∨ m = 31 ∨ m = 223 ∨ m = 607 ∨ m = 3967 ∨ m = 6913) :
    x = 3967 ∨ x = 7933 ∨ x = 8191 ∨ x = 16381 ∨ x = 19423 ∨ x = 37633 ∨ x = 63463 ∨ x = 63487 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · have he12 : 12 ≤ e := by
      by_contra h; have : 2 ^ e ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    have he17 : e < 17 := by
      by_contra h; have : 2 ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e - 1 := by omega
    clear hxm hxLo hxHi he1
    interval_cases e
    all_goals first | exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim | exact Or.inr (Or.inr (Or.inl rfl)) | exact (not_prime_wit (d := 7) (by decide) (by decide) (by decide) hxP).elim
  · have he7 : 7 ≤ e := by
      by_contra h; have : 2 ^ e ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    have he12 : e < 12 := by
      by_contra h; have : 2 ^ 12 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 31 - 1 := by omega
    clear hxm hxLo hxHi he1
    interval_cases e
    all_goals first | exact Or.inl rfl | exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim | exact (not_prime_wit (d := 59) (by decide) (by decide) (by decide) hxP).elim | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · have he4 : 4 ≤ e := by
      by_contra h; have : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    have he9 : e < 9 := by
      by_contra h; have : 2 ^ 9 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 223 - 1 := by omega
    clear hxm hxLo hxHi he1
    interval_cases e
    all_goals first | exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim | exact (not_prime_wit (d := 5) (by decide) (by decide) (by decide) hxP).elim | exact (not_prime_wit (d := 17) (by decide) (by decide) (by decide) hxP).elim
  · have he2 : 2 ≤ e := by
      by_contra h; have : 2 ^ e ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    have he8 : e < 8 := by
      by_contra h; have : 2 ^ 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 607 - 1 := by omega
    clear hxm hxLo hxHi he1
    interval_cases e
    all_goals first | exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim | exact (not_prime_wit (d := 5) (by decide) (by decide) (by decide) hxP).elim | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have he5 : e < 5 := by
      by_contra h; have : 2 ^ 5 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 3967 - 1 := by omega
    clear hxm hxLo hxHi
    interval_cases e
    all_goals first | exact Or.inr (Or.inl rfl) | exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim | exact (not_prime_wit (d := 5) (by decide) (by decide) (by decide) hxP).elim
  · have he4 : e < 4 := by
      by_contra h; have : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 6913 - 1 := by omega
    clear hxm hxLo hxHi
    interval_cases e
    · exact (not_prime_wit (d := 5) (by decide) (by decide) (by decide) hxP).elim
    · exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim
    · exact (not_prime_wit (d := 29) (by decide) (by decide) (by decide) hxP).elim

private lemma prime_tree_large_m {x e m : ℕ} (hxP : x.Prime) (hxHi : x < 85000)
    (he1 : 1 ≤ e) (hxm : x + 1 = 2 ^ e * m)
    (hm : m = 18817 ∨ m = 7933 ∨ m = 8191 ∨ m = 16381 ∨ m = 19423 ∨ m = 37633) :
    x = 3967 ∨ x = 7933 ∨ x = 8191 ∨ x = 16381 ∨ x = 19423 ∨ x = 37633 ∨ x = 63463 ∨ x = 63487 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · have he3 : e < 3 := by
      by_contra h; have : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 18817 - 1 := by omega
    clear hxm hxHi
    interval_cases e
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim
  · have he4 : e < 4 := by
      by_contra h; have : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 7933 - 1 := by omega
    clear hxm hxHi
    interval_cases e
    · exact (not_prime_wit (d := 5) (by decide) (by decide) (by decide) hxP).elim
    · exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · have he4 : e < 4 := by
      by_contra h; have : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 8191 - 1 := by omega
    clear hxm hxHi
    interval_cases e
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim
    · exact (not_prime_wit (d := 7) (by decide) (by decide) (by decide) hxP).elim
  · have he3 : e < 3 := by
      by_contra h; have : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 16381 - 1 := by omega
    clear hxm hxHi
    interval_cases e
    · exact (not_prime_wit (d := 181) (by decide) (by decide) (by decide) hxP).elim
    · exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim
  · have he3 : e < 3 := by
      by_contra h; have : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 19423 - 1 := by omega
    clear hxm hxHi
    interval_cases e
    · exact (not_prime_wit (d := 5) (by decide) (by decide) (by decide) hxP).elim
    · exact (not_prime_wit (d := 3) (by decide) (by decide) (by decide) hxP).elim
  · have he2 : e < 2 := by
      by_contra h; have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at this; omega
    obtain rfl : x = 2 ^ e * 37633 - 1 := by omega
    clear hxm hxHi
    interval_cases e
    · exact (not_prime_wit (d := 5) (by decide) (by decide) (by decide) hxP).elim

private lemma prime_tree_lt_85000 (Valid : ℕ → Prop)
    (hStep : ∀ x, Valid x → x.Prime ∧ 2223 ≤ x ∧ x < 85000 ∧
      ¬ 31 * 31 ∣ x + 1 ∧ ¬ 223 * 223 ∣ x + 1 ∧ ¬ 607 * 607 ∣ x + 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ x + 1 →
        r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨ (2223 ≤ r ∧ Valid r)) :
    ∀ x, Valid x →
      x = 3967 ∨ x = 7933 ∨ x = 8191 ∨ x = 16381 ∨ x = 19423 ∨ x = 37633 ∨ x = 63463 ∨ x = 63487 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    obtain ⟨hxP, hxLo, hxHi, h31sq, h223sq, h607sq, hfac⟩ := hStep x hx
    have hx2 : x ≠ 2 := by linarith
    have h2dvd : 2 ∣ x + 1 := by obtain ⟨k, hk⟩ := hxP.odd_of_ne_two hx2; exact ⟨k + 1, by linarith⟩
    have hN0 : x + 1 ≠ 0 := Nat.succ_ne_zero x
    obtain ⟨e, m, hmo, hxm⟩ := Nat.exists_eq_two_pow_mul_odd hN0
    have he1 : 1 ≤ e := by
      by_contra h0
      have : e = 0 := by linarith
      subst this; rw [pow_zero, one_mul] at hxm
      exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr (hxm ▸ h2dvd))
    have hm0 : m ≠ 0 := hmo.pos.ne'
    have hmodd : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr h)
    have h2e : 2 ≤ 2 ^ e := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he1
    have hmle : m ≤ 42500 := by nlinarith
    have hmdvd : m ∣ x + 1 := ⟨2 ^ e, by rw [hxm, mul_comm]⟩
    have hmfac : ∀ r : ℕ, r.Prime → r ∣ m → r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨ 2223 ≤ r :=
      fun r hr hrd => by
        have hr2 : r ≠ 2 := fun h => hmodd (h ▸ hrd)
        rcases hfac r hr hr2 (hrd.trans hmdvd) with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))
    have hcl := odd_part_classify hm0 hmodd hmle hmfac
      (fun h => h31sq (h.trans hmdvd)) (fun h => h223sq (h.trans hmdvd)) (fun h => h607sq (h.trans hmdvd))
    have hmsplit : (m = 1 ∨ m = 31 ∨ m = 223 ∨ m = 607 ∨ m = 3967 ∨ m = 6913) ∨
        (m = 18817 ∨ m = 7933 ∨ m = 8191 ∨ m = 16381 ∨ m = 19423 ∨ m = 37633) := by
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hmP, hm2223⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inl rfl)
      · have hmlt : m < x := by nlinarith
        rcases hfac m hmP (fun h2 => hmodd (by rw [h2])) hmdvd with rfl | rfl | rfl | rfl | ⟨_, hmVal⟩
        · linarith
        · linarith
        · linarith
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rcases ih m hmlt hmVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          · linarith
          · linarith
    rcases hmsplit with hsm | hlg
    · exact prime_tree_small_m hxP hxLo hxHi he1 hxm hsm
    · exact prime_tree_large_m hxP hxHi he1 hxm hlg

private lemma no_simple_child_of_repeated {n b c : ℕ} {S P : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hPmem : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (hbS : b ∈ S) (hodd : Odd (n.factorization b))
    (hc : c.Prime) (hc2 : c ≠ 2) (hfc : n.factorization c = 1)
    (hbc : c ∣ b + 1) :
    ∀ p ∈ P, ¬ c ∣ p + 1 := by
  intro p hp hpc
  obtain ⟨hpP, hp2, hpn, hpnotS⟩ := (hPmem p).mp hp
  have hbp : b.Prime := ((hS b).mp hbS).1
  have hbn : b ∣ n := (dvd_pow_self b (by decide : 2 ≠ 0)).trans ((hS b).mp hbS).2.2
  have hne : p ≠ b := fun heq => hpnotS (heq ▸ hbS)
  have hfp1 : n.factorization p = 1 := by
    have hpos := hpP.factorization_pos_of_dvd h.2.ne' hpn
    have hlt2 : ¬ 2 ≤ n.factorization p := fun h2 =>
      hpnotS ((hS p).mpr ⟨hpP, hp2, (hpP.pow_dvd_iff_le_factorization h.2.ne').mpr h2⟩)
    omega
  have hbdvd : b + 1 ∣ 1 + b ^ n.factorization b := by
    have ht := hodd.nat_add_dvd_pow_add_pow b 1
    rw [one_pow, add_comm (b ^ n.factorization b)] at ht
    exact ht
  have hsub : ({p, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hpP, hpn, h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hbp, hbn, h.2.ne'⟩
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rw [prod_eq_two_mul h, Finset.prod_insert (by simp [hne]), Finset.prod_singleton, hfp1, pow_one, add_comm 1 p] at hprod
  have hc2_2n : c ^ 2 ∣ 2 * n := by
    rw [sq]; exact (mul_dvd_mul hpc (hbc.trans hbdvd)).trans hprod
  have hc2n : c ^ 2 ∣ n := (hc.coprime_iff_not_dvd.mpr (by
    intro h2; exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h2))).pow_left 2 |>.dvd_of_dvd_mul_left hc2_2n
  have hge2 : 2 ≤ n.factorization c := (hc.pow_dvd_iff_le_factorization h.2.ne').mp hc2n
  omega

end Erdos1052H2R2H2


open Erdos1052H2R2H2 OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7 HeavyLeaves in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1.H3 := by
  classical
  refine ⟨20, ?_⟩
  intro n
  dsimp only
  intro h _ S hS adm wt _ h3 h5 h7 h19 _ _ _ h31 small h607 h223 _ _ _ _ _ hcase hr hc ha1 ha2
    h7933 h8191 _ _ _ hc3 hbex
  by_contra hgt
  push Not at hgt
  have hm : 20 ≤ padicValNat 2 n := le_of_lt hgt
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩
  have hNb := adm_ge_2100 hNS wt
  have hY := adm_hY hNS wt
  obtain ⟨K, K', P, hP, hK, hKK, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, _, uniq, _, _, S4b, _, _⟩ := facts hP hK E
  have mem (q : ℕ) (qp : q.Prime) (hd : q ∣ n) (hq : q < 2100) (hq2 : q ≠ 2) : q ∈ P :=
    (hmem q).mpr ⟨qp, hq2, hd, big_notMem hNb hq⟩
  have m3 := mem 3 (by norm_num) h3 (by decide) (by decide)
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m7 := mem 7 (by norm_num) h7 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have m31 := mem 31 (by norm_num) h31 (by decide) (by decide)
  have m223 := mem 223 (by norm_num) h223 (by decide) (by decide)
  have m607 := mem 607 (by norm_num) h607 (by decide) (by decide)
  have h3967notP : 3967 ∉ P := fun hh => ((hmem 3967).mp hh).2.2.2 hr
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    uniq 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    uniq 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have low : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    obtain ⟨qp, q2, hd, _⟩ := (hmem q).mp hq
    exact (small q qp hd hlt).resolve_left q2
  have hPN : ∀ c ∈ P, c ∉ S := fun c hc => ((hmem c).mp hc).2.2.2
  have stdW_nn : ∀ u : ℕ, 3 ≤ u → 0 ≤ (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
    intro u hu; have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
    split <;> exact div_nonneg (by norm_num) (by linarith)
  have stdW_fib : ∀ u : ℕ, 3 ≤ u → u % 3 ≠ 0 → u ≠ 3967 →
      ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) →
        ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          1 + (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) :=
    fun u hu hu3 _ Q hQ => fiber3 hu hu3 Q (fun q hq => (hQ q hq).2)
  -- Case 1: S.card = 4
  by_cases hc4 : S.card = 4
  · exact master_contradiction hP hNS hPN hK hKr hKK hNb E hm T3 T5 low
      m3 m5 m7 m19 m31 m223 m607 h3967notP true true true true
      (by simp) (by simp) (by simp) (by simp)
      (26762 / 1000000000) (by norm_num) (by norm_num)
      (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      stdW_nn stdW_fib
      (card4_smooth_weight hr hc4 (fun z hz => (hNS z hz).1) (fun z hz => (adm z hz).2) wt)
      bound_card4
  -- Case 2: S.card = 3
  have hc3eq : S.card = 3 := by clear * - hc hc3 hc4; omega
  obtain ⟨b, hbS, hbne, hb3, hbodd, _⟩ := hbex
  obtain ⟨zF, hzFS, hzF3, hzFge⟩ := exists_fermat_seed h hS adm h3 h5 hcase ha1 ha2 hm
  have hzFne3967 : zF ≠ 3967 := by rintro rfl; norm_num at hzF3
  have hbnezF : b ≠ zF := by intro heq; rw [heq] at hb3; clear * - hb3 hzF3; omega
  have hSeq : S = {3967, zF, b} := by
    symm
    have hsub : ({3967, zF, b} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hc3eq, Finset.card_insert_of_notMem (by simp [Ne.symm hzFne3967, Ne.symm hbne]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hbnezF]), Finset.card_singleton]
  have hbge : 15292 ≤ b := card3_member_ge hr hc3eq (fun z hz => (adm z hz).2) wt hbS hbne
  have hzFp : zF.Prime := (hNS zF hzFS).1
  have hbp : b.Prime := (hNS b hbS).1
  -- Subcase 2a: 85000 ≤ b
  by_cases hb85 : 85000 ≤ b
  · exact master_contradiction hP hNS hPN hK hKr hKK hNb E hm T3 T5 low
      m3 m5 m7 m19 m31 m223 m607 h3967notP true true true true
      (by simp) (by simp) (by simp) (by simp)
      (2 / (3 * 65537 - 2) + 4 / (3 * 85000 - 4) + 15 / 100000000) (by norm_num) (by norm_num)
      (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      stdW_nn stdW_fib
      (card3_smooth_weight hSeq hzFp hbp hzF3 hb3 hzFge hbge hbne (4 / (3 * 85000 - 4)) (by norm_num)
        (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
        (by
          rw [if_pos hb3]
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          have hbq : (85000 : ℚ) ≤ b := by exact_mod_cast hb85
          linarith)
        (fun _ _ _ => rfl))
      bound_card3_ge85
  -- Subcase 2b: 15292 ≤ b < 85000
  push Not at hb85
  have gapP : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp [e3, e5, e7, e19, e31, e223, e607]
    have h := S_abund hP (K_pos hNS hK) hKK E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h; linarith
  have exp1_of_P : ∀ q ∈ P, n.factorization q = 1 := fun q hq => by
    obtain ⟨qp, q2, hd, hns⟩ := (hmem q).mp hq
    have hpos := qp.factorization_pos_of_dvd h.2.ne' hd
    have hlt2 : ¬ 2 ≤ n.factorization q := fun h2 =>
      hns ((hS q).mpr ⟨qp, q2, (qp.pow_dvd_iff_le_factorization h.2.ne').mpr h2⟩)
    clear * - hpos hlt2; omega
  have no_small_sup : ∀ x : ℕ, x.Prime → x ∣ n → 2223 ≤ x → (x ∈ P ∨ x = b) →
      ∀ c ∈ ({3, 5, 7, 19} : Finset ℕ), ¬ c ∣ x + 1 := by
    intro x hxP hxn hx2223 hxCase c hc hcx
    have hxdvd : x + 1 ∣ 1 + x ^ n.factorization x := by
      rcases hxCase with hxInP | hxEq
      · rw [exp1_of_P x hxInP, pow_one, add_comm]
      · rw [hxEq]
        have ht := hbodd.nat_add_dvd_pow_add_pow b 1
        rw [one_pow, add_comm (b ^ n.factorization b)] at ht; exact ht
    have hkill (p0 : ℕ) (hp0 : p0 ∈ P) (hcp0 : c ∣ p0 + 1) (hcp : c.Prime) (hc2 : c ≠ 2)
        (hclt : c < 2100) (hne : x ≠ p0) : False := by
      obtain ⟨hp0P, _, hp0n, _⟩ := (hmem p0).mp hp0
      have hsub : ({x, p0} : Finset ℕ) ⊆ n.primeFactors := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Nat.mem_primeFactors.mpr ⟨hxP, hxn, h.2.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨hp0P, hp0n, h.2.ne'⟩
      have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
      rw [prod_eq_two_mul h, Finset.prod_insert (by simp [hne]), Finset.prod_singleton,
        exp1_of_P p0 hp0, pow_one, add_comm 1 p0] at hprod
      have hc2_2n : c ^ 2 ∣ 2 * n := by rw [sq]; exact (mul_dvd_mul (hcx.trans hxdvd) hcp0).trans hprod
      have hc2n : c ^ 2 ∣ n := (hcp.coprime_iff_not_dvd.mpr (fun h2 =>
        hc2 ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp h2))).pow_left 2 |>.dvd_of_dvd_mul_left hc2_2n
      have := hNb c ((hS c).mpr ⟨hcp, hc2, hc2n⟩)
      linarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hkill 5 m5 (by decide) Nat.prime_three (by decide) (by decide) (by linarith)
    · exact hkill 19 m19 (by decide) (by norm_num) (by decide) (by decide) (by linarith)
    · exact hkill 223 m223 (by decide) (by norm_num) (by decide) (by decide) (by linarith)
    · exact hkill 607 m607 (by decide) (by norm_num) (by decide) (by decide) (by linarith)
  let Valid (x : ℕ) : Prop := ((x ∈ P ∧ x < b) ∨ x = b) ∧ 2223 ≤ x ∧ x < 85000
  have hStep : ∀ x, Valid x → x.Prime ∧ 2223 ≤ x ∧ x < 85000 ∧
      ¬ 31 * 31 ∣ x + 1 ∧ ¬ 223 * 223 ∣ x + 1 ∧ ¬ 607 * 607 ∣ x + 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ x + 1 →
        r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨ (2223 ≤ r ∧ Valid r) := by
    intro x ⟨hxCase, hxLo, hxHi⟩
    have hxleb : x ≤ b := by rcases hxCase with ⟨_, hlt⟩ | rfl <;> linarith
    have hxCase0 : x ∈ P ∨ x = b := hxCase.imp And.left id
    have hxP : x.Prime := by rcases hxCase0 with hp | hxEq; exact (hP x hp).1; exact hxEq ▸ hbp
    have hxn : x ∣ n := by
      rcases hxCase0 with hp | hxEq
      · exact ((hmem x).mp hp).2.2.1
      · rw [hxEq]
        exact (dvd_pow_self b (by decide : 2 ≠ 0)).trans ((hS b).mp hbS).2.2
    have hx1dvd : x + 1 ∣ 2 * n := by
      have hmemx : x ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hxP, hxn, h.2.ne'⟩
      have hs := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmemx
      rw [prod_eq_two_mul h] at hs
      rcases hxCase0 with hxInP | hxEq
      · rw [exp1_of_P x hxInP, pow_one, add_comm] at hs; exact hs
      · rw [hxEq] at hs ⊢
        have ht := hbodd.nat_add_dvd_pow_add_pow b 1
        rw [one_pow, add_comm (b ^ n.factorization b)] at ht; exact ht.trans hs
    have hnsq (c : ℕ) (hcp : c.Prime) (hc2 : c ≠ 2) (hclt : c < 2100) : ¬ c * c ∣ x + 1 := by
      intro hsq
      have hc2n : c ^ 2 ∣ n := by
        rw [sq]
        exact (hcp.coprime_iff_not_dvd.mpr (fun h2 =>
          hc2 ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp h2))).mul_left
            (hcp.coprime_iff_not_dvd.mpr (fun h2 =>
              hc2 ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp h2))) |>.dvd_of_dvd_mul_left (hsq.trans hx1dvd)
      have := hNb c ((hS c).mpr ⟨hcp, hc2, hc2n⟩)
      linarith
    refine ⟨hxP, hxLo, hxHi, hnsq 31 (by norm_num) (by decide) (by decide),
      hnsq 223 (by norm_num) (by decide) (by decide),
      hnsq 607 (by norm_num) (by decide) (by decide), ?_⟩
    intro r hr hr2 hrd
    have hrn : r ∣ n :=
      (hr.coprime_iff_not_dvd.mpr (fun h2 => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2))).dvd_of_dvd_mul_left
        (hrd.trans hx1dvd)
    have h2r_le : 2 * r ≤ x + 1 := by
      have h2x : 2 ∣ x + 1 := by obtain ⟨k, hk⟩ := hxP.odd_of_ne_two (by linarith); exact ⟨k + 1, by linarith⟩
      have h2r : 2 * r ∣ x + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2).symm))
        h2x hrd
      exact Nat.le_of_dvd (Nat.succ_pos x) h2r
    by_cases hrS : r ∈ S
    · rw [hSeq] at hrS; simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
      rcases hrS with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · linarith
      · linarith
    · have hrP : r ∈ P := (hmem r).mpr ⟨hr, hr2, hrn, hrS⟩
      have hno3 := no_small_sup x hxP hxn hxLo hxCase0 3 (by simp)
      have hno5 := no_small_sup x hxP hxn hxLo hxCase0 5 (by simp)
      have hno7 := no_small_sup x hxP hxn hxLo hxCase0 7 (by simp)
      have hno19 := no_small_sup x hxP hxn hxLo hxCase0 19 (by simp)
      by_cases e31 : r = 31; · exact Or.inl e31
      by_cases e223 : r = 223; · exact Or.inr (Or.inl e223)
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inl e607))
      have hr2223 : 2223 ≤ r := gapP r hrP (fun h => hno3 (h ▸ hrd)) (fun h => hno5 (h ▸ hrd))
        (fun h => hno7 (h ▸ hrd)) (fun h => hno19 (h ▸ hrd)) e31 e223 e607
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hr2223, Or.inl ⟨hrP, by linarith⟩, hr2223, by linarith⟩)))
  have hble : Valid b := ⟨Or.inr rfl, by linarith, hb85⟩
  have hbcases := prime_tree_lt_85000 Valid hStep b hble
  have hb5 : b = 16381 ∨ b = 19423 ∨ b = 37633 ∨ b = 63463 ∨ b = 63487 := by
    clear * - hbcases hbge
    omega
  rcases hb5 with rfl | rfl | rfl | rfl | rfl
  · -- b = 16381: 8191 has no simple children, and u = 16381 fiber starts at 8*16381-1
    have hno8191 : ∀ p ∈ P, ¬ 8191 ∣ p + 1 :=
      no_simple_child_of_repeated h hS hmem hbS hbodd (by norm_num) (by decide) h8191 (by decide)
    let uW (u : ℕ) : ℚ :=
      if u = 16381 then 4 / (12 * 16381 - 4)
      else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
    exact master_contradiction hP hNS hPN hK hKr hKK hNb E hm T3 T5 low
      m3 m5 m7 m19 m31 m223 m607 h3967notP true true false true
      (by simp) (by simp) (fun _ => hno8191) (by simp)
      (2 / (3 * 65537 - 2) + 4 / (12 * 16381 - 4) + 15 / 100000000) (by norm_num) (by norm_num)
      uW
      (fun u hu => by
        dsimp [uW]; split_ifs
        · norm_num
        · have : (3 : ℚ) ≤ u := by exact_mod_cast hu
          exact div_nonneg (by norm_num) (by linarith)
        · have : (3 : ℚ) ≤ u := by exact_mod_cast hu
          exact div_nonneg (by norm_num) (by linarith))
      (fun u hu hu3 hu3967 Q hQ => by
        dsimp [uW]
        by_cases h16 : u = 16381
        · subst u; simp only [↓reduceIte]; exact fiber_16381 Q hQ
        · simp only [if_neg h16]; exact fiber3 hu hu3 Q (fun q hq => (hQ q hq).2))
      (card3_smooth_weight hSeq hzFp hbp hzF3 hb3 hzFge hbge hbne (4 / (12 * 16381 - 4)) (by norm_num)
        uW (by simp [uW]) (fun u hne _ => by simp [uW, hne]))
      bound_b16381
  · -- b = 19423: 607 has no simple children
    have hno607 : ∀ p ∈ P, ¬ 607 ∣ p + 1 :=
      no_simple_child_of_repeated h hS hmem hbS hbodd (by norm_num) (by decide) (exp1_of_P 607 m607) (by decide)
    exact master_contradiction hP hNS hPN hK hKr hKK hNb E hm T3 T5 low
      m3 m5 m7 m19 m31 m223 m607 h3967notP false true true true
      (fun _ => hno607) (by simp) (by simp) (by simp)
      (2 / (3 * 65537 - 2) + 4 / (3 * 19423 - 4) + 15 / 100000000) (by norm_num) (by norm_num)
      (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      stdW_nn stdW_fib
      (card3_smooth_weight hSeq hzFp hbp hzF3 hb3 hzFge hbge hbne (4 / (3 * 19423 - 4)) (by norm_num)
        (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
        (by norm_num) (fun _ _ _ => rfl))
      bound_b19423
  · -- b = 37633: both 31 and 607 have no simple children
    have hno607 : ∀ p ∈ P, ¬ 607 ∣ p + 1 :=
      no_simple_child_of_repeated h hS hmem hbS hbodd (by norm_num) (by decide) (exp1_of_P 607 m607) (by decide)
    have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 :=
      no_simple_child_of_repeated h hS hmem hbS hbodd (by norm_num) (by decide) (exp1_of_P 31 m31) (by decide)
    exact master_contradiction hP hNS hPN hK hKr hKK hNb E hm T3 T5 low
      m3 m5 m7 m19 m31 m223 m607 h3967notP false false true true
      (fun _ => hno607) (fun _ => hno31) (by simp) (by simp)
      (2 / (3 * 65537 - 2) + 4 / (3 * 37633 - 4) + 15 / 100000000) (by norm_num) (by norm_num)
      (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      stdW_nn stdW_fib
      (card3_smooth_weight hSeq hzFp hbp hzF3 hb3 hzFge hbge hbne (4 / (3 * 37633 - 4)) (by norm_num)
        (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
        (by norm_num) (fun _ _ _ => rfl))
      bound_b37633
  · -- b = 63463: 7933 has no simple children
    have hno7933 : ∀ p ∈ P, ¬ 7933 ∣ p + 1 :=
      no_simple_child_of_repeated h hS hmem hbS hbodd (by norm_num) (by decide) h7933 (by decide)
    exact master_contradiction hP hNS hPN hK hKr hKK hNb E hm T3 T5 low
      m3 m5 m7 m19 m31 m223 m607 h3967notP true true true false
      (by simp) (by simp) (by simp) (fun _ => hno7933)
      (2 / (3 * 65537 - 2) + 4 / (3 * 63463 - 4) + 15 / 100000000) (by norm_num) (by norm_num)
      (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      stdW_nn stdW_fib
      (card3_smooth_weight hSeq hzFp hbp hzF3 hb3 hzFge hbge hbne (4 / (3 * 63463 - 4)) (by norm_num)
        (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
        (by norm_num) (fun _ _ _ => rfl))
      bound_b63463
  · -- b = 63487: 31 has no simple children; no quadratic-residue premise is needed.
    have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 :=
      no_simple_child_of_repeated h hS hmem hbS hbodd (by norm_num) (by decide) (exp1_of_P 31 m31) (by decide)
    exact master_contradiction hP hNS hPN hK hKr hKK hNb E hm T3 T5 low
      m3 m5 m7 m19 m31 m223 m607 h3967notP true false true true
      (by simp) (fun _ => hno31) (by simp) (by simp)
      (2 / (3 * 65537 - 2) + 4 / (3 * 63487 - 4) + 15 / 100000000) (by norm_num) (by norm_num)
      (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      stdW_nn stdW_fib
      (card3_smooth_weight hSeq hzFp hbp hzF3 hb3 hzFge hbge hbne (4 / (3 * 63487 - 4)) (by norm_num)
        (fun u => if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
        (by norm_num) (fun _ _ _ => rfl))
      bound_b63487


