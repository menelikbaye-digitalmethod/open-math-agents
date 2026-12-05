import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- These factor chains increase the exponent divisibility required for z = 23, 41 and 53.
-- Credit: @stubbi. The other-core grouping follows @aroth01. Candidate factors
-- were found through FactorDB and are certified here through Lucas's theorem.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)


private theorem force_simple {a z e c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z)
    (hd : c ∣ (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases hc.dvd_mul.mp hd with h | h
  · rcases hc.dvd_mul.mp h with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h))).elim
    · exact (hcz ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))).elim
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp)).mp hcp]

private theorem no_square_simple {a z e c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z)
    (hd : c * c ∣ (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1)) : False := by
  have hcP := force_simple hP hz E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases hc.dvd_mul.mp h with h | h
  · rcases hc.dvd_mul.mp h with h | h
    · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h))
    · exact hcz ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    exact (ne_of_mem_erase hp) ((Nat.prime_dvd_prime_iff_eq hc
      (hP p (mem_of_mem_erase hp))).mp hpd).symm

private theorem five_dvd_seed {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have h : a = 2 * (2 * (a / 4) + 1) := by omega
  have ho : Odd (2 * (a / 4) + 1) := ⟨a / 4, rfl⟩
  rw [h, pow_mul]
  change (4 : ℕ) + 1 ∣ 4 ^ (2 * (a / 4) + 1) + 1
  simpa using ho.nat_add_dvd_pow_add_pow (4 : ℕ) 1

private theorem root_to_core {z e t r : ℕ}
    (he : e % (2 ^ (t + 1)) = 2 ^ t) (hr : r ∣ z ^ (2 ^ t) + 1) :
    r ∣ 1 + z ^ e := by
  let d : ℕ := 2 ^ t
  have hmod : e % (2 * d) = d := by
    simpa [d, pow_succ', Nat.mul_comm] using he
  have hdiv := Nat.mod_add_div e (2 * d)
  have hexp : e = d * (2 * (e / (2 * d)) + 1) := by
    rw [hmod] at hdiv
    nlinarith
  have ho : Odd (2 * (e / (2 * d)) + 1) := ⟨e / (2 * d), rfl⟩
  have hpow : z ^ d + 1 ∣ 1 + z ^ e := by
    rw [hexp, pow_mul]
    simpa [Nat.add_comm] using ho.nat_add_dvd_pow_add_pow (z ^ d) 1
  exact hr.trans hpow

private theorem five_clashes_with_root {a z e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (hr : r ∈ P) (hr5 : r ≠ 5) (hr3 : r % 3 = 2) : False := by
  have h5P := force_simple hP hz E (show Nat.Prime 5 by decide) (by decide) hz5.symm
    (((five_dvd_seed ha).mul_right _).mul_right _)
  have hpair : ({5, r} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, h5P, hr]
  have hprod : (5+1) * (r+1) ∣ ∏ p ∈ P, (p+1) := by
    have h := prod_dvd_prod_of_subset _ _ (fun p => p + 1) hpair
    rwa [prod_pair hr5.symm] at h
  have h3r : 3 ∣ r + 1 := by omega
  have hsq : 3 * 3 ∣ (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) :=
    ((mul_dvd_mul (by decide : 3 ∣ 5 + 1) h3r).trans hprod).mul_left _
  exact no_square_simple hP hz E (by decide) (by decide) hz3.symm hsq

private theorem core_collision {a z e t r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
    (hr5 : r ≠ 5) (hr3 : r % 3 = 2) (hroot : r ∣ z ^ (2 ^ t) + 1) :
    e % (2 ^ (t + 1)) ≠ 2 ^ t := by
  intro he
  have hrP := force_simple hP hz E hr hr2 hrz (((root_to_core he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP hz hz3 hz5 E ha hrP hr5 hr3

private theorem child_collision {a z e t r c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z) (hc5 : c ≠ 5) (hc3 : c % 3 = 2)
    (hchild : c ∣ r + 1) (hroot : r ∣ z ^ (2 ^ t) + 1) :
    e % (2 ^ (t + 1)) ≠ 2 ^ t := by
  intro he
  have hrP := force_simple hP hz E hr hr2 hrz (((root_to_core he hroot).mul_left _).mul_right _)
  have hcP := force_simple hP hz E hc hc2 hcz
    ((hchild.trans (dvd_prod_of_mem (fun p => p + 1) hrP)).mul_left _)
  exact five_clashes_with_root hP hz hz3 hz5 E ha hcP hc5 hc3


private theorem child_double_five {a z e t r c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (hz5 : z ≠ 5)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z) (hfive : 5 ∣ c + 1)
    (hchild : c ∣ r + 1) (hroot : r ∣ z ^ (2 ^ t) + 1) :
    e % (2 ^ (t + 1)) ≠ 2 ^ t := by
  intro he
  have hrP := force_simple hP hz E hr hr2 hrz (((root_to_core he hroot).mul_left _).mul_right _)
  have hcP := force_simple hP hz E hc hc2 hcz
    ((hchild.trans (dvd_prod_of_mem (fun p => p + 1) hrP)).mul_left _)
  have hsucc := hfive.trans (dvd_prod_of_mem (fun p => p + 1) hcP)
  have hsq : 5 * 5 ∣ (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) :=
    mul_dvd_mul ((five_dvd_seed ha).mul_right _) hsucc
  exact no_square_simple hP hz E (by decide) (by decide) hz5.symm hsq

private theorem modular_root {z t r : ℕ} (hr : (z : ZMod r) ^ (2 ^ t) + 1 = 0) :
    r ∣ z ^ (2 ^ t) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  exact_mod_cast hr

theorem excludes_23_15 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 65536 ≠ 32768 := by
  apply core_collision (t := 15) (r := 65537) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_41_7 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 256 ≠ 128 := by
  apply core_collision (t := 7) (r := 257) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_41_8 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 512 ≠ 256 := by
  apply core_collision (t := 8) (r := 59393) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_41_10 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 2048 ≠ 1024 := by
  apply core_collision (t := 10) (r := 133121) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_41_15 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 65536 ≠ 32768 := by
  apply core_collision (t := 15) (r := 65537) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_53_7 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 256 ≠ 128 := by
  apply core_collision (t := 7) (r := 257) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_53_8 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 512 ≠ 256 := by
  apply core_collision (t := 8) (r := 36353) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_53_9 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 1024 ≠ 512 := by
  apply core_collision (t := 9) (r := 25601) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_53_14 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 32768 ≠ 16384 := by
  apply core_collision (t := 14) (r := 65537) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_53_6 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 128 ≠ 64 := by
  apply child_collision (t := 6) (r := 72577) (c := 11) hP (by decide) (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem excludes_41_6 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 128 ≠ 64 := by
  apply child_double_five (t := 6) (r := 120577) (c := 60289) hP (by decide) (by decide) E ha
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  apply modular_root
  reduce_mod_char

theorem either_41_32_or_512 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (he : e % 32 = 0) :
    e % 64 = 32 ∨ 512 ∣ e := by
  have h6 := excludes_41_6 hP E ha
  have h7 := excludes_41_7 hP E ha
  have h8 := excludes_41_8 hP E ha
  omega

theorem either_53_32_or_1024 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (he : e % 32 = 0) :
    e % 64 = 32 ∨ 1024 ∣ e := by
  have h6 := excludes_53_6 hP E ha
  have h7 := excludes_53_7 hP E ha
  have h8 := excludes_53_8 hP E ha
  have h9 := excludes_53_9 hP E ha
  omega


private theorem prime_19267 : Nat.Prime 19267 := by
  refine lucas_primality 19267 (3 : ZMod 19267) ?_ (fun q hq hd => ?_)
  · rw [show 19267 - 1 = 19266 by decide]
    reduce_mod_char
  · rw [show 19267 - 1 = [2 ^ 1, 3 ^ 1, 13 ^ 2, 19 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19267 - 1) / 2 = 9633 by decide]
      have hres : (3 : ZMod 19267) ^ 9633 = (19266 : ZMod 19267) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19267 - 1) / 3 = 6422 by decide]
      have hres : (3 : ZMod 19267) ^ 6422 = (7149 : ZMod 19267) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19267 - 1) / 13 = 1482 by decide]
      have hres : (3 : ZMod 19267) ^ 1482 = (17399 : ZMod 19267) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 19 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19267 - 1) / 19 = 1014 by decide]
      have hres : (3 : ZMod 19267) ^ 1014 = (11161 : ZMod 19267) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_20887 : Nat.Prime 20887 := by
  refine lucas_primality 20887 (3 : ZMod 20887) ?_ (fun q hq hd => ?_)
  · rw [show 20887 - 1 = 20886 by decide]
    reduce_mod_char
  · rw [show 20887 - 1 = [2 ^ 1, 3 ^ 1, 59 ^ 2].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (20887 - 1) / 2 = 10443 by decide]
      have hres : (3 : ZMod 20887) ^ 10443 = (20886 : ZMod 20887) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (20887 - 1) / 3 = 6962 by decide]
      have hres : (3 : ZMod 20887) ^ 6962 = (7010 : ZMod 20887) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 59 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (20887 - 1) / 59 = 354 by decide]
      have hres : (3 : ZMod 20887) ^ 354 = (3231 : ZMod 20887) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_36871 : Nat.Prime 36871 := by
  refine lucas_primality 36871 (15 : ZMod 36871) ?_ (fun q hq hd => ?_)
  · rw [show 36871 - 1 = 36870 by decide]
    reduce_mod_char
  · rw [show 36871 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 1229 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (36871 - 1) / 2 = 18435 by decide]
      have hres : (15 : ZMod 36871) ^ 18435 = (36870 : ZMod 36871) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (36871 - 1) / 3 = 12290 by decide]
      have hres : (15 : ZMod 36871) ^ 12290 = (19019 : ZMod 36871) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (36871 - 1) / 5 = 7374 by decide]
      have hres : (15 : ZMod 36871) ^ 7374 = (14459 : ZMod 36871) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 1229 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1229 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (36871 - 1) / 1229 = 30 by decide]
      have hres : (15 : ZMod 36871) ^ 30 = (5194 : ZMod 36871) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_47297 : Nat.Prime 47297 := by
  refine lucas_primality 47297 (3 : ZMod 47297) ?_ (fun q hq hd => ?_)
  · rw [show 47297 - 1 = 47296 by decide]
    reduce_mod_char
  · rw [show 47297 - 1 = [2 ^ 6, 739 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (47297 - 1) / 2 = 23648 by decide]
      have hres : (3 : ZMod 47297) ^ 23648 = (47296 : ZMod 47297) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 739 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 739 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (47297 - 1) / 739 = 64 by decide]
      have hres : (3 : ZMod 47297) ^ 64 = (36931 : ZMod 47297) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_108023 : Nat.Prime 108023 := by
  refine lucas_primality 108023 (5 : ZMod 108023) ?_ (fun q hq hd => ?_)
  · rw [show 108023 - 1 = 108022 by decide]
    reduce_mod_char
  · rw [show 108023 - 1 = [2 ^ 1, 54011 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (108023 - 1) / 2 = 54011 by decide]
      have hres : (5 : ZMod 108023) ^ 54011 = (108022 : ZMod 108023) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 54011 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 54011 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (108023 - 1) / 54011 = 2 by decide]
      have hres : (5 : ZMod 108023) ^ 2 = (25 : ZMod 108023) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_160201 : Nat.Prime 160201 := by
  refine lucas_primality 160201 (7 : ZMod 160201) ?_ (fun q hq hd => ?_)
  · rw [show 160201 - 1 = 160200 by decide]
    reduce_mod_char
  · rw [show 160201 - 1 = [2 ^ 3, 3 ^ 2, 5 ^ 2, 89 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (160201 - 1) / 2 = 80100 by decide]
      have hres : (7 : ZMod 160201) ^ 80100 = (160200 : ZMod 160201) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (160201 - 1) / 3 = 53400 by decide]
      have hres : (7 : ZMod 160201) ^ 53400 = (128606 : ZMod 160201) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (160201 - 1) / 5 = 32040 by decide]
      have hres : (7 : ZMod 160201) ^ 32040 = (49402 : ZMod 160201) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 89 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 89 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (160201 - 1) / 89 = 1800 by decide]
      have hres : (7 : ZMod 160201) ^ 1800 = (82303 : ZMod 160201) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_652943 : Nat.Prime 652943 := by
  refine lucas_primality 652943 (5 : ZMod 652943) ?_ (fun q hq hd => ?_)
  · rw [show 652943 - 1 = 652942 by decide]
    reduce_mod_char
  · rw [show 652943 - 1 = [2 ^ 1, 137 ^ 1, 2383 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (652943 - 1) / 2 = 326471 by decide]
      have hres : (5 : ZMod 652943) ^ 326471 = (652942 : ZMod 652943) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 137 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 137 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (652943 - 1) / 137 = 4766 by decide]
      have hres : (5 : ZMod 652943) ^ 4766 = (318371 : ZMod 652943) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 2383 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2383 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (652943 - 1) / 2383 = 274 by decide]
      have hres : (5 : ZMod 652943) ^ 274 = (3936 : ZMod 652943) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_811163 : Nat.Prime 811163 := by
  refine lucas_primality 811163 (2 : ZMod 811163) ?_ (fun q hq hd => ?_)
  · rw [show 811163 - 1 = 811162 by decide]
    reduce_mod_char
  · rw [show 811163 - 1 = [2 ^ 1, 11 ^ 1, 36871 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (811163 - 1) / 2 = 405581 by decide]
      have hres : (2 : ZMod 811163) ^ 405581 = (811162 : ZMod 811163) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (811163 - 1) / 11 = 73742 by decide]
      have hres : (2 : ZMod 811163) ^ 73742 = (439287 : ZMod 811163) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 36871 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 36871 from prime_36871)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (811163 - 1) / 36871 = 22 by decide]
      have hres : (2 : ZMod 811163) ^ 22 = (138489 : ZMod 811163) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_840269 : Nat.Prime 840269 := by
  refine lucas_primality 840269 (2 : ZMod 840269) ?_ (fun q hq hd => ?_)
  · rw [show 840269 - 1 = 840268 by decide]
    reduce_mod_char
  · rw [show 840269 - 1 = [2 ^ 2, 11 ^ 1, 13 ^ 2, 113 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (840269 - 1) / 2 = 420134 by decide]
      have hres : (2 : ZMod 840269) ^ 420134 = (840268 : ZMod 840269) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (840269 - 1) / 11 = 76388 by decide]
      have hres : (2 : ZMod 840269) ^ 76388 = (3696 : ZMod 840269) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (840269 - 1) / 13 = 64636 by decide]
      have hres : (2 : ZMod 840269) ^ 64636 = (305903 : ZMod 840269) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 113 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (840269 - 1) / 113 = 7436 by decide]
      have hres : (2 : ZMod 840269) ^ 7436 = (255562 : ZMod 840269) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_937429 : Nat.Prime 937429 := by
  refine lucas_primality 937429 (2 : ZMod 937429) ?_ (fun q hq hd => ?_)
  · rw [show 937429 - 1 = 937428 by decide]
    reduce_mod_char
  · rw [show 937429 - 1 = [2 ^ 2, 3 ^ 1, 191 ^ 1, 409 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (937429 - 1) / 2 = 468714 by decide]
      have hres : (2 : ZMod 937429) ^ 468714 = (937428 : ZMod 937429) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (937429 - 1) / 3 = 312476 by decide]
      have hres : (2 : ZMod 937429) ^ 312476 = (181520 : ZMod 937429) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 191 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 191 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (937429 - 1) / 191 = 4908 by decide]
      have hres : (2 : ZMod 937429) ^ 4908 = (762010 : ZMod 937429) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 409 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 409 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (937429 - 1) / 409 = 2292 by decide]
      have hres : (2 : ZMod 937429) ^ 2292 = (363146 : ZMod 937429) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_1502827 : Nat.Prime 1502827 := by
  refine lucas_primality 1502827 (2 : ZMod 1502827) ?_ (fun q hq hd => ?_)
  · rw [show 1502827 - 1 = 1502826 by decide]
    reduce_mod_char
  · rw [show 1502827 - 1 = [2 ^ 1, 3 ^ 1, 13 ^ 1, 19267 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1502827 - 1) / 2 = 751413 by decide]
      have hres : (2 : ZMod 1502827) ^ 751413 = (1502826 : ZMod 1502827) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1502827 - 1) / 3 = 500942 by decide]
      have hres : (2 : ZMod 1502827) ^ 500942 = (145262 : ZMod 1502827) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1502827 - 1) / 13 = 115602 by decide]
      have hres : (2 : ZMod 1502827) ^ 115602 = (894260 : ZMod 1502827) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 19267 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 19267 from prime_19267)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1502827 - 1) / 19267 = 78 by decide]
      have hres : (2 : ZMod 1502827) ^ 78 = (1206285 : ZMod 1502827) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_2710207 : Nat.Prime 2710207 := by
  refine lucas_primality 2710207 (3 : ZMod 2710207) ?_ (fun q hq hd => ?_)
  · rw [show 2710207 - 1 = 2710206 by decide]
    reduce_mod_char
  · rw [show 2710207 - 1 = [2 ^ 1, 3 ^ 3, 31 ^ 1, 1619 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2710207 - 1) / 2 = 1355103 by decide]
      have hres : (3 : ZMod 2710207) ^ 1355103 = (2710206 : ZMod 2710207) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2710207 - 1) / 3 = 903402 by decide]
      have hres : (3 : ZMod 2710207) ^ 903402 = (2330460 : ZMod 2710207) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 31 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2710207 - 1) / 31 = 87426 by decide]
      have hres : (3 : ZMod 2710207) ^ 87426 = (2458634 : ZMod 2710207) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 1619 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1619 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2710207 - 1) / 1619 = 1674 by decide]
      have hres : (3 : ZMod 2710207) ^ 1674 = (1745059 : ZMod 2710207) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_3391489 : Nat.Prime 3391489 := by
  refine lucas_primality 3391489 (7 : ZMod 3391489) ?_ (fun q hq hd => ?_)
  · rw [show 3391489 - 1 = 3391488 by decide]
    reduce_mod_char
  · rw [show 3391489 - 1 = [2 ^ 14, 3 ^ 2, 23 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3391489 - 1) / 2 = 1695744 by decide]
      have hres : (7 : ZMod 3391489) ^ 1695744 = (3391488 : ZMod 3391489) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3391489 - 1) / 3 = 1130496 by decide]
      have hres : (7 : ZMod 3391489) ^ 1130496 = (2271319 : ZMod 3391489) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 23 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3391489 - 1) / 23 = 147456 by decide]
      have hres : (7 : ZMod 3391489) ^ 147456 = (772132 : ZMod 3391489) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_3491051 : Nat.Prime 3491051 := by
  refine lucas_primality 3491051 (2 : ZMod 3491051) ?_ (fun q hq hd => ?_)
  · rw [show 3491051 - 1 = 3491050 by decide]
    reduce_mod_char
  · rw [show 3491051 - 1 = [2 ^ 1, 5 ^ 2, 69821 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3491051 - 1) / 2 = 1745525 by decide]
      have hres : (2 : ZMod 3491051) ^ 1745525 = (3491050 : ZMod 3491051) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3491051 - 1) / 5 = 698210 by decide]
      have hres : (2 : ZMod 3491051) ^ 698210 = (24739 : ZMod 3491051) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 69821 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 69821 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3491051 - 1) / 69821 = 50 by decide]
      have hres : (2 : ZMod 3491051) ^ 50 = (1517324 : ZMod 3491051) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_4386271 : Nat.Prime 4386271 := by
  refine lucas_primality 4386271 (6 : ZMod 4386271) ?_ (fun q hq hd => ?_)
  · rw [show 4386271 - 1 = 4386270 by decide]
    reduce_mod_char
  · rw [show 4386271 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 7 ^ 1, 20887 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (4386271 - 1) / 2 = 2193135 by decide]
      have hres : (6 : ZMod 4386271) ^ 2193135 = (4386270 : ZMod 4386271) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (4386271 - 1) / 3 = 1462090 by decide]
      have hres : (6 : ZMod 4386271) ^ 1462090 = (3327989 : ZMod 4386271) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (4386271 - 1) / 5 = 877254 by decide]
      have hres : (6 : ZMod 4386271) ^ 877254 = (2766361 : ZMod 4386271) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (4386271 - 1) / 7 = 626610 by decide]
      have hres : (6 : ZMod 4386271) ^ 626610 = (3089172 : ZMod 4386271) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 20887 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 20887 from prime_20887)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (4386271 - 1) / 20887 = 210 by decide]
      have hres : (6 : ZMod 4386271) ^ 210 = (2035569 : ZMod 4386271) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_6011309 : Nat.Prime 6011309 := by
  refine lucas_primality 6011309 (2 : ZMod 6011309) ?_ (fun q hq hd => ?_)
  · rw [show 6011309 - 1 = 6011308 by decide]
    reduce_mod_char
  · rw [show 6011309 - 1 = [2 ^ 2, 1502827 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (6011309 - 1) / 2 = 3005654 by decide]
      have hres : (2 : ZMod 6011309) ^ 3005654 = (6011308 : ZMod 6011309) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 1502827 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1502827 from prime_1502827)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (6011309 - 1) / 1502827 = 4 by decide]
      have hres : (2 : ZMod 6011309) ^ 4 = (16 : ZMod 6011309) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_11162093 : Nat.Prime 11162093 := by
  refine lucas_primality 11162093 (2 : ZMod 11162093) ?_ (fun q hq hd => ?_)
  · rw [show 11162093 - 1 = 11162092 by decide]
    reduce_mod_char
  · rw [show 11162093 - 1 = [2 ^ 2, 59 ^ 1, 47297 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (11162093 - 1) / 2 = 5581046 by decide]
      have hres : (2 : ZMod 11162093) ^ 5581046 = (11162092 : ZMod 11162093) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 59 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (11162093 - 1) / 59 = 189188 by decide]
      have hres : (2 : ZMod 11162093) ^ 189188 = (9495010 : ZMod 11162093) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 47297 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 47297 from prime_47297)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (11162093 - 1) / 47297 = 236 by decide]
      have hres : (2 : ZMod 11162093) ^ 236 = (2811650 : ZMod 11162093) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_11534473 : Nat.Prime 11534473 := by
  refine lucas_primality 11534473 (5 : ZMod 11534473) ?_ (fun q hq hd => ?_)
  · rw [show 11534473 - 1 = 11534472 by decide]
    reduce_mod_char
  · rw [show 11534473 - 1 = [2 ^ 3, 3 ^ 2, 160201 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (11534473 - 1) / 2 = 5767236 by decide]
      have hres : (5 : ZMod 11534473) ^ 5767236 = (11534472 : ZMod 11534473) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (11534473 - 1) / 3 = 3844824 by decide]
      have hres : (5 : ZMod 11534473) ^ 3844824 = (6713410 : ZMod 11534473) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 160201 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 160201 from prime_160201)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (11534473 - 1) / 160201 = 72 by decide]
      have hres : (5 : ZMod 11534473) ^ 72 = (9432314 : ZMod 11534473) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_16261243 : Nat.Prime 16261243 := by
  refine lucas_primality 16261243 (2 : ZMod 16261243) ?_ (fun q hq hd => ?_)
  · rw [show 16261243 - 1 = 16261242 by decide]
    reduce_mod_char
  · rw [show 16261243 - 1 = [2 ^ 1, 3 ^ 1, 2710207 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (16261243 - 1) / 2 = 8130621 by decide]
      have hres : (2 : ZMod 16261243) ^ 8130621 = (16261242 : ZMod 16261243) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (16261243 - 1) / 3 = 5420414 by decide]
      have hres : (2 : ZMod 16261243) ^ 5420414 = (7724751 : ZMod 16261243) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 2710207 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2710207 from prime_2710207)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (16261243 - 1) / 2710207 = 6 by decide]
      have hres : (2 : ZMod 16261243) ^ 6 = (64 : ZMod 16261243) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_218416129 : Nat.Prime 218416129 := by
  refine lucas_primality 218416129 (19 : ZMod 218416129) ?_ (fun q hq hd => ?_)
  · rw [show 218416129 - 1 = 218416128 by decide]
    reduce_mod_char
  · rw [show 218416129 - 1 = [2 ^ 10, 3 ^ 1, 7 ^ 2, 1451 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (218416129 - 1) / 2 = 109208064 by decide]
      have hres : (19 : ZMod 218416129) ^ 109208064 = (218416128 : ZMod 218416129) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (218416129 - 1) / 3 = 72805376 by decide]
      have hres : (19 : ZMod 218416129) ^ 72805376 = (37728584 : ZMod 218416129) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (218416129 - 1) / 7 = 31202304 by decide]
      have hres : (19 : ZMod 218416129) ^ 31202304 = (216884797 : ZMod 218416129) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 1451 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1451 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (218416129 - 1) / 1451 = 150528 by decide]
      have hres : (19 : ZMod 218416129) ^ 150528 = (142229392 : ZMod 218416129) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_692068381 : Nat.Prime 692068381 := by
  refine lucas_primality 692068381 (6 : ZMod 692068381) ?_ (fun q hq hd => ?_)
  · rw [show 692068381 - 1 = 692068380 by decide]
    reduce_mod_char
  · rw [show 692068381 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 11534473 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (692068381 - 1) / 2 = 346034190 by decide]
      have hres : (6 : ZMod 692068381) ^ 346034190 = (692068380 : ZMod 692068381) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (692068381 - 1) / 3 = 230689460 by decide]
      have hres : (6 : ZMod 692068381) ^ 230689460 = (681564890 : ZMod 692068381) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (692068381 - 1) / 5 = 138413676 by decide]
      have hres : (6 : ZMod 692068381) ^ 138413676 = (464412201 : ZMod 692068381) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 11534473 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11534473 from prime_11534473)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (692068381 - 1) / 11534473 = 60 by decide]
      have hres : (6 : ZMod 692068381) ^ 60 = (198100214 : ZMod 692068381) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_8745518543 : Nat.Prime 8745518543 := by
  refine lucas_primality 8745518543 (5 : ZMod 8745518543) ?_ (fun q hq hd => ?_)
  · rw [show 8745518543 - 1 = 8745518542 by decide]
    reduce_mod_char
  · rw [show 8745518543 - 1 = [2 ^ 1, 37 ^ 1, 181 ^ 1, 652943 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (8745518543 - 1) / 2 = 4372759271 by decide]
      have hres : (5 : ZMod 8745518543) ^ 4372759271 = (8745518542 : ZMod 8745518543) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 37 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (8745518543 - 1) / 37 = 236365366 by decide]
      have hres : (5 : ZMod 8745518543) ^ 236365366 = (2378701366 : ZMod 8745518543) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 181 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 181 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (8745518543 - 1) / 181 = 48317782 by decide]
      have hres : (5 : ZMod 8745518543) ^ 48317782 = (8242957556 : ZMod 8745518543) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 652943 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 652943 from prime_652943)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (8745518543 - 1) / 652943 = 13394 by decide]
      have hres : (5 : ZMod 8745518543) ^ 13394 = (3340548428 : ZMod 8745518543) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_25995071489 : Nat.Prime 25995071489 := by
  refine lucas_primality 25995071489 (3 : ZMod 25995071489) ?_ (fun q hq hd => ?_)
  · rw [show 25995071489 - 1 = 25995071488 by decide]
    reduce_mod_char
  · rw [show 25995071489 - 1 = [2 ^ 12, 59 ^ 1, 263 ^ 1, 409 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (25995071489 - 1) / 2 = 12997535744 by decide]
      have hres : (3 : ZMod 25995071489) ^ 12997535744 = (25995071488 : ZMod 25995071489) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 59 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (25995071489 - 1) / 59 = 440594432 by decide]
      have hres : (3 : ZMod 25995071489) ^ 440594432 = (24710471174 : ZMod 25995071489) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 263 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 263 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (25995071489 - 1) / 263 = 98840576 by decide]
      have hres : (3 : ZMod 25995071489) ^ 98840576 = (14129788113 : ZMod 25995071489) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 409 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 409 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (25995071489 - 1) / 409 = 63557632 by decide]
      have hres : (3 : ZMod 25995071489) ^ 63557632 = (7748699688 : ZMod 25995071489) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_30668259329 : Nat.Prime 30668259329 := by
  refine lucas_primality 30668259329 (3 : ZMod 30668259329) ?_ (fun q hq hd => ?_)
  · rw [show 30668259329 - 1 = 30668259328 by decide]
    reduce_mod_char
  · rw [show 30668259329 - 1 = [2 ^ 15, 7 ^ 1, 19 ^ 1, 31 ^ 1, 227 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (30668259329 - 1) / 2 = 15334129664 by decide]
      have hres : (3 : ZMod 30668259329) ^ 15334129664 = (30668259328 : ZMod 30668259329) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (30668259329 - 1) / 7 = 4381179904 by decide]
      have hres : (3 : ZMod 30668259329) ^ 4381179904 = (24904989537 : ZMod 30668259329) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 19 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (30668259329 - 1) / 19 = 1614118912 by decide]
      have hres : (3 : ZMod 30668259329) ^ 1614118912 = (1488349680 : ZMod 30668259329) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 31 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (30668259329 - 1) / 31 = 989298688 by decide]
      have hres : (3 : ZMod 30668259329) ^ 989298688 = (7108867639 : ZMod 30668259329) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 227 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 227 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (30668259329 - 1) / 227 = 135102464 by decide]
      have hres : (3 : ZMod 30668259329) ^ 135102464 = (7436238924 : ZMod 30668259329) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_78455307869 : Nat.Prime 78455307869 := by
  refine lucas_primality 78455307869 (2 : ZMod 78455307869) ?_ (fun q hq hd => ?_)
  · rw [show 78455307869 - 1 = 78455307868 by decide]
    reduce_mod_char
  · rw [show 78455307869 - 1 = [2 ^ 2, 7 ^ 3, 61 ^ 1, 937429 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (78455307869 - 1) / 2 = 39227653934 by decide]
      have hres : (2 : ZMod 78455307869) ^ 39227653934 = (78455307868 : ZMod 78455307869) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (78455307869 - 1) / 7 = 11207901124 by decide]
      have hres : (2 : ZMod 78455307869) ^ 11207901124 = (25542362219 : ZMod 78455307869) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 61 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 61 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (78455307869 - 1) / 61 = 1286152588 by decide]
      have hres : (2 : ZMod 78455307869) ^ 1286152588 = (11338901949 : ZMod 78455307869) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 937429 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 937429 from prime_937429)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (78455307869 - 1) / 937429 = 83692 by decide]
      have hres : (2 : ZMod 78455307869) ^ 83692 = (17411587242 : ZMod 78455307869) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_110135738369 : Nat.Prime 110135738369 := by
  refine lucas_primality 110135738369 (3 : ZMod 110135738369) ?_ (fun q hq hd => ?_)
  · rw [show 110135738369 - 1 = 110135738368 by decide]
    reduce_mod_char
  · rw [show 110135738369 - 1 = [2 ^ 17, 840269 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (110135738369 - 1) / 2 = 55067869184 by decide]
      have hres : (3 : ZMod 110135738369) ^ 55067869184 = (110135738368 : ZMod 110135738369) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 840269 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 840269 from prime_840269)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (110135738369 - 1) / 840269 = 131072 by decide]
      have hres : (3 : ZMod 110135738369) ^ 131072 = (20191058521 : ZMod 110135738369) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_19927944770561 : Nat.Prime 19927944770561 := by
  refine lucas_primality 19927944770561 (3 : ZMod 19927944770561) ?_ (fun q hq hd => ?_)
  · rw [show 19927944770561 - 1 = 19927944770560 by decide]
    reduce_mod_char
  · rw [show 19927944770561 - 1 = [2 ^ 10, 5 ^ 1, 137 ^ 1, 263 ^ 1, 108023 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19927944770561 - 1) / 2 = 9963972385280 by decide]
      have hres : (3 : ZMod 19927944770561) ^ 9963972385280 = (19927944770560 : ZMod 19927944770561) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19927944770561 - 1) / 5 = 3985588954112 by decide]
      have hres : (3 : ZMod 19927944770561) ^ 3985588954112 = (4709848491693 : ZMod 19927944770561) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 137 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 137 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19927944770561 - 1) / 137 = 145459450880 by decide]
      have hres : (3 : ZMod 19927944770561) ^ 145459450880 = (3039026712285 : ZMod 19927944770561) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 263 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 263 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19927944770561 - 1) / 263 = 75771653120 by decide]
      have hres : (3 : ZMod 19927944770561) ^ 75771653120 = (12821747011862 : ZMod 19927944770561) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 108023 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 108023 from prime_108023)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (19927944770561 - 1) / 108023 = 184478720 by decide]
      have hres : (3 : ZMod 19927944770561) ^ 184478720 = (14789118338819 : ZMod 19927944770561) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_179130288069377 : Nat.Prime 179130288069377 := by
  refine lucas_primality 179130288069377 (3 : ZMod 179130288069377) ?_ (fun q hq hd => ?_)
  · rw [show 179130288069377 - 1 = 179130288069376 by decide]
    reduce_mod_char
  · rw [show 179130288069377 - 1 = [2 ^ 8, 7 ^ 1, 3313 ^ 1, 3919 ^ 1, 7699 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (179130288069377 - 1) / 2 = 89565144034688 by decide]
      have hres : (3 : ZMod 179130288069377) ^ 89565144034688 = (179130288069376 : ZMod 179130288069377) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (179130288069377 - 1) / 7 = 25590041152768 by decide]
      have hres : (3 : ZMod 179130288069377) ^ 25590041152768 = (93911009659744 : ZMod 179130288069377) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3313 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3313 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (179130288069377 - 1) / 3313 = 54068906752 by decide]
      have hres : (3 : ZMod 179130288069377) ^ 54068906752 = (163548059847628 : ZMod 179130288069377) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3919 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3919 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (179130288069377 - 1) / 3919 = 45708162304 by decide]
      have hres : (3 : ZMod 179130288069377) ^ 45708162304 = (114123588019386 : ZMod 179130288069377) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 7699 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7699 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (179130288069377 - 1) / 7699 = 23266695424 by decide]
      have hres : (3 : ZMod 179130288069377) ^ 23266695424 = (143540878972498 : ZMod 179130288069377) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_268395160438949 : Nat.Prime 268395160438949 := by
  refine lucas_primality 268395160438949 (2 : ZMod 268395160438949) ?_ (fun q hq hd => ?_)
  · rw [show 268395160438949 - 1 = 268395160438948 by decide]
    reduce_mod_char
  · rw [show 268395160438949 - 1 = [2 ^ 2, 6011309 ^ 1, 11162093 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (268395160438949 - 1) / 2 = 134197580219474 by decide]
      have hres : (2 : ZMod 268395160438949) ^ 134197580219474 = (268395160438948 : ZMod 268395160438949) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 6011309 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 6011309 from prime_6011309)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (268395160438949 - 1) / 6011309 = 44648372 by decide]
      have hres : (2 : ZMod 268395160438949) ^ 44648372 = (64468479035611 : ZMod 268395160438949) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 11162093 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11162093 from prime_11162093)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (268395160438949 - 1) / 11162093 = 24045236 by decide]
      have hres : (2 : ZMod 268395160438949) ^ 24045236 = (266970236386168 : ZMod 268395160438949) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_268662329640961 : Nat.Prime 268662329640961 := by
  refine lucas_primality 268662329640961 (23 : ZMod 268662329640961) ?_ (fun q hq hd => ?_)
  · rw [show 268662329640961 - 1 = 268662329640960 by decide]
    reduce_mod_char
  · rw [show 268662329640961 - 1 = [2 ^ 11, 3 ^ 1, 5 ^ 1, 8745518543 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (268662329640961 - 1) / 2 = 134331164820480 by decide]
      have hres : (23 : ZMod 268662329640961) ^ 134331164820480 = (268662329640960 : ZMod 268662329640961) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (268662329640961 - 1) / 3 = 89554109880320 by decide]
      have hres : (23 : ZMod 268662329640961) ^ 89554109880320 = (146404486081932 : ZMod 268662329640961) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (268662329640961 - 1) / 5 = 53732465928192 by decide]
      have hres : (23 : ZMod 268662329640961) ^ 53732465928192 = (60114562398387 : ZMod 268662329640961) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 8745518543 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 8745518543 from prime_8745518543)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (268662329640961 - 1) / 8745518543 = 30720 by decide]
      have hres : (23 : ZMod 268662329640961) ^ 30720 = (122725018252664 : ZMod 268662329640961) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_333174736076801 : Nat.Prime 333174736076801 := by
  refine lucas_primality 333174736076801 (3 : ZMod 333174736076801) ?_ (fun q hq hd => ?_)
  · rw [show 333174736076801 - 1 = 333174736076800 by decide]
    reduce_mod_char
  · rw [show 333174736076801 - 1 = [2 ^ 14, 5 ^ 2, 233 ^ 1, 3491051 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (333174736076801 - 1) / 2 = 166587368038400 by decide]
      have hres : (3 : ZMod 333174736076801) ^ 166587368038400 = (333174736076800 : ZMod 333174736076801) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (333174736076801 - 1) / 5 = 66634947215360 by decide]
      have hres : (3 : ZMod 333174736076801) ^ 66634947215360 = (42252319318318 : ZMod 333174736076801) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 233 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 233 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (333174736076801 - 1) / 233 = 1429934489600 by decide]
      have hres : (3 : ZMod 333174736076801) ^ 1429934489600 = (322522209430270 : ZMod 333174736076801) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3491051 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3491051 from prime_3491051)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (333174736076801 - 1) / 3491051 = 95436800 by decide]
      have hres : (3 : ZMod 333174736076801) ^ 95436800 = (107160526637236 : ZMod 333174736076801) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_2309192848273921 : Nat.Prime 2309192848273921 := by
  refine lucas_primality 2309192848273921 (17 : ZMod 2309192848273921) ?_ (fun q hq hd => ?_)
  · rw [show 2309192848273921 - 1 = 2309192848273920 by decide]
    reduce_mod_char
  · rw [show 2309192848273921 - 1 = [2 ^ 9, 3 ^ 1, 5 ^ 1, 7 ^ 1, 1297 ^ 1, 1381 ^ 1, 23981 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2309192848273921 - 1) / 2 = 1154596424136960 by decide]
      have hres : (17 : ZMod 2309192848273921) ^ 1154596424136960 = (2309192848273920 : ZMod 2309192848273921) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2309192848273921 - 1) / 3 = 769730949424640 by decide]
      have hres : (17 : ZMod 2309192848273921) ^ 769730949424640 = (1252970303825727 : ZMod 2309192848273921) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2309192848273921 - 1) / 5 = 461838569654784 by decide]
      have hres : (17 : ZMod 2309192848273921) ^ 461838569654784 = (753482528996344 : ZMod 2309192848273921) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2309192848273921 - 1) / 7 = 329884692610560 by decide]
      have hres : (17 : ZMod 2309192848273921) ^ 329884692610560 = (242280502353059 : ZMod 2309192848273921) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 1297 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1297 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2309192848273921 - 1) / 1297 = 1780410831360 by decide]
      have hres : (17 : ZMod 2309192848273921) ^ 1780410831360 = (2257337540949039 : ZMod 2309192848273921) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 1381 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1381 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2309192848273921 - 1) / 1381 = 1672116472320 by decide]
      have hres : (17 : ZMod 2309192848273921) ^ 1672116472320 = (2141201132753451 : ZMod 2309192848273921) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 23981 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 23981 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (2309192848273921 - 1) / 23981 = 96292600320 by decide]
      have hres : (17 : ZMod 2309192848273921) ^ 96292600320 = (62279104768663 : ZMod 2309192848273921) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_31468795771145892353 : Nat.Prime 31468795771145892353 := by
  refine lucas_primality 31468795771145892353 (3 : ZMod 31468795771145892353) ?_ (fun q hq hd => ?_)
  · rw [show 31468795771145892353 - 1 = 31468795771145892352 by decide]
    reduce_mod_char
  · rw [show 31468795771145892353 - 1 = [2 ^ 9, 229 ^ 1, 268395160438949 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (31468795771145892353 - 1) / 2 = 15734397885572946176 by decide]
      have hres : (3 : ZMod 31468795771145892353) ^ 15734397885572946176 = (31468795771145892352 : ZMod 31468795771145892353) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 229 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 229 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (31468795771145892353 - 1) / 229 = 137418322144741888 by decide]
      have hres : (3 : ZMod 31468795771145892353) ^ 137418322144741888 = (20481993106637374745 : ZMod 31468795771145892353) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 268395160438949 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 268395160438949 from prime_268395160438949)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (31468795771145892353 - 1) / 268395160438949 = 117248 by decide]
      have hres : (3 : ZMod 31468795771145892353) ^ 117248 = (10406277616066389037 : ZMod 31468795771145892353) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_1260241990896941895937 : Nat.Prime 1260241990896941895937 := by
  refine lucas_primality 1260241990896941895937 (5 : ZMod 1260241990896941895937) ?_ (fun q hq hd => ?_)
  · rw [show 1260241990896941895937 - 1 = 1260241990896941895936 by decide]
    reduce_mod_char
  · rw [show 1260241990896941895937 - 1 = [2 ^ 8, 3 ^ 1, 31 ^ 1, 4013 ^ 1, 811163 ^ 1, 16261243 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1260241990896941895937 - 1) / 2 = 630120995448470947968 by decide]
      have hres : (5 : ZMod 1260241990896941895937) ^ 630120995448470947968 = (1260241990896941895936 : ZMod 1260241990896941895937) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1260241990896941895937 - 1) / 3 = 420080663632313965312 by decide]
      have hres : (5 : ZMod 1260241990896941895937) ^ 420080663632313965312 = (437580593706742397202 : ZMod 1260241990896941895937) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 31 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1260241990896941895937 - 1) / 31 = 40652967448288448256 by decide]
      have hres : (5 : ZMod 1260241990896941895937) ^ 40652967448288448256 = (1165600643342071011443 : ZMod 1260241990896941895937) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 4013 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 4013 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1260241990896941895937 - 1) / 4013 = 314039868152739072 by decide]
      have hres : (5 : ZMod 1260241990896941895937) ^ 314039868152739072 = (3748261757879154088 : ZMod 1260241990896941895937) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 811163 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 811163 from prime_811163)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1260241990896941895937 - 1) / 811163 = 1553623613129472 by decide]
      have hres : (5 : ZMod 1260241990896941895937) ^ 1553623613129472 = (1215050058161946572291 : ZMod 1260241990896941895937) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 16261243 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 16261243 from prime_16261243)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (1260241990896941895937 - 1) / 16261243 = 77499733009152 by decide]
      have hres : (5 : ZMod 1260241990896941895937) ^ 77499733009152 = (902896451365662921544 : ZMod 1260241990896941895937) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_3206568320177992037683 : Nat.Prime 3206568320177992037683 := by
  refine lucas_primality 3206568320177992037683 (2 : ZMod 3206568320177992037683) ?_ (fun q hq hd => ?_)
  · rw [show 3206568320177992037683 - 1 = 3206568320177992037682 by decide]
    reduce_mod_char
  · rw [show 3206568320177992037683 - 1 = [2 ^ 1, 3 ^ 1, 1553 ^ 1, 4386271 ^ 1, 78455307869 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3206568320177992037683 - 1) / 2 = 1603284160088996018841 by decide]
      have hres : (2 : ZMod 3206568320177992037683) ^ 1603284160088996018841 = (3206568320177992037682 : ZMod 3206568320177992037683) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3206568320177992037683 - 1) / 3 = 1068856106725997345894 by decide]
      have hres : (2 : ZMod 3206568320177992037683) ^ 1068856106725997345894 = (2593491839797031885915 : ZMod 3206568320177992037683) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 1553 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1553 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3206568320177992037683 - 1) / 1553 = 2064757450211198994 by decide]
      have hres : (2 : ZMod 3206568320177992037683) ^ 2064757450211198994 = (1819817658596816368861 : ZMod 3206568320177992037683) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 4386271 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 4386271 from prime_4386271)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3206568320177992037683 - 1) / 4386271 = 731046558723342 by decide]
      have hres : (2 : ZMod 3206568320177992037683) ^ 731046558723342 = (1403095205243217633140 : ZMod 3206568320177992037683) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 78455307869 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 78455307869 from prime_78455307869)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3206568320177992037683 - 1) / 78455307869 = 40871273178 by decide]
      have hres : (2 : ZMod 3206568320177992037683) ^ 40871273178 = (2089563653283349440970 : ZMod 3206568320177992037683) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem prime_3283525959862263846587393 : Nat.Prime 3283525959862263846587393 := by
  refine lucas_primality 3283525959862263846587393 (3 : ZMod 3283525959862263846587393) ?_ (fun q hq hd => ?_)
  · rw [show 3283525959862263846587393 - 1 = 3283525959862263846587392 by decide]
    reduce_mod_char
  · rw [show 3283525959862263846587393 - 1 = [2 ^ 10, 3206568320177992037683 ^ 1].prod by decide] at hd
    obtain ⟨x, hx, hxd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have hqval : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num))).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3283525959862263846587393 - 1) / 2 = 1641762979931131923293696 by decide]
      have hres : (3 : ZMod 3283525959862263846587393) ^ 1641762979931131923293696 = (3283525959862263846587392 : ZMod 3283525959862263846587393) := by
        reduce_mod_char
      rw [hres]
      decide
    · have hqval : q = 3206568320177992037683 := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3206568320177992037683 from prime_3206568320177992037683)).mp (hq.dvd_of_dvd_pow hxd)
      subst q
      rw [show (3283525959862263846587393 - 1) / 3206568320177992037683 = 1024 by decide]
      have hres : (3 : ZMod 3283525959862263846587393) ^ 1024 = (1073585427084811703981530 : ZMod 3283525959862263846587393) := by
        reduce_mod_char
      rw [hres]
      decide

private theorem force_child {a z e r c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (hr : r ∈ P) (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z) (h : c ∣ r+1) : c ∈ P :=
  force_simple hP hz E hc hc2 hcz ((h.trans (dvd_prod_of_mem (fun p => p + 1) hr)).mul_left _)

private theorem five_clashes_with_child {a z e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hz : z.Prime) (hz5 : z ≠ 5) (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) (hr : r ∈ P) (h5 : 5 ∣ r + 1) : False := by
  have hsucc := h5.trans (dvd_prod_of_mem (fun p => p + 1) hr)
  exact no_square_simple hP hz E (by decide) (by decide) hz5.symm
    (mul_dvd_mul ((five_dvd_seed ha).mul_right _) hsucc)

theorem excludes_23_5 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 64 ≠ 32 := by
  intro he
  have hroot : 257 ∣ 23 ^ (2 ^ 5) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E (by norm_num) (by decide) (by decide)
    (((root_to_core (t := 5) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_23_6 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 128 ≠ 64 := by
  intro he
  have hroot : 1260241990896941895937 ∣ 23 ^ (2 ^ 6) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_1260241990896941895937 (by decide) (by decide)
    (((root_to_core (t := 6) he hroot).mul_left _).mul_right _)
  have hchild1 := force_child (c := 307) hP (by decide) E hp (by norm_num) (by decide) (by decide) (by decide)
  have hchild2 := force_child (c := 11) hP (by decide) E hchild1 (by norm_num) (by decide) (by decide) (by decide)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hchild2 (by decide) (by decide)

theorem excludes_23_7 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 256 ≠ 128 := by
  intro he
  have hroot : 179130288069377 ∣ 23 ^ (2 ^ 7) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_179130288069377 (by decide) (by decide)
    (((root_to_core (t := 7) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_23_8 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 512 ≠ 256 := by
  intro he
  have hroot : 2309192848273921 ∣ 23 ^ (2 ^ 8) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_2309192848273921 (by decide) (by decide)
    (((root_to_core (t := 8) he hroot).mul_left _).mul_right _)
  have hchild1 := force_child (c := 1171) hP (by decide) E hp (by norm_num) (by decide) (by decide) (by decide)
  have hchild2 := force_child (c := 293) hP (by decide) E hchild1 (by norm_num) (by decide) (by decide) (by decide)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hchild2 (by decide) (by decide)

theorem excludes_23_9 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 1024 ≠ 512 := by
  intro he
  have hroot : 19927944770561 ∣ 23 ^ (2 ^ 9) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_19927944770561 (by decide) (by decide)
    (((root_to_core (t := 9) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_23_10 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 2048 ≠ 1024 := by
  intro he
  have hroot : 333174736076801 ∣ 23 ^ (2 ^ 10) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_333174736076801 (by decide) (by decide)
    (((root_to_core (t := 10) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_41_5 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 64 ≠ 32 := by
  intro he
  have hroot : 31468795771145892353 ∣ 41 ^ (2 ^ 5) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_31468795771145892353 (by decide) (by decide)
    (((root_to_core (t := 5) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_41_9 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 1024 ≠ 512 := by
  intro he
  have hroot : 218416129 ∣ 41 ^ (2 ^ 9) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_218416129 (by decide) (by decide)
    (((root_to_core (t := 9) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_child hP (by decide) (by decide) E ha hp (by decide)

theorem excludes_41_11 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 4096 ≠ 2048 := by
  intro he
  have hroot : 12289 ∣ 41 ^ (2 ^ 11) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E (by norm_num) (by decide) (by decide)
    (((root_to_core (t := 11) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_child hP (by decide) (by decide) E ha hp (by decide)

theorem excludes_41_12 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 8192 ≠ 4096 := by
  intro he
  have hroot : 3391489 ∣ 41 ^ (2 ^ 12) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_3391489 (by decide) (by decide)
    (((root_to_core (t := 12) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_child hP (by decide) (by decide) E ha hp (by decide)

theorem excludes_41_13 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 16384 ≠ 8192 := by
  intro he
  have hroot : 30668259329 ∣ 41 ^ (2 ^ 13) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_30668259329 (by decide) (by decide)
    (((root_to_core (t := 13) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_41_14 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 32768 ≠ 16384 := by
  intro he
  have hroot : 110135738369 ∣ 41 ^ (2 ^ 14) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_110135738369 (by decide) (by decide)
    (((root_to_core (t := 14) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_53_5 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 64 ≠ 32 := by
  intro he
  have hroot : 3283525959862263846587393 ∣ 53 ^ (2 ^ 5) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_3283525959862263846587393 (by decide) (by decide)
    (((root_to_core (t := 5) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

theorem excludes_53_10 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 2048 ≠ 1024 := by
  intro he
  have hroot : 268662329640961 ∣ 53 ^ (2 ^ 10) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_268662329640961 (by decide) (by decide)
    (((root_to_core (t := 10) he hroot).mul_left _).mul_right _)
  have hchild1 := force_child (c := 692068381) hP (by decide) E hp prime_692068381 (by decide) (by decide) (by decide)
  have hchild2 := force_child (c := 71) hP (by decide) E hchild1 (by norm_num) (by decide) (by decide) (by decide)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hchild2 (by decide) (by decide)

theorem excludes_53_11 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) : e % 4096 ≠ 2048 := by
  intro he
  have hroot : 25995071489 ∣ 53 ^ (2 ^ 11) + 1 := by
    apply modular_root
    reduce_mod_char
  have hp := force_simple hP (by decide) E prime_25995071489 (by decide) (by decide)
    (((root_to_core (t := 11) he hroot).mul_left _).mul_right _)
  exact five_clashes_with_root hP (by decide) (by decide) (by decide) E ha hp (by decide) (by decide)

private theorem double_dvd_of_exclusion {m e : ℕ} (hm : 0 < m) (hd : m ∣ e)
    (hn : e % (2 * m) ≠ m) : 2 * m ∣ e := by
  have hr : (e % (2 * m)) % m = 0 := by
    rw [Nat.mod_mod_of_dvd e (dvd_mul_left m 2), Nat.mod_eq_zero_of_dvd hd]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hr
  have hb := Nat.mod_lt e (by omega : 0 < 2*m)
  have hklt : k < 2 := by
    by_contra! h
    have hprod := Nat.mul_le_mul_left m h
    nlinarith
  interval_cases k
  · exact Nat.dvd_of_mod_eq_zero (by simpa using hk)
  · exact (hn (by simpa using hk)).elim

theorem core_23_exponent_dvd {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (he : e % 32 = 0) : 2048 ∣ e := by
  have h5 : 32 ∣ e := Nat.dvd_of_mod_eq_zero he
  have h6 : 64 ∣ e := double_dvd_of_exclusion (by decide) h5 (excludes_23_5 hP E ha)
  have h7 : 128 ∣ e := double_dvd_of_exclusion (by decide) h6 (excludes_23_6 hP E ha)
  have h8 : 256 ∣ e := double_dvd_of_exclusion (by decide) h7 (excludes_23_7 hP E ha)
  have h9 : 512 ∣ e := double_dvd_of_exclusion (by decide) h8 (excludes_23_8 hP E ha)
  have h10 : 1024 ∣ e := double_dvd_of_exclusion (by decide) h9 (excludes_23_9 hP E ha)
  have h11 : 2048 ∣ e := double_dvd_of_exclusion (by decide) h10 (excludes_23_10 hP E ha)
  exact h11

theorem core_41_exponent_dvd {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (he : e % 32 = 0) : 65536 ∣ e := by
  have h5 : 32 ∣ e := Nat.dvd_of_mod_eq_zero he
  have h6 : 64 ∣ e := double_dvd_of_exclusion (by decide) h5 (excludes_41_5 hP E ha)
  have h7 : 128 ∣ e := double_dvd_of_exclusion (by decide) h6 (excludes_41_6 hP E ha)
  have h8 : 256 ∣ e := double_dvd_of_exclusion (by decide) h7 (excludes_41_7 hP E ha)
  have h9 : 512 ∣ e := double_dvd_of_exclusion (by decide) h8 (excludes_41_8 hP E ha)
  have h10 : 1024 ∣ e := double_dvd_of_exclusion (by decide) h9 (excludes_41_9 hP E ha)
  have h11 : 2048 ∣ e := double_dvd_of_exclusion (by decide) h10 (excludes_41_10 hP E ha)
  have h12 : 4096 ∣ e := double_dvd_of_exclusion (by decide) h11 (excludes_41_11 hP E ha)
  have h13 : 8192 ∣ e := double_dvd_of_exclusion (by decide) h12 (excludes_41_12 hP E ha)
  have h14 : 16384 ∣ e := double_dvd_of_exclusion (by decide) h13 (excludes_41_13 hP E ha)
  have h15 : 32768 ∣ e := double_dvd_of_exclusion (by decide) h14 (excludes_41_14 hP E ha)
  have h16 : 65536 ∣ e := double_dvd_of_exclusion (by decide) h15 (excludes_41_15 hP E ha)
  exact h16

theorem core_53_exponent_dvd {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) (ha : a % 4 = 2) (he : e % 32 = 0) : 4096 ∣ e := by
  have h5 : 32 ∣ e := Nat.dvd_of_mod_eq_zero he
  have h6 : 64 ∣ e := double_dvd_of_exclusion (by decide) h5 (excludes_53_5 hP E ha)
  have h7 : 128 ∣ e := double_dvd_of_exclusion (by decide) h6 (excludes_53_6 hP E ha)
  have h8 : 256 ∣ e := double_dvd_of_exclusion (by decide) h7 (excludes_53_7 hP E ha)
  have h9 : 512 ∣ e := double_dvd_of_exclusion (by decide) h8 (excludes_53_8 hP E ha)
  have h10 : 1024 ∣ e := double_dvd_of_exclusion (by decide) h9 (excludes_53_9 hP E ha)
  have h11 : 2048 ∣ e := double_dvd_of_exclusion (by decide) h10 (excludes_53_10 hP E ha)
  have h12 : 4096 ∣ e := double_dvd_of_exclusion (by decide) h11 (excludes_53_11 hP E ha)
  exact h12


-- The remaining thirteen choices of the repeated prime.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z = 37 ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    65536 ∣ n.factorization 41 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n hn z hz hzmem hS he h20 h28 ha => ?_⟩
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  rcases hzmem with hl | hr
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · have he' := core_23_exponent_dvd (fun p hp => (hP p hp).1) E ha he
      exact (h2 n hn hS he' h20 h28 ha).trans (le_max_of_le_left (le_max_right _ _))
    · exact (h1 n hn 37 hz (Or.inl rfl) hS he h20 h28 ha).trans (le_max_of_le_left (le_max_left _ _))
    · have he' := core_41_exponent_dvd (fun p hp => (hP p hp).1) E ha he
      exact (h3 n hn hS he' h20 h28 ha).trans (le_max_of_le_right (le_max_left _ _))
    · have he' := core_53_exponent_dvd (fun p hp => (hP p hp).1) E ha he
      exact (h4 n hn hS he' h20 h28 ha).trans (le_max_of_le_right (le_max_right _ _))
  · exact (h1 n hn z hz (Or.inr hr) hS he h20 h28 ha).trans (le_max_of_le_left (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3
