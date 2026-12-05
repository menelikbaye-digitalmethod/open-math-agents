import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2

/-!
# Seed-order obstruction and closed-core parent sieve

In the odd-exponent sole-repeated-prime-five branch, every nontrivial
prime root q of 5^e+1 other than 2,3,5 has a prime order divisor
r >= 307 with r | e and 6r | q-1. In particular q >= 1843. The nontrivial roots of 2^a+1 have
an analogous divisor r >= 11 with 12r | q-1 and q >= 229.
The forced simple primes 103 and 157 cannot come from either seed.
Saturation of the six known simple sources improves their parent
floors: 823 or >=11329, and 313 or >=5023, respectively.
The common-parent case forces a parent >=32341.
The four residual hypotheses distinguish the source topology.
-/
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)
open scoped BigOperators
namespace LTS1052S4D


lemma neg_of_dvd_pow_add {q b e : ℕ} (h : q ∣ b^e+1) :
    (b : ZMod q)^e = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff (b^e+1) q).2 h
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

lemma prime_order {M : Type*} [Monoid M] {x : M} {r : ℕ}
    (hr : r.Prime) (hx : x^r = 1) (hne : x ≠ 1) : orderOf x = r := by
  rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
  · exact False.elim (hne (orderOf_eq_one_iff.mp h))
  · exact h

lemma no103_two (a : ℕ) : ¬ 103 ∣ 2^a+1 := by
  intro h
  have hn := neg_of_dvd_pow_add h
  have hh := congrArg (fun z : ZMod 103 => z^51) hn
  rw [←pow_mul, mul_comm a 51, pow_mul] at hh
  change ((2:ZMod 103)^51)^a = (-1)^51 at hh
  rw [show (2:ZMod 103)^51=1 by decide, one_pow] at hh
  exact (by decide : (1:ZMod 103) ≠ (-1)^51) hh

lemma no103_five {e : ℕ} (he : ¬3 ∣ e) : ¬103 ∣ 5^e+1 := by
  intro h
  have hn := neg_of_dvd_pow_add h
  have hh := congrArg (fun z : ZMod 103 => z^34) hn
  rw [←pow_mul, mul_comm e 34, pow_mul] at hh
  have h1 : ((5:ZMod 103)^34)^e = 1 := by
    exact hh.trans (by decide)
  have ho : orderOf ((5:ZMod 103)^34) = 3 :=
    prime_order (by norm_num) (by decide) (by decide)
  exact he (ho ▸ orderOf_dvd_of_pow_eq_one h1)

lemma no157_two {a : ℕ} (ha : ¬13 ∣ a) : ¬157 ∣ 2^a+1 := by
  intro h
  have hn := neg_of_dvd_pow_add h
  have hh := congrArg (fun z : ZMod 157 => z^4) hn
  rw [←pow_mul, mul_comm a 4, pow_mul] at hh
  have h1 : ((2:ZMod 157)^4)^a = 1 := hh.trans (by decide)
  have ho : orderOf ((2:ZMod 157)^4) = 13 :=
    prime_order (by norm_num) (by decide) (by decide)
  exact ha (ho ▸ orderOf_dvd_of_pow_eq_one h1)

set_option maxRecDepth 4096 in
lemma no157_five {e : ℕ} (he : Odd e) : ¬157 ∣ 5^e+1 := by
  intro h
  have hn := neg_of_dvd_pow_add h
  have hh := congrArg (fun z : ZMod 157 => z^78) hn
  rw [←pow_mul, mul_comm e 78, pow_mul] at hh
  change ((5:ZMod 157)^78)^e = (-1)^78 at hh
  rw [show (5:ZMod 157)^78 = -1 by decide, he.neg_one_pow] at hh
  exact (by decide : (-1:ZMod 157) ≠ (-1)^78) hh

lemma prime_mod3_one {q : ℕ} (hq : q.Prime) (h3 : q ≠ 3)
    (hcl : ¬3 ∣ q+1) : q%3=1 := by
  have hn : ¬ 3 ∣ q := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hq).mp hd).symm
  omega

lemma divisor_floor307 {r : ℕ} (hr : r.Prime) (h283 : 283 < r) (h6 : r%6=1) :
    307 ≤ r := by
  by_contra! hlt
  have h : r=289 ∨ r=295 ∨ r=301 := by omega
  rcases h with rfl|rfl|rfl
  · rcases hr.eq_one_or_self_of_dvd 17 (by norm_num) with hh|hh <;> norm_num at hh
  · rcases hr.eq_one_or_self_of_dvd 5 (by norm_num) with hh|hh <;> norm_num at hh
  · rcases hr.eq_one_or_self_of_dvd 7 (by norm_num) with hh|hh <;> norm_num at hh

lemma seed5_floor {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hq5 : q ≠ 5) (hqmod : q%3=1) (hd : q ∣ 5^e+1)
    (h6 : ∀ d, d ∣ e → d%6=1)
    (hsmall : ∀ d, 3≤d → d≤283 → ¬d ∣ e) :
    ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ e ∧ 6*r ∣ q-1 ∧ 1843 ≤ q := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hneg := neg_of_dvd_pow_add hd
  have hpow : (25:ZMod q)^e = 1 := by
    have hh := congrArg (fun z : ZMod q => z^2) hneg
    rw [←pow_mul, mul_comm e 2, pow_mul] at hh
    change ((5:ZMod q)^2)^e = (-1)^2 at hh
    norm_num at hh
    exact hh
  have h25ne : (25:ZMod q) ≠ 1 := by
    intro heq
    have hz : (24:ZMod q)=0 := by
      have hh : (24:ZMod q)+1=0+1 := by norm_num; exact heq
      exact add_right_cancel hh
    have hd24 : q ∣ 24 := (ZMod.natCast_eq_zero_iff 24 q).mp (by exact_mod_cast hz)
    have h24 : 24 = 2^3*3 := by norm_num
    rw [h24] at hd24
    rcases hq.dvd_mul.mp hd24 with h2|h3
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h3)
  have hdne : orderOf (25:ZMod q) ≠ 1 := fun h => h25ne (orderOf_eq_one_iff.mp h)
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hdne
  have hre := hrd.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hr6 := h6 r hre
  have hr283 : 283 < r := by
    by_contra! hle
    have hr3 : 3 ≤ r := by have := hr.two_le; omega
    exact hsmall r hr3 hle hre
  have hr307 := divisor_floor307 hr hr283 hr6
  have h25nz : (25:ZMod q) ≠ 0 := by
    intro heq
    have h25 : q ∣ 25 := (ZMod.natCast_eq_zero_iff 25 q).mp (by exact_mod_cast heq)
    have h5 : q ∣ 5 := hq.dvd_of_dvd_pow (show q ∣ 5^2 by simpa using h25)
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h5)
  have hrq := hrd.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h25nz))
  have h2q : 2 ∣ q-1 := by
    obtain ⟨k,hk⟩ := hq.odd_of_ne_two hq2
    exact ⟨k,by omega⟩
  have h3q : 3 ∣ q-1 := by omega
  have h6q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2q h3q
  have hcr : Nat.Coprime 6 r := (hr.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (by decide : 0<6) hd
    omega)).symm
  have hprod := hcr.mul_dvd_of_dvd_of_dvd h6q hrq
  have hle := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) hprod
  exact ⟨r,hr,hr307,hre,hprod,by omega⟩

lemma not_prime_factor {p d : ℕ} (hp : p.Prime) (hd : d ∣ p) (hd1 : 1 < d) (hdp : d < p) : False := by
  rcases hp.eq_one_or_self_of_dvd d hd with h | h
  · exact (ne_of_gt hd1) h
  · exact (ne_of_lt hdp) h

lemma prime_mod6_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h3 : ¬3 ∣ p+1) : p%6=1 := by
  have hm := prime_mod3_one hp hp3 h3
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  omega

lemma parent103_sieve {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 103 ∣ p+1) (hcl : ∀ c ∈ ({3,7,13,19,31,37,79} : Finset ℕ), ¬c ∣ p+1) :
    p = 823 ∨ 11329 ≤ p := by
  by_cases hlarge : 11329 ≤ p
  · exact Or.inr hlarge
  left
  have hp3 : p ≠ 3 := by intro h; subst p; norm_num at hd
  have hmod := prime_mod6_one hp hp2 hp3 (hcl 3 (by decide))
  obtain ⟨k,hk⟩ := hd
  have hk6 : k%6=2 := by omega
  have hke : k = 6*(k/6)+2 := by omega
  let j := k/6
  have hj : k = 6*j+2 := hke
  have hjhi : j < 18 := by omega
  clear hke
  interval_cases j
  · have he : p = 205 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=5) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 823 := by omega
    subst p
    rfl
  · have he : p = 1441 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=11) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 2059 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=29) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 2677 := by omega
    subst p
    exact False.elim (hcl 13 (by decide) (by norm_num))
  · have he : p = 3295 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=5) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 3913 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=7) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 4531 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=23) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 5149 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=19) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 5767 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=73) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 6385 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=5) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 7003 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=47) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 7621 := by omega
    subst p
    exact False.elim (hcl 37 (by decide) (by norm_num))
  · have he : p = 8239 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=7) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 8857 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=17) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 9475 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=5) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 10093 := by omega
    subst p
    exact False.elim (hcl 7 (by decide) (by norm_num))
  · have he : p = 10711 := by omega
    subst p
    exact False.elim (hcl 13 (by decide) (by norm_num))

lemma parent157_sieve {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 157 ∣ p+1) (hcl : ∀ c ∈ ({3,7,13,19,31,37,79} : Finset ℕ), ¬c ∣ p+1) :
    p = 313 ∨ 5023 ≤ p := by
  by_cases hlarge : 5023 ≤ p
  · exact Or.inr hlarge
  left
  have hp3 : p ≠ 3 := by intro h; subst p; norm_num at hd
  have hmod := prime_mod6_one hp hp2 hp3 (hcl 3 (by decide))
  obtain ⟨k,hk⟩ := hd
  have hk6 : k%6=2 := by omega
  have hke : k = 6*(k/6)+2 := by omega
  let j := k/6
  have hj : k = 6*j+2 := hke
  have hjhi : j < 5 := by omega
  clear hke
  interval_cases j
  · have he : p = 313 := by omega
    subst p
    rfl
  · have he : p = 1255 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=5) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 2197 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=13) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 3139 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=43) (by norm_num) (by norm_num) (by norm_num))
  · have he : p = 4081 := by omega
    subst p
    exact False.elim (not_prime_factor hp (d:=7) (by norm_num) (by norm_num) (by norm_num))


lemma source_in_P {a e q : ℕ} {P : Finset ℕ}
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (hq : q.Prime) (hm : q ∈ P) (h2 : ¬q ∣ 2^a+1) (h5 : ¬q ∣ 5^e+1) :
    ∃ p ∈ P, q ∣ p+1 := by
  have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hm).mul_left (2^(a+1)*5^e)
  rw [←E] at hd
  have h := (hq.dvd_mul.mp hd).resolve_left (fun hh => (hq.dvd_mul.mp hh).elim h2 (fun h' => h5 (by simpa [add_comm] using h')))
  exact (Prime.dvd_finsetProd_iff hq.prime _).mp h

lemma source_gt157 {p q : ℕ} (hp : p.Prime) (hq : q=103 ∨ q=157) (hd : q ∣ p+1) : 157 < p := by
  obtain ⟨k,hk⟩ := hd
  by_contra! hle
  rcases hq with rfl|rfl
  · have h : k=1 := by omega
    have he : p=102 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 102) hp
  · have h : k=1 := by omega
    have he : p=156 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 156) hp

lemma shared_parent_floor {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h103 : 103 ∣ p+1) (h157 : 157 ∣ p+1) : 32341 ≤ p := by
  have hc1 : Nat.Coprime 103 157 :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 103)).mpr (by norm_num)
  have h1 := hc1.mul_dvd_of_dvd_of_dvd h103 h157
  have h2 : 2 ∣ p+1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k+1,by rw [hk]; ring⟩
  have hc2 : Nat.Coprime 2 (103*157) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by norm_num)
  have h := hc2.mul_dvd_of_dvd_of_dvd h2 h1
  have hle := Nat.le_of_dvd (Nat.succ_pos p) h
  exact Nat.le_of_succ_le_succ hle


lemma seed2_floor {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hq5 : q ≠ 5) (hqmod : q%3=1) (hd : q ∣ 2^a+1)
    (ha4 : a%4=2) (ha3 : ¬3 ∣ a) (ha5 : ¬5 ∣ a) (ha7 : ¬7 ∣ a) (ha13 : ¬13 ∣ a) (ha17 : ¬17 ∣ a)
    : ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ a ∧ 12*r ∣ q-1 ∧ 229 ≤ q := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).2 hd
  push_cast at hz
  have hneg : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
  let t := a/2
  have ha : a=2*t := by dsimp [t]; omega
  have htodd : Odd t := by
    refine ⟨t/2,?_⟩
    dsimp [t]; omega
  have hpow : (16:ZMod q)^t = 1 := by
    have hh := congrArg (fun z : ZMod q => z^2) hneg
    change ((2:ZMod q)^a)^2 = (-1)^2 at hh
    rw [ha, pow_mul, ← pow_mul, mul_comm t 2, pow_mul, ←pow_mul] at hh
    rw [pow_mul] at hh
    norm_num at hh
    exact hh
  have h16ne : (16:ZMod q) ≠ 1 := by
    intro heq
    have h15 : (15:ZMod q) = 0 := by
      apply add_right_cancel (b:=1)
      norm_num
      exact heq
    have hd15 : q ∣ 15 := (ZMod.natCast_eq_zero_iff 15 q).mp (by exact_mod_cast h15)
    rw [show 15=3*5 by norm_num] at hd15
    rcases hq.dvd_mul.mp hd15 with h3|h5
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h3)
    · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h5)
  have hod : orderOf (16:ZMod q) ≠ 1 := fun h => h16ne (orderOf_eq_one_iff.mp h)
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hod
  have hrt := hrd.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hra : r ∣ a := hrt.trans ⟨2,by rw [ha,mul_comm]⟩
  have hr2 : r≠2 := by
    intro he; subst r
    obtain ⟨k,hk⟩ := htodd
    omega
  have hr3 : r≠3 := fun h => ha3 (h ▸ hra)
  have hr5 : r≠5 := fun h => ha5 (h ▸ hra)
  have hr7 : r≠7 := fun h => ha7 (h ▸ hra)
  have hr11 : 11 ≤ r := by
    by_contra! hh
    have hrr : r=2∨r=3∨r=4∨r=5∨r=6∨r=7∨r=8∨r=9∨r=10 := by have := hr.two_le; omega
    rcases hrr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *
  have h16nz : (16:ZMod q) ≠ 0 := by
    intro heq
    have hd16 : q ∣ 16 := (ZMod.natCast_eq_zero_iff 16 q).mp (by exact_mod_cast heq)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (show q ∣ 2^4 by simpa using hd16)))
  have hrq := hrd.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h16nz))
  have h4q : 4 ∣ q-1 := by
    rw [ha, mul_comm, pow_mul] at hd
    obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt (n:=1) hq hq2
      (show q ∣ (2^t)^(2^1)+1 by simpa using hd)
    exact ⟨j,by omega⟩
  have h3q : 3 ∣ q-1 := by omega
  have h12q := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4q h3q
  have hcr : Nat.Coprime 12 r := (hr.coprime_iff_not_dvd.mpr (fun h => by
    rw [show 12=2^2*3 by norm_num] at h
    rcases hr.dvd_mul.mp h with h2|h3
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2))
    · exact hr3 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h3))).symm
  have hprod := hcr.mul_dvd_of_dvd_of_dvd h12q hrq
  have hle := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) hprod
  have h229 : 229 ≤ q := by
    by_contra! hh
    have hr19 : r < 19 := by omega
    have hr13 : r≠13 := fun h => ha13 (h ▸ hra)
    have hr17 : r≠17 := fun h => ha17 (h ▸ hra)
    have hr11' : r=11 := by
      have hrr : r=11∨r=12∨r=13∨r=14∨r=15∨r=16∨r=17∨r=18 := by omega
      rcases hrr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *
    obtain ⟨k,hk⟩ := hprod
    rw [hr11'] at hk
    have hk1 : k=1 := by have := hq.two_le; omega
    have hq133 : q=133 := by omega
    subst q
    exact (by decide : ¬ Nat.Prime 133) hq
  exact ⟨r,hr,hr11,hra,hprod,h229⟩

end LTS1052S4D

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 229 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p=r ∧ 32341 ≤ p) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 229 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ p=823 ∧ (r=313 ∨ 5023 ≤ r)) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 229 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ 11329 ≤ p ∧ r=313) → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 229 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ 11329 ≤ p ∧ 5023 ≤ r) → padicValNat 2 n ≤ A


open LTS1052S4D
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩ ⟨A3,hA3⟩ ⟨A4,hA4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), fun n h hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 => ?_⟩
  set a := padicValNat 2 n
  set e := n.factorization 5
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP,h5P,E⟩ := setup h hiff
  obtain ⟨-, S2, S3, -, -, -, S7, S8⟩ := facts hP (hK5 e) E
  have h3K : 3 ∣ 1 + 5 ^ e :=
    (by norm_num : 3 ∣ 1 + 5 ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1) (e := e) (by rw [mul_one]; exact Nat.odd_iff.mp heodd))
  have h3cl : ∀ p ∈ P, ¬3 ∣ p+1 := S8 3 (by norm_num) (by norm_num) (by decide) h3K
  have mem (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hqn : q ∣ n) : q ∈ P := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨hq2,Nat.mem_primeFactors.mpr ⟨hq,hqn,h.2.ne'⟩⟩,?_⟩
    simpa using hq5
  have m13 := mem 13 (by norm_num) (by norm_num) (by norm_num) (hcore 13 (by decide))
  have m37 := mem 37 (by norm_num) (by norm_num) (by norm_num) (hcore 37 (by decide))
  have m61 := mem 61 (by norm_num) (by norm_num) (by norm_num) (hcore 61 (by decide))
  have m73 := mem 73 (by norm_num) (by norm_num) (by norm_num) (hcore 73 (by decide))
  have m103 := mem 103 (by norm_num) (by norm_num) (by norm_num) h103
  have m157 := mem 157 (by norm_num) (by norm_num) (by norm_num) h157
  have hclosed : ∀ p ∈ P, 157 < p → ∀ c ∈ ({3,7,13,19,31,37,79} : Finset ℕ), ¬c ∣ p+1 := by
    intro p hp hgt c hc hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h3cl p hp hd
    · have hh := S3 7 (by norm_num) (by norm_num) (by decide) p hp 13 m13 hd (by norm_num)
      exact (by decide : ¬157 < 13) (hh ▸ hgt)
    · have hh := S3 13 (by norm_num) (by norm_num) (by decide) p hp 103 m103 hd (by norm_num)
      exact (by decide : ¬157 < 103) (hh ▸ hgt)
    · have hh := S3 19 (by norm_num) (by norm_num) (by decide) p hp 37 m37 hd (by norm_num)
      exact (by decide : ¬157 < 37) (hh ▸ hgt)
    · have hh := S3 31 (by norm_num) (by norm_num) (by decide) p hp 61 m61 hd (by norm_num)
      exact (by decide : ¬157 < 61) (hh ▸ hgt)
    · have hh := S3 37 (by norm_num) (by norm_num) (by decide) p hp 73 m73 hd (by norm_num)
      exact (by decide : ¬157 < 73) (hh ▸ hgt)
    · have hh := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 m157 hd (by norm_num)
      exact (by decide : ¬157 < 157) (hh ▸ hgt)
  have hseed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^e+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ e ∧ 6*r ∣ q-1 ∧ 1843 ≤ q := by
    intro q hq hq2 hq3 hq5 hqd
    have hqP := S7 q hq hq2 (by simpa using hq5) (by simpa [add_comm] using hqd)
    exact seed5_floor hq hq2 hq3 hq5 (prime_mod3_one hq hq3 (h3cl q hqP)) hqd he6 he283d
  have h3e : ¬3 ∣ e := he283d 3 (by norm_num) (by norm_num)
  have h13a : ¬13 ∣ a := hno 13 (by decide)
  have hseed2 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^a+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ a ∧ 12*r ∣ q-1 ∧ 229 ≤ q := by
    intro q hq hq2 hq3 hq5 hqd
    have hqP := S2 q hq hq2 (by simpa using hq5) hqd
    exact seed2_floor hq hq2 hq3 hq5 (prime_mod3_one hq hq3 (h3cl q hqP)) hqd ha4
      (hno 3 (by decide)) (hno 5 (by decide)) (hno 7 (by decide)) h13a (hno 17 (by decide))
  obtain ⟨p,hp,hdp⟩ := source_in_P E (by norm_num : Nat.Prime 103) m103 (no103_two a) (no103_five h3e)
  obtain ⟨r,hr,hdr⟩ := source_in_P E (by norm_num : Nat.Prime 157) m157 (no157_two h13a) (no157_five heodd)
  have hpgt := source_gt157 (hP p hp).1 (q:=103) (Or.inl rfl) hdp
  have hrgt := source_gt157 (hP r hr).1 (q:=157) (Or.inr rfl) hdr
  have hpclass := parent103_sieve (hP p hp).1 (hP p hp).2 hdp (hclosed p hp hpgt)
  have hrclass := parent157_sieve (hP r hr).1 (hP r hr).2 hdr (hclosed r hr hrgt)
  have hpu : ∀ v ∈ P, 103 ∣ v+1 → v=p := fun v hv hd =>
    S3 103 (by norm_num) (by norm_num) (by decide) v hv p hp hd hdp
  have hru : ∀ v ∈ P, 157 ∣ v+1 → v=r := fun v hv hd =>
    S3 157 (by norm_num) (by norm_num) (by decide) v hv r hr hd hdr
  by_cases hpr : p=r
  · have hpf := shared_parent_floor (hP p hp).1 (hP p hp).2 hdp (hpr.symm ▸ hdr)
    exact (hA1 n h hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed hseed2
      ⟨p,hp,r,hr,hdp,hdr,hpu,hru,hpr,hpf⟩).trans (le_max_left _ _)
  · rcases hpclass with hp823|hpbig
    · exact (hA2 n h hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed hseed2
        ⟨p,hp,r,hr,hdp,hdr,hpu,hru,hpr,hp823,hrclass⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rcases hrclass with hr313|hrbig
      · exact (hA3 n h hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed hseed2
          ⟨p,hp,r,hr,hdp,hdr,hpu,hru,hpr,hpbig,hr313⟩).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (hA4 n h hiff he283 heodd he6 he283d ha4 hno hcore h103 h157 hseed hseed2
          ⟨p,hp,r,hr,hdp,hdr,hpu,hru,hpr,hpbig,hrbig⟩).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
