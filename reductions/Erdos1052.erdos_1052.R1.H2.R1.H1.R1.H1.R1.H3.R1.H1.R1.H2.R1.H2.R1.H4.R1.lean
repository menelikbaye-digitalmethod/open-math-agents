import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# High-valuation branch for the exponent-764 repeated prime

A Fermat divisor of `2^(2^t)+1` divides `2^a+1` whenever the 2-adic valuation of
`a` equals `t`. Twelve levels are impossible: a successor either contains an
odd square or conflicts with another forced source for a simple prime.

Fermat divisor data come from the FermatSearch table at
https://www.fermatsearch.org/factors/faclist.php. All divisibilities and
primalities are certified here. The 41-to-7 source is due to @heavydawson
in the parent discussion and reduction. The moving-level obstruction at multiples of four is due to @dalenz50010. The level-13 chain was also reported by @ChristFollower873461 and @ayutaz. The other eleven fixed levels and their assembly come from @justusklocke-cloud.

When one of 4, 5, 6, 7, 9, 11, 23 or 29 divides the level, the corresponding Fermat number must be composite.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- uses note #219869
-- uses note #219876
-- uses note #219882
-- uses note #219885
-- uses note #219887
-- uses note #219894
-- uses note #220654
-- uses note #217632
-- uses note #222493

open Finset


private theorem order_eq_two_pow_succ {F : Type*} [Field F] {z : F} {t : ℕ}
    (hne : (-1 : F) ≠ 1) (h : z ^ (2 ^ t) = -1) :
    orderOf z = 2 ^ (t + 1) := by
  have htop : z ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) t, pow_mul, h]
    simp
  obtain ⟨s, hs, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one htop)
  have hsmall : ¬ orderOf z ∣ 2 ^ t := fun hd =>
    hne (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have hts : t < s := by
    by_contra! hst
    apply hsmall
    rw [horder]
    exact pow_dvd_pow 2 hst
  rw [horder, show s = t + 1 by omega]

private theorem two_pow_succ_dvd_prime_sub_one {q b e t : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hpow : 2 ^ t ∣ e) (hqf : q ∣ b ^ e + 1) :
    2 ^ (t + 1) ∣ q - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsign : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hs' : (0 : ZMod q) = 1 + 1 := by
      simpa only [neg_add_cancel] using congrArg (· + (1 : ZMod q)) he
    have hs : (0 : ZMod q) = (2 : ZMod q) := hs'.trans (by norm_num)
    have hdZ : (q : ℤ) ∣ (2 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp (by exact_mod_cast hs.symm)
    have hd : q ∣ 2 := by exact_mod_cast hdZ
    exact hq2.not_ge (Nat.le_of_dvd (by decide) hd)
  have hcast : (((b ^ e + 1) : ℕ) : ZMod q) = 0 := by
    obtain ⟨m, hm⟩ := hqf
    rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  push_cast at hcast
  have heq : (b : ZMod q) ^ e = -1 := eq_neg_of_add_eq_zero_left hcast
  obtain ⟨m, hm⟩ := hpow
  let z := (b : ZMod q) ^ m
  have hz : z ^ (2 ^ t) = -1 := by
    rw [show z = (b : ZMod q)^m from rfl, ← pow_mul, mul_comm m, ← hm]
    exact heq
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by positivity : (2 : ℕ)^t ≠ 0)] at hz
    exact (neg_ne_zero.mpr one_ne_zero) hz.symm
  have ho := order_eq_two_pow_succ hsign hz
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz0)

private theorem prime_of_dvd_dyadic_power_add_one {b Q t : ℕ} (hQ : 1 < Q) (ho : Odd Q)
    (hd : Q ∣ b ^ (2 ^ t) + 1) (hlt : Q < (2 ^ (t + 1) + 1) ^ 2) : Q.Prime := by
  by_contra hn
  let q := Q.minFac
  have hq : q.Prime := Nat.minFac_prime (ne_of_gt hQ)
  have hqQ : q ∣ Q := Nat.minFac_dvd Q
  have hq2 : 2 < q := by
    by_contra! hle
    have htwo : q = 2 := le_antisymm hle hq.two_le
    have hdiv : 2 ∣ Q := htwo ▸ hqQ
    obtain ⟨j, hj⟩ := ho
    omega
  have ht : 2 ^ (t + 1) ∣ q - 1 :=
    two_pow_succ_dvd_prime_sub_one hq hq2 dvd_rfl (hqQ.trans hd)
  have hlower : 2 ^ (t + 1) + 1 ≤ q := by
    have hle := Nat.le_of_dvd (show 0 < q - 1 by omega) ht
    omega
  exact (not_le_of_gt hlt)
    ((Nat.pow_le_pow_left hlower 2).trans (Nat.minFac_sq_le_self (by omega) hn))


private theorem square_iterate_mod_eq_pow (b Q t : ℕ) :
    (fun r : ℕ => r^2 % Q)^[t] (b % Q) = b ^ (2 ^ t) % Q := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ (2 : ℕ) t, pow_mul]
    simpa only [pow_two] using (Nat.mul_mod (b ^ (2 ^ t)) (b ^ (2 ^ t)) Q).symm

private theorem prime_mem_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^(m+1)*3^e*∏ p ∈ P, p) : r ∈ P := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with ht | hp
  · rcases (Nat.Prime.dvd_mul hr).mp ht with ht | ht
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ht))).elim
    · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow ht))).elim
  · obtain ⟨p, hp, hp'⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p)).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hp').symm ▸ hp

private theorem force_from_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : r ∈ P :=
  prime_mem_rhs hP hr hr2 hr3 (hE ▸ hd)

private theorem force_from_two {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^m+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_right _).mul_right _)

private theorem force_from_three {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 1+3^e) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_left _).mul_right _)

private theorem force_from_child {m e r p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)).mul_left _)


private theorem square_in_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hleft : r*r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : False := by
  have hright : r*r ∣ 2^(m+1)*3^e*∏ p ∈ P, p := hE ▸ hleft
  have hrP := force_from_left hP hE hr hr2 hr3 ((dvd_mul_right r r).trans hleft)
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hright
  have hcancel : r*r ∣ r * (2^(m+1)*3^e*∏ p ∈ P.erase r, p) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright
  have hErase : r ∈ P.erase r := prime_mem_rhs
    (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hr hr2 hr3
    (Nat.dvd_of_mul_dvd_mul_left hr.pos hcancel)
  exact Finset.notMem_erase r P hErase

theorem square_successor {m e r q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hq : q ∈ P) (hsq : r*r ∣ q+1) : False :=
  square_in_left hP hE hr hr2 hr3
    ((hsq.trans (Finset.dvd_prod_of_mem (fun p => p+1) hq)).mul_left _)

private theorem collision {m e r a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hda : r ∣ a+1) (hdb : r ∣ b+1) : False := by
  have hPair : ({a,b} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, ha, hb]
  have hDiv : (a+1)*(b+1) ∣ ∏ p ∈ P, (p+1) := by
    simpa only [Finset.prod_pair hne] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hPair)
  exact square_in_left hP hE hr hr2 hr3 (((mul_dvd_mul hda hdb).trans hDiv).mul_left _)

private theorem dvd_pow_add_one_of_odd_multiple {b d m r : ℕ}
    (hm : m % (2*d) = d) (hr : r ∣ b^d+1) : r ∣ b^m+1 := by
  have hIndex : m = d * (2*(m/(2*d))+1) := by
    have h := Nat.mod_add_div m (2*d)
    rw [hm] at h
    calc
      m = d + (2*d)*(m/(2*d)) := h.symm
      _ = d * (2*(m/(2*d))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.add_comm]
  have hOdd : Odd (2*(m/(2*d))+1) := ⟨m/(2*d), rfl⟩
  have hDiv : b^d+1 ∣ b^m+1 := by
    rw [hIndex, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
  exact hr.trans hDiv


private theorem force_fermat_root {m e t Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ t) = 2 ^ t) (hQ : 3 < Q) (ho : Odd Q)
    (hmod : (fun r : ℕ => r^2 % Q)^[t] (2 % Q) = Q - 1)
    (hlt : Q < (2 ^ (t + 1) + 1) ^ 2) : Q ∈ P := by
  have hq1 : 1 < Q := by omega
  have hd : Q ∣ 2 ^ (2 ^ t) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← square_iterate_mod_eq_pow, hmod, Nat.mod_eq_of_lt hq1,
      Nat.sub_add_cancel hq1.le, Nat.mod_self]
  have hprime := prime_of_dvd_dyadic_power_add_one hq1 ho hd hlt
  exact force_from_two hP hE hprime (by omega) (by omega)
    (dvd_pow_add_one_of_odd_multiple hm hd)

private theorem force_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (he : e % 8 = 4) : 41 ∈ P :=
  force_from_three hP hE (by norm_num) (by decide) (by decide) (by
    rw [Nat.add_comm]
    exact dvd_pow_add_one_of_odd_multiple (d := 4) he ⟨2, rfl⟩)

set_option maxRecDepth 8192 in
private theorem exclude_F39 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ 39) = 2 ^ 39) : False := by
  have hQ : 46179488366593 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨23089744183296, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  have hs : 263 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    hQ ⟨175587408238, rfl⟩
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    hQ hs (by decide) ⟨4198135306054, rfl⟩ ⟨24, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F52 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ 52) = 2 ^ 52) : False := by
  have hQ : 1475547810493913550438096961537 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨737773905246956775219048480768, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact square_successor hP hE (r := 7) (by norm_num) (by decide) (by decide)
    hQ ⟨30113220622324766335471366562, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F58 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % (2 * 2 ^ 58) = 2 ^ 58) : False := by
  have hQ : 219055085875300925441 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨109527542937650462720, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  have hs : 139 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    hQ ⟨1575935869606481478, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    hs (force_41 hP hE he) (by decide) ⟨20, rfl⟩ ⟨6, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F62 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % (2 * 2 ^ 62) = 2 ^ 62) : False := by
  have hQ : 12857380619375557476353 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨6428690309687778738176, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  have hs : 13 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    hQ ⟨989029278413504421258, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    hs (force_41 hP hE he) (by decide) ⟨2, rfl⟩ ⟨6, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F65 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ 65) = 2 ^ 65) : False := by
  have hQ : 357393347081793620781479724788482049 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨178696673540896810390739862394241024, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact square_successor hP hE (r := 5) (by norm_num) (by decide) (by decide)
    hQ ⟨14295733883271744831259188991539282, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F73 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ 73) = 2 ^ 73) : False := by
  have hQ : 188894659314785808547841 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨94447329657392904273920, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact square_successor hP hE (r := 7) (by norm_num) (by decide) (by decide)
    hQ ⟨3854993047240526705058, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F77 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ 77) = 2 ^ 77) : False := by
  have hQ : 256896736668108699625062401 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨128448368334054349812531200, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact square_successor hP hE (r := 11) (by norm_num) (by decide) (by decide)
    hQ ⟨2123113526182716525826962, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F81 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % (2 * 2 ^ 81) = 2 ^ 81) : False := by
  have hQ : 5241902353849032101525979137 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨2620951176924516050762989568, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    hQ (force_41 hP hE he) (by decide) ⟨748843193407004585932282734, rfl⟩ ⟨6, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F86 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % (2 * 2 ^ 86) = 2 ^ 86) : False := by
  have hQ : 6195449970597928748332522715641578258433 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨3097724985298964374166261357820789129216, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    hQ (force_41 hP hE he) (by decide) ⟨885064281513989821190360387948796894062, rfl⟩ ⟨6, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F88 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ 88) = 2 ^ 88) : False := by
  have hQ : 148481934042154969241780501829489000449 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨74240967021077484620890250914744500224, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact square_successor hP hE (r := 5) (by norm_num) (by decide) (by decide)
    hQ ⟨5939277361686198769671220073179560018, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_F90 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2 * 2 ^ 90) = 2 ^ 90) : False := by
  have hQ : 985016348367230226078056532654006730753 ∈ P := force_fermat_root hP hE hm
    (by decide) ⟨492508174183615113039028266327003365376, rfl⟩ (by exact Eq.refl _) (by decide +kernel)
  exact square_successor hP hE (r := 23) (by norm_num) (by decide) (by decide)
    hQ ⟨1862034685004215928313906488948973026, rfl⟩


private theorem excluded_levels {m e t : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (ht : t ∈ ({39, 52, 58, 62, 65, 73, 77, 81, 86, 88, 90} : Finset ℕ)) :
    m % (2 * 2^t) ≠ 2^t := by
  intro htmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_F39 hP hE htmod
  · exact exclude_F52 hP hE htmod
  · exact exclude_F58 hP hE he htmod
  · exact exclude_F62 hP hE he htmod
  · exact exclude_F65 hP hE htmod
  · exact exclude_F73 hP hE htmod
  · exact exclude_F77 hP hE htmod
  · exact exclude_F81 hP hE he htmod
  · exact exclude_F86 hP hE he htmod
  · exact exclude_F88 hP hE htmod
  · exact exclude_F90 hP hE htmod


private theorem exact_residue_of_factorization {m t : ℕ} (hm : m ≠ 0)
    (ht : t = m.factorization 2) : m % (2 * 2^t) = 2^t := by
  have hd : 2^t ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr ht.le
  have hnd : ¬ 2^(t+1) ∣ m := by
    intro he
    have hle : t + 1 ≤ m.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp he
    omega
  obtain ⟨u, hu⟩ := hd
  have hodd : u % 2 = 1 := by
    by_contra h
    have hzero : u % 2 = 0 := by omega
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hzero
    apply hnd
    refine ⟨v, ?_⟩
    rw [hu, hv, pow_succ, Nat.mul_assoc]
  rw [hu, Nat.mul_comm 2 (2^t), Nat.mul_mod_mul_left, hodd, mul_one]

lemma certify_prime {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hprimes : ∀ f ∈ fs, Nat.Prime f.1) (hall : (a : ZMod p) ^ (p - 1) = 1)
    (htest : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hall
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  exact (Nat.prime_dvd_prime_iff_eq hq (hprimes f hf)).mp (hq.dvd_of_dvd_pow hqv) ▸ htest f hf


lemma prime_715827883 : Nat.Prime 715827883 := by
  apply certify_prime (a := 5) [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_3033169 : Nat.Prime 3033169 := by
  apply certify_prime (a := 7) [(2, 4), (3, 1), (29, 1), (2179, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_649657 : Nat.Prime 649657 := by
  apply certify_prime (a := 5) [(2, 3), (3, 2), (7, 1), (1289, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_174763 : Nat.Prime 174763 := by
  apply certify_prime (a := 17) [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_699053 : Nat.Prime 699053 := by
  apply certify_prime (a := 2) [(2, 2), (174763, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_174763
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_77158673929 : Nat.Prime 77158673929 := by
  apply certify_prime (a := 11) [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_699053
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  apply certify_prime (a := 3) [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_649657
    · exact prime_77158673929
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_62020897 : Nat.Prime 62020897 := by
  apply certify_prime (a := 15) [(2, 5), (3, 1), (7, 1), (17, 1), (61, 1), (89, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_165768537521 : Nat.Prime 165768537521 := by
  apply certify_prime (a := 3) [(2, 4), (5, 1), (47, 1), (2887, 1), (15271, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_752107 : Nat.Prime 752107 := by
  apply certify_prime (a := 2) [(2, 1), (3, 1), (103, 1), (1217, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_2710954639361 : Nat.Prime 2710954639361 := by
  apply certify_prime (a := 3) [(2, 16), (5, 1), (11, 1), (752107, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_752107
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_7658063953 : Nat.Prime 7658063953 := by
  apply certify_prime (a := 10) [(2, 4), (3, 1), (7, 1), (11, 1), (61, 1), (33967, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


lemma prime_182587 : Nat.Prime 182587 := by
  apply certify_prime (a := 5) [(2, 1), (3, 1), (30431, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide


private theorem exclude_F13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (hE : (2^m+1)*(1+3^764)*∏ p ∈ P, (p+1) = 2^(m+1)*3^764*∏ p ∈ P, p) (hm : m%(2*2^13)=2^13) : False := by
  have h2710954639361 := force_from_two hP hE prime_2710954639361 (by decide) (by decide)
    (dvd_pow_add_one_of_odd_multiple hm (by decide +kernel : 2710954639361 ∣ 2^(2^13)+1))
  have h7658063953 := force_from_child hP hE (r:=7658063953) prime_7658063953 (by decide) (by decide) h2710954639361 ⟨354, rfl⟩
  have h182587 := force_from_child hP hE (r:=182587) prime_182587 (by decide) (by decide) h7658063953 ⟨41942, rfl⟩
  have h41 := force_41 hP hE (by decide)
  exact collision hP hE (r:=7) (by norm_num) (by decide) (by decide) h182587 h41 (by decide) ⟨26084, rfl⟩ ⟨6, rfl⟩


private theorem seed_collision {m q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^764)*∏ p ∈ P, (p+1) = 2^(m+1)*3^764*∏ p ∈ P, p) (hq : q ∈ P) (hd : 41 ∣ q+1) : False := by
  have h1 : 41 ∣ (2^m+1)*(1+3^764) := (show 41 ∣ 1+3^764 by decide +kernel).mul_left _
  exact square_in_left hP hE (r:=41) (by decide) (by decide) (by decide)
    (mul_dvd_mul h1 (hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hq)))

private theorem fermat_restriction {m t : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^764)*∏ p ∈ P, (p+1) = 2^(m+1)*3^764*∏ p ∈ P, p) (ht : 13 ≤ t) (hm : m%(2*2^t)=2^t) : ((∃ s ∈ ({4,5,6,7,9,11,23,29} : Finset ℕ), s ∣ t) → ¬ (2^(2^t)+1).Prime) := by
  rintro ⟨s,sm,hs⟩ prime
  let f := 2^(2^t)+1
  have h1 : 2^1 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have h2 : 2^2 ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide : 0<2) h1
  have big : 3<f := by dsimp only [f]; omega
  have hf : f ∈ P := force_from_two hP hE prime (by omega) (by omega)
    (dvd_pow_add_one_of_odd_multiple hm (dvd_refl f))
  let k := 2^t-1
  have hk : k+1=2^t := by dsimp [k]; omega
  have even : 2 ∣ 2^t := dvd_pow_self 2 (by omega : t≠0)
  have eq : f+1=2*(2^k+1) := by dsimp only [f]; rw [←hk,pow_succ]; ring
  have lift (r d : ℕ) (pr : r.Prime) (big : 3<r) (dv : r∣2^d+1) (rem : k%(2*d)=d) : r ∈ P := by
    apply force_from_child hP hE pr (by omega) (by omega) hf
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_add_one_of_odd_multiple rem dv) 2
  have h41 := force_41 hP hE (by decide)
  simp only [Finset.mem_insert,Finset.mem_singleton] at sm
  rcases sm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have mod15 : 2^t % 15 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem15 : k % (2*15) = 15 := by dsimp only [k]; omega
    have h331 := lift 331 15 (by norm_num) (by decide) ⟨99, rfl⟩ rem15
    have h83 := force_from_child hP hE (r:=83) (by norm_num) (by decide) (by decide) h331 ⟨4, rfl⟩
    exact collision hP hE (r:=7) (by norm_num) (by decide) (by decide) h83 h41 (by decide) ⟨12, rfl⟩ ⟨6, rfl⟩
  · have mod31 : 2^t % 31 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem31 : k % (2*31) = 31 := by dsimp only [k]; omega
    have h715827883 := lift 715827883 31 prime_715827883 (by decide) ⟨3, rfl⟩ rem31
    have h3033169 := force_from_child hP hE (r:=3033169) prime_3033169 (by decide) (by decide) h715827883 ⟨236, rfl⟩
    exact collision hP hE (r:=7) (by norm_num) (by decide) (by decide) h3033169 h41 (by decide) ⟨433310, rfl⟩ ⟨6, rfl⟩
  · have mod9 : 2^t % 9 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem9 : k % (2*9) = 9 := by dsimp only [k]; omega
    have h19 := lift 19 9 (by norm_num) (by decide) ⟨27, rfl⟩ rem9
    have mod21 : 2^t % 21 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem21 : k % (2*21) = 21 := by dsimp only [k]; omega
    have h5419 := lift 5419 21 (by norm_num) (by decide) ⟨387, rfl⟩ rem21
    exact collision hP hE (r:=5) (by norm_num) (by decide) (by decide) h19 h5419 (by decide) ⟨4, rfl⟩ ⟨1084, rfl⟩
  · have mod127 : 2^t % 127 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem127 : k % (2*127) = 127 := by dsimp only [k]; omega
    have h56713727820156410577229101238628035243 := lift 56713727820156410577229101238628035243 127 prime_56713727820156410577229101238628035243 (by decide) ⟨3, rfl⟩ rem127
    have h4051 := force_from_child hP hE (r:=4051) (by norm_num) (by decide) (by decide) h56713727820156410577229101238628035243 ⟨13999932811690054450068896874507044, rfl⟩
    have h1013 := force_from_child hP hE (r:=1013) (by norm_num) (by decide) (by decide) h4051 ⟨4, rfl⟩
    exact square_successor hP hE (r:=13) (by norm_num) (by decide) (by decide) h1013 ⟨6, rfl⟩
  · have mod7 : 2^t % 7 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem7 : k % (2*7) = 7 := by dsimp only [k]; omega
    have h43 := lift 43 7 (by norm_num) (by decide) ⟨3, rfl⟩ rem7
    have mod73 : 2^t % 73 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem73 : k % (2*73) = 73 := by dsimp only [k]; omega
    have h1753 := lift 1753 73 (by norm_num) (by decide) ⟨5387754116223211881, rfl⟩ rem73
    have h877 := force_from_child hP hE (r:=877) (by norm_num) (by decide) (by decide) h1753 ⟨2, rfl⟩
    have h439 := force_from_child hP hE (r:=439) (by norm_num) (by decide) (by decide) h877 ⟨2, rfl⟩
    exact collision hP hE (r:=11) (by norm_num) (by decide) (by decide) h43 h439 (by decide) ⟨4, rfl⟩ ⟨40, rfl⟩
  · have mod89 : 2^t % 89 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem89 : k % (2*89) = 89 := by dsimp only [k]; omega
    have h62020897 := lift 62020897 89 prime_62020897 (by decide) ⟨9980023662713071329, rfl⟩ rem89
    have h2459 := force_from_child hP hE (r:=2459) (by norm_num) (by decide) (by decide) h62020897 ⟨25222, rfl⟩
    exact seed_collision hP hE h2459 ⟨60, rfl⟩
  · have mod47 : 2^t % 47 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem47 : k % (2*47) = 47 := by dsimp only [k]; omega
    have h165768537521 := lift 165768537521 47 prime_165768537521 (by decide) ⟨849, rfl⟩ rem47
    exact square_successor hP hE (r:=7) (by norm_num) (by decide) (by decide) h165768537521 ⟨3383031378, rfl⟩
  · have mod233 : 2^t % 233 = 1 := by
      obtain ⟨j, hj⟩ := hs
      rw [hj,pow_mul,Nat.pow_mod]
      norm_num
    have rem233 : k % (2*233) = 233 := by dsimp only [k]; omega
    have h27961 := lift 27961 233 (by norm_num) (by decide) ⟨493669492993137855401076918728015840095211828773676660717608399113, rfl⟩ rem233
    exact seed_collision hP hE h27961 ⟨682, rfl⟩

private theorem admissible_of_unitary {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 764) (ht : 13 ≤ t)
    (hm : padicValNat 2 n % (2*2^t)=2^t) : ((∃ s ∈ ({4,5,6,7,9,11,23,29} : Finset ℕ), s ∣ t) → ¬ (2^(2^t)+1).Prime) := by
  obtain ⟨P,hP,hE⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.balance_764 hn hs he
  exact fermat_restriction (fun p hp => (hP p hp).1) hE ht hm


private theorem excluded_of_unitary_perfect {n t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 764) (ht : t ∈ ({13, 39, 52, 58, 62, 65, 73, 77, 81, 86, 88, 90} : Finset ℕ)) :
    padicValNat 2 n % (2 * 2^t) ≠ 2^t := by
  obtain ⟨P, hP, hE⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.balance_764 hn hs he
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact fun hm => exclude_F13 (fun p hp => (hP p hp).1) hE hm
  exact excluded_levels (fun p hp => (hP p hp).1) hE (by decide) ht

/-- The finite range of still possible dyadic valuations can be handled one
valuation at a time. Each fixed valuation still admits unbounded exponents. -/
def H1 : Prop :=
  ∀ t ∈ Finset.Icc 13 90 \ ({13, 39, 52, 58, 62, 65, 73, 77, 81, 86, 88, 90} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 764 →
      padicValNat 2 n % (2 * 2^t) = 2^t → ((∃ s ∈ ({4,5,6,7,9,11,23,29} : Finset ℕ), s ∣ t) → ¬ (2^(2^t)+1).Prime) →
      padicValNat 2 n ≤ A

/-- A uniform bound when the exponent of 2 is divisible by `2^91`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (2:ℕ)^91 ∣ padicValNat 2 n →
    (∀ t, 91 ≤ t → padicValNat 2 n % (2*2^t) = 2^t → ((∃ s ∈ ({4,5,6,7,9,11,23,29} : Finset ℕ), s ∣ t) → ¬ (2^(2^t)+1).Prime)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  classical
  intro hLow hHigh
  obtain ⟨AHigh, hAHigh⟩ := hHigh
  let levels := Finset.Icc 13 90 \ ({13, 39, 52, 58, 62, 65, 73, 77, 81, 86, 88, 90} : Finset ℕ)
  let B : ℕ → ℕ := fun k => if hk : k ∈ levels then (hLow k hk).choose else 0
  refine ⟨max (levels.sup B) AHigh, ?_⟩
  intro n hn hs he h13 _
  let a := padicValNat 2 n
  change a ≤ max (levels.sup B) AHigh
  by_cases ha : a = 0
  · rw [ha]
    exact Nat.zero_le _
  have hdiv : (2:ℕ)^13 ∣ a := by
    apply Nat.dvd_of_mod_eq_zero
    exact h13
  let t := a.factorization 2
  have ht13 : 13 ≤ t := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp hdiv
  by_cases ht90 : t ≤ 90
  · have htmod := exact_residue_of_factorization ha (t := t) rfl
    have htGood : t ∈ levels := by
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨ht13, ht90⟩, fun htBad =>
        excluded_of_unitary_perfect hn hs he htBad htmod⟩
    have haB : a ≤ B t := by
      simpa only [B, dif_pos htGood] using (hLow t htGood).choose_spec n hn hs he htmod (admissible_of_unitary hn hs he ht13 htmod)
    exact haB.trans ((Finset.le_sup (f := B) htGood).trans (le_max_left _ _))
  · have h91 : (2:ℕ)^91 ∣ a := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr (by omega)
    exact (hAHigh n hn hs he h91 (fun t ht hm => admissible_of_unitary hn hs he (by omega) hm)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
