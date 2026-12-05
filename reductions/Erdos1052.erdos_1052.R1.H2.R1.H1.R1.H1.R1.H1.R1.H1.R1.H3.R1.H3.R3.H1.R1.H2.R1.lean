import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1.R1.H2
-- Credit: @ALavault
-- uses note #277118
-- uses note #305493
-- uses note #305947
-- uses note #310893

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

theorem extra_two {x a k : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hk : 2 ≤ k)
    (ha : 2^k ∣ a) (hroot : x ∣ 2^a+1) : 2^(k+2) ∣ x-1 := by
  let : Fact x.Prime := ⟨hx⟩
  obtain ⟨t,rfl⟩ := ha
  have hbase : (2 : ZMod x)^(2^k*t) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^(2^k*t)+1) x).mpr hroot
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hfirst : ((2 : ZMod x)^t)^(2^k) = -1 := by rw [←pow_mul,mul_comm t]; exact hbase
  have hd := dyadic_order hx2 hfirst
  have he : (8 : ℕ) ∣ x-1 :=
    (show (2:ℕ)^3 ∣ 2^(k+1) from pow_dvd_pow _ (by omega)).trans hd
  have hp2 := hx.two_le
  obtain ⟨v,hv⟩ := (ZMod.exists_sq_eq_two_iff hx2).mpr (Or.inl (by omega))
  have hv' : v^2 = (2 : ZMod x) := by simpa [pow_two] using hv.symm
  apply dyadic_order (k:=k+1) (w:=v^t) hx2
  rw [←pow_mul,show t*2^(k+1) = 2*(2^k*t) by rw [pow_succ]; ring,pow_mul,hv']
  exact hbase

theorem lifted {m q : ℕ} (hm : 2^33 ∣ m) (hq : q.Prime) (lo : 2^34+1 ≤ q) (seed : q ∣ 2^m+1) : 2^35 ∣ q-1 :=
  extra_two (k:=33) hq (by omega) (by decide) hm seed

theorem candidates {m q : ℕ} (hm : 2^33 ∣ m) (hq : q.Prime) (lo : 2^34+1 ≤ q)
    (h3 : 3 ∣ q+1) (seed : q ∣ 2^m+1) :
    q ∈ ([2027224563713,2748779069441,4294967296001,5119601016833,5841155522561,6150393167873,6768868458497,7799660609537,8624294330369,10479720202241,10685878632449,12025908428801,12232066859009,16561393893377,17076789968897,18519898980353,18726057410561,19035295055873,19756849561601,20581483282433,22643067584513,22746146799617,23364622090241,24807731101697,25632364822529,26456998543361,27281632264193,27384711479297,27797028339713,28930899705857,32332513804289,33466385170433,34187939676161,34703335751681,35012573396993,35424890257409,36455682408449,36661840838657,37177236914177,37486474559489,37589553774593,38723425140737,40785009442817,41197326303233,42846593744897,42949672960001,45732811767809,50474455662593,50577534877697,51608327028737,54185307406337,54803782696961,55525337202689,56040733278209,56556129353729,56865366999041,58926951301121,60163901882369,60266981097473,62328565399553,62534723829761,64493228916737,65008624992257,65936337928193,69234872811521] : List ℕ).toFinset ∨ 4096*2^34 ≤ q := by
  by_cases high : 4096*2^34 ≤ q
  · exact Or.inr high
  left
  rw [List.mem_toFinset]
  let targets : List ℕ := [2027224563713,2748779069441,4294967296001,5119601016833,5841155522561,6150393167873,6768868458497,7799660609537,8624294330369,10479720202241,10685878632449,12025908428801,12232066859009,16561393893377,17076789968897,18519898980353,18726057410561,19035295055873,19756849561601,20581483282433,22643067584513,22746146799617,23364622090241,24807731101697,25632364822529,26456998543361,27281632264193,27384711479297,27797028339713,28930899705857,32332513804289,33466385170433,34187939676161,34703335751681,35012573396993,35424890257409,36455682408449,36661840838657,37177236914177,37486474559489,37589553774593,38723425140737,40785009442817,41197326303233,42846593744897,42949672960001,45732811767809,50474455662593,50577534877697,51608327028737,54185307406337,54803782696961,55525337202689,56040733278209,56556129353729,56865366999041,58926951301121,60163901882369,60266981097473,62328565399553,62534723829761,64493228916737,65008624992257,65936337928193,69234872811521]
  change q ∈ targets
  obtain ⟨k,hk⟩ := lifted hm hq lo seed
  have qeq : q = 2^35*k+1 := by rw [←hk,Nat.sub_add_cancel hq.pos]
  let j := k/3
  have mod := Nat.mod_eq_zero_of_dvd h3
  rw [qeq, Nat.add_assoc, Nat.add_mod, Nat.mul_mod] at mod
  norm_num at mod
  have cert3 : ∀ r : Fin 3, (2*r.val%3 + 2)%3=0 → r.val=2 := by decide
  have reduced : (2*(k%3)%3 + 2)%3 = 0 := by
    simpa only [Nat.mul_mod_mod, Nat.mod_add_mod] using mod
  have rem := cert3 ⟨k%3,Nat.mod_lt k (by decide)⟩ reduced
  change k%3=2 at rem
  have rep : k=3*j+2 := by rw [←rem,Nat.add_comm]; exact (Nat.mod_add_div k 3).symm
  have eq : q = 2^34*(6*j+4)+1 := by rw [qeq,rep]; ring
  have jlim : j < 682 := by
    by_contra! large
    have b : 4096 ≤ 6*j+4 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 large) 4
    apply high
    rw [eq, Nat.mul_comm 4096 (2^34)]
    exact (Nat.mul_le_mul_left (2^34) b).trans (Nat.le_succ _)
  let ds : Array ℕ := #[17,7,5,13,166609,19,47,5,7,25247,257,37,5,29,43,7,13,5,11,0,131,108587,5,59,19,14747,0,5,23,7,31,35603,5,107,17,109,7,5,811,2213,11,0,5,7,283,77369,383,5,37,0,7,11,5,47,139,13,0,5,2659,0,17737,31,5,41113,7,0,89,5,13,53,71,7,5,11,23,0,83,5,7,173,57689,13,5,0,11,7,1867,5,309031,5303,199,463807,5,103,13,11,73,5,41,7,19,0,5,0,1229,2399,7,5,61,478207,66361,151,5,7,97,101,0,5,0,17,7,15809,5,31,4673,179,127,5,11,29,259429,661,5,13,7,211,17,5,19,11,107,7,5,23,109,2467,13,5,7,172441,11,131,5,17,31,7,4073,5,29,13,0,11,5,28559,157,0,23,5,1171,7,17,3631,5,349,4603,53,7,5,761,0,41,0,5,7,0,13,43,5,7727,23,7,0,5,139,11,19,37,5,13,0,59,293,5,4643,7,11,67,5,4547,430277,1249,7,5,467,19,1287173,11,5,7,0,0,17,5,1051,13,7,0,5,53,43,61,79,5,19,3943,23,607,5,11,7,0,47,5,491,89,29,7,5,0,11,13,227,5,7,311,17,0,5,23,59,7,1237,5,13,0,0,561797,5,113,0,37,11,5,67,7,4493,13,5,31,5867,0,7,5,71,683,3371,359,5,7,13,19,61,5,11,1553,7,119689,5,708493,103,163,44267,5,29,11,197,17,5,97,7,79,263,5,0,247547,11,7,5,59,41911,677,157,5,7,0,83,11,5,13,7237,7,0,5,89,53,47,0,5,149,0,17,13,5,0,7,431,211,5,11,409,23,7,5,0,13,0,1439,5,7,11,0,29,5,0,0,7,19,5,577,32779,11,31,5,23,17,0,620603,5,5447669,7,13,11,5,9001,4507,19,7,5,73,79,29,17,5,7,6397,0,23,5,563,0,7,43,5,11,19,97,13,5,17,2699,9181,1559,5,61,7,0,0,5,37,13,591863,7,5,19,311027,11,41,5,7,47,46771,3607,5,31,3137,7,11,5,1609,5577997,53,449,5,0,43,13,2741,5,29,7,6414073,331,5,10069,62057,37,7,5,11,17,229,19,5,7,31,23,4523,5,79,11,7,13,5,115343,61,4080239,17,5,157,137,11,4463,5,179,7,1962409,5477,5,23,0,0,7,5,17,113,31,71,5,7,19,0,719,5,849763,9733,7,29,5,41,6143,13,23,5,11,3947,105227,371389,5,19,7,738937,2352557,5,13,11,0,7,5,3833,37,43,0,5,7,23,11,13,5,0,251,7,67,5,0,17,4679,11,5,0,13,313,0,5,6553,7,167,19,5,1019,1660727,829,7,5,1123,29,311,37,5,7,379,47,0,5,43,83,7,401,5,17,11,23,31259,5,0,0,1487,138793,5,13,7,11,463,5,29,19,17,7,5,173,53,89,11,5,7,0,15937,0,5,67,503,7,1741,5,19,13,2917,43,5,55849,31,101,1493,5,11,7,0,23,5,1181,17,0,7,5,15973,11,157,149,5,7,0,13,453377,5,10979,941,7,17,5,421,23,31,19,5,13,25343,1667,11,5,6196079,7,4799,787,5,17,47,3469,7,5,1307,653,19,0,5,7,4831,67,619,5,11,13,7,31]
  have sieve : ∀ i : Fin 682, let p := 2^34*(6*i.val+4)+1; let d := ds[i.val]!;
      (2≤d ∧ d<p ∧ d∣p) ∨ p∈targets := by decide +kernel
  have hg := sieve ⟨j,jlim⟩
  change (2 ≤ ds[j]! ∧ ds[j]! < 2^34*(6*j+4)+1 ∧ ds[j]! ∣ 2^34*(6*j+4)+1) ∨ 2^34*(6*j+4)+1∈targets at hg
  rw [←eq] at hg
  rcases hg with h | h
  · exact ((Nat.not_prime_of_dvd_of_lt h.2.2 h.1 h.2.1) hq).elim
  · exact h


private theorem zmod_pow_small {p a r d : ℕ} (hr : (a ^ r) % p = d % p) :
    (a : ZMod p) ^ r = (d : ZMod p) := by
  simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff' (a ^ r) d p).mpr hr

private theorem sq8_mod {p a e q c d : ℕ} (r : ℕ) (he : q * 8 + r = e)
    (hq : (a : ZMod p) ^ q = (c : ZMod p))
    (hr : (c ^ 8 * a ^ r) % p = d % p) :
    (a : ZMod p) ^ e = (d : ZMod p) := by
  rw [← he, pow_add, pow_mul, hq]
  simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff' (c ^ 8 * a ^ r) d p).mpr hr

private theorem zmod_pow_ne_one {p a e c : ℕ}
    (hpow : (a : ZMod p) ^ e = (c : ZMod p)) (hc1 : 1 < c) (hcp : c < p) :
    (a : ZMod p) ^ e ≠ 1 := by
  rw [hpow]
  intro h
  have hmod := (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hcp, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
  omega

private theorem prime_of_lucas (p a : ℕ) (L : List ℕ)
    (hp1 : p - 1 = L.prod)
    (hfull : (a : ZMod p) ^ (p - 1) = 1)
    (hall : ∀ q ∈ L, (a : ZMod p) ^ ((p - 1) / q) ≠ 1)
    (hL : ∀ q ∈ L, q.Prime) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hqd h
  rw [hp1] at hqd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
  subst hqx'
  exact hall q hx h

private theorem prime118589 : Nat.Prime 118589 := by
  have hf_0 : (2 : ZMod 118589) ^ 3 = (8 : ZMod 118589) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 118589) ^ 28 = (68549 : ZMod 118589) := sq8_mod 4 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 118589) ^ 231 = (39651 : ZMod 118589) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 118589) ^ 1852 = (107438 : ZMod 118589) := sq8_mod 4 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 118589) ^ 14823 = (39448 : ZMod 118589) := sq8_mod 7 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 118589) ^ 118588 = (1 : ZMod 118589) := sq8_mod 4 (by norm_num1) hf_4 (by norm_num1)
  have hq0_0 : (2 : ZMod 118589) ^ 1 = (2 : ZMod 118589) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 118589) ^ 14 = (16384 : ZMod 118589) := sq8_mod 6 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 118589) ^ 115 = (94558 : ZMod 118589) := sq8_mod 3 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 118589) ^ 926 = (43230 : ZMod 118589) := sq8_mod 6 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 118589) ^ 7411 = (73821 : ZMod 118589) := sq8_mod 3 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 118589) ^ 59294 = (118588 : ZMod 118589) := sq8_mod 6 (by norm_num1) hq0_4 (by norm_num1)
  have hne0 : (2 : ZMod 118589) ^ 59294 ≠ 1 := zmod_pow_ne_one hq0_5 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 118589) ^ 1 = (2 : ZMod 118589) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 118589) ^ 10 = (1024 : ZMod 118589) := sq8_mod 2 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 118589) ^ 80 = (109492 : ZMod 118589) := sq8_mod 0 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 118589) ^ 644 = (68070 : ZMod 118589) := sq8_mod 4 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 118589) ^ 5156 = (34563 : ZMod 118589) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hne1 : (2 : ZMod 118589) ^ 5156 ≠ 1 := zmod_pow_ne_one hq1_4 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 118589) ^ 1 = (2 : ZMod 118589) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 118589) ^ 11 = (2048 : ZMod 118589) := sq8_mod 3 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 118589) ^ 92 = (94223 : ZMod 118589) := sq8_mod 4 (by norm_num1) hq2_1 (by norm_num1)
  have hne2 : (2 : ZMod 118589) ^ 92 ≠ 1 := zmod_pow_ne_one hq2_2 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 118589 2 [2, 2, 23, 1289] (by decide) (by simpa using hf_5)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime196201 : Nat.Prime 196201 := by
  have hf_0 : (7 : ZMod 196201) ^ 5 = (16807 : ZMod 196201) := zmod_pow_small (by norm_num1)
  have hf_1 : (7 : ZMod 196201) ^ 47 = (58448 : ZMod 196201) := sq8_mod 7 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (7 : ZMod 196201) ^ 383 = (194959 : ZMod 196201) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (7 : ZMod 196201) ^ 3065 = (167999 : ZMod 196201) := sq8_mod 1 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (7 : ZMod 196201) ^ 24525 = (84575 : ZMod 196201) := sq8_mod 5 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (7 : ZMod 196201) ^ 196200 = (1 : ZMod 196201) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hq0_0 : (7 : ZMod 196201) ^ 2 = (49 : ZMod 196201) := zmod_pow_small (by norm_num1)
  have hq0_1 : (7 : ZMod 196201) ^ 23 = (191686 : ZMod 196201) := sq8_mod 7 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (7 : ZMod 196201) ^ 191 = (121791 : ZMod 196201) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (7 : ZMod 196201) ^ 1532 = (136809 : ZMod 196201) := sq8_mod 4 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (7 : ZMod 196201) ^ 12262 = (99493 : ZMod 196201) := sq8_mod 6 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (7 : ZMod 196201) ^ 98100 = (196200 : ZMod 196201) := sq8_mod 4 (by norm_num1) hq0_4 (by norm_num1)
  have hne0 : (7 : ZMod 196201) ^ 98100 ≠ 1 := zmod_pow_ne_one hq0_5 (by norm_num1) (by norm_num1)
  have hq1_0 : (7 : ZMod 196201) ^ 1 = (7 : ZMod 196201) := zmod_pow_small (by norm_num1)
  have hq1_1 : (7 : ZMod 196201) ^ 15 = (173106 : ZMod 196201) := sq8_mod 7 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (7 : ZMod 196201) ^ 127 = (115973 : ZMod 196201) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (7 : ZMod 196201) ^ 1021 = (38890 : ZMod 196201) := sq8_mod 5 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (7 : ZMod 196201) ^ 8175 = (151324 : ZMod 196201) := sq8_mod 7 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (7 : ZMod 196201) ^ 65400 = (36069 : ZMod 196201) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hne1 : (7 : ZMod 196201) ^ 65400 ≠ 1 := zmod_pow_ne_one hq1_5 (by norm_num1) (by norm_num1)
  have hq2_0 : (7 : ZMod 196201) ^ 1 = (7 : ZMod 196201) := zmod_pow_small (by norm_num1)
  have hq2_1 : (7 : ZMod 196201) ^ 9 = (132402 : ZMod 196201) := sq8_mod 1 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (7 : ZMod 196201) ^ 76 = (170050 : ZMod 196201) := sq8_mod 4 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (7 : ZMod 196201) ^ 613 = (151835 : ZMod 196201) := sq8_mod 5 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (7 : ZMod 196201) ^ 4905 = (12098 : ZMod 196201) := sq8_mod 1 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (7 : ZMod 196201) ^ 39240 = (2433 : ZMod 196201) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hne2 : (7 : ZMod 196201) ^ 39240 ≠ 1 := zmod_pow_ne_one hq2_5 (by norm_num1) (by norm_num1)
  have hq3_0 : (7 : ZMod 196201) ^ 3 = (343 : ZMod 196201) := zmod_pow_small (by norm_num1)
  have hq3_1 : (7 : ZMod 196201) ^ 28 = (46182 : ZMod 196201) := sq8_mod 4 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (7 : ZMod 196201) ^ 225 = (171140 : ZMod 196201) := sq8_mod 1 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (7 : ZMod 196201) ^ 1800 = (113690 : ZMod 196201) := sq8_mod 0 (by norm_num1) hq3_2 (by norm_num1)
  have hne3 : (7 : ZMod 196201) ^ 1800 ≠ 1 := zmod_pow_ne_one hq3_3 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 196201 7 [2, 2, 2, 3, 3, 5, 5, 109] (by decide) (by simpa using hf_5)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne2
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime226397 : Nat.Prime 226397 := by
  have hf_0 : (2 : ZMod 226397) ^ 6 = (64 : ZMod 226397) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 226397) ^ 55 = (108660 : ZMod 226397) := sq8_mod 7 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 226397) ^ 442 = (36694 : ZMod 226397) := sq8_mod 2 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 226397) ^ 3537 = (106049 : ZMod 226397) := sq8_mod 1 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 226397) ^ 28299 = (33464 : ZMod 226397) := sq8_mod 3 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 226397) ^ 226396 = (1 : ZMod 226397) := sq8_mod 4 (by norm_num1) hf_4 (by norm_num1)
  have hq0_0 : (2 : ZMod 226397) ^ 3 = (8 : ZMod 226397) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 226397) ^ 27 = (190704 : ZMod 226397) := sq8_mod 3 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 226397) ^ 221 = (30460 : ZMod 226397) := sq8_mod 5 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 226397) ^ 1768 = (64440 : ZMod 226397) := sq8_mod 0 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 226397) ^ 14149 = (22540 : ZMod 226397) := sq8_mod 5 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 226397) ^ 113198 = (226396 : ZMod 226397) := sq8_mod 6 (by norm_num1) hq0_4 (by norm_num1)
  have hne0 : (2 : ZMod 226397) ^ 113198 ≠ 1 := zmod_pow_ne_one hq0_5 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 226397) ^ 4 = (16 : ZMod 226397) := zmod_pow_small (by norm_num1)
  have hne1 : (2 : ZMod 226397) ^ 4 ≠ 1 := zmod_pow_ne_one hq1_0 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 226397 2 [2, 2, 56599] (by decide) (by simpa using hf_5)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne1
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime302833 : Nat.Prime 302833 := by
  have hf_0 : (5 : ZMod 302833) ^ 1 = (5 : ZMod 302833) := zmod_pow_small (by norm_num1)
  have hf_1 : (5 : ZMod 302833) ^ 9 = (136127 : ZMod 302833) := sq8_mod 1 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (5 : ZMod 302833) ^ 73 = (24194 : ZMod 302833) := sq8_mod 1 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (5 : ZMod 302833) ^ 591 = (117782 : ZMod 302833) := sq8_mod 7 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (5 : ZMod 302833) ^ 4731 = (84632 : ZMod 302833) := sq8_mod 3 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (5 : ZMod 302833) ^ 37854 = (288603 : ZMod 302833) := sq8_mod 6 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (5 : ZMod 302833) ^ 302832 = (1 : ZMod 302833) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (5 : ZMod 302833) ^ 4 = (625 : ZMod 302833) := zmod_pow_small (by norm_num1)
  have hq0_1 : (5 : ZMod 302833) ^ 36 = (199563 : ZMod 302833) := sq8_mod 4 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (5 : ZMod 302833) ^ 295 = (146634 : ZMod 302833) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (5 : ZMod 302833) ^ 2365 = (134071 : ZMod 302833) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (5 : ZMod 302833) ^ 18927 = (211109 : ZMod 302833) := sq8_mod 7 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (5 : ZMod 302833) ^ 151416 = (302832 : ZMod 302833) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hne0 : (5 : ZMod 302833) ^ 151416 ≠ 1 := zmod_pow_ne_one hq0_5 (by norm_num1) (by norm_num1)
  have hq1_0 : (5 : ZMod 302833) ^ 3 = (125 : ZMod 302833) := zmod_pow_small (by norm_num1)
  have hq1_1 : (5 : ZMod 302833) ^ 24 = (93467 : ZMod 302833) := sq8_mod 0 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (5 : ZMod 302833) ^ 197 = (216343 : ZMod 302833) := sq8_mod 5 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (5 : ZMod 302833) ^ 1577 = (226647 : ZMod 302833) := sq8_mod 1 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (5 : ZMod 302833) ^ 12618 = (202814 : ZMod 302833) := sq8_mod 2 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (5 : ZMod 302833) ^ 100944 = (258102 : ZMod 302833) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hne1 : (5 : ZMod 302833) ^ 100944 ≠ 1 := zmod_pow_ne_one hq1_5 (by norm_num1) (by norm_num1)
  have hq2_0 : (5 : ZMod 302833) ^ 6 = (15625 : ZMod 302833) := zmod_pow_small (by norm_num1)
  have hq2_1 : (5 : ZMod 302833) ^ 54 = (108662 : ZMod 302833) := sq8_mod 6 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (5 : ZMod 302833) ^ 432 = (126399 : ZMod 302833) := sq8_mod 0 (by norm_num1) hq2_1 (by norm_num1)
  have hne2 : (5 : ZMod 302833) ^ 432 ≠ 1 := zmod_pow_ne_one hq2_2 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 302833 5 [2, 2, 2, 2, 3, 3, 3, 701] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime367841 : Nat.Prime 367841 := by
  have hf_0 : (3 : ZMod 367841) ^ 1 = (3 : ZMod 367841) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 367841) ^ 11 = (177147 : ZMod 367841) := sq8_mod 3 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 367841) ^ 89 = (135178 : ZMod 367841) := sq8_mod 1 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 367841) ^ 718 = (325634 : ZMod 367841) := sq8_mod 6 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 367841) ^ 5747 = (299203 : ZMod 367841) := sq8_mod 3 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 367841) ^ 45980 = (163996 : ZMod 367841) := sq8_mod 4 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 367841) ^ 367840 = (1 : ZMod 367841) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (3 : ZMod 367841) ^ 5 = (243 : ZMod 367841) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 367841) ^ 44 = (297499 : ZMod 367841) := sq8_mod 4 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 367841) ^ 359 = (320663 : ZMod 367841) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 367841) ^ 2873 = (87751 : ZMod 367841) := sq8_mod 1 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 367841) ^ 22990 = (246218 : ZMod 367841) := sq8_mod 6 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 367841) ^ 183920 = (367840 : ZMod 367841) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hne0 : (3 : ZMod 367841) ^ 183920 ≠ 1 := zmod_pow_ne_one hq0_5 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 367841) ^ 2 = (9 : ZMod 367841) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 367841) ^ 17 = (27972 : ZMod 367841) := sq8_mod 1 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 367841) ^ 143 = (109491 : ZMod 367841) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 367841) ^ 1149 = (133060 : ZMod 367841) := sq8_mod 5 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 367841) ^ 9196 = (120532 : ZMod 367841) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 367841) ^ 73568 = (135422 : ZMod 367841) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hne1 : (3 : ZMod 367841) ^ 73568 ≠ 1 := zmod_pow_ne_one hq1_5 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 367841) ^ 1 = (3 : ZMod 367841) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 367841) ^ 8 = (6561 : ZMod 367841) := sq8_mod 0 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 367841) ^ 65 = (188931 : ZMod 367841) := sq8_mod 1 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 367841) ^ 522 = (6333 : ZMod 367841) := sq8_mod 2 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (3 : ZMod 367841) ^ 4180 = (77546 : ZMod 367841) := sq8_mod 4 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (3 : ZMod 367841) ^ 33440 = (365810 : ZMod 367841) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hne2 : (3 : ZMod 367841) ^ 33440 ≠ 1 := zmod_pow_ne_one hq2_5 (by norm_num1) (by norm_num1)
  have hq3_0 : (3 : ZMod 367841) ^ 4 = (81 : ZMod 367841) := zmod_pow_small (by norm_num1)
  have hq3_1 : (3 : ZMod 367841) ^ 37 = (208697 : ZMod 367841) := sq8_mod 5 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (3 : ZMod 367841) ^ 302 = (321444 : ZMod 367841) := sq8_mod 6 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (3 : ZMod 367841) ^ 2420 = (307953 : ZMod 367841) := sq8_mod 4 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (3 : ZMod 367841) ^ 19360 = (278144 : ZMod 367841) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hne3 : (3 : ZMod 367841) ^ 19360 ≠ 1 := zmod_pow_ne_one hq3_4 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 367841 3 [2, 2, 2, 2, 2, 5, 11, 11, 19] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime528947 : Nat.Prime 528947 := by
  have hf_0 : (2 : ZMod 528947) ^ 2 = (4 : ZMod 528947) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 528947) ^ 16 = (65536 : ZMod 528947) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 528947) ^ 129 = (254242 : ZMod 528947) := sq8_mod 1 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 528947) ^ 1033 = (352541 : ZMod 528947) := sq8_mod 1 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 528947) ^ 8264 = (277957 : ZMod 528947) := sq8_mod 0 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 528947) ^ 66118 = (32995 : ZMod 528947) := sq8_mod 6 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 528947) ^ 528946 = (1 : ZMod 528947) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (2 : ZMod 528947) ^ 1 = (2 : ZMod 528947) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 528947) ^ 8 = (256 : ZMod 528947) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 528947) ^ 64 = (491690 : ZMod 528947) := sq8_mod 0 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 528947) ^ 516 = (262755 : ZMod 528947) := sq8_mod 4 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 528947) ^ 4132 = (240481 : ZMod 528947) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 528947) ^ 33059 = (341049 : ZMod 528947) := sq8_mod 3 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 528947) ^ 264473 = (528946 : ZMod 528947) := sq8_mod 1 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (2 : ZMod 528947) ^ 264473 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 528947) ^ 1 = (2 : ZMod 528947) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 528947) ^ 11 = (2048 : ZMod 528947) := sq8_mod 3 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 528947) ^ 93 = (528673 : ZMod 528947) := sq8_mod 5 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 528947) ^ 751 = (360149 : ZMod 528947) := sq8_mod 7 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 528947) ^ 6010 = (31821 : ZMod 528947) := sq8_mod 2 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 528947) ^ 48086 = (147080 : ZMod 528947) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hne1 : (2 : ZMod 528947) ^ 48086 ≠ 1 := zmod_pow_ne_one hq1_5 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 528947) ^ 2 = (4 : ZMod 528947) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 528947) ^ 22 = (491675 : ZMod 528947) := sq8_mod 6 (by norm_num1) hq2_0 (by norm_num1)
  have hne2 : (2 : ZMod 528947) ^ 22 ≠ 1 := zmod_pow_ne_one hq2_1 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 528947 2 [2, 11, 24043] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime569603 : Nat.Prime 569603 := by
  have hf_0 : (5 : ZMod 569603) ^ 2 = (25 : ZMod 569603) := zmod_pow_small (by norm_num1)
  have hf_1 : (5 : ZMod 569603) ^ 17 = (94056 : ZMod 569603) := sq8_mod 1 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (5 : ZMod 569603) ^ 139 = (460089 : ZMod 569603) := sq8_mod 3 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (5 : ZMod 569603) ^ 1112 = (50090 : ZMod 569603) := sq8_mod 0 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (5 : ZMod 569603) ^ 8900 = (379923 : ZMod 569603) := sq8_mod 4 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (5 : ZMod 569603) ^ 71200 = (527004 : ZMod 569603) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (5 : ZMod 569603) ^ 569602 = (1 : ZMod 569603) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (5 : ZMod 569603) ^ 1 = (5 : ZMod 569603) := zmod_pow_small (by norm_num1)
  have hq0_1 : (5 : ZMod 569603) ^ 8 = (390625 : ZMod 569603) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (5 : ZMod 569603) ^ 69 = (115929 : ZMod 569603) := sq8_mod 5 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (5 : ZMod 569603) ^ 556 = (312948 : ZMod 569603) := sq8_mod 4 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (5 : ZMod 569603) ^ 4450 = (506990 : ZMod 569603) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (5 : ZMod 569603) ^ 35600 = (69356 : ZMod 569603) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (5 : ZMod 569603) ^ 284801 = (569602 : ZMod 569603) := sq8_mod 1 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (5 : ZMod 569603) ^ 284801 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (5 : ZMod 569603) ^ 1 = (5 : ZMod 569603) := zmod_pow_small (by norm_num1)
  have hq1_1 : (5 : ZMod 569603) ^ 12 = (350541 : ZMod 569603) := sq8_mod 4 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (5 : ZMod 569603) ^ 101 = (218729 : ZMod 569603) := sq8_mod 5 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (5 : ZMod 569603) ^ 809 = (389902 : ZMod 569603) := sq8_mod 1 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (5 : ZMod 569603) ^ 6472 = (132583 : ZMod 569603) := sq8_mod 0 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (5 : ZMod 569603) ^ 51782 = (251021 : ZMod 569603) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hne1 : (5 : ZMod 569603) ^ 51782 ≠ 1 := zmod_pow_ne_one hq1_5 (by norm_num1) (by norm_num1)
  have hq2_0 : (5 : ZMod 569603) ^ 1 = (5 : ZMod 569603) := zmod_pow_small (by norm_num1)
  have hq2_1 : (5 : ZMod 569603) ^ 8 = (390625 : ZMod 569603) := sq8_mod 0 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (5 : ZMod 569603) ^ 65 = (188838 : ZMod 569603) := sq8_mod 1 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (5 : ZMod 569603) ^ 523 = (318125 : ZMod 569603) := sq8_mod 3 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (5 : ZMod 569603) ^ 4188 = (559478 : ZMod 569603) := sq8_mod 4 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (5 : ZMod 569603) ^ 33506 = (68719 : ZMod 569603) := sq8_mod 2 (by norm_num1) hq2_4 (by norm_num1)
  have hne2 : (5 : ZMod 569603) ^ 33506 ≠ 1 := zmod_pow_ne_one hq2_5 (by norm_num1) (by norm_num1)
  have hq3_0 : (5 : ZMod 569603) ^ 5 = (3125 : ZMod 569603) := zmod_pow_small (by norm_num1)
  have hq3_1 : (5 : ZMod 569603) ^ 46 = (38820 : ZMod 569603) := sq8_mod 6 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (5 : ZMod 569603) ^ 374 = (342624 : ZMod 569603) := sq8_mod 6 (by norm_num1) hq3_1 (by norm_num1)
  have hne3 : (5 : ZMod 569603) ^ 374 ≠ 1 := zmod_pow_ne_one hq3_2 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 569603 5 [2, 11, 17, 1523] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime648293 : Nat.Prime 648293 := by
  have hf_0 : (2 : ZMod 648293) ^ 2 = (4 : ZMod 648293) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 648293) ^ 19 = (524288 : ZMod 648293) := sq8_mod 3 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 648293) ^ 158 = (294200 : ZMod 648293) := sq8_mod 6 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 648293) ^ 1266 = (626471 : ZMod 648293) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 648293) ^ 10129 = (454863 : ZMod 648293) := sq8_mod 1 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 648293) ^ 81036 = (145939 : ZMod 648293) := sq8_mod 4 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 648293) ^ 648292 = (1 : ZMod 648293) := sq8_mod 4 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (2 : ZMod 648293) ^ 1 = (2 : ZMod 648293) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 648293) ^ 9 = (512 : ZMod 648293) := sq8_mod 1 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 648293) ^ 79 = (99920 : ZMod 648293) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 648293) ^ 633 = (79817 : ZMod 648293) := sq8_mod 1 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 648293) ^ 5064 = (325777 : ZMod 648293) := sq8_mod 0 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 648293) ^ 40518 = (236622 : ZMod 648293) := sq8_mod 6 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 648293) ^ 324146 = (648292 : ZMod 648293) := sq8_mod 2 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (2 : ZMod 648293) ^ 324146 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 648293) ^ 3 = (8 : ZMod 648293) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 648293) ^ 30 = (168616 : ZMod 648293) := sq8_mod 6 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 648293) ^ 247 = (313932 : ZMod 648293) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 648293) ^ 1976 = (578013 : ZMod 648293) := sq8_mod 0 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 648293) ^ 15812 = (188887 : ZMod 648293) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hne1 : (2 : ZMod 648293) ^ 15812 ≠ 1 := zmod_pow_ne_one hq1_4 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 648293) ^ 2 = (4 : ZMod 648293) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 648293) ^ 21 = (152273 : ZMod 648293) := sq8_mod 5 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 648293) ^ 171 = (381319 : ZMod 648293) := sq8_mod 3 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 648293) ^ 1373 = (55765 : ZMod 648293) := sq8_mod 5 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 648293) ^ 10988 = (23084 : ZMod 648293) := sq8_mod 4 (by norm_num1) hq2_3 (by norm_num1)
  have hne2 : (2 : ZMod 648293) ^ 10988 ≠ 1 := zmod_pow_ne_one hq2_4 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 648293) ^ 2 = (4 : ZMod 648293) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 648293) ^ 18 = (262144 : ZMod 648293) := sq8_mod 2 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 648293) ^ 151 = (204890 : ZMod 648293) := sq8_mod 7 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (2 : ZMod 648293) ^ 1209 = (495905 : ZMod 648293) := sq8_mod 1 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (2 : ZMod 648293) ^ 9676 = (584828 : ZMod 648293) := sq8_mod 4 (by norm_num1) hq3_3 (by norm_num1)
  have hne3 : (2 : ZMod 648293) ^ 9676 ≠ 1 := zmod_pow_ne_one hq3_4 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 648293 2 [2, 2, 41, 59, 67] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime855419 : Nat.Prime 855419 := by
  have hf_0 : (2 : ZMod 855419) ^ 3 = (8 : ZMod 855419) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 855419) ^ 26 = (386182 : ZMod 855419) := sq8_mod 2 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 855419) ^ 208 = (840200 : ZMod 855419) := sq8_mod 0 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 855419) ^ 1670 = (605502 : ZMod 855419) := sq8_mod 6 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 855419) ^ 13365 = (465711 : ZMod 855419) := sq8_mod 5 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 855419) ^ 106927 = (176771 : ZMod 855419) := sq8_mod 7 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 855419) ^ 855418 = (1 : ZMod 855419) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (2 : ZMod 855419) ^ 1 = (2 : ZMod 855419) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 855419) ^ 13 = (8192 : ZMod 855419) := sq8_mod 5 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 855419) ^ 104 = (269974 : ZMod 855419) := sq8_mod 0 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 855419) ^ 835 = (461280 : ZMod 855419) := sq8_mod 3 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 855419) ^ 6682 = (243774 : ZMod 855419) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 855419) ^ 53463 = (406210 : ZMod 855419) := sq8_mod 7 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 855419) ^ 427709 = (855418 : ZMod 855419) := sq8_mod 5 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (2 : ZMod 855419) ^ 427709 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 855419) ^ 1 = (2 : ZMod 855419) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 855419) ^ 10 = (1024 : ZMod 855419) := sq8_mod 2 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 855419) ^ 87 = (359407 : ZMod 855419) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 855419) ^ 703 = (499917 : ZMod 855419) := sq8_mod 7 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 855419) ^ 5627 = (402904 : ZMod 855419) := sq8_mod 3 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 855419) ^ 45022 = (92169 : ZMod 855419) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hne1 : (2 : ZMod 855419) ^ 45022 ≠ 1 := zmod_pow_ne_one hq1_5 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 855419) ^ 4 = (16 : ZMod 855419) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 855419) ^ 38 = (131741 : ZMod 855419) := sq8_mod 6 (by norm_num1) hq2_0 (by norm_num1)
  have hne2 : (2 : ZMod 855419) ^ 38 ≠ 1 := zmod_pow_ne_one hq2_1 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 855419 2 [2, 19, 22511] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime1111333 : Nat.Prime 1111333 := by
  have hf_0 : (5 : ZMod 1111333) ^ 4 = (625 : ZMod 1111333) := zmod_pow_small (by norm_num1)
  have hf_1 : (5 : ZMod 1111333) ^ 33 = (169552 : ZMod 1111333) := sq8_mod 1 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (5 : ZMod 1111333) ^ 271 = (115314 : ZMod 1111333) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (5 : ZMod 1111333) ^ 2170 = (1049962 : ZMod 1111333) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (5 : ZMod 1111333) ^ 17364 = (552125 : ZMod 1111333) := sq8_mod 4 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (5 : ZMod 1111333) ^ 138916 = (572969 : ZMod 1111333) := sq8_mod 4 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (5 : ZMod 1111333) ^ 1111332 = (1 : ZMod 1111333) := sq8_mod 4 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (5 : ZMod 1111333) ^ 2 = (25 : ZMod 1111333) := zmod_pow_small (by norm_num1)
  have hq0_1 : (5 : ZMod 1111333) ^ 16 = (758392 : ZMod 1111333) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (5 : ZMod 1111333) ^ 135 = (437391 : ZMod 1111333) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (5 : ZMod 1111333) ^ 1085 = (349097 : ZMod 1111333) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (5 : ZMod 1111333) ^ 8682 = (771344 : ZMod 1111333) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (5 : ZMod 1111333) ^ 69458 = (444067 : ZMod 1111333) := sq8_mod 2 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (5 : ZMod 1111333) ^ 555666 = (1111332 : ZMod 1111333) := sq8_mod 2 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (5 : ZMod 1111333) ^ 555666 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (5 : ZMod 1111333) ^ 1 = (5 : ZMod 1111333) := zmod_pow_small (by norm_num1)
  have hq1_1 : (5 : ZMod 1111333) ^ 11 = (1040806 : ZMod 1111333) := sq8_mod 3 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (5 : ZMod 1111333) ^ 90 = (747769 : ZMod 1111333) := sq8_mod 2 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (5 : ZMod 1111333) ^ 723 = (85052 : ZMod 1111333) := sq8_mod 3 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (5 : ZMod 1111333) ^ 5788 = (1007229 : ZMod 1111333) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (5 : ZMod 1111333) ^ 46305 = (202103 : ZMod 1111333) := sq8_mod 1 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (5 : ZMod 1111333) ^ 370444 = (389364 : ZMod 1111333) := sq8_mod 4 (by norm_num1) hq1_5 (by norm_num1)
  have hne1 : (5 : ZMod 1111333) ^ 370444 ≠ 1 := zmod_pow_ne_one hq1_6 (by norm_num1) (by norm_num1)
  have hq2_0 : (5 : ZMod 1111333) ^ 7 = (78125 : ZMod 1111333) := zmod_pow_small (by norm_num1)
  have hq2_1 : (5 : ZMod 1111333) ^ 58 = (794057 : ZMod 1111333) := sq8_mod 2 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (5 : ZMod 1111333) ^ 469 = (633686 : ZMod 1111333) := sq8_mod 5 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (5 : ZMod 1111333) ^ 3754 = (762325 : ZMod 1111333) := sq8_mod 2 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (5 : ZMod 1111333) ^ 30036 = (749975 : ZMod 1111333) := sq8_mod 4 (by norm_num1) hq2_3 (by norm_num1)
  have hne2 : (5 : ZMod 1111333) ^ 30036 ≠ 1 := zmod_pow_ne_one hq2_4 (by norm_num1) (by norm_num1)
  have hq3_0 : (5 : ZMod 1111333) ^ 6 = (15625 : ZMod 1111333) := zmod_pow_small (by norm_num1)
  have hq3_1 : (5 : ZMod 1111333) ^ 55 = (415323 : ZMod 1111333) := sq8_mod 7 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (5 : ZMod 1111333) ^ 444 = (603762 : ZMod 1111333) := sq8_mod 4 (by norm_num1) hq3_1 (by norm_num1)
  have hne3 : (5 : ZMod 1111333) ^ 444 ≠ 1 := zmod_pow_ne_one hq3_2 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1111333 5 [2, 2, 3, 37, 2503] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime1177207 : Nat.Prime 1177207 := by
  have hf_0 : (3 : ZMod 1177207) ^ 4 = (81 : ZMod 1177207) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 1177207) ^ 35 = (583018 : ZMod 1177207) := sq8_mod 3 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 1177207) ^ 287 = (927909 : ZMod 1177207) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 1177207) ^ 2299 = (1126901 : ZMod 1177207) := sq8_mod 3 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 1177207) ^ 18393 = (119597 : ZMod 1177207) := sq8_mod 1 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 1177207) ^ 147150 = (360529 : ZMod 1177207) := sq8_mod 6 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 1177207) ^ 1177206 = (1 : ZMod 1177207) := sq8_mod 6 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (3 : ZMod 1177207) ^ 2 = (9 : ZMod 1177207) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 1177207) ^ 17 = (824600 : ZMod 1177207) := sq8_mod 1 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 1177207) ^ 143 = (66630 : ZMod 1177207) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 1177207) ^ 1149 = (389874 : ZMod 1177207) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 1177207) ^ 9196 = (626378 : ZMod 1177207) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 1177207) ^ 73575 = (446370 : ZMod 1177207) := sq8_mod 7 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 1177207) ^ 588603 = (1177206 : ZMod 1177207) := sq8_mod 3 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (3 : ZMod 1177207) ^ 588603 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 1177207) ^ 1 = (3 : ZMod 1177207) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 1177207) ^ 11 = (177147 : ZMod 1177207) := sq8_mod 3 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 1177207) ^ 95 = (808832 : ZMod 1177207) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 1177207) ^ 766 = (311679 : ZMod 1177207) := sq8_mod 6 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 1177207) ^ 6131 = (506061 : ZMod 1177207) := sq8_mod 3 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 1177207) ^ 49050 = (610332 : ZMod 1177207) := sq8_mod 2 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 1177207) ^ 392402 = (91184 : ZMod 1177207) := sq8_mod 2 (by norm_num1) hq1_5 (by norm_num1)
  have hne1 : (3 : ZMod 1177207) ^ 392402 ≠ 1 := zmod_pow_ne_one hq1_6 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 1177207) ^ 6 = (729 : ZMod 1177207) := zmod_pow_small (by norm_num1)
  have hne2 : (3 : ZMod 1177207) ^ 6 ≠ 1 := zmod_pow_ne_one hq2_0 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1177207 3 [2, 3, 196201] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime196201
private theorem prime1296587 : Nat.Prime 1296587 := by
  have hf_0 : (2 : ZMod 1296587) ^ 4 = (16 : ZMod 1296587) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 1296587) ^ 39 = (332714 : ZMod 1296587) := sq8_mod 7 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 1296587) ^ 316 = (724411 : ZMod 1296587) := sq8_mod 4 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 1296587) ^ 2532 = (518374 : ZMod 1296587) := sq8_mod 4 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 1296587) ^ 20259 = (595566 : ZMod 1296587) := sq8_mod 3 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 1296587) ^ 162073 = (755419 : ZMod 1296587) := sq8_mod 1 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 1296587) ^ 1296586 = (1 : ZMod 1296587) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (2 : ZMod 1296587) ^ 2 = (4 : ZMod 1296587) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 1296587) ^ 19 = (524288 : ZMod 1296587) := sq8_mod 3 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 1296587) ^ 158 = (1185605 : ZMod 1296587) := sq8_mod 6 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 1296587) ^ 1266 = (744356 : ZMod 1296587) := sq8_mod 2 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 1296587) ^ 10129 = (702089 : ZMod 1296587) := sq8_mod 1 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 1296587) ^ 81036 = (326931 : ZMod 1296587) := sq8_mod 4 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 1296587) ^ 648293 = (1296586 : ZMod 1296587) := sq8_mod 5 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (2 : ZMod 1296587) ^ 648293 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 1296587) ^ 2 = (4 : ZMod 1296587) := zmod_pow_small (by norm_num1)
  have hne1 : (2 : ZMod 1296587) ^ 2 ≠ 1 := zmod_pow_ne_one hq1_0 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1296587 2 [2, 648293] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact hne0
    · exact hne1
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num1
    · exact prime648293
private theorem prime1386283 : Nat.Prime 1386283 := by
  have hf_0 : (2 : ZMod 1386283) ^ 5 = (32 : ZMod 1386283) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 1386283) ^ 42 = (1310869 : ZMod 1386283) := sq8_mod 2 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 1386283) ^ 338 = (1217388 : ZMod 1386283) := sq8_mod 2 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 1386283) ^ 2707 = (1262685 : ZMod 1386283) := sq8_mod 3 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 1386283) ^ 21660 = (730242 : ZMod 1386283) := sq8_mod 4 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 1386283) ^ 173285 = (209567 : ZMod 1386283) := sq8_mod 5 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 1386283) ^ 1386282 = (1 : ZMod 1386283) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (2 : ZMod 1386283) ^ 2 = (4 : ZMod 1386283) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 1386283) ^ 21 = (710869 : ZMod 1386283) := sq8_mod 5 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 1386283) ^ 169 = (891930 : ZMod 1386283) := sq8_mod 1 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 1386283) ^ 1353 = (723245 : ZMod 1386283) := sq8_mod 1 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 1386283) ^ 10830 = (383649 : ZMod 1386283) := sq8_mod 6 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 1386283) ^ 86642 = (1144698 : ZMod 1386283) := sq8_mod 2 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 1386283) ^ 693141 = (1386282 : ZMod 1386283) := sq8_mod 5 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (2 : ZMod 1386283) ^ 693141 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 1386283) ^ 1 = (2 : ZMod 1386283) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 1386283) ^ 14 = (16384 : ZMod 1386283) := sq8_mod 6 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 1386283) ^ 112 = (830201 : ZMod 1386283) := sq8_mod 0 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 1386283) ^ 902 = (323773 : ZMod 1386283) := sq8_mod 6 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 1386283) ^ 7220 = (862880 : ZMod 1386283) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 1386283) ^ 57761 = (679719 : ZMod 1386283) := sq8_mod 1 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 1386283) ^ 462094 = (1096581 : ZMod 1386283) := sq8_mod 6 (by norm_num1) hq1_5 (by norm_num1)
  have hne1 : (2 : ZMod 1386283) ^ 462094 ≠ 1 := zmod_pow_ne_one hq1_6 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 1386283) ^ 2 = (4 : ZMod 1386283) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 1386283) ^ 19 = (524288 : ZMod 1386283) := sq8_mod 3 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 1386283) ^ 159 = (241846 : ZMod 1386283) := sq8_mod 7 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 1386283) ^ 1274 = (1332198 : ZMod 1386283) := sq8_mod 2 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 1386283) ^ 10193 = (500365 : ZMod 1386283) := sq8_mod 1 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (2 : ZMod 1386283) ^ 81546 = (253554 : ZMod 1386283) := sq8_mod 2 (by norm_num1) hq2_4 (by norm_num1)
  have hne2 : (2 : ZMod 1386283) ^ 81546 ≠ 1 := zmod_pow_ne_one hq2_5 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 1386283) ^ 1 = (2 : ZMod 1386283) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 1386283) ^ 12 = (4096 : ZMod 1386283) := sq8_mod 4 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 1386283) ^ 102 = (1242238 : ZMod 1386283) := sq8_mod 6 (by norm_num1) hq3_1 (by norm_num1)
  have hne3 : (2 : ZMod 1386283) ^ 102 ≠ 1 := zmod_pow_ne_one hq3_2 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1386283 2 [2, 3, 17, 13591] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime1659451 : Nat.Prime 1659451 := by
  have hf_0 : (2 : ZMod 1659451) ^ 6 = (64 : ZMod 1659451) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 1659451) ^ 50 = (1523931 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 1659451) ^ 405 = (460115 : ZMod 1659451) := sq8_mod 5 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 1659451) ^ 3241 = (1219062 : ZMod 1659451) := sq8_mod 1 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 1659451) ^ 25928 = (1046428 : ZMod 1659451) := sq8_mod 0 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 1659451) ^ 207431 = (1053139 : ZMod 1659451) := sq8_mod 7 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 1659451) ^ 1659450 = (1 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hq0_0 : (2 : ZMod 1659451) ^ 3 = (8 : ZMod 1659451) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 1659451) ^ 25 = (365412 : ZMod 1659451) := sq8_mod 1 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 1659451) ^ 202 = (1405733 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 1659451) ^ 1620 = (570052 : ZMod 1659451) := sq8_mod 4 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 1659451) ^ 12964 = (467558 : ZMod 1659451) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 1659451) ^ 103715 = (558804 : ZMod 1659451) := sq8_mod 3 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 1659451) ^ 829725 = (1659450 : ZMod 1659451) := sq8_mod 5 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (2 : ZMod 1659451) ^ 829725 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 1659451) ^ 2 = (4 : ZMod 1659451) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 1659451) ^ 16 = (65536 : ZMod 1659451) := sq8_mod 0 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 1659451) ^ 135 = (713297 : ZMod 1659451) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 1659451) ^ 1080 = (894252 : ZMod 1659451) := sq8_mod 0 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 1659451) ^ 8642 = (563567 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 1659451) ^ 69143 = (672416 : ZMod 1659451) := sq8_mod 7 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 1659451) ^ 553150 = (63775 : ZMod 1659451) := sq8_mod 6 (by norm_num1) hq1_5 (by norm_num1)
  have hne1 : (2 : ZMod 1659451) ^ 553150 ≠ 1 := zmod_pow_ne_one hq1_6 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 1659451) ^ 1 = (2 : ZMod 1659451) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 1659451) ^ 10 = (1024 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 1659451) ^ 81 = (154951 : ZMod 1659451) := sq8_mod 1 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 1659451) ^ 648 = (1172279 : ZMod 1659451) := sq8_mod 0 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 1659451) ^ 5185 = (1609081 : ZMod 1659451) := sq8_mod 1 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (2 : ZMod 1659451) ^ 41486 = (602348 : ZMod 1659451) := sq8_mod 6 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (2 : ZMod 1659451) ^ 331890 = (329211 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq2_5 (by norm_num1)
  have hne2 : (2 : ZMod 1659451) ^ 331890 ≠ 1 := zmod_pow_ne_one hq2_6 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 1659451) ^ 3 = (8 : ZMod 1659451) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 1659451) ^ 31 = (154054 : ZMod 1659451) := sq8_mod 7 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 1659451) ^ 249 = (4830 : ZMod 1659451) := sq8_mod 1 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (2 : ZMod 1659451) ^ 1994 = (243315 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (2 : ZMod 1659451) ^ 15956 = (124 : ZMod 1659451) := sq8_mod 4 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (2 : ZMod 1659451) ^ 127650 = (1372969 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq3_4 (by norm_num1)
  have hne3 : (2 : ZMod 1659451) ^ 127650 ≠ 1 := zmod_pow_ne_one hq3_5 (by norm_num1) (by norm_num1)
  have hq4_0 : (2 : ZMod 1659451) ^ 2 = (4 : ZMod 1659451) := zmod_pow_small (by norm_num1)
  have hq4_1 : (2 : ZMod 1659451) ^ 17 = (131072 : ZMod 1659451) := sq8_mod 1 (by norm_num1) hq4_0 (by norm_num1)
  have hq4_2 : (2 : ZMod 1659451) ^ 140 = (1252641 : ZMod 1659451) := sq8_mod 4 (by norm_num1) hq4_1 (by norm_num1)
  have hq4_3 : (2 : ZMod 1659451) ^ 1127 = (499299 : ZMod 1659451) := sq8_mod 7 (by norm_num1) hq4_2 (by norm_num1)
  have hq4_4 : (2 : ZMod 1659451) ^ 9018 = (920560 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq4_3 (by norm_num1)
  have hq4_5 : (2 : ZMod 1659451) ^ 72150 = (361724 : ZMod 1659451) := sq8_mod 6 (by norm_num1) hq4_4 (by norm_num1)
  have hne4 : (2 : ZMod 1659451) ^ 72150 ≠ 1 := zmod_pow_ne_one hq4_5 (by norm_num1) (by norm_num1)
  have hq5_0 : (2 : ZMod 1659451) ^ 1 = (2 : ZMod 1659451) := zmod_pow_small (by norm_num1)
  have hq5_1 : (2 : ZMod 1659451) ^ 10 = (1024 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq5_0 (by norm_num1)
  have hq5_2 : (2 : ZMod 1659451) ^ 87 = (1619609 : ZMod 1659451) := sq8_mod 7 (by norm_num1) hq5_1 (by norm_num1)
  have hq5_3 : (2 : ZMod 1659451) ^ 700 = (1165620 : ZMod 1659451) := sq8_mod 4 (by norm_num1) hq5_2 (by norm_num1)
  have hq5_4 : (2 : ZMod 1659451) ^ 5606 = (536371 : ZMod 1659451) := sq8_mod 6 (by norm_num1) hq5_3 (by norm_num1)
  have hq5_5 : (2 : ZMod 1659451) ^ 44850 = (499409 : ZMod 1659451) := sq8_mod 2 (by norm_num1) hq5_4 (by norm_num1)
  have hne5 : (2 : ZMod 1659451) ^ 44850 ≠ 1 := zmod_pow_ne_one hq5_5 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1659451 2 [2, 3, 5, 5, 13, 23, 37] (by decide) (by simpa using hf_6)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne2
    · exact hne3
    · exact hne4
    · exact hne5
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime4163699 : Nat.Prime 4163699 := by
  have hf_0 : (2 : ZMod 4163699) ^ 1 = (2 : ZMod 4163699) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 4163699) ^ 15 = (32768 : ZMod 4163699) := sq8_mod 7 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 4163699) ^ 127 = (2751524 : ZMod 4163699) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 4163699) ^ 1016 = (1022439 : ZMod 4163699) := sq8_mod 0 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 4163699) ^ 8132 = (11798 : ZMod 4163699) := sq8_mod 4 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 4163699) ^ 65057 = (2061737 : ZMod 4163699) := sq8_mod 1 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 4163699) ^ 520462 = (652087 : ZMod 4163699) := sq8_mod 6 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 4163699) ^ 4163698 = (1 : ZMod 4163699) := sq8_mod 2 (by norm_num1) hf_6 (by norm_num1)
  have hq0_0 : (2 : ZMod 4163699) ^ 7 = (128 : ZMod 4163699) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 4163699) ^ 63 = (4158565 : ZMod 4163699) := sq8_mod 7 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 4163699) ^ 508 = (4016354 : ZMod 4163699) := sq8_mod 4 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 4163699) ^ 4066 = (3887407 : ZMod 4163699) := sq8_mod 2 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 4163699) ^ 32528 = (3762834 : ZMod 4163699) := sq8_mod 0 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 4163699) ^ 260231 = (2506482 : ZMod 4163699) := sq8_mod 7 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 4163699) ^ 2081849 = (4163698 : ZMod 4163699) := sq8_mod 1 (by norm_num1) hq0_5 (by norm_num1)
  have hne0 : (2 : ZMod 4163699) ^ 2081849 ≠ 1 := zmod_pow_ne_one hq0_6 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 4163699) ^ 2 = (4 : ZMod 4163699) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 4163699) ^ 18 = (262144 : ZMod 4163699) := sq8_mod 2 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 4163699) ^ 145 = (1274890 : ZMod 4163699) := sq8_mod 1 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 4163699) ^ 1161 = (1320372 : ZMod 4163699) := sq8_mod 1 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 4163699) ^ 9293 = (1350897 : ZMod 4163699) := sq8_mod 5 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 4163699) ^ 74351 = (603824 : ZMod 4163699) := sq8_mod 7 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 4163699) ^ 594814 = (2842108 : ZMod 4163699) := sq8_mod 6 (by norm_num1) hq1_5 (by norm_num1)
  have hne1 : (2 : ZMod 4163699) ^ 594814 ≠ 1 := zmod_pow_ne_one hq1_6 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 4163699) ^ 1 = (2 : ZMod 4163699) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 4163699) ^ 11 = (2048 : ZMod 4163699) := sq8_mod 3 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 4163699) ^ 92 = (2692909 : ZMod 4163699) := sq8_mod 4 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 4163699) ^ 739 = (2314966 : ZMod 4163699) := sq8_mod 3 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 4163699) ^ 5914 = (3096654 : ZMod 4163699) := sq8_mod 2 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (2 : ZMod 4163699) ^ 47314 = (4059323 : ZMod 4163699) := sq8_mod 2 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (2 : ZMod 4163699) ^ 378518 = (2387057 : ZMod 4163699) := sq8_mod 6 (by norm_num1) hq2_5 (by norm_num1)
  have hne2 : (2 : ZMod 4163699) ^ 378518 ≠ 1 := zmod_pow_ne_one hq2_6 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 4163699) ^ 6 = (64 : ZMod 4163699) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 4163699) ^ 53 = (2317679 : ZMod 4163699) := sq8_mod 5 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 4163699) ^ 428 = (2672041 : ZMod 4163699) := sq8_mod 4 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (2 : ZMod 4163699) ^ 3424 = (1895392 : ZMod 4163699) := sq8_mod 0 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (2 : ZMod 4163699) ^ 27392 = (446197 : ZMod 4163699) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (2 : ZMod 4163699) ^ 219142 = (3489980 : ZMod 4163699) := sq8_mod 6 (by norm_num1) hq3_4 (by norm_num1)
  have hne3 : (2 : ZMod 4163699) ^ 219142 ≠ 1 := zmod_pow_ne_one hq3_5 (by norm_num1) (by norm_num1)
  have hq4_0 : (2 : ZMod 4163699) ^ 5 = (32 : ZMod 4163699) := zmod_pow_small (by norm_num1)
  have hq4_1 : (2 : ZMod 4163699) ^ 45 = (3831199 : ZMod 4163699) := sq8_mod 5 (by norm_num1) hq4_0 (by norm_num1)
  have hq4_2 : (2 : ZMod 4163699) ^ 365 = (3573578 : ZMod 4163699) := sq8_mod 5 (by norm_num1) hq4_1 (by norm_num1)
  have hq4_3 : (2 : ZMod 4163699) ^ 2926 = (1462808 : ZMod 4163699) := sq8_mod 6 (by norm_num1) hq4_2 (by norm_num1)
  have hne4 : (2 : ZMod 4163699) ^ 2926 ≠ 1 := zmod_pow_ne_one hq4_3 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 4163699 2 [2, 7, 11, 19, 1423] (by decide) (by simpa using hf_7)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime8902657 : Nat.Prime 8902657 := by
  have hf_0 : (10 : ZMod 8902657) ^ 4 = (10000 : ZMod 8902657) := zmod_pow_small (by norm_num1)
  have hf_1 : (10 : ZMod 8902657) ^ 33 = (4267144 : ZMod 8902657) := sq8_mod 1 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (10 : ZMod 8902657) ^ 271 = (5729583 : ZMod 8902657) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (10 : ZMod 8902657) ^ 2173 = (6124589 : ZMod 8902657) := sq8_mod 5 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (10 : ZMod 8902657) ^ 17388 = (4970574 : ZMod 8902657) := sq8_mod 4 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (10 : ZMod 8902657) ^ 139104 = (7066448 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (10 : ZMod 8902657) ^ 1112832 = (2070559 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (10 : ZMod 8902657) ^ 8902656 = (1 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hf_6 (by norm_num1)
  have hq0_0 : (10 : ZMod 8902657) ^ 2 = (100 : ZMod 8902657) := zmod_pow_small (by norm_num1)
  have hq0_1 : (10 : ZMod 8902657) ^ 16 = (2533624 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (10 : ZMod 8902657) ^ 135 = (869266 : ZMod 8902657) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (10 : ZMod 8902657) ^ 1086 = (1055720 : ZMod 8902657) := sq8_mod 6 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (10 : ZMod 8902657) ^ 8694 = (5396860 : ZMod 8902657) := sq8_mod 6 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (10 : ZMod 8902657) ^ 69552 = (5248968 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (10 : ZMod 8902657) ^ 556416 = (975759 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (10 : ZMod 8902657) ^ 4451328 = (8902656 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq0_6 (by norm_num1)
  have hne0 : (10 : ZMod 8902657) ^ 4451328 ≠ 1 := zmod_pow_ne_one hq0_7 (by norm_num1) (by norm_num1)
  have hq1_0 : (10 : ZMod 8902657) ^ 1 = (10 : ZMod 8902657) := zmod_pow_small (by norm_num1)
  have hq1_1 : (10 : ZMod 8902657) ^ 11 = (5356576 : ZMod 8902657) := sq8_mod 3 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (10 : ZMod 8902657) ^ 90 = (4282531 : ZMod 8902657) := sq8_mod 2 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (10 : ZMod 8902657) ^ 724 = (6439369 : ZMod 8902657) := sq8_mod 4 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (10 : ZMod 8902657) ^ 5796 = (4787872 : ZMod 8902657) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (10 : ZMod 8902657) ^ 46368 = (6071065 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (10 : ZMod 8902657) ^ 370944 = (3025347 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (10 : ZMod 8902657) ^ 2967552 = (719376 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq1_6 (by norm_num1)
  have hne1 : (10 : ZMod 8902657) ^ 2967552 ≠ 1 := zmod_pow_ne_one hq1_7 (by norm_num1) (by norm_num1)
  have hq2_0 : (10 : ZMod 8902657) ^ 4 = (10000 : ZMod 8902657) := zmod_pow_small (by norm_num1)
  have hq2_1 : (10 : ZMod 8902657) ^ 38 = (1147333 : ZMod 8902657) := sq8_mod 6 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (10 : ZMod 8902657) ^ 310 = (8082907 : ZMod 8902657) := sq8_mod 6 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (10 : ZMod 8902657) ^ 2484 = (2160232 : ZMod 8902657) := sq8_mod 4 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (10 : ZMod 8902657) ^ 19872 = (476241 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (10 : ZMod 8902657) ^ 158976 = (3278770 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (10 : ZMod 8902657) ^ 1271808 = (5389254 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq2_5 (by norm_num1)
  have hne2 : (10 : ZMod 8902657) ^ 1271808 ≠ 1 := zmod_pow_ne_one hq2_6 (by norm_num1) (by norm_num1)
  have hq3_0 : (10 : ZMod 8902657) ^ 1 = (10 : ZMod 8902657) := zmod_pow_small (by norm_num1)
  have hq3_1 : (10 : ZMod 8902657) ^ 11 = (5356576 : ZMod 8902657) := sq8_mod 3 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (10 : ZMod 8902657) ^ 94 = (3529830 : ZMod 8902657) := sq8_mod 6 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (10 : ZMod 8902657) ^ 756 = (3787323 : ZMod 8902657) := sq8_mod 4 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (10 : ZMod 8902657) ^ 6048 = (8667507 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (10 : ZMod 8902657) ^ 48384 = (6407285 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq3_4 (by norm_num1)
  have hq3_6 : (10 : ZMod 8902657) ^ 387072 = (2076407 : ZMod 8902657) := sq8_mod 0 (by norm_num1) hq3_5 (by norm_num1)
  have hne3 : (10 : ZMod 8902657) ^ 387072 ≠ 1 := zmod_pow_ne_one hq3_6 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 8902657 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 23] (by decide) (by simpa using hf_7)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime35610629 : Nat.Prime 35610629 := by
  have hf_0 : (2 : ZMod 35610629) ^ 2 = (4 : ZMod 35610629) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 35610629) ^ 16 = (65536 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 35610629) ^ 135 = (25631434 : ZMod 35610629) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 35610629) ^ 1086 = (14106485 : ZMod 35610629) := sq8_mod 6 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 35610629) ^ 8694 = (31421703 : ZMod 35610629) := sq8_mod 6 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 35610629) ^ 69552 = (1549284 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 35610629) ^ 556416 = (21139768 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 35610629) ^ 4451328 = (32400253 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 35610629) ^ 35610628 = (1 : ZMod 35610629) := sq8_mod 4 (by norm_num1) hf_7 (by norm_num1)
  have hq0_0 : (2 : ZMod 35610629) ^ 1 = (2 : ZMod 35610629) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 35610629) ^ 8 = (256 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 35610629) ^ 67 = (1412013 : ZMod 35610629) := sq8_mod 3 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 35610629) ^ 543 = (33255450 : ZMod 35610629) := sq8_mod 7 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 35610629) ^ 4347 = (25840312 : ZMod 35610629) := sq8_mod 3 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 35610629) ^ 34776 = (814292 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 35610629) ^ 278208 = (13717171 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 35610629) ^ 2225664 = (6075230 : ZMod 35610629) := sq8_mod 0 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 35610629) ^ 17805314 = (35610628 : ZMod 35610629) := sq8_mod 2 (by norm_num1) hq0_7 (by norm_num1)
  have hne0 : (2 : ZMod 35610629) ^ 17805314 ≠ 1 := zmod_pow_ne_one hq0_8 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 35610629) ^ 4 = (16 : ZMod 35610629) := zmod_pow_small (by norm_num1)
  have hne1 : (2 : ZMod 35610629) ^ 4 ≠ 1 := zmod_pow_ne_one hq1_0 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 35610629 2 [2, 2, 8902657] (by decide) (by simpa using hf_8)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne1
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime8902657
private theorem prime71221259 : Nat.Prime 71221259 := by
  have hf_0 : (2 : ZMod 71221259) ^ 4 = (16 : ZMod 71221259) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 71221259) ^ 33 = (43383512 : ZMod 71221259) := sq8_mod 1 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 71221259) ^ 271 = (8696244 : ZMod 71221259) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 71221259) ^ 2173 = (54637166 : ZMod 71221259) := sq8_mod 5 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 71221259) ^ 17388 = (19877878 : ZMod 71221259) := sq8_mod 4 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 71221259) ^ 139104 = (30894545 : ZMod 71221259) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 71221259) ^ 1112832 = (13146247 : ZMod 71221259) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 71221259) ^ 8902657 = (24395187 : ZMod 71221259) := sq8_mod 1 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 71221259) ^ 71221258 = (1 : ZMod 71221259) := sq8_mod 2 (by norm_num1) hf_7 (by norm_num1)
  have hq0_0 : (2 : ZMod 71221259) ^ 2 = (4 : ZMod 71221259) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 71221259) ^ 16 = (65536 : ZMod 71221259) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 71221259) ^ 135 = (33519277 : ZMod 71221259) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 71221259) ^ 1086 = (35558515 : ZMod 71221259) := sq8_mod 6 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 71221259) ^ 8694 = (21577998 : ZMod 71221259) := sq8_mod 6 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 71221259) ^ 69552 = (11246023 : ZMod 71221259) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 71221259) ^ 556416 = (29768839 : ZMod 71221259) := sq8_mod 0 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 71221259) ^ 4451328 = (53834719 : ZMod 71221259) := sq8_mod 0 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 71221259) ^ 35610629 = (71221258 : ZMod 71221259) := sq8_mod 5 (by norm_num1) hq0_7 (by norm_num1)
  have hne0 : (2 : ZMod 71221259) ^ 35610629 ≠ 1 := zmod_pow_ne_one hq0_8 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 71221259) ^ 2 = (4 : ZMod 71221259) := zmod_pow_small (by norm_num1)
  have hne1 : (2 : ZMod 71221259) ^ 2 ≠ 1 := zmod_pow_ne_one hq1_0 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 71221259 2 [2, 35610629] (by decide) (by simpa using hf_8)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact hne0
    · exact hne1
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · norm_num1
    · exact prime35610629
private theorem prime112795393 : Nat.Prime 112795393 := by
  have hf_0 : (5 : ZMod 112795393) ^ 6 = (15625 : ZMod 112795393) := zmod_pow_small (by norm_num1)
  have hf_1 : (5 : ZMod 112795393) ^ 53 = (108569453 : ZMod 112795393) := sq8_mod 5 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (5 : ZMod 112795393) ^ 430 = (83542741 : ZMod 112795393) := sq8_mod 6 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (5 : ZMod 112795393) ^ 3442 = (52354996 : ZMod 112795393) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (5 : ZMod 112795393) ^ 27537 = (16419146 : ZMod 112795393) := sq8_mod 1 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (5 : ZMod 112795393) ^ 220303 = (93338388 : ZMod 112795393) := sq8_mod 7 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (5 : ZMod 112795393) ^ 1762428 = (94089656 : ZMod 112795393) := sq8_mod 4 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (5 : ZMod 112795393) ^ 14099424 = (90394448 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (5 : ZMod 112795393) ^ 112795392 = (1 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hf_7 (by norm_num1)
  have hq0_0 : (5 : ZMod 112795393) ^ 3 = (125 : ZMod 112795393) := zmod_pow_small (by norm_num1)
  have hq0_1 : (5 : ZMod 112795393) ^ 26 = (111360719 : ZMod 112795393) := sq8_mod 2 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (5 : ZMod 112795393) ^ 215 = (104096523 : ZMod 112795393) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (5 : ZMod 112795393) ^ 1721 = (7912966 : ZMod 112795393) := sq8_mod 1 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (5 : ZMod 112795393) ^ 13768 = (32140444 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (5 : ZMod 112795393) ^ 110151 = (81881750 : ZMod 112795393) := sq8_mod 7 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (5 : ZMod 112795393) ^ 881214 = (45375497 : ZMod 112795393) := sq8_mod 6 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (5 : ZMod 112795393) ^ 7049712 = (620442 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (5 : ZMod 112795393) ^ 56397696 = (112795392 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq0_7 (by norm_num1)
  have hne0 : (5 : ZMod 112795393) ^ 56397696 ≠ 1 := zmod_pow_ne_one hq0_8 (by norm_num1) (by norm_num1)
  have hq1_0 : (5 : ZMod 112795393) ^ 2 = (25 : ZMod 112795393) := zmod_pow_small (by norm_num1)
  have hq1_1 : (5 : ZMod 112795393) ^ 17 = (104210266 : ZMod 112795393) := sq8_mod 1 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (5 : ZMod 112795393) ^ 143 = (100574912 : ZMod 112795393) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (5 : ZMod 112795393) ^ 1147 = (93367973 : ZMod 112795393) := sq8_mod 3 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (5 : ZMod 112795393) ^ 9179 = (15237664 : ZMod 112795393) := sq8_mod 3 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (5 : ZMod 112795393) ^ 73434 = (66314040 : ZMod 112795393) := sq8_mod 2 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (5 : ZMod 112795393) ^ 587476 = (52859661 : ZMod 112795393) := sq8_mod 4 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (5 : ZMod 112795393) ^ 4699808 = (69589647 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (5 : ZMod 112795393) ^ 37598464 = (97743601 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq1_7 (by norm_num1)
  have hne1 : (5 : ZMod 112795393) ^ 37598464 ≠ 1 := zmod_pow_ne_one hq1_8 (by norm_num1) (by norm_num1)
  have hq2_0 : (5 : ZMod 112795393) ^ 1 = (5 : ZMod 112795393) := zmod_pow_small (by norm_num1)
  have hq2_1 : (5 : ZMod 112795393) ^ 15 = (62822015 : ZMod 112795393) := sq8_mod 7 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (5 : ZMod 112795393) ^ 121 = (73615027 : ZMod 112795393) := sq8_mod 1 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (5 : ZMod 112795393) ^ 970 = (102622064 : ZMod 112795393) := sq8_mod 2 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (5 : ZMod 112795393) ^ 7764 = (306256 : ZMod 112795393) := sq8_mod 4 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (5 : ZMod 112795393) ^ 62112 = (15400853 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (5 : ZMod 112795393) ^ 496896 = (54381807 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq2_5 (by norm_num1)
  have hne2 : (5 : ZMod 112795393) ^ 496896 ≠ 1 := zmod_pow_ne_one hq2_6 (by norm_num1) (by norm_num1)
  have hq3_0 : (5 : ZMod 112795393) ^ 5 = (3125 : ZMod 112795393) := zmod_pow_small (by norm_num1)
  have hq3_1 : (5 : ZMod 112795393) ^ 42 = (10551914 : ZMod 112795393) := sq8_mod 2 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (5 : ZMod 112795393) ^ 340 = (38223282 : ZMod 112795393) := sq8_mod 4 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (5 : ZMod 112795393) ^ 2724 = (39205567 : ZMod 112795393) := sq8_mod 4 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (5 : ZMod 112795393) ^ 21792 = (98874179 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (5 : ZMod 112795393) ^ 174336 = (99687240 : ZMod 112795393) := sq8_mod 0 (by norm_num1) hq3_4 (by norm_num1)
  have hne3 : (5 : ZMod 112795393) ^ 174336 ≠ 1 := zmod_pow_ne_one hq3_5 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 112795393 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 227, 647] (by decide) (by simpa using hf_8)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime220698103 : Nat.Prime 220698103 := by
  have hf_0 : (5 : ZMod 220698103) ^ 1 = (5 : ZMod 220698103) := zmod_pow_small (by norm_num1)
  have hf_1 : (5 : ZMod 220698103) ^ 13 = (117212610 : ZMod 220698103) := sq8_mod 5 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (5 : ZMod 220698103) ^ 105 = (131185546 : ZMod 220698103) := sq8_mod 1 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (5 : ZMod 220698103) ^ 841 = (123603777 : ZMod 220698103) := sq8_mod 1 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (5 : ZMod 220698103) ^ 6735 = (201948016 : ZMod 220698103) := sq8_mod 7 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (5 : ZMod 220698103) ^ 53881 = (6483600 : ZMod 220698103) := sq8_mod 1 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (5 : ZMod 220698103) ^ 431050 = (105593042 : ZMod 220698103) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (5 : ZMod 220698103) ^ 3448407 = (4889712 : ZMod 220698103) := sq8_mod 7 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (5 : ZMod 220698103) ^ 27587262 = (217073743 : ZMod 220698103) := sq8_mod 6 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (5 : ZMod 220698103) ^ 220698102 = (1 : ZMod 220698103) := sq8_mod 6 (by norm_num1) hf_8 (by norm_num1)
  have hq0_0 : (5 : ZMod 220698103) ^ 6 = (15625 : ZMod 220698103) := zmod_pow_small (by norm_num1)
  have hq0_1 : (5 : ZMod 220698103) ^ 52 = (160419017 : ZMod 220698103) := sq8_mod 4 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (5 : ZMod 220698103) ^ 420 = (196613613 : ZMod 220698103) := sq8_mod 4 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (5 : ZMod 220698103) ^ 3367 = (63588760 : ZMod 220698103) := sq8_mod 7 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (5 : ZMod 220698103) ^ 26940 = (152533368 : ZMod 220698103) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (5 : ZMod 220698103) ^ 215525 = (173293168 : ZMod 220698103) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (5 : ZMod 220698103) ^ 1724203 = (102255334 : ZMod 220698103) := sq8_mod 3 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (5 : ZMod 220698103) ^ 13793631 = (107037958 : ZMod 220698103) := sq8_mod 7 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (5 : ZMod 220698103) ^ 110349051 = (220698102 : ZMod 220698103) := sq8_mod 3 (by norm_num1) hq0_7 (by norm_num1)
  have hne0 : (5 : ZMod 220698103) ^ 110349051 ≠ 1 := zmod_pow_ne_one hq0_8 (by norm_num1) (by norm_num1)
  have hq1_0 : (5 : ZMod 220698103) ^ 4 = (625 : ZMod 220698103) := zmod_pow_small (by norm_num1)
  have hq1_1 : (5 : ZMod 220698103) ^ 35 = (54489019 : ZMod 220698103) := sq8_mod 3 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (5 : ZMod 220698103) ^ 280 = (157417118 : ZMod 220698103) := sq8_mod 0 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (5 : ZMod 220698103) ^ 2245 = (102361236 : ZMod 220698103) := sq8_mod 5 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (5 : ZMod 220698103) ^ 17960 = (27536239 : ZMod 220698103) := sq8_mod 0 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (5 : ZMod 220698103) ^ 143683 = (104865431 : ZMod 220698103) := sq8_mod 3 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (5 : ZMod 220698103) ^ 1149469 = (168934031 : ZMod 220698103) := sq8_mod 5 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (5 : ZMod 220698103) ^ 9195754 = (68460395 : ZMod 220698103) := sq8_mod 2 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (5 : ZMod 220698103) ^ 73566034 = (109150109 : ZMod 220698103) := sq8_mod 2 (by norm_num1) hq1_7 (by norm_num1)
  have hne1 : (5 : ZMod 220698103) ^ 73566034 ≠ 1 := zmod_pow_ne_one hq1_8 (by norm_num1) (by norm_num1)
  have hq2_0 : (5 : ZMod 220698103) ^ 2 = (25 : ZMod 220698103) := zmod_pow_small (by norm_num1)
  have hq2_1 : (5 : ZMod 220698103) ^ 19 = (94172556 : ZMod 220698103) := sq8_mod 3 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (5 : ZMod 220698103) ^ 156 = (216291410 : ZMod 220698103) := sq8_mod 4 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (5 : ZMod 220698103) ^ 1253 = (10067767 : ZMod 220698103) := sq8_mod 5 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (5 : ZMod 220698103) ^ 10024 = (197954597 : ZMod 220698103) := sq8_mod 0 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (5 : ZMod 220698103) ^ 80195 = (107230407 : ZMod 220698103) := sq8_mod 3 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (5 : ZMod 220698103) ^ 641564 = (212441477 : ZMod 220698103) := sq8_mod 4 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (5 : ZMod 220698103) ^ 5132514 = (209863589 : ZMod 220698103) := sq8_mod 2 (by norm_num1) hq2_6 (by norm_num1)
  have hne2 : (5 : ZMod 220698103) ^ 5132514 ≠ 1 := zmod_pow_ne_one hq2_7 (by norm_num1) (by norm_num1)
  have hq3_0 : (5 : ZMod 220698103) ^ 4 = (625 : ZMod 220698103) := zmod_pow_small (by norm_num1)
  have hq3_1 : (5 : ZMod 220698103) ^ 32 = (92246323 : ZMod 220698103) := sq8_mod 0 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (5 : ZMod 220698103) ^ 258 = (63375116 : ZMod 220698103) := sq8_mod 2 (by norm_num1) hq3_1 (by norm_num1)
  have hne3 : (5 : ZMod 220698103) ^ 258 ≠ 1 := zmod_pow_ne_one hq3_2 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 220698103 5 [2, 3, 43, 855419] (by decide) (by simpa using hf_9)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime855419
private theorem prime676772359 : Nat.Prime 676772359 := by
  have hf_0 : (3 : ZMod 676772359) ^ 5 = (243 : ZMod 676772359) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 676772359) ^ 40 = (558201843 : ZMod 676772359) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 676772359) ^ 322 = (581878339 : ZMod 676772359) := sq8_mod 2 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 676772359) ^ 2581 = (485886658 : ZMod 676772359) := sq8_mod 5 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 676772359) ^ 20653 = (229239503 : ZMod 676772359) := sq8_mod 5 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 676772359) ^ 165227 = (221779952 : ZMod 676772359) := sq8_mod 3 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 676772359) ^ 1321821 = (653757419 : ZMod 676772359) := sq8_mod 5 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 676772359) ^ 10574568 = (409391775 : ZMod 676772359) := sq8_mod 0 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 676772359) ^ 84596544 = (260077329 : ZMod 676772359) := sq8_mod 0 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 676772359) ^ 676772358 = (1 : ZMod 676772359) := sq8_mod 6 (by norm_num1) hf_8 (by norm_num1)
  have hq0_0 : (3 : ZMod 676772359) ^ 2 = (9 : ZMod 676772359) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 676772359) ^ 20 = (102922606 : ZMod 676772359) := sq8_mod 4 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 676772359) ^ 161 = (638660660 : ZMod 676772359) := sq8_mod 1 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 676772359) ^ 1290 = (551926040 : ZMod 676772359) := sq8_mod 2 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 676772359) ^ 10326 = (434391420 : ZMod 676772359) := sq8_mod 6 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 676772359) ^ 82613 = (44097904 : ZMod 676772359) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 676772359) ^ 660910 = (642567169 : ZMod 676772359) := sq8_mod 6 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 676772359) ^ 5287284 = (316546170 : ZMod 676772359) := sq8_mod 4 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 676772359) ^ 42298272 = (181983015 : ZMod 676772359) := sq8_mod 0 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 676772359) ^ 338386179 = (676772358 : ZMod 676772359) := sq8_mod 3 (by norm_num1) hq0_8 (by norm_num1)
  have hne0 : (3 : ZMod 676772359) ^ 338386179 ≠ 1 := zmod_pow_ne_one hq0_9 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 676772359) ^ 1 = (3 : ZMod 676772359) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 676772359) ^ 13 = (1594323 : ZMod 676772359) := sq8_mod 5 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 676772359) ^ 107 = (479502198 : ZMod 676772359) := sq8_mod 3 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 676772359) ^ 860 = (202879125 : ZMod 676772359) := sq8_mod 4 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 676772359) ^ 6884 = (363046967 : ZMod 676772359) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 676772359) ^ 55075 = (434181457 : ZMod 676772359) := sq8_mod 3 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 676772359) ^ 440607 = (419527537 : ZMod 676772359) := sq8_mod 7 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 676772359) ^ 3524856 = (493394902 : ZMod 676772359) := sq8_mod 0 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 676772359) ^ 28198848 = (107885850 : ZMod 676772359) := sq8_mod 0 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 676772359) ^ 225590786 = (28062498 : ZMod 676772359) := sq8_mod 2 (by norm_num1) hq1_8 (by norm_num1)
  have hne1 : (3 : ZMod 676772359) ^ 225590786 ≠ 1 := zmod_pow_ne_one hq1_9 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 676772359) ^ 6 = (729 : ZMod 676772359) := zmod_pow_small (by norm_num1)
  have hne2 : (3 : ZMod 676772359) ^ 6 ≠ 1 := zmod_pow_ne_one hq2_0 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 676772359 3 [2, 3, 112795393] (by decide) (by simpa using hf_9)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime112795393
private theorem prime684919943 : Nat.Prime 684919943 := by
  have hf_0 : (5 : ZMod 684919943) ^ 5 = (3125 : ZMod 684919943) := zmod_pow_small (by norm_num1)
  have hf_1 : (5 : ZMod 684919943) ^ 40 = (447297364 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (5 : ZMod 684919943) ^ 326 = (272365376 : ZMod 684919943) := sq8_mod 6 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (5 : ZMod 684919943) ^ 2612 = (32717302 : ZMod 684919943) := sq8_mod 4 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (5 : ZMod 684919943) ^ 20902 = (141394688 : ZMod 684919943) := sq8_mod 6 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (5 : ZMod 684919943) ^ 167216 = (446672520 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (5 : ZMod 684919943) ^ 1337734 = (359647905 : ZMod 684919943) := sq8_mod 6 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (5 : ZMod 684919943) ^ 10701874 = (66902379 : ZMod 684919943) := sq8_mod 2 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (5 : ZMod 684919943) ^ 85614992 = (449394973 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (5 : ZMod 684919943) ^ 684919942 = (1 : ZMod 684919943) := sq8_mod 6 (by norm_num1) hf_8 (by norm_num1)
  have hq0_0 : (5 : ZMod 684919943) ^ 2 = (25 : ZMod 684919943) := zmod_pow_small (by norm_num1)
  have hq0_1 : (5 : ZMod 684919943) ^ 20 = (548617191 : ZMod 684919943) := sq8_mod 4 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (5 : ZMod 684919943) ^ 163 = (381450071 : ZMod 684919943) := sq8_mod 3 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (5 : ZMod 684919943) ^ 1306 = (206491915 : ZMod 684919943) := sq8_mod 2 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (5 : ZMod 684919943) ^ 10451 = (489981991 : ZMod 684919943) := sq8_mod 3 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (5 : ZMod 684919943) ^ 83608 = (65777510 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (5 : ZMod 684919943) ^ 668867 = (165741909 : ZMod 684919943) := sq8_mod 3 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (5 : ZMod 684919943) ^ 5350937 = (242475574 : ZMod 684919943) := sq8_mod 1 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (5 : ZMod 684919943) ^ 42807496 = (328628632 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (5 : ZMod 684919943) ^ 342459971 = (684919942 : ZMod 684919943) := sq8_mod 3 (by norm_num1) hq0_8 (by norm_num1)
  have hne0 : (5 : ZMod 684919943) ^ 342459971 ≠ 1 := zmod_pow_ne_one hq0_9 (by norm_num1) (by norm_num1)
  have hq1_0 : (5 : ZMod 684919943) ^ 5 = (3125 : ZMod 684919943) := zmod_pow_small (by norm_num1)
  have hq1_1 : (5 : ZMod 684919943) ^ 46 = (98214128 : ZMod 684919943) := sq8_mod 6 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (5 : ZMod 684919943) ^ 373 = (425476750 : ZMod 684919943) := sq8_mod 5 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (5 : ZMod 684919943) ^ 2986 = (241840070 : ZMod 684919943) := sq8_mod 2 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (5 : ZMod 684919943) ^ 23888 = (491135846 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (5 : ZMod 684919943) ^ 191104 = (119884597 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (5 : ZMod 684919943) ^ 1528839 = (256748497 : ZMod 684919943) := sq8_mod 7 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (5 : ZMod 684919943) ^ 12230713 = (605835482 : ZMod 684919943) := sq8_mod 1 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (5 : ZMod 684919943) ^ 97845706 = (283977284 : ZMod 684919943) := sq8_mod 2 (by norm_num1) hq1_7 (by norm_num1)
  have hne1 : (5 : ZMod 684919943) ^ 97845706 ≠ 1 := zmod_pow_ne_one hq1_8 (by norm_num1) (by norm_num1)
  have hq2_0 : (5 : ZMod 684919943) ^ 2 = (25 : ZMod 684919943) := zmod_pow_small (by norm_num1)
  have hq2_1 : (5 : ZMod 684919943) ^ 17 = (623556566 : ZMod 684919943) := sq8_mod 1 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (5 : ZMod 684919943) ^ 137 = (7550892 : ZMod 684919943) := sq8_mod 1 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (5 : ZMod 684919943) ^ 1100 = (502328715 : ZMod 684919943) := sq8_mod 4 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (5 : ZMod 684919943) ^ 8800 = (69342817 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (5 : ZMod 684919943) ^ 70407 = (164674869 : ZMod 684919943) := sq8_mod 7 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (5 : ZMod 684919943) ^ 563256 = (222257452 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (5 : ZMod 684919943) ^ 4506052 = (484798554 : ZMod 684919943) := sq8_mod 4 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (5 : ZMod 684919943) ^ 36048418 = (438957421 : ZMod 684919943) := sq8_mod 2 (by norm_num1) hq2_7 (by norm_num1)
  have hne2 : (5 : ZMod 684919943) ^ 36048418 ≠ 1 := zmod_pow_ne_one hq2_8 (by norm_num1) (by norm_num1)
  have hq3_0 : (5 : ZMod 684919943) ^ 3 = (125 : ZMod 684919943) := zmod_pow_small (by norm_num1)
  have hq3_1 : (5 : ZMod 684919943) ^ 29 = (425705069 : ZMod 684919943) := sq8_mod 5 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (5 : ZMod 684919943) ^ 232 = (660744708 : ZMod 684919943) := sq8_mod 0 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (5 : ZMod 684919943) ^ 1862 = (246692516 : ZMod 684919943) := sq8_mod 6 (by norm_num1) hq3_2 (by norm_num1)
  have hne3 : (5 : ZMod 684919943) ^ 1862 ≠ 1 := zmod_pow_ne_one hq3_3 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 684919943 5 [2, 7, 7, 19, 367841] (by decide) (by simpa using hf_9)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime367841
private theorem prime733868243 : Nat.Prime 733868243 := by
  have hf_0 : (2 : ZMod 733868243) ^ 5 = (32 : ZMod 733868243) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 733868243) ^ 43 = (682129853 : ZMod 733868243) := sq8_mod 3 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 733868243) ^ 349 = (270910828 : ZMod 733868243) := sq8_mod 5 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 733868243) ^ 2799 = (173102736 : ZMod 733868243) := sq8_mod 7 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 733868243) ^ 22395 = (699269240 : ZMod 733868243) := sq8_mod 3 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 733868243) ^ 179167 = (237052529 : ZMod 733868243) := sq8_mod 7 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 733868243) ^ 1433336 = (436435532 : ZMod 733868243) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 733868243) ^ 11466691 = (534986682 : ZMod 733868243) := sq8_mod 3 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 733868243) ^ 91733530 = (692126373 : ZMod 733868243) := sq8_mod 2 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (2 : ZMod 733868243) ^ 733868242 = (1 : ZMod 733868243) := sq8_mod 2 (by norm_num1) hf_8 (by norm_num1)
  have hq0_0 : (2 : ZMod 733868243) ^ 2 = (4 : ZMod 733868243) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 733868243) ^ 21 = (2097152 : ZMod 733868243) := sq8_mod 5 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 733868243) ^ 174 = (286338095 : ZMod 733868243) := sq8_mod 6 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 733868243) ^ 1399 = (679389048 : ZMod 733868243) := sq8_mod 7 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 733868243) ^ 11197 = (603560677 : ZMod 733868243) := sq8_mod 5 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 733868243) ^ 89583 = (464479031 : ZMod 733868243) := sq8_mod 7 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 733868243) ^ 716668 = (708081412 : ZMod 733868243) := sq8_mod 4 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 733868243) ^ 5733345 = (138134015 : ZMod 733868243) := sq8_mod 1 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 733868243) ^ 45866765 = (404228572 : ZMod 733868243) := sq8_mod 5 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (2 : ZMod 733868243) ^ 366934121 = (733868242 : ZMod 733868243) := sq8_mod 1 (by norm_num1) hq0_8 (by norm_num1)
  have hne0 : (2 : ZMod 733868243) ^ 366934121 ≠ 1 := zmod_pow_ne_one hq0_9 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 733868243) ^ 1 = (2 : ZMod 733868243) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 733868243) ^ 9 = (512 : ZMod 733868243) := sq8_mod 1 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 733868243) ^ 79 = (598308200 : ZMod 733868243) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 733868243) ^ 633 = (248626415 : ZMod 733868243) := sq8_mod 1 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 733868243) ^ 5064 = (517210658 : ZMod 733868243) := sq8_mod 0 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 733868243) ^ 40518 = (251808096 : ZMod 733868243) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 733868243) ^ 324146 = (156023667 : ZMod 733868243) := sq8_mod 2 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (2 : ZMod 733868243) ^ 2593174 = (229579519 : ZMod 733868243) := sq8_mod 6 (by norm_num1) hq1_6 (by norm_num1)
  have hne1 : (2 : ZMod 733868243) ^ 2593174 ≠ 1 := zmod_pow_ne_one hq1_7 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 733868243) ^ 1 = (2 : ZMod 733868243) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 733868243) ^ 8 = (256 : ZMod 733868243) := sq8_mod 0 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 733868243) ^ 70 = (12635262 : ZMod 733868243) := sq8_mod 6 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 733868243) ^ 566 = (106447470 : ZMod 733868243) := sq8_mod 6 (by norm_num1) hq2_2 (by norm_num1)
  have hne2 : (2 : ZMod 733868243) ^ 566 ≠ 1 := zmod_pow_ne_one hq2_3 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 733868243 2 [2, 283, 1296587] (by decide) (by simpa using hf_9)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime1296587
private theorem prime2136637771 : Nat.Prime 2136637771 := by
  have hf_0 : (3 : ZMod 2136637771) ^ 1 = (3 : ZMod 2136637771) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 2136637771) ^ 15 = (14348907 : ZMod 2136637771) := sq8_mod 7 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 2136637771) ^ 127 = (228118821 : ZMod 2136637771) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 2136637771) ^ 1018 = (1600147559 : ZMod 2136637771) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 2136637771) ^ 8150 = (1400251256 : ZMod 2136637771) := sq8_mod 6 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 2136637771) ^ 65205 = (321156076 : ZMod 2136637771) := sq8_mod 5 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 2136637771) ^ 521640 = (2122330951 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 2136637771) ^ 4173120 = (822772247 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 2136637771) ^ 33384965 = (1988821310 : ZMod 2136637771) := sq8_mod 5 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 2136637771) ^ 267079721 = (346668780 : ZMod 2136637771) := sq8_mod 1 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (3 : ZMod 2136637771) ^ 2136637770 = (1 : ZMod 2136637771) := sq8_mod 2 (by norm_num1) hf_9 (by norm_num1)
  have hq0_0 : (3 : ZMod 2136637771) ^ 7 = (2187 : ZMod 2136637771) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 2136637771) ^ 63 = (1447341338 : ZMod 2136637771) := sq8_mod 7 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 2136637771) ^ 509 = (1950413461 : ZMod 2136637771) := sq8_mod 5 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 2136637771) ^ 4075 = (205273739 : ZMod 2136637771) := sq8_mod 3 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 2136637771) ^ 32602 = (1704948309 : ZMod 2136637771) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 2136637771) ^ 260820 = (1546075142 : ZMod 2136637771) := sq8_mod 4 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 2136637771) ^ 2086560 = (1321204261 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 2136637771) ^ 16692482 = (1522495964 : ZMod 2136637771) := sq8_mod 2 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 2136637771) ^ 133539860 = (1864716183 : ZMod 2136637771) := sq8_mod 4 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 2136637771) ^ 1068318885 = (2136637770 : ZMod 2136637771) := sq8_mod 5 (by norm_num1) hq0_8 (by norm_num1)
  have hne0 : (3 : ZMod 2136637771) ^ 1068318885 ≠ 1 := zmod_pow_ne_one hq0_9 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 2136637771) ^ 5 = (243 : ZMod 2136637771) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 2136637771) ^ 42 = (1061141500 : ZMod 2136637771) := sq8_mod 2 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 2136637771) ^ 339 = (1942363650 : ZMod 2136637771) := sq8_mod 3 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 2136637771) ^ 2716 = (1919439013 : ZMod 2136637771) := sq8_mod 4 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 2136637771) ^ 21735 = (640572907 : ZMod 2136637771) := sq8_mod 7 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 2136637771) ^ 173880 = (1176395726 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 2136637771) ^ 1391040 = (1465595199 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 2136637771) ^ 11128321 = (895008913 : ZMod 2136637771) := sq8_mod 1 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 2136637771) ^ 89026573 = (428640327 : ZMod 2136637771) := sq8_mod 5 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 2136637771) ^ 712212590 = (1865688261 : ZMod 2136637771) := sq8_mod 6 (by norm_num1) hq1_8 (by norm_num1)
  have hne1 : (3 : ZMod 2136637771) ^ 712212590 ≠ 1 := zmod_pow_ne_one hq1_9 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 2136637771) ^ 3 = (27 : ZMod 2136637771) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 2136637771) ^ 25 = (1180052127 : ZMod 2136637771) := sq8_mod 1 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 2136637771) ^ 203 = (411541944 : ZMod 2136637771) := sq8_mod 3 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 2136637771) ^ 1630 = (1353789220 : ZMod 2136637771) := sq8_mod 6 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (3 : ZMod 2136637771) ^ 13041 = (540214173 : ZMod 2136637771) := sq8_mod 1 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (3 : ZMod 2136637771) ^ 104328 = (127065103 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (3 : ZMod 2136637771) ^ 834624 = (2095171392 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (3 : ZMod 2136637771) ^ 6676993 = (113892706 : ZMod 2136637771) := sq8_mod 1 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (3 : ZMod 2136637771) ^ 53415944 = (2067013761 : ZMod 2136637771) := sq8_mod 0 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (3 : ZMod 2136637771) ^ 427327554 = (448695963 : ZMod 2136637771) := sq8_mod 2 (by norm_num1) hq2_8 (by norm_num1)
  have hne2 : (3 : ZMod 2136637771) ^ 427327554 ≠ 1 := zmod_pow_ne_one hq2_9 (by norm_num1) (by norm_num1)
  have hq3_0 : (3 : ZMod 2136637771) ^ 3 = (27 : ZMod 2136637771) := zmod_pow_small (by norm_num1)
  have hq3_1 : (3 : ZMod 2136637771) ^ 30 = (443205547 : ZMod 2136637771) := sq8_mod 6 (by norm_num1) hq3_0 (by norm_num1)
  have hne3 : (3 : ZMod 2136637771) ^ 30 ≠ 1 := zmod_pow_ne_one hq3_1 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 2136637771 3 [2, 3, 5, 71221259] (by decide) (by simpa using hf_10)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime71221259
private theorem prime4855358267 : Nat.Prime 4855358267 := by
  have hf_0 : (2 : ZMod 4855358267) ^ 4 = (16 : ZMod 4855358267) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 4855358267) ^ 36 = (744460998 : ZMod 4855358267) := sq8_mod 4 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 4855358267) ^ 289 = (1986681739 : ZMod 4855358267) := sq8_mod 1 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 4855358267) ^ 2315 = (1788806409 : ZMod 4855358267) := sq8_mod 3 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 4855358267) ^ 18521 = (1303429857 : ZMod 4855358267) := sq8_mod 1 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 4855358267) ^ 148173 = (2247094382 : ZMod 4855358267) := sq8_mod 5 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 4855358267) ^ 1185390 = (1294571042 : ZMod 4855358267) := sq8_mod 6 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 4855358267) ^ 9483121 = (3057050861 : ZMod 4855358267) := sq8_mod 1 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 4855358267) ^ 75864972 = (1604170241 : ZMod 4855358267) := sq8_mod 4 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (2 : ZMod 4855358267) ^ 606919783 = (511362979 : ZMod 4855358267) := sq8_mod 7 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (2 : ZMod 4855358267) ^ 4855358266 = (1 : ZMod 4855358267) := sq8_mod 2 (by norm_num1) hf_9 (by norm_num1)
  have hq0_0 : (2 : ZMod 4855358267) ^ 2 = (4 : ZMod 4855358267) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 4855358267) ^ 18 = (262144 : ZMod 4855358267) := sq8_mod 2 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 4855358267) ^ 144 = (1115256675 : ZMod 4855358267) := sq8_mod 0 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 4855358267) ^ 1157 = (4184398694 : ZMod 4855358267) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 4855358267) ^ 9260 = (4528189012 : ZMod 4855358267) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 4855358267) ^ 74086 = (4752137760 : ZMod 4855358267) := sq8_mod 6 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 4855358267) ^ 592695 = (2360949716 : ZMod 4855358267) := sq8_mod 7 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 4855358267) ^ 4741560 = (4297827057 : ZMod 4855358267) := sq8_mod 0 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 4855358267) ^ 37932486 = (2399779630 : ZMod 4855358267) := sq8_mod 6 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (2 : ZMod 4855358267) ^ 303459891 = (1064883359 : ZMod 4855358267) := sq8_mod 3 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (2 : ZMod 4855358267) ^ 2427679133 = (4855358266 : ZMod 4855358267) := sq8_mod 5 (by norm_num1) hq0_9 (by norm_num1)
  have hne0 : (2 : ZMod 4855358267) ^ 2427679133 ≠ 1 := zmod_pow_ne_one hq0_10 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 4855358267) ^ 3 = (8 : ZMod 4855358267) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 4855358267) ^ 26 = (67108864 : ZMod 4855358267) := sq8_mod 2 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 4855358267) ^ 210 = (4597207679 : ZMod 4855358267) := sq8_mod 2 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 4855358267) ^ 1683 = (2260395208 : ZMod 4855358267) := sq8_mod 3 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 4855358267) ^ 13470 = (2981651542 : ZMod 4855358267) := sq8_mod 6 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 4855358267) ^ 107762 = (3076592576 : ZMod 4855358267) := sq8_mod 2 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 4855358267) ^ 862101 = (4687501857 : ZMod 4855358267) := sq8_mod 5 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (2 : ZMod 4855358267) ^ 6896815 = (1890908578 : ZMod 4855358267) := sq8_mod 7 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (2 : ZMod 4855358267) ^ 55174525 = (3765956656 : ZMod 4855358267) := sq8_mod 5 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (2 : ZMod 4855358267) ^ 441396206 = (4516835074 : ZMod 4855358267) := sq8_mod 6 (by norm_num1) hq1_8 (by norm_num1)
  have hne1 : (2 : ZMod 4855358267) ^ 441396206 ≠ 1 := zmod_pow_ne_one hq1_9 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 4855358267) ^ 2 = (4 : ZMod 4855358267) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 4855358267) ^ 22 = (4194304 : ZMod 4855358267) := sq8_mod 6 (by norm_num1) hq2_0 (by norm_num1)
  have hne2 : (2 : ZMod 4855358267) ^ 22 ≠ 1 := zmod_pow_ne_one hq2_1 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 4855358267 2 [2, 11, 220698103] (by decide) (by simpa using hf_10)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime220698103
private theorem prime12366186031 : Nat.Prime 12366186031 := by
  have hf_0 : (3 : ZMod 12366186031) ^ 1 = (3 : ZMod 12366186031) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 12366186031) ^ 11 = (177147 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 12366186031) ^ 92 = (5796615340 : ZMod 12366186031) := sq8_mod 4 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 12366186031) ^ 737 = (2720947896 : ZMod 12366186031) := sq8_mod 1 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 12366186031) ^ 5896 = (800487816 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 12366186031) ^ 47173 = (12029086464 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 12366186031) ^ 377386 = (10205953576 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 12366186031) ^ 3019088 = (2392393077 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 12366186031) ^ 24152707 = (11513615330 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 12366186031) ^ 193221656 = (8629741815 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (3 : ZMod 12366186031) ^ 1545773253 = (7126206948 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (3 : ZMod 12366186031) ^ 12366186030 = (1 : ZMod 12366186031) := sq8_mod 6 (by norm_num1) hf_10 (by norm_num1)
  have hq0_0 : (3 : ZMod 12366186031) ^ 5 = (243 : ZMod 12366186031) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 12366186031) ^ 46 = (10470912917 : ZMod 12366186031) := sq8_mod 6 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 12366186031) ^ 368 = (12107894747 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 12366186031) ^ 2948 = (8862915745 : ZMod 12366186031) := sq8_mod 4 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 12366186031) ^ 23586 = (2832356100 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 12366186031) ^ 188693 = (9252055449 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 12366186031) ^ 1509544 = (9532974349 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 12366186031) ^ 12076353 = (11782922978 : ZMod 12366186031) := sq8_mod 1 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 12366186031) ^ 96610828 = (5660455759 : ZMod 12366186031) := sq8_mod 4 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 12366186031) ^ 772886626 = (4331525200 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (3 : ZMod 12366186031) ^ 6183093015 = (12366186030 : ZMod 12366186031) := sq8_mod 7 (by norm_num1) hq0_9 (by norm_num1)
  have hne0 : (3 : ZMod 12366186031) ^ 6183093015 ≠ 1 := zmod_pow_ne_one hq0_10 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 12366186031) ^ 3 = (27 : ZMod 12366186031) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 12366186031) ^ 30 = (6500864530 : ZMod 12366186031) := sq8_mod 6 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 12366186031) ^ 245 = (83365357 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 12366186031) ^ 1965 = (11314606680 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 12366186031) ^ 15724 = (2612888299 : ZMod 12366186031) := sq8_mod 4 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 12366186031) ^ 125795 = (8525696394 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 12366186031) ^ 1006362 = (2423498652 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 12366186031) ^ 8050902 = (1554937291 : ZMod 12366186031) := sq8_mod 6 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 12366186031) ^ 64407218 = (9207397782 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 12366186031) ^ 515257751 = (4574738270 : ZMod 12366186031) := sq8_mod 7 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (3 : ZMod 12366186031) ^ 4122062010 = (1651159415 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq1_9 (by norm_num1)
  have hne1 : (3 : ZMod 12366186031) ^ 4122062010 ≠ 1 := zmod_pow_ne_one hq1_10 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 12366186031) ^ 2 = (9 : ZMod 12366186031) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 12366186031) ^ 18 = (387420489 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 12366186031) ^ 147 = (4265676814 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 12366186031) ^ 1179 = (4675779617 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (3 : ZMod 12366186031) ^ 9434 = (6270946673 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (3 : ZMod 12366186031) ^ 75477 = (6314740195 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (3 : ZMod 12366186031) ^ 603817 = (1947423663 : ZMod 12366186031) := sq8_mod 1 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (3 : ZMod 12366186031) ^ 4830541 = (8194617460 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (3 : ZMod 12366186031) ^ 38644331 = (7605596411 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (3 : ZMod 12366186031) ^ 309154650 = (1764129722 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (3 : ZMod 12366186031) ^ 2473237206 = (12155626874 : ZMod 12366186031) := sq8_mod 6 (by norm_num1) hq2_9 (by norm_num1)
  have hne2 : (3 : ZMod 12366186031) ^ 2473237206 ≠ 1 := zmod_pow_ne_one hq2_10 (by norm_num1) (by norm_num1)
  have hq3_0 : (3 : ZMod 12366186031) ^ 1 = (3 : ZMod 12366186031) := zmod_pow_small (by norm_num1)
  have hq3_1 : (3 : ZMod 12366186031) ^ 8 = (6561 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (3 : ZMod 12366186031) ^ 67 = (1064100057 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (3 : ZMod 12366186031) ^ 536 = (1808080537 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (3 : ZMod 12366186031) ^ 4288 = (8423221254 : ZMod 12366186031) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (3 : ZMod 12366186031) ^ 34307 = (8269173504 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hq3_4 (by norm_num1)
  have hq3_6 : (3 : ZMod 12366186031) ^ 274462 = (3187975078 : ZMod 12366186031) := sq8_mod 6 (by norm_num1) hq3_5 (by norm_num1)
  have hq3_7 : (3 : ZMod 12366186031) ^ 2195700 = (11148620996 : ZMod 12366186031) := sq8_mod 4 (by norm_num1) hq3_6 (by norm_num1)
  have hq3_8 : (3 : ZMod 12366186031) ^ 17565605 = (8887190425 : ZMod 12366186031) := sq8_mod 5 (by norm_num1) hq3_7 (by norm_num1)
  have hq3_9 : (3 : ZMod 12366186031) ^ 140524841 = (4366158346 : ZMod 12366186031) := sq8_mod 1 (by norm_num1) hq3_8 (by norm_num1)
  have hq3_10 : (3 : ZMod 12366186031) ^ 1124198730 = (6137834324 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq3_9 (by norm_num1)
  have hne3 : (3 : ZMod 12366186031) ^ 1124198730 ≠ 1 := zmod_pow_ne_one hq3_10 (by norm_num1) (by norm_num1)
  have hq4_0 : (3 : ZMod 12366186031) ^ 5 = (243 : ZMod 12366186031) := zmod_pow_small (by norm_num1)
  have hq4_1 : (3 : ZMod 12366186031) ^ 46 = (10470912917 : ZMod 12366186031) := sq8_mod 6 (by norm_num1) hq4_0 (by norm_num1)
  have hq4_2 : (3 : ZMod 12366186031) ^ 371 = (5392321363 : ZMod 12366186031) := sq8_mod 3 (by norm_num1) hq4_1 (by norm_num1)
  have hq4_3 : (3 : ZMod 12366186031) ^ 2970 = (11422435919 : ZMod 12366186031) := sq8_mod 2 (by norm_num1) hq4_2 (by norm_num1)
  have hne4 : (3 : ZMod 12366186031) ^ 2970 ≠ 1 := zmod_pow_ne_one hq4_3 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 12366186031 3 [2, 3, 3, 3, 5, 11, 4163699] (by decide) (by simpa using hf_11)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime4163699
private theorem prime188576692739 : Nat.Prime 188576692739 := by
  have hf_0 : (2 : ZMod 188576692739) ^ 2 = (4 : ZMod 188576692739) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 188576692739) ^ 21 = (2097152 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 188576692739) ^ 175 = (92885329513 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 188576692739) ^ 1405 = (2453499230 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 188576692739) ^ 11240 = (172972961573 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 188576692739) ^ 89920 = (125893189490 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 188576692739) ^ 719362 = (61690374610 : ZMod 188576692739) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 188576692739) ^ 5754903 = (80112349019 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 188576692739) ^ 46039231 = (137472305877 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (2 : ZMod 188576692739) ^ 368313853 = (49213682561 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (2 : ZMod 188576692739) ^ 2946510824 = (70165307568 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (2 : ZMod 188576692739) ^ 23572086592 = (89405619204 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (2 : ZMod 188576692739) ^ 188576692738 = (1 : ZMod 188576692739) := sq8_mod 2 (by norm_num1) hf_11 (by norm_num1)
  have hq0_0 : (2 : ZMod 188576692739) ^ 1 = (2 : ZMod 188576692739) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 188576692739) ^ 10 = (1024 : ZMod 188576692739) := sq8_mod 2 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 188576692739) ^ 87 = (23798920311 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 188576692739) ^ 702 = (133380899269 : ZMod 188576692739) := sq8_mod 6 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 188576692739) ^ 5620 = (44695872011 : ZMod 188576692739) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 188576692739) ^ 44960 = (8678513253 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 188576692739) ^ 359681 = (98192388611 : ZMod 188576692739) := sq8_mod 1 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 188576692739) ^ 2877451 = (80900176388 : ZMod 188576692739) := sq8_mod 3 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 188576692739) ^ 23019615 = (80543371280 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (2 : ZMod 188576692739) ^ 184156926 = (177316084061 : ZMod 188576692739) := sq8_mod 6 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (2 : ZMod 188576692739) ^ 1473255412 = (35866308985 : ZMod 188576692739) := sq8_mod 4 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (2 : ZMod 188576692739) ^ 11786043296 = (56612245238 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (2 : ZMod 188576692739) ^ 94288346369 = (188576692738 : ZMod 188576692739) := sq8_mod 1 (by norm_num1) hq0_11 (by norm_num1)
  have hne0 : (2 : ZMod 188576692739) ^ 94288346369 ≠ 1 := zmod_pow_ne_one hq0_12 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 188576692739) ^ 3 = (8 : ZMod 188576692739) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 188576692739) ^ 25 = (33554432 : ZMod 188576692739) := sq8_mod 1 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 188576692739) ^ 200 = (171905930125 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 188576692739) ^ 1605 = (36183598443 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 188576692739) ^ 12845 = (146433718099 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 188576692739) ^ 102766 = (134771583865 : ZMod 188576692739) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 188576692739) ^ 822129 = (96010094947 : ZMod 188576692739) := sq8_mod 1 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (2 : ZMod 188576692739) ^ 6577033 = (169341006729 : ZMod 188576692739) := sq8_mod 1 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (2 : ZMod 188576692739) ^ 52616264 = (78205649328 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (2 : ZMod 188576692739) ^ 420930117 = (86874917787 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (2 : ZMod 188576692739) ^ 3367440941 = (142450577111 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (2 : ZMod 188576692739) ^ 26939527534 = (109592028444 : ZMod 188576692739) := sq8_mod 6 (by norm_num1) hq1_10 (by norm_num1)
  have hne1 : (2 : ZMod 188576692739) ^ 26939527534 ≠ 1 := zmod_pow_ne_one hq1_11 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 188576692739) ^ 1 = (2 : ZMod 188576692739) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 188576692739) ^ 11 = (2048 : ZMod 188576692739) := sq8_mod 3 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 188576692739) ^ 88 = (47597840622 : ZMod 188576692739) := sq8_mod 0 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 188576692739) ^ 708 = (50426379961 : ZMod 188576692739) := sq8_mod 4 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 188576692739) ^ 5671 = (136807488500 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (2 : ZMod 188576692739) ^ 45375 = (50265413738 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (2 : ZMod 188576692739) ^ 363004 = (136282790353 : ZMod 188576692739) := sq8_mod 4 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (2 : ZMod 188576692739) ^ 2904039 = (9848612013 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (2 : ZMod 188576692739) ^ 23232314 = (65943126899 : ZMod 188576692739) := sq8_mod 2 (by norm_num1) hq2_7 (by norm_num1)
  have hne2 : (2 : ZMod 188576692739) ^ 23232314 ≠ 1 := zmod_pow_ne_one hq2_8 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 188576692739) ^ 3 = (8 : ZMod 188576692739) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 188576692739) ^ 27 = (134217728 : ZMod 188576692739) := sq8_mod 3 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 188576692739) ^ 221 = (52792871577 : ZMod 188576692739) := sq8_mod 5 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (2 : ZMod 188576692739) ^ 1775 = (85141824996 : ZMod 188576692739) := sq8_mod 7 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (2 : ZMod 188576692739) ^ 14204 = (14470703544 : ZMod 188576692739) := sq8_mod 4 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (2 : ZMod 188576692739) ^ 113638 = (103617900782 : ZMod 188576692739) := sq8_mod 6 (by norm_num1) hq3_4 (by norm_num1)
  have hne3 : (2 : ZMod 188576692739) ^ 113638 ≠ 1 := zmod_pow_ne_one hq3_5 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 188576692739 2 [2, 7, 8117, 1659451] (by decide) (by simpa using hf_12)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime1659451
private theorem prime282036185771 : Nat.Prime 282036185771 := by
  have hf_0 : (2 : ZMod 282036185771) ^ 4 = (16 : ZMod 282036185771) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 282036185771) ^ 32 = (4294967296 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 282036185771) ^ 262 = (53530680298 : ZMod 282036185771) := sq8_mod 6 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 282036185771) ^ 2101 = (196362787850 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 282036185771) ^ 16810 = (272343006504 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 282036185771) ^ 134485 = (69711713113 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 282036185771) ^ 1075882 = (210122346673 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 282036185771) ^ 8607061 = (23507827942 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 282036185771) ^ 68856490 = (222948172343 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (2 : ZMod 282036185771) ^ 550851925 = (102903181304 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (2 : ZMod 282036185771) ^ 4406815402 = (239731712820 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (2 : ZMod 282036185771) ^ 35254523221 = (275612445893 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (2 : ZMod 282036185771) ^ 282036185770 = (1 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hf_11 (by norm_num1)
  have hq0_0 : (2 : ZMod 282036185771) ^ 2 = (4 : ZMod 282036185771) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 282036185771) ^ 16 = (65536 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 282036185771) ^ 131 = (109196238293 : ZMod 282036185771) := sq8_mod 3 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 282036185771) ^ 1050 = (220651288192 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 282036185771) ^ 8405 = (20627823586 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 282036185771) ^ 67242 = (246839442699 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 282036185771) ^ 537941 = (3227001914 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 282036185771) ^ 4303530 = (37251080152 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 282036185771) ^ 34428245 = (263585797740 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (2 : ZMod 282036185771) ^ 275425962 = (72818399483 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (2 : ZMod 282036185771) ^ 2203407701 = (100603511269 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (2 : ZMod 282036185771) ^ 17627261610 = (25573440380 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (2 : ZMod 282036185771) ^ 141018092885 = (282036185770 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq0_11 (by norm_num1)
  have hne0 : (2 : ZMod 282036185771) ^ 141018092885 ≠ 1 := zmod_pow_ne_one hq0_12 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 282036185771) ^ 6 = (64 : ZMod 282036185771) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 282036185771) ^ 52 = (45812979168 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 282036185771) ^ 420 = (252567702388 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 282036185771) ^ 3362 = (97939514008 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 282036185771) ^ 26897 = (101544678772 : ZMod 282036185771) := sq8_mod 1 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 282036185771) ^ 215176 = (227147717169 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 282036185771) ^ 1721412 = (58516646561 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (2 : ZMod 282036185771) ^ 13771298 = (70662702016 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (2 : ZMod 282036185771) ^ 110170385 = (194662593435 : ZMod 282036185771) := sq8_mod 1 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (2 : ZMod 282036185771) ^ 881363080 = (595824412 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (2 : ZMod 282036185771) ^ 7050904644 = (126343236220 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (2 : ZMod 282036185771) ^ 56407237154 = (223141273221 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq1_10 (by norm_num1)
  have hne1 : (2 : ZMod 282036185771) ^ 56407237154 ≠ 1 := zmod_pow_ne_one hq1_11 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 282036185771) ^ 5 = (32 : ZMod 282036185771) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 282036185771) ^ 44 = (105942526614 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 282036185771) ^ 357 = (28723381116 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 282036185771) ^ 2861 = (156715304355 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 282036185771) ^ 22891 = (182853367550 : ZMod 282036185771) := sq8_mod 3 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (2 : ZMod 282036185771) ^ 183128 = (136590875764 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (2 : ZMod 282036185771) ^ 1465031 = (42339941651 : ZMod 282036185771) := sq8_mod 7 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (2 : ZMod 282036185771) ^ 11720253 = (222142090182 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (2 : ZMod 282036185771) ^ 93762029 = (198105870097 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (2 : ZMod 282036185771) ^ 750096238 = (13226452808 : ZMod 282036185771) := sq8_mod 6 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (2 : ZMod 282036185771) ^ 6000769910 = (47336364120 : ZMod 282036185771) := sq8_mod 6 (by norm_num1) hq2_9 (by norm_num1)
  have hne2 : (2 : ZMod 282036185771) ^ 6000769910 ≠ 1 := zmod_pow_ne_one hq2_10 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 282036185771) ^ 3 = (8 : ZMod 282036185771) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 282036185771) ^ 31 = (2147483648 : ZMod 282036185771) := sq8_mod 7 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 282036185771) ^ 250 = (216084736726 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (2 : ZMod 282036185771) ^ 2007 = (59624450272 : ZMod 282036185771) := sq8_mod 7 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (2 : ZMod 282036185771) ^ 16057 = (105676266655 : ZMod 282036185771) := sq8_mod 1 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (2 : ZMod 282036185771) ^ 128463 = (143017850664 : ZMod 282036185771) := sq8_mod 7 (by norm_num1) hq3_4 (by norm_num1)
  have hq3_6 : (2 : ZMod 282036185771) ^ 1027708 = (17899888766 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq3_5 (by norm_num1)
  have hq3_7 : (2 : ZMod 282036185771) ^ 8221670 = (170773219454 : ZMod 282036185771) := sq8_mod 6 (by norm_num1) hq3_6 (by norm_num1)
  have hq3_8 : (2 : ZMod 282036185771) ^ 65773364 = (35980421867 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq3_7 (by norm_num1)
  have hq3_9 : (2 : ZMod 282036185771) ^ 526186913 = (44684222168 : ZMod 282036185771) := sq8_mod 1 (by norm_num1) hq3_8 (by norm_num1)
  have hq3_10 : (2 : ZMod 282036185771) ^ 4209495310 = (132739497767 : ZMod 282036185771) := sq8_mod 6 (by norm_num1) hq3_9 (by norm_num1)
  have hne3 : (2 : ZMod 282036185771) ^ 4209495310 ≠ 1 := zmod_pow_ne_one hq3_10 (by norm_num1) (by norm_num1)
  have hq4_0 : (2 : ZMod 282036185771) ^ 1 = (2 : ZMod 282036185771) := zmod_pow_small (by norm_num1)
  have hq4_1 : (2 : ZMod 282036185771) ^ 9 = (512 : ZMod 282036185771) := sq8_mod 1 (by norm_num1) hq4_0 (by norm_num1)
  have hq4_2 : (2 : ZMod 282036185771) ^ 74 = (52120990604 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq4_1 (by norm_num1)
  have hq4_3 : (2 : ZMod 282036185771) ^ 597 = (166782175515 : ZMod 282036185771) := sq8_mod 5 (by norm_num1) hq4_2 (by norm_num1)
  have hq4_4 : (2 : ZMod 282036185771) ^ 4779 = (50220907691 : ZMod 282036185771) := sq8_mod 3 (by norm_num1) hq4_3 (by norm_num1)
  have hq4_5 : (2 : ZMod 282036185771) ^ 38232 = (184291057604 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hq4_4 (by norm_num1)
  have hq4_6 : (2 : ZMod 282036185771) ^ 305858 = (192772657435 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq4_5 (by norm_num1)
  have hq4_7 : (2 : ZMod 282036185771) ^ 2446871 = (193379657616 : ZMod 282036185771) := sq8_mod 7 (by norm_num1) hq4_6 (by norm_num1)
  have hq4_8 : (2 : ZMod 282036185771) ^ 19574971 = (167154009457 : ZMod 282036185771) := sq8_mod 3 (by norm_num1) hq4_7 (by norm_num1)
  have hq4_9 : (2 : ZMod 282036185771) ^ 156599770 = (214956696702 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq4_8 (by norm_num1)
  have hne4 : (2 : ZMod 282036185771) ^ 156599770 ≠ 1 := zmod_pow_ne_one hq4_9 (by norm_num1) (by norm_num1)
  have hq5_0 : (2 : ZMod 282036185771) ^ 3 = (8 : ZMod 282036185771) := zmod_pow_small (by norm_num1)
  have hq5_1 : (2 : ZMod 282036185771) ^ 27 = (134217728 : ZMod 282036185771) := sq8_mod 3 (by norm_num1) hq5_0 (by norm_num1)
  have hq5_2 : (2 : ZMod 282036185771) ^ 216 = (216219868428 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hq5_1 (by norm_num1)
  have hq5_3 : (2 : ZMod 282036185771) ^ 1730 = (26763765059 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq5_2 (by norm_num1)
  have hq5_4 : (2 : ZMod 282036185771) ^ 13846 = (22054199764 : ZMod 282036185771) := sq8_mod 6 (by norm_num1) hq5_3 (by norm_num1)
  have hq5_5 : (2 : ZMod 282036185771) ^ 110768 = (38026830553 : ZMod 282036185771) := sq8_mod 0 (by norm_num1) hq5_4 (by norm_num1)
  have hq5_6 : (2 : ZMod 282036185771) ^ 886148 = (147552251259 : ZMod 282036185771) := sq8_mod 4 (by norm_num1) hq5_5 (by norm_num1)
  have hq5_7 : (2 : ZMod 282036185771) ^ 7089186 = (134829065659 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq5_6 (by norm_num1)
  have hq5_8 : (2 : ZMod 282036185771) ^ 56713490 = (36511686600 : ZMod 282036185771) := sq8_mod 2 (by norm_num1) hq5_7 (by norm_num1)
  have hne5 : (2 : ZMod 282036185771) ^ 56713490 ≠ 1 := zmod_pow_ne_one hq5_8 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 282036185771 2 [2, 5, 47, 67, 1801, 4973] (by decide) (by simpa using hf_12)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
    · exact hne5
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime290295738263 : Nat.Prime 290295738263 := by
  have hf_0 : (5 : ZMod 290295738263) ^ 4 = (625 : ZMod 290295738263) := zmod_pow_small (by norm_num1)
  have hf_1 : (5 : ZMod 290295738263) ^ 33 = (128348233486 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (5 : ZMod 290295738263) ^ 270 = (3723850772 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (5 : ZMod 290295738263) ^ 2162 = (68941437138 : ZMod 290295738263) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (5 : ZMod 290295738263) ^ 17302 = (190289322905 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (5 : ZMod 290295738263) ^ 138423 = (14085073268 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (5 : ZMod 290295738263) ^ 1107390 = (164684343285 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (5 : ZMod 290295738263) ^ 8859122 = (276762340215 : ZMod 290295738263) := sq8_mod 2 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (5 : ZMod 290295738263) ^ 70872982 = (199781950609 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (5 : ZMod 290295738263) ^ 566983863 = (119639794713 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (5 : ZMod 290295738263) ^ 4535870910 = (4303125632 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (5 : ZMod 290295738263) ^ 36286967282 = (83787731867 : ZMod 290295738263) := sq8_mod 2 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (5 : ZMod 290295738263) ^ 290295738262 = (1 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hf_11 (by norm_num1)
  have hq0_0 : (5 : ZMod 290295738263) ^ 2 = (25 : ZMod 290295738263) := zmod_pow_small (by norm_num1)
  have hq0_1 : (5 : ZMod 290295738263) ^ 16 = (152587890625 : ZMod 290295738263) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (5 : ZMod 290295738263) ^ 135 = (210202988870 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (5 : ZMod 290295738263) ^ 1081 = (240423999616 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (5 : ZMod 290295738263) ^ 8651 = (129028702914 : ZMod 290295738263) := sq8_mod 3 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (5 : ZMod 290295738263) ^ 69211 = (197438005784 : ZMod 290295738263) := sq8_mod 3 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (5 : ZMod 290295738263) ^ 553695 = (115063433641 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (5 : ZMod 290295738263) ^ 4429561 = (166840808460 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (5 : ZMod 290295738263) ^ 35436491 = (13119547991 : ZMod 290295738263) := sq8_mod 3 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (5 : ZMod 290295738263) ^ 283491931 = (215240409771 : ZMod 290295738263) := sq8_mod 3 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (5 : ZMod 290295738263) ^ 2267935455 = (261023591512 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (5 : ZMod 290295738263) ^ 18143483641 = (257618108087 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (5 : ZMod 290295738263) ^ 145147869131 = (290295738262 : ZMod 290295738263) := sq8_mod 3 (by norm_num1) hq0_11 (by norm_num1)
  have hne0 : (5 : ZMod 290295738263) ^ 145147869131 ≠ 1 := zmod_pow_ne_one hq0_12 (by norm_num1) (by norm_num1)
  have hq1_0 : (5 : ZMod 290295738263) ^ 2 = (25 : ZMod 290295738263) := zmod_pow_small (by norm_num1)
  have hq1_1 : (5 : ZMod 290295738263) ^ 16 = (152587890625 : ZMod 290295738263) := sq8_mod 0 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (5 : ZMod 290295738263) ^ 132 = (24905282972 : ZMod 290295738263) := sq8_mod 4 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (5 : ZMod 290295738263) ^ 1056 = (169706300 : ZMod 290295738263) := sq8_mod 0 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (5 : ZMod 290295738263) ^ 8453 = (31916345120 : ZMod 290295738263) := sq8_mod 5 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (5 : ZMod 290295738263) ^ 67626 = (177707865536 : ZMod 290295738263) := sq8_mod 2 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (5 : ZMod 290295738263) ^ 541015 = (27698849170 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (5 : ZMod 290295738263) ^ 4328121 = (148075534194 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (5 : ZMod 290295738263) ^ 34624968 = (165386825208 : ZMod 290295738263) := sq8_mod 0 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (5 : ZMod 290295738263) ^ 276999750 = (202165708784 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (5 : ZMod 290295738263) ^ 2215998002 = (154854870356 : ZMod 290295738263) := sq8_mod 2 (by norm_num1) hq1_9 (by norm_num1)
  have hne1 : (5 : ZMod 290295738263) ^ 2215998002 ≠ 1 := zmod_pow_ne_one hq1_10 (by norm_num1) (by norm_num1)
  have hq2_0 : (5 : ZMod 290295738263) ^ 2 = (25 : ZMod 290295738263) := zmod_pow_small (by norm_num1)
  have hq2_1 : (5 : ZMod 290295738263) ^ 17 = (182347976599 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (5 : ZMod 290295738263) ^ 138 = (148757165080 : ZMod 290295738263) := sq8_mod 2 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (5 : ZMod 290295738263) ^ 1110 = (285536909629 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (5 : ZMod 290295738263) ^ 8885 = (51848476176 : ZMod 290295738263) := sq8_mod 5 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (5 : ZMod 290295738263) ^ 71086 = (161943868677 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (5 : ZMod 290295738263) ^ 568689 = (223887769026 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (5 : ZMod 290295738263) ^ 4549519 = (138260193900 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (5 : ZMod 290295738263) ^ 36396155 = (8778180517 : ZMod 290295738263) := sq8_mod 3 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (5 : ZMod 290295738263) ^ 291169246 = (73469960068 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hq2_8 (by norm_num1)
  have hne2 : (5 : ZMod 290295738263) ^ 291169246 ≠ 1 := zmod_pow_ne_one hq2_9 (by norm_num1) (by norm_num1)
  have hq3_0 : (5 : ZMod 290295738263) ^ 7 = (78125 : ZMod 290295738263) := zmod_pow_small (by norm_num1)
  have hq3_1 : (5 : ZMod 290295738263) ^ 63 = (112047484660 : ZMod 290295738263) := sq8_mod 7 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (5 : ZMod 290295738263) ^ 510 = (15103747403 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (5 : ZMod 290295738263) ^ 4081 = (43282055336 : ZMod 290295738263) := sq8_mod 1 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (5 : ZMod 290295738263) ^ 32651 = (21822154071 : ZMod 290295738263) := sq8_mod 3 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (5 : ZMod 290295738263) ^ 261214 = (285149978088 : ZMod 290295738263) := sq8_mod 6 (by norm_num1) hq3_4 (by norm_num1)
  have hne3 : (5 : ZMod 290295738263) ^ 261214 ≠ 1 := zmod_pow_ne_one hq3_5 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 290295738263 5 [2, 131, 997, 1111333] (by decide) (by simpa using hf_12)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime1111333
private theorem prime548550209033 : Nat.Prime 548550209033 := by
  have hf_0 : (3 : ZMod 548550209033) ^ 7 = (2187 : ZMod 548550209033) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 548550209033) ^ 63 = (461655322317 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 548550209033) ^ 510 = (454651728439 : ZMod 548550209033) := sq8_mod 6 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 548550209033) ^ 4087 = (174779187227 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 548550209033) ^ 32696 = (29695065521 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 548550209033) ^ 261569 = (497715096613 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 548550209033) ^ 2092552 = (358789672201 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 548550209033) ^ 16740423 = (274818763434 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 548550209033) ^ 133923390 = (129309227744 : ZMod 548550209033) := sq8_mod 6 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 548550209033) ^ 1071387127 = (494127205031 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (3 : ZMod 548550209033) ^ 8571097016 = (16477918687 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (3 : ZMod 548550209033) ^ 68568776129 = (341409931527 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (3 : ZMod 548550209033) ^ 548550209032 = (1 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hf_11 (by norm_num1)
  have hq0_0 : (3 : ZMod 548550209033) ^ 3 = (27 : ZMod 548550209033) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 548550209033) ^ 31 = (5860912789 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 548550209033) ^ 255 = (177886601628 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 548550209033) ^ 2043 = (95181408719 : ZMod 548550209033) := sq8_mod 3 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 548550209033) ^ 16348 = (485627709223 : ZMod 548550209033) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 548550209033) ^ 130784 = (403637177764 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 548550209033) ^ 1046276 = (314023264360 : ZMod 548550209033) := sq8_mod 4 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 548550209033) ^ 8370211 = (374597852655 : ZMod 548550209033) := sq8_mod 3 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 548550209033) ^ 66961695 = (214227631102 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 548550209033) ^ 535693563 = (400949044175 : ZMod 548550209033) := sq8_mod 3 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (3 : ZMod 548550209033) ^ 4285548508 = (426974862816 : ZMod 548550209033) := sq8_mod 4 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (3 : ZMod 548550209033) ^ 34284388064 = (9415328810 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (3 : ZMod 548550209033) ^ 274275104516 = (548550209032 : ZMod 548550209033) := sq8_mod 4 (by norm_num1) hq0_11 (by norm_num1)
  have hne0 : (3 : ZMod 548550209033) ^ 274275104516 ≠ 1 := zmod_pow_ne_one hq0_12 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 548550209033) ^ 1 = (3 : ZMod 548550209033) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 548550209033) ^ 9 = (19683 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 548550209033) ^ 72 = (27496533866 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 548550209033) ^ 583 = (325777988925 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 548550209033) ^ 4670 = (115615608100 : ZMod 548550209033) := sq8_mod 6 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 548550209033) ^ 37367 = (496832359832 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 548550209033) ^ 298936 = (38219287628 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 548550209033) ^ 2391489 = (520112677815 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 548550209033) ^ 19131912 = (259577583198 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 548550209033) ^ 153055303 = (176426257120 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (3 : ZMod 548550209033) ^ 1224442430 = (420688445185 : ZMod 548550209033) := sq8_mod 6 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (3 : ZMod 548550209033) ^ 9795539447 = (344675337662 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq1_10 (by norm_num1)
  have hq1_12 : (3 : ZMod 548550209033) ^ 78364315576 = (101499891601 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq1_11 (by norm_num1)
  have hne1 : (3 : ZMod 548550209033) ^ 78364315576 ≠ 1 := zmod_pow_ne_one hq1_12 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 548550209033) ^ 1 = (3 : ZMod 548550209033) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 548550209033) ^ 9 = (19683 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 548550209033) ^ 77 = (99055221042 : ZMod 548550209033) := sq8_mod 5 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 548550209033) ^ 616 = (342330443923 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (3 : ZMod 548550209033) ^ 4935 = (142450537537 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (3 : ZMod 548550209033) ^ 39482 = (357444972458 : ZMod 548550209033) := sq8_mod 2 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (3 : ZMod 548550209033) ^ 315857 = (363129395072 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (3 : ZMod 548550209033) ^ 2526856 = (320664524408 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (3 : ZMod 548550209033) ^ 20214851 = (226812597481 : ZMod 548550209033) := sq8_mod 3 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (3 : ZMod 548550209033) ^ 161718811 = (469575275193 : ZMod 548550209033) := sq8_mod 3 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (3 : ZMod 548550209033) ^ 1293750493 = (350026101088 : ZMod 548550209033) := sq8_mod 5 (by norm_num1) hq2_9 (by norm_num1)
  have hq2_11 : (3 : ZMod 548550209033) ^ 10350003944 = (464873849328 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq2_10 (by norm_num1)
  have hne2 : (3 : ZMod 548550209033) ^ 10350003944 ≠ 1 := zmod_pow_ne_one hq2_11 (by norm_num1) (by norm_num1)
  have hq3_0 : (3 : ZMod 548550209033) ^ 3 = (27 : ZMod 548550209033) := zmod_pow_small (by norm_num1)
  have hq3_1 : (3 : ZMod 548550209033) ^ 26 = (347664992197 : ZMod 548550209033) := sq8_mod 2 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (3 : ZMod 548550209033) ^ 208 = (441553984705 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (3 : ZMod 548550209033) ^ 1666 = (485980694144 : ZMod 548550209033) := sq8_mod 2 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (3 : ZMod 548550209033) ^ 13328 = (230933187896 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (3 : ZMod 548550209033) ^ 106626 = (414504453570 : ZMod 548550209033) := sq8_mod 2 (by norm_num1) hq3_4 (by norm_num1)
  have hq3_6 : (3 : ZMod 548550209033) ^ 853015 = (92021147725 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq3_5 (by norm_num1)
  have hq3_7 : (3 : ZMod 548550209033) ^ 6824121 = (510423771589 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hq3_6 (by norm_num1)
  have hq3_8 : (3 : ZMod 548550209033) ^ 54592974 = (186941881239 : ZMod 548550209033) := sq8_mod 6 (by norm_num1) hq3_7 (by norm_num1)
  have hq3_9 : (3 : ZMod 548550209033) ^ 436743797 = (400644609117 : ZMod 548550209033) := sq8_mod 5 (by norm_num1) hq3_8 (by norm_num1)
  have hq3_10 : (3 : ZMod 548550209033) ^ 3493950376 = (179467895321 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq3_9 (by norm_num1)
  have hne3 : (3 : ZMod 548550209033) ^ 3493950376 ≠ 1 := zmod_pow_ne_one hq3_10 (by norm_num1) (by norm_num1)
  have hq4_0 : (3 : ZMod 548550209033) ^ 1 = (3 : ZMod 548550209033) := zmod_pow_small (by norm_num1)
  have hq4_1 : (3 : ZMod 548550209033) ^ 14 = (4782969 : ZMod 548550209033) := sq8_mod 6 (by norm_num1) hq4_0 (by norm_num1)
  have hq4_2 : (3 : ZMod 548550209033) ^ 113 = (407841297438 : ZMod 548550209033) := sq8_mod 1 (by norm_num1) hq4_1 (by norm_num1)
  have hq4_3 : (3 : ZMod 548550209033) ^ 910 = (198061320115 : ZMod 548550209033) := sq8_mod 6 (by norm_num1) hq4_2 (by norm_num1)
  have hq4_4 : (3 : ZMod 548550209033) ^ 7280 = (1121898497 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq4_3 (by norm_num1)
  have hq4_5 : (3 : ZMod 548550209033) ^ 58247 = (435663351890 : ZMod 548550209033) := sq8_mod 7 (by norm_num1) hq4_4 (by norm_num1)
  have hq4_6 : (3 : ZMod 548550209033) ^ 465976 = (46235932473 : ZMod 548550209033) := sq8_mod 0 (by norm_num1) hq4_5 (by norm_num1)
  have hne4 : (3 : ZMod 548550209033) ^ 465976 ≠ 1 := zmod_pow_ne_one hq4_6 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 548550209033 3 [2, 2, 2, 7, 53, 157, 1177207] (by decide) (by simpa using hf_12)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime1177207
private theorem prime1057516391993 : Nat.Prime 1057516391993 := by
  have hf_0 : (3 : ZMod 1057516391993) ^ 1 = (3 : ZMod 1057516391993) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 1057516391993) ^ 15 = (14348907 : ZMod 1057516391993) := sq8_mod 7 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 1057516391993) ^ 123 = (395473693492 : ZMod 1057516391993) := sq8_mod 3 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 1057516391993) ^ 984 = (384720509663 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 1057516391993) ^ 7879 = (913069609816 : ZMod 1057516391993) := sq8_mod 7 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 1057516391993) ^ 63032 = (137583201005 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 1057516391993) ^ 504263 = (211131666476 : ZMod 1057516391993) := sq8_mod 7 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 1057516391993) ^ 4034104 = (778284004174 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 1057516391993) ^ 32272839 = (934054888238 : ZMod 1057516391993) := sq8_mod 7 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 1057516391993) ^ 258182712 = (958897275344 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (3 : ZMod 1057516391993) ^ 2065461703 = (176335603456 : ZMod 1057516391993) := sq8_mod 7 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (3 : ZMod 1057516391993) ^ 16523693624 = (786077736154 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (3 : ZMod 1057516391993) ^ 132189548999 = (891095534187 : ZMod 1057516391993) := sq8_mod 7 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (3 : ZMod 1057516391993) ^ 1057516391992 = (1 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hf_12 (by norm_num1)
  have hq0_0 : (3 : ZMod 1057516391993) ^ 7 = (2187 : ZMod 1057516391993) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 1057516391993) ^ 61 = (681032577378 : ZMod 1057516391993) := sq8_mod 5 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 1057516391993) ^ 492 = (881694466161 : ZMod 1057516391993) := sq8_mod 4 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 1057516391993) ^ 3939 = (118661886046 : ZMod 1057516391993) := sq8_mod 3 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 1057516391993) ^ 31516 = (797134805357 : ZMod 1057516391993) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 1057516391993) ^ 252131 = (237366339148 : ZMod 1057516391993) := sq8_mod 3 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 1057516391993) ^ 2017052 = (229189341633 : ZMod 1057516391993) := sq8_mod 4 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 1057516391993) ^ 16136419 = (272262378799 : ZMod 1057516391993) := sq8_mod 3 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 1057516391993) ^ 129091356 = (761151717243 : ZMod 1057516391993) := sq8_mod 4 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 1057516391993) ^ 1032730851 = (840089925485 : ZMod 1057516391993) := sq8_mod 3 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (3 : ZMod 1057516391993) ^ 8261846812 = (730556812240 : ZMod 1057516391993) := sq8_mod 4 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (3 : ZMod 1057516391993) ^ 66094774499 = (48438479420 : ZMod 1057516391993) := sq8_mod 3 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (3 : ZMod 1057516391993) ^ 528758195996 = (1057516391992 : ZMod 1057516391993) := sq8_mod 4 (by norm_num1) hq0_11 (by norm_num1)
  have hne0 : (3 : ZMod 1057516391993) ^ 528758195996 ≠ 1 := zmod_pow_ne_one hq0_12 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 1057516391993) ^ 5 = (243 : ZMod 1057516391993) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 1057516391993) ^ 40 = (169624059825 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 1057516391993) ^ 326 = (449168164921 : ZMod 1057516391993) := sq8_mod 6 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 1057516391993) ^ 2612 = (107534736757 : ZMod 1057516391993) := sq8_mod 4 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 1057516391993) ^ 20902 = (171731031470 : ZMod 1057516391993) := sq8_mod 6 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 1057516391993) ^ 167216 = (800756372287 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 1057516391993) ^ 1337734 = (845796869409 : ZMod 1057516391993) := sq8_mod 6 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 1057516391993) ^ 10701874 = (681797145826 : ZMod 1057516391993) := sq8_mod 2 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 1057516391993) ^ 85614992 = (707617783372 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 1057516391993) ^ 684919943 = (943418592992 : ZMod 1057516391993) := sq8_mod 7 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (3 : ZMod 1057516391993) ^ 5479359544 = (623547490515 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hq1_9 (by norm_num1)
  have hne1 : (3 : ZMod 1057516391993) ^ 5479359544 ≠ 1 := zmod_pow_ne_one hq1_10 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 1057516391993) ^ 3 = (27 : ZMod 1057516391993) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 1057516391993) ^ 24 = (282429536481 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 1057516391993) ^ 193 = (996610132999 : ZMod 1057516391993) := sq8_mod 1 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 1057516391993) ^ 1544 = (898647973430 : ZMod 1057516391993) := sq8_mod 0 (by norm_num1) hq2_2 (by norm_num1)
  have hne2 : (3 : ZMod 1057516391993) ^ 1544 ≠ 1 := zmod_pow_ne_one hq2_3 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1057516391993 3 [2, 2, 2, 193, 684919943] (by decide) (by simpa using hf_13)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne0
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime684919943
private theorem prime1128144743083 : Nat.Prime 1128144743083 := by
  have hf_0 : (3 : ZMod 1128144743083) ^ 2 = (9 : ZMod 1128144743083) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 1128144743083) ^ 16 = (43046721 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 1128144743083) ^ 131 = (452080651625 : ZMod 1128144743083) := sq8_mod 3 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 1128144743083) ^ 1050 = (561175583585 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 1128144743083) ^ 8405 = (491679588139 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 1128144743083) ^ 67242 = (463058687170 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 1128144743083) ^ 537941 = (618532938487 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 1128144743083) ^ 4303530 = (794376476517 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 1128144743083) ^ 34428245 = (536410235034 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 1128144743083) ^ 275425962 = (280231442047 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (3 : ZMod 1128144743083) ^ 2203407701 = (110087510810 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (3 : ZMod 1128144743083) ^ 17627261610 = (695436287977 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (3 : ZMod 1128144743083) ^ 141018092885 = (313931558117 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (3 : ZMod 1128144743083) ^ 1128144743082 = (1 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hf_12 (by norm_num1)
  have hq0_0 : (3 : ZMod 1128144743083) ^ 1 = (3 : ZMod 1128144743083) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 1128144743083) ^ 8 = (6561 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 1128144743083) ^ 65 = (284171001352 : ZMod 1128144743083) := sq8_mod 1 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 1128144743083) ^ 525 = (1091494092509 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 1128144743083) ^ 4202 = (853457074837 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 1128144743083) ^ 33621 = (708248950347 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 1128144743083) ^ 268970 = (431688406446 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 1128144743083) ^ 2151765 = (39943232043 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 1128144743083) ^ 17214122 = (960908707690 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 1128144743083) ^ 137712981 = (1061904747052 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (3 : ZMod 1128144743083) ^ 1101703850 = (181884095177 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (3 : ZMod 1128144743083) ^ 8813630805 = (979475834337 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (3 : ZMod 1128144743083) ^ 70509046442 = (205269081491 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq0_11 (by norm_num1)
  have hq0_13 : (3 : ZMod 1128144743083) ^ 564072371541 = (1128144743082 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq0_12 (by norm_num1)
  have hne0 : (3 : ZMod 1128144743083) ^ 564072371541 ≠ 1 := zmod_pow_ne_one hq0_13 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 1128144743083) ^ 5 = (243 : ZMod 1128144743083) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 1128144743083) ^ 43 = (1075093800831 : ZMod 1128144743083) := sq8_mod 3 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 1128144743083) ^ 350 = (254050492044 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 1128144743083) ^ 2801 = (956984726740 : ZMod 1128144743083) := sq8_mod 1 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 1128144743083) ^ 22414 = (25019246115 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 1128144743083) ^ 179313 = (846101286163 : ZMod 1128144743083) := sq8_mod 1 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 1128144743083) ^ 1434510 = (33328563985 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 1128144743083) ^ 11476081 = (145174550501 : ZMod 1128144743083) := sq8_mod 1 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 1128144743083) ^ 91808654 = (49937385596 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 1128144743083) ^ 734469233 = (207233722640 : ZMod 1128144743083) := sq8_mod 1 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (3 : ZMod 1128144743083) ^ 5875753870 = (1074572528324 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (3 : ZMod 1128144743083) ^ 47006030961 = (311309425467 : ZMod 1128144743083) := sq8_mod 1 (by norm_num1) hq1_10 (by norm_num1)
  have hq1_12 : (3 : ZMod 1128144743083) ^ 376048247694 = (24611675863 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq1_11 (by norm_num1)
  have hne1 : (3 : ZMod 1128144743083) ^ 376048247694 ≠ 1 := zmod_pow_ne_one hq1_12 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 1128144743083) ^ 2 = (9 : ZMod 1128144743083) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 1128144743083) ^ 18 = (387420489 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 1128144743083) ^ 150 = (531462053449 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 1128144743083) ^ 1200 = (619008838490 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (3 : ZMod 1128144743083) ^ 9606 = (735366588599 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (3 : ZMod 1128144743083) ^ 76848 = (443681586008 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (3 : ZMod 1128144743083) ^ 614790 = (310628340963 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (3 : ZMod 1128144743083) ^ 4918320 = (478313397558 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (3 : ZMod 1128144743083) ^ 39346566 = (284146384900 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (3 : ZMod 1128144743083) ^ 314772528 = (1025081866721 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (3 : ZMod 1128144743083) ^ 2518180230 = (434046392637 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq2_9 (by norm_num1)
  have hq2_11 : (3 : ZMod 1128144743083) ^ 20145441840 = (989564443584 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq2_10 (by norm_num1)
  have hq2_12 : (3 : ZMod 1128144743083) ^ 161163534726 = (925794971897 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq2_11 (by norm_num1)
  have hne2 : (3 : ZMod 1128144743083) ^ 161163534726 ≠ 1 := zmod_pow_ne_one hq2_12 (by norm_num1) (by norm_num1)
  have hq3_0 : (3 : ZMod 1128144743083) ^ 4 = (81 : ZMod 1128144743083) := zmod_pow_small (by norm_num1)
  have hq3_1 : (3 : ZMod 1128144743083) ^ 36 = (617953521386 : ZMod 1128144743083) := sq8_mod 4 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (3 : ZMod 1128144743083) ^ 293 = (97884799409 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (3 : ZMod 1128144743083) ^ 2349 = (358182456187 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (3 : ZMod 1128144743083) ^ 18792 = (161036795560 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (3 : ZMod 1128144743083) ^ 150341 = (550683999369 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq3_4 (by norm_num1)
  have hq3_6 : (3 : ZMod 1128144743083) ^ 1202733 = (126458608960 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq3_5 (by norm_num1)
  have hq3_7 : (3 : ZMod 1128144743083) ^ 9621867 = (249426896073 : ZMod 1128144743083) := sq8_mod 3 (by norm_num1) hq3_6 (by norm_num1)
  have hq3_8 : (3 : ZMod 1128144743083) ^ 76974941 = (733657231727 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq3_7 (by norm_num1)
  have hq3_9 : (3 : ZMod 1128144743083) ^ 615799532 = (203668918152 : ZMod 1128144743083) := sq8_mod 4 (by norm_num1) hq3_8 (by norm_num1)
  have hq3_10 : (3 : ZMod 1128144743083) ^ 4926396258 = (962634668769 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq3_9 (by norm_num1)
  have hne3 : (3 : ZMod 1128144743083) ^ 4926396258 ≠ 1 := zmod_pow_ne_one hq3_10 (by norm_num1) (by norm_num1)
  have hq4_0 : (3 : ZMod 1128144743083) ^ 3 = (27 : ZMod 1128144743083) := zmod_pow_small (by norm_num1)
  have hq4_1 : (3 : ZMod 1128144743083) ^ 24 = (282429536481 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq4_0 (by norm_num1)
  have hq4_2 : (3 : ZMod 1128144743083) ^ 197 = (396171812890 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq4_1 (by norm_num1)
  have hq4_3 : (3 : ZMod 1128144743083) ^ 1576 = (858752484032 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq4_2 (by norm_num1)
  have hq4_4 : (3 : ZMod 1128144743083) ^ 12615 = (1057649961037 : ZMod 1128144743083) := sq8_mod 7 (by norm_num1) hq4_3 (by norm_num1)
  have hq4_5 : (3 : ZMod 1128144743083) ^ 100925 = (817238677279 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq4_4 (by norm_num1)
  have hq4_6 : (3 : ZMod 1128144743083) ^ 807404 = (640417940884 : ZMod 1128144743083) := sq8_mod 4 (by norm_num1) hq4_5 (by norm_num1)
  have hq4_7 : (3 : ZMod 1128144743083) ^ 6459238 = (483737111927 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq4_6 (by norm_num1)
  have hq4_8 : (3 : ZMod 1128144743083) ^ 51673907 = (149377590902 : ZMod 1128144743083) := sq8_mod 3 (by norm_num1) hq4_7 (by norm_num1)
  have hq4_9 : (3 : ZMod 1128144743083) ^ 413391258 = (895108623421 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq4_8 (by norm_num1)
  have hne4 : (3 : ZMod 1128144743083) ^ 413391258 ≠ 1 := zmod_pow_ne_one hq4_9 (by norm_num1) (by norm_num1)
  have hq5_0 : (3 : ZMod 1128144743083) ^ 4 = (81 : ZMod 1128144743083) := zmod_pow_small (by norm_num1)
  have hq5_1 : (3 : ZMod 1128144743083) ^ 37 = (725715821075 : ZMod 1128144743083) := sq8_mod 5 (by norm_num1) hq5_0 (by norm_num1)
  have hq5_2 : (3 : ZMod 1128144743083) ^ 300 = (854699864796 : ZMod 1128144743083) := sq8_mod 4 (by norm_num1) hq5_1 (by norm_num1)
  have hq5_3 : (3 : ZMod 1128144743083) ^ 2403 = (1110237733788 : ZMod 1128144743083) := sq8_mod 3 (by norm_num1) hq5_2 (by norm_num1)
  have hq5_4 : (3 : ZMod 1128144743083) ^ 19224 = (822075649044 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq5_3 (by norm_num1)
  have hq5_5 : (3 : ZMod 1128144743083) ^ 153794 = (1126927926503 : ZMod 1128144743083) := sq8_mod 2 (by norm_num1) hq5_4 (by norm_num1)
  have hq5_6 : (3 : ZMod 1128144743083) ^ 1230352 = (240034034022 : ZMod 1128144743083) := sq8_mod 0 (by norm_num1) hq5_5 (by norm_num1)
  have hq5_7 : (3 : ZMod 1128144743083) ^ 9842820 = (508288203583 : ZMod 1128144743083) := sq8_mod 4 (by norm_num1) hq5_6 (by norm_num1)
  have hq5_8 : (3 : ZMod 1128144743083) ^ 78742566 = (756927491582 : ZMod 1128144743083) := sq8_mod 6 (by norm_num1) hq5_7 (by norm_num1)
  have hne5 : (3 : ZMod 1128144743083) ^ 78742566 ≠ 1 := zmod_pow_ne_one hq5_8 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1128144743083 3 [2, 3, 3, 7, 229, 2729, 14327] (by decide) (by simpa using hf_13)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
    · exact hne5
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
private theorem prime1132916928967 : Nat.Prime 1132916928967 := by
  have hf_0 : (3 : ZMod 1132916928967) ^ 2 = (9 : ZMod 1132916928967) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 1132916928967) ^ 16 = (43046721 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 1132916928967) ^ 131 = (977718598579 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 1132916928967) ^ 1055 = (1009247831649 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 1132916928967) ^ 8440 = (1118805920182 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 1132916928967) ^ 67527 = (55410943534 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 1132916928967) ^ 540216 = (975190949351 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 1132916928967) ^ 4321735 = (18720773028 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 1132916928967) ^ 34573880 = (714691542311 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 1132916928967) ^ 276591047 = (239394124107 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (3 : ZMod 1132916928967) ^ 2212728376 = (176322416607 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (3 : ZMod 1132916928967) ^ 17701827015 = (668445938652 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (3 : ZMod 1132916928967) ^ 141614616120 = (621238030503 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (3 : ZMod 1132916928967) ^ 1132916928966 = (1 : ZMod 1132916928967) := sq8_mod 6 (by norm_num1) hf_12 (by norm_num1)
  have hq0_0 : (3 : ZMod 1132916928967) ^ 1 = (3 : ZMod 1132916928967) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 1132916928967) ^ 8 = (6561 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 1132916928967) ^ 65 = (88147249101 : ZMod 1132916928967) := sq8_mod 1 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 1132916928967) ^ 527 = (258007823855 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 1132916928967) ^ 4220 = (961558988356 : ZMod 1132916928967) := sq8_mod 4 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 1132916928967) ^ 33763 = (339931534424 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 1132916928967) ^ 270108 = (614950303372 : ZMod 1132916928967) := sq8_mod 4 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 1132916928967) ^ 2160867 = (656625479240 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 1132916928967) ^ 17286940 = (673425637158 : ZMod 1132916928967) := sq8_mod 4 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 1132916928967) ^ 138295523 = (614734775758 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (3 : ZMod 1132916928967) ^ 1106364188 = (705523149065 : ZMod 1132916928967) := sq8_mod 4 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (3 : ZMod 1132916928967) ^ 8850913507 = (552366746620 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (3 : ZMod 1132916928967) ^ 70807308060 = (916167694331 : ZMod 1132916928967) := sq8_mod 4 (by norm_num1) hq0_11 (by norm_num1)
  have hq0_13 : (3 : ZMod 1132916928967) ^ 566458464483 = (1132916928966 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hq0_12 (by norm_num1)
  have hne0 : (3 : ZMod 1132916928967) ^ 566458464483 ≠ 1 := zmod_pow_ne_one hq0_13 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 1132916928967) ^ 5 = (243 : ZMod 1132916928967) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 1132916928967) ^ 43 = (526421608208 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 1132916928967) ^ 351 = (762340634330 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 1132916928967) ^ 2813 = (777750387387 : ZMod 1132916928967) := sq8_mod 5 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 1132916928967) ^ 22509 = (531505287814 : ZMod 1132916928967) := sq8_mod 5 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 1132916928967) ^ 180072 = (1107820440006 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 1132916928967) ^ 1440578 = (81294560952 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 1132916928967) ^ 11524626 = (1021369753341 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 1132916928967) ^ 92197015 = (212875220486 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 1132916928967) ^ 737576125 = (644273310065 : ZMod 1132916928967) := sq8_mod 5 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (3 : ZMod 1132916928967) ^ 5900609005 = (281302569436 : ZMod 1132916928967) := sq8_mod 5 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (3 : ZMod 1132916928967) ^ 47204872040 = (667219066467 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hq1_10 (by norm_num1)
  have hq1_12 : (3 : ZMod 1132916928967) ^ 377638976322 = (1009354214345 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq1_11 (by norm_num1)
  have hne1 : (3 : ZMod 1132916928967) ^ 377638976322 ≠ 1 := zmod_pow_ne_one hq1_12 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 1132916928967) ^ 4 = (81 : ZMod 1132916928967) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 1132916928967) ^ 34 = (644505272329 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 1132916928967) ^ 272 = (825035367157 : ZMod 1132916928967) := sq8_mod 0 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 1132916928967) ^ 2178 = (5310954758 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (3 : ZMod 1132916928967) ^ 17426 = (128065046355 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (3 : ZMod 1132916928967) ^ 139410 = (1020281505107 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (3 : ZMod 1132916928967) ^ 1115286 = (59142309023 : ZMod 1132916928967) := sq8_mod 6 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (3 : ZMod 1132916928967) ^ 8922291 = (271950550463 : ZMod 1132916928967) := sq8_mod 3 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (3 : ZMod 1132916928967) ^ 71378334 = (968363155763 : ZMod 1132916928967) := sq8_mod 6 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (3 : ZMod 1132916928967) ^ 571026677 = (227857045273 : ZMod 1132916928967) := sq8_mod 5 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (3 : ZMod 1132916928967) ^ 4568213423 = (769663950406 : ZMod 1132916928967) := sq8_mod 7 (by norm_num1) hq2_9 (by norm_num1)
  have hq2_11 : (3 : ZMod 1132916928967) ^ 36545707386 = (666895414054 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq2_10 (by norm_num1)
  have hne2 : (3 : ZMod 1132916928967) ^ 36545707386 ≠ 1 := zmod_pow_ne_one hq2_11 (by norm_num1) (by norm_num1)
  have hq3_0 : (3 : ZMod 1132916928967) ^ 3 = (27 : ZMod 1132916928967) := zmod_pow_small (by norm_num1)
  have hq3_1 : (3 : ZMod 1132916928967) ^ 26 = (276031970395 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (3 : ZMod 1132916928967) ^ 209 = (1129767172545 : ZMod 1132916928967) := sq8_mod 1 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (3 : ZMod 1132916928967) ^ 1674 = (1070808307564 : ZMod 1132916928967) := sq8_mod 2 (by norm_num1) hq3_2 (by norm_num1)
  have hne3 : (3 : ZMod 1132916928967) ^ 1674 ≠ 1 := zmod_pow_ne_one hq3_3 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1132916928967 3 [2, 3, 3, 3, 31, 676772359] (by decide) (by simpa using hf_13)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime676772359
private theorem prime1699375393451 : Nat.Prime 1699375393451 := by
  have hf_0 : (6 : ZMod 1699375393451) ^ 3 = (216 : ZMod 1699375393451) := zmod_pow_small (by norm_num1)
  have hf_1 : (6 : ZMod 1699375393451) ^ 24 = (1033134439439 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (6 : ZMod 1699375393451) ^ 197 = (730945112280 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (6 : ZMod 1699375393451) ^ 1582 = (1532837194576 : ZMod 1699375393451) := sq8_mod 6 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (6 : ZMod 1699375393451) ^ 12661 = (264237383943 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (6 : ZMod 1699375393451) ^ 101290 = (1270682855823 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (6 : ZMod 1699375393451) ^ 810325 = (384460836063 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (6 : ZMod 1699375393451) ^ 6482602 = (722975435800 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (6 : ZMod 1699375393451) ^ 51860821 = (977202203542 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (6 : ZMod 1699375393451) ^ 414886570 = (113954895838 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (6 : ZMod 1699375393451) ^ 3319092565 = (837640293025 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (6 : ZMod 1699375393451) ^ 26552740522 = (898084594275 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (6 : ZMod 1699375393451) ^ 212421924181 = (109056225166 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (6 : ZMod 1699375393451) ^ 1699375393450 = (1 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hf_12 (by norm_num1)
  have hq0_0 : (6 : ZMod 1699375393451) ^ 1 = (6 : ZMod 1699375393451) := zmod_pow_small (by norm_num1)
  have hq0_1 : (6 : ZMod 1699375393451) ^ 12 = (2176782336 : ZMod 1699375393451) := sq8_mod 4 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (6 : ZMod 1699375393451) ^ 98 = (783061170092 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (6 : ZMod 1699375393451) ^ 791 = (1108785122916 : ZMod 1699375393451) := sq8_mod 7 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (6 : ZMod 1699375393451) ^ 6330 = (1438674416697 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (6 : ZMod 1699375393451) ^ 50645 = (705291240606 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (6 : ZMod 1699375393451) ^ 405162 = (42862054461 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (6 : ZMod 1699375393451) ^ 3241301 = (1309046635770 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (6 : ZMod 1699375393451) ^ 25930410 = (1585272133698 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (6 : ZMod 1699375393451) ^ 207443285 = (1523033821866 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (6 : ZMod 1699375393451) ^ 1659546282 = (277710408904 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (6 : ZMod 1699375393451) ^ 13276370261 = (427882323526 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (6 : ZMod 1699375393451) ^ 106210962090 = (1517575732747 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq0_11 (by norm_num1)
  have hq0_13 : (6 : ZMod 1699375393451) ^ 849687696725 = (1699375393450 : ZMod 1699375393451) := sq8_mod 5 (by norm_num1) hq0_12 (by norm_num1)
  have hne0 : (6 : ZMod 1699375393451) ^ 849687696725 ≠ 1 := zmod_pow_ne_one hq0_13 (by norm_num1) (by norm_num1)
  have hq1_0 : (6 : ZMod 1699375393451) ^ 4 = (1296 : ZMod 1699375393451) := zmod_pow_small (by norm_num1)
  have hq1_1 : (6 : ZMod 1699375393451) ^ 39 = (646384145816 : ZMod 1699375393451) := sq8_mod 7 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (6 : ZMod 1699375393451) ^ 316 = (97578312107 : ZMod 1699375393451) := sq8_mod 4 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (6 : ZMod 1699375393451) ^ 2532 = (1622603672815 : ZMod 1699375393451) := sq8_mod 4 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (6 : ZMod 1699375393451) ^ 20258 = (1193695754142 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (6 : ZMod 1699375393451) ^ 162065 = (423390507423 : ZMod 1699375393451) := sq8_mod 1 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (6 : ZMod 1699375393451) ^ 1296520 = (958918743959 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (6 : ZMod 1699375393451) ^ 10372164 = (1079620090220 : ZMod 1699375393451) := sq8_mod 4 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (6 : ZMod 1699375393451) ^ 82977314 = (792087443822 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (6 : ZMod 1699375393451) ^ 663818513 = (238778442083 : ZMod 1699375393451) := sq8_mod 1 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (6 : ZMod 1699375393451) ^ 5310548104 = (1386505731993 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (6 : ZMod 1699375393451) ^ 42484384836 = (1440290151621 : ZMod 1699375393451) := sq8_mod 4 (by norm_num1) hq1_10 (by norm_num1)
  have hq1_12 : (6 : ZMod 1699375393451) ^ 339875078690 = (1164936846573 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq1_11 (by norm_num1)
  have hne1 : (6 : ZMod 1699375393451) ^ 339875078690 ≠ 1 := zmod_pow_ne_one hq1_12 (by norm_num1) (by norm_num1)
  have hq2_0 : (6 : ZMod 1699375393451) ^ 3 = (216 : ZMod 1699375393451) := zmod_pow_small (by norm_num1)
  have hq2_1 : (6 : ZMod 1699375393451) ^ 28 = (1533798867007 : ZMod 1699375393451) := sq8_mod 4 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (6 : ZMod 1699375393451) ^ 226 = (580640400781 : ZMod 1699375393451) := sq8_mod 2 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (6 : ZMod 1699375393451) ^ 1808 = (1120508679170 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (6 : ZMod 1699375393451) ^ 14470 = (487383499795 : ZMod 1699375393451) := sq8_mod 6 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (6 : ZMod 1699375393451) ^ 115760 = (1515271329093 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (6 : ZMod 1699375393451) ^ 926086 = (1516281631276 : ZMod 1699375393451) := sq8_mod 6 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (6 : ZMod 1699375393451) ^ 7408688 = (72751044532 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (6 : ZMod 1699375393451) ^ 59269510 = (1638011796206 : ZMod 1699375393451) := sq8_mod 6 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (6 : ZMod 1699375393451) ^ 474156080 = (1387749096051 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (6 : ZMod 1699375393451) ^ 3793248646 = (1210331415538 : ZMod 1699375393451) := sq8_mod 6 (by norm_num1) hq2_9 (by norm_num1)
  have hq2_11 : (6 : ZMod 1699375393451) ^ 30345989168 = (1189624426031 : ZMod 1699375393451) := sq8_mod 0 (by norm_num1) hq2_10 (by norm_num1)
  have hq2_12 : (6 : ZMod 1699375393451) ^ 242767913350 = (746438738719 : ZMod 1699375393451) := sq8_mod 6 (by norm_num1) hq2_11 (by norm_num1)
  have hne2 : (6 : ZMod 1699375393451) ^ 242767913350 ≠ 1 := zmod_pow_ne_one hq2_12 (by norm_num1) (by norm_num1)
  have hq3_0 : (6 : ZMod 1699375393451) ^ 5 = (7776 : ZMod 1699375393451) := zmod_pow_small (by norm_num1)
  have hq3_1 : (6 : ZMod 1699375393451) ^ 43 = (1621159399644 : ZMod 1699375393451) := sq8_mod 3 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (6 : ZMod 1699375393451) ^ 350 = (125706858079 : ZMod 1699375393451) := sq8_mod 6 (by norm_num1) hq3_1 (by norm_num1)
  have hne3 : (6 : ZMod 1699375393451) ^ 350 ≠ 1 := zmod_pow_ne_one hq3_2 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 1699375393451 6 [2, 5, 5, 7, 4855358267] (by decide) (by simpa using hf_13)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime4855358267
private theorem prime3086649830059 : Nat.Prime 3086649830059 := by
  have hf_0 : (3 : ZMod 3086649830059) ^ 5 = (243 : ZMod 3086649830059) := zmod_pow_small (by norm_num1)
  have hf_1 : (3 : ZMod 3086649830059) ^ 44 = (1055075885530 : ZMod 3086649830059) := sq8_mod 4 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (3 : ZMod 3086649830059) ^ 359 = (534663755657 : ZMod 3086649830059) := sq8_mod 7 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (3 : ZMod 3086649830059) ^ 2874 = (2454790392917 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (3 : ZMod 3086649830059) ^ 22997 = (2620814846173 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (3 : ZMod 3086649830059) ^ 183978 = (1275466256229 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (3 : ZMod 3086649830059) ^ 1471829 = (2770399178743 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (3 : ZMod 3086649830059) ^ 11774634 = (1267182854232 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (3 : ZMod 3086649830059) ^ 94197077 = (1445551141092 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (3 : ZMod 3086649830059) ^ 753576618 = (1191624584582 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (3 : ZMod 3086649830059) ^ 6028612949 = (1157926383685 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (3 : ZMod 3086649830059) ^ 48228903594 = (721344147331 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (3 : ZMod 3086649830059) ^ 385831228757 = (1169108112225 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (3 : ZMod 3086649830059) ^ 3086649830058 = (1 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hf_12 (by norm_num1)
  have hq0_0 : (3 : ZMod 3086649830059) ^ 2 = (9 : ZMod 3086649830059) := zmod_pow_small (by norm_num1)
  have hq0_1 : (3 : ZMod 3086649830059) ^ 22 = (31381059609 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (3 : ZMod 3086649830059) ^ 179 = (1710744558007 : ZMod 3086649830059) := sq8_mod 3 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (3 : ZMod 3086649830059) ^ 1437 = (1179321475629 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (3 : ZMod 3086649830059) ^ 11498 = (2356411326333 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (3 : ZMod 3086649830059) ^ 91989 = (1221189078033 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (3 : ZMod 3086649830059) ^ 735914 = (1111991833790 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (3 : ZMod 3086649830059) ^ 5887317 = (2278325524211 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (3 : ZMod 3086649830059) ^ 47098538 = (1277298800306 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (3 : ZMod 3086649830059) ^ 376788309 = (88623311258 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (3 : ZMod 3086649830059) ^ 3014306474 = (885590221471 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (3 : ZMod 3086649830059) ^ 24114451797 = (2642348611774 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (3 : ZMod 3086649830059) ^ 192915614378 = (566143443832 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq0_11 (by norm_num1)
  have hq0_13 : (3 : ZMod 3086649830059) ^ 1543324915029 = (3086649830058 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hq0_12 (by norm_num1)
  have hne0 : (3 : ZMod 3086649830059) ^ 1543324915029 ≠ 1 := zmod_pow_ne_one hq0_13 (by norm_num1) (by norm_num1)
  have hq1_0 : (3 : ZMod 3086649830059) ^ 1 = (3 : ZMod 3086649830059) := zmod_pow_small (by norm_num1)
  have hq1_1 : (3 : ZMod 3086649830059) ^ 14 = (4782969 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (3 : ZMod 3086649830059) ^ 119 = (1705202254683 : ZMod 3086649830059) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (3 : ZMod 3086649830059) ^ 958 = (2829923395285 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (3 : ZMod 3086649830059) ^ 7665 = (2682211574358 : ZMod 3086649830059) := sq8_mod 1 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (3 : ZMod 3086649830059) ^ 61326 = (2766110444868 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (3 : ZMod 3086649830059) ^ 490609 = (714324034504 : ZMod 3086649830059) := sq8_mod 1 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (3 : ZMod 3086649830059) ^ 3924878 = (1927231604409 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (3 : ZMod 3086649830059) ^ 31399025 = (2204979313814 : ZMod 3086649830059) := sq8_mod 1 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (3 : ZMod 3086649830059) ^ 251192206 = (2225270335620 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (3 : ZMod 3086649830059) ^ 2009537649 = (3051839872339 : ZMod 3086649830059) := sq8_mod 1 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (3 : ZMod 3086649830059) ^ 16076301198 = (380687984247 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq1_10 (by norm_num1)
  have hq1_12 : (3 : ZMod 3086649830059) ^ 128610409585 = (1505627476973 : ZMod 3086649830059) := sq8_mod 1 (by norm_num1) hq1_11 (by norm_num1)
  have hq1_13 : (3 : ZMod 3086649830059) ^ 1028883276686 = (3018492932451 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq1_12 (by norm_num1)
  have hne1 : (3 : ZMod 3086649830059) ^ 1028883276686 ≠ 1 := zmod_pow_ne_one hq1_13 (by norm_num1) (by norm_num1)
  have hq2_0 : (3 : ZMod 3086649830059) ^ 4 = (81 : ZMod 3086649830059) := zmod_pow_small (by norm_num1)
  have hq2_1 : (3 : ZMod 3086649830059) ^ 32 = (1030290816441 : ZMod 3086649830059) := sq8_mod 0 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (3 : ZMod 3086649830059) ^ 262 = (2224854108104 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (3 : ZMod 3086649830059) ^ 2099 = (16378807931 : ZMod 3086649830059) := sq8_mod 3 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (3 : ZMod 3086649830059) ^ 16796 = (1310959197695 : ZMod 3086649830059) := sq8_mod 4 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (3 : ZMod 3086649830059) ^ 134375 = (382693723029 : ZMod 3086649830059) := sq8_mod 7 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (3 : ZMod 3086649830059) ^ 1075002 = (2876837080770 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (3 : ZMod 3086649830059) ^ 8600018 = (3082287557171 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (3 : ZMod 3086649830059) ^ 68800147 = (91862099107 : ZMod 3086649830059) := sq8_mod 3 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (3 : ZMod 3086649830059) ^ 550401182 = (1544958847861 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (3 : ZMod 3086649830059) ^ 4403209458 = (2857858350986 : ZMod 3086649830059) := sq8_mod 2 (by norm_num1) hq2_9 (by norm_num1)
  have hne2 : (3 : ZMod 3086649830059) ^ 4403209458 ≠ 1 := zmod_pow_ne_one hq2_10 (by norm_num1) (by norm_num1)
  have hq3_0 : (3 : ZMod 3086649830059) ^ 1 = (3 : ZMod 3086649830059) := zmod_pow_small (by norm_num1)
  have hq3_1 : (3 : ZMod 3086649830059) ^ 8 = (6561 : ZMod 3086649830059) := sq8_mod 0 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (3 : ZMod 3086649830059) ^ 65 = (1787098086370 : ZMod 3086649830059) := sq8_mod 1 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (3 : ZMod 3086649830059) ^ 525 = (1053337026357 : ZMod 3086649830059) := sq8_mod 5 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (3 : ZMod 3086649830059) ^ 4206 = (564195034678 : ZMod 3086649830059) := sq8_mod 6 (by norm_num1) hq3_3 (by norm_num1)
  have hne3 : (3 : ZMod 3086649830059) ^ 4206 ≠ 1 := zmod_pow_ne_one hq3_4 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 3086649830059 3 [2, 3, 701, 733868243] (by decide) (by simpa using hf_13)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime733868243
private theorem prime4134621850283 : Nat.Prime 4134621850283 := by
  have hf_0 : (2 : ZMod 4134621850283) ^ 7 = (128 : ZMod 4134621850283) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 4134621850283) ^ 60 = (2874764683841 : ZMod 4134621850283) := sq8_mod 4 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 4134621850283) ^ 481 = (615201151159 : ZMod 4134621850283) := sq8_mod 1 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 4134621850283) ^ 3850 = (3965189522117 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 4134621850283) ^ 30805 = (2120244380567 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 4134621850283) ^ 246442 = (1746491638492 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 4134621850283) ^ 1971541 = (2762861980205 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 4134621850283) ^ 15772330 = (1327833788095 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 4134621850283) ^ 126178645 = (3056490538955 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (2 : ZMod 4134621850283) ^ 1009429162 = (1325221648687 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (2 : ZMod 4134621850283) ^ 8075433301 = (3781356118196 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (2 : ZMod 4134621850283) ^ 64603466410 = (2037681454276 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (2 : ZMod 4134621850283) ^ 516827731285 = (120358692690 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (2 : ZMod 4134621850283) ^ 4134621850282 = (1 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hf_12 (by norm_num1)
  have hq0_0 : (2 : ZMod 4134621850283) ^ 3 = (8 : ZMod 4134621850283) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 4134621850283) ^ 30 = (1073741824 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 4134621850283) ^ 240 = (3539338334692 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 4134621850283) ^ 1925 = (2712997292326 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 4134621850283) ^ 15402 = (411436987528 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 4134621850283) ^ 123221 = (76846959913 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 4134621850283) ^ 985770 = (3138857982294 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 4134621850283) ^ 7886165 = (1025547812231 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 4134621850283) ^ 63089322 = (2938219179151 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (2 : ZMod 4134621850283) ^ 504714581 = (1720957782592 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (2 : ZMod 4134621850283) ^ 4037716650 = (3681448665595 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (2 : ZMod 4134621850283) ^ 32301733205 = (798607915669 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (2 : ZMod 4134621850283) ^ 258413865642 = (4082149564782 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq0_11 (by norm_num1)
  have hq0_13 : (2 : ZMod 4134621850283) ^ 2067310925141 = (4134621850282 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq0_12 (by norm_num1)
  have hne0 : (2 : ZMod 4134621850283) ^ 2067310925141 ≠ 1 := zmod_pow_ne_one hq0_13 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 4134621850283) ^ 1 = (2 : ZMod 4134621850283) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 4134621850283) ^ 8 = (256 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 4134621850283) ^ 68 = (4111691563205 : ZMod 4134621850283) := sq8_mod 4 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 4134621850283) ^ 550 = (3880479534531 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 4134621850283) ^ 4400 = (1332492924455 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 4134621850283) ^ 35206 = (2737565589413 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 4134621850283) ^ 281648 = (481326633897 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (2 : ZMod 4134621850283) ^ 2253190 = (1153899062104 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (2 : ZMod 4134621850283) ^ 18025520 = (2912861398549 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (2 : ZMod 4134621850283) ^ 144204166 = (4011465758818 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (2 : ZMod 4134621850283) ^ 1153633328 = (1615511906911 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (2 : ZMod 4134621850283) ^ 9229066630 = (1959135328673 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq1_10 (by norm_num1)
  have hq1_12 : (2 : ZMod 4134621850283) ^ 73832533040 = (3256525590095 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq1_11 (by norm_num1)
  have hq1_13 : (2 : ZMod 4134621850283) ^ 590660264326 = (3844959631469 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq1_12 (by norm_num1)
  have hne1 : (2 : ZMod 4134621850283) ^ 590660264326 ≠ 1 := zmod_pow_ne_one hq1_13 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 4134621850283) ^ 5 = (32 : ZMod 4134621850283) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 4134621850283) ^ 43 = (526849321642 : ZMod 4134621850283) := sq8_mod 3 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 4134621850283) ^ 350 = (3050903892819 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 4134621850283) ^ 2800 = (754015060696 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 4134621850283) ^ 22403 = (3495820911459 : ZMod 4134621850283) := sq8_mod 3 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (2 : ZMod 4134621850283) ^ 179231 = (720588845384 : ZMod 4134621850283) := sq8_mod 7 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (2 : ZMod 4134621850283) ^ 1433848 = (532056203279 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (2 : ZMod 4134621850283) ^ 11470785 = (2132453795133 : ZMod 4134621850283) := sq8_mod 1 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (2 : ZMod 4134621850283) ^ 91766287 = (880224319050 : ZMod 4134621850283) := sq8_mod 7 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (2 : ZMod 4134621850283) ^ 734130300 = (3965717544780 : ZMod 4134621850283) := sq8_mod 4 (by norm_num1) hq2_8 (by norm_num1)
  have hq2_10 : (2 : ZMod 4134621850283) ^ 5873042400 = (1169572633782 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq2_9 (by norm_num1)
  have hq2_11 : (2 : ZMod 4134621850283) ^ 46984339207 = (1584658439855 : ZMod 4134621850283) := sq8_mod 7 (by norm_num1) hq2_10 (by norm_num1)
  have hq2_12 : (2 : ZMod 4134621850283) ^ 375874713662 = (1865994453993 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq2_11 (by norm_num1)
  have hne2 : (2 : ZMod 4134621850283) ^ 375874713662 ≠ 1 := zmod_pow_ne_one hq2_12 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 4134621850283) ^ 2 = (4 : ZMod 4134621850283) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 4134621850283) ^ 16 = (65536 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 4134621850283) ^ 132 = (467133211967 : ZMod 4134621850283) := sq8_mod 4 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (2 : ZMod 4134621850283) ^ 1063 = (716690674055 : ZMod 4134621850283) := sq8_mod 7 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (2 : ZMod 4134621850283) ^ 8511 = (1096938903912 : ZMod 4134621850283) := sq8_mod 7 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (2 : ZMod 4134621850283) ^ 68095 = (1963697614488 : ZMod 4134621850283) := sq8_mod 7 (by norm_num1) hq3_4 (by norm_num1)
  have hq3_6 : (2 : ZMod 4134621850283) ^ 544767 = (3354544330146 : ZMod 4134621850283) := sq8_mod 7 (by norm_num1) hq3_5 (by norm_num1)
  have hq3_7 : (2 : ZMod 4134621850283) ^ 4358142 = (827087420189 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq3_6 (by norm_num1)
  have hq3_8 : (2 : ZMod 4134621850283) ^ 34865138 = (213907791595 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq3_7 (by norm_num1)
  have hne3 : (2 : ZMod 4134621850283) ^ 34865138 ≠ 1 := zmod_pow_ne_one hq3_8 (by norm_num1) (by norm_num1)
  have hq4_0 : (2 : ZMod 4134621850283) ^ 1 = (2 : ZMod 4134621850283) := zmod_pow_small (by norm_num1)
  have hq4_1 : (2 : ZMod 4134621850283) ^ 8 = (256 : ZMod 4134621850283) := sq8_mod 0 (by norm_num1) hq4_0 (by norm_num1)
  have hq4_2 : (2 : ZMod 4134621850283) ^ 69 = (4088761276127 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq4_1 (by norm_num1)
  have hq4_3 : (2 : ZMod 4134621850283) ^ 557 = (546758386008 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq4_2 (by norm_num1)
  have hq4_4 : (2 : ZMod 4134621850283) ^ 4458 = (2219640574304 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq4_3 (by norm_num1)
  have hq4_5 : (2 : ZMod 4134621850283) ^ 35669 = (2675895193326 : ZMod 4134621850283) := sq8_mod 5 (by norm_num1) hq4_4 (by norm_num1)
  have hq4_6 : (2 : ZMod 4134621850283) ^ 285354 = (4020602692356 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq4_5 (by norm_num1)
  have hq4_7 : (2 : ZMod 4134621850283) ^ 2282838 = (3687368599392 : ZMod 4134621850283) := sq8_mod 6 (by norm_num1) hq4_6 (by norm_num1)
  have hq4_8 : (2 : ZMod 4134621850283) ^ 18262706 = (1499939784539 : ZMod 4134621850283) := sq8_mod 2 (by norm_num1) hq4_7 (by norm_num1)
  have hne4 : (2 : ZMod 4134621850283) ^ 18262706 ≠ 1 := zmod_pow_ne_one hq4_8 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 4134621850283 2 [2, 7, 11, 118589, 226397] (by decide) (by simpa using hf_13)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime118589
    · exact prime226397
private theorem prime6797501573803 : Nat.Prime 6797501573803 := by
  have hf_0 : (2 : ZMod 6797501573803) ^ 1 = (2 : ZMod 6797501573803) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 6797501573803) ^ 12 = (4096 : ZMod 6797501573803) := sq8_mod 4 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 6797501573803) ^ 98 = (1651805103530 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 6797501573803) ^ 791 = (1491054360747 : ZMod 6797501573803) := sq8_mod 7 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 6797501573803) ^ 6330 = (1772108715458 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 6797501573803) ^ 50645 = (606509353760 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 6797501573803) ^ 405162 = (48673613947 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 6797501573803) ^ 3241301 = (1095682835918 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 6797501573803) ^ 25930410 = (2457152753093 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (2 : ZMod 6797501573803) ^ 207443285 = (1503929915822 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (2 : ZMod 6797501573803) ^ 1659546282 = (3304010024857 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (2 : ZMod 6797501573803) ^ 13276370261 = (3476312330963 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (2 : ZMod 6797501573803) ^ 106210962090 = (821488750919 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (2 : ZMod 6797501573803) ^ 849687696725 = (466769416106 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hf_12 (by norm_num1)
  have hf_14 : (2 : ZMod 6797501573803) ^ 6797501573802 = (1 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hf_13 (by norm_num1)
  have hq0_0 : (2 : ZMod 6797501573803) ^ 6 = (64 : ZMod 6797501573803) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 6797501573803) ^ 49 = (5554824369466 : ZMod 6797501573803) := sq8_mod 1 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 6797501573803) ^ 395 = (3852788684227 : ZMod 6797501573803) := sq8_mod 3 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 6797501573803) ^ 3165 = (3956031642915 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 6797501573803) ^ 25322 = (4826588681766 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 6797501573803) ^ 202581 = (4187072127430 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 6797501573803) ^ 1620650 = (930970630398 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 6797501573803) ^ 12965205 = (3199849580260 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 6797501573803) ^ 103721642 = (3757378006622 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (2 : ZMod 6797501573803) ^ 829773141 = (3337392462111 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (2 : ZMod 6797501573803) ^ 6638185130 = (5802755695720 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (2 : ZMod 6797501573803) ^ 53105481045 = (3217171536081 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (2 : ZMod 6797501573803) ^ 424843848362 = (2063208632289 : ZMod 6797501573803) := sq8_mod 2 (by norm_num1) hq0_11 (by norm_num1)
  have hq0_13 : (2 : ZMod 6797501573803) ^ 3398750786901 = (6797501573802 : ZMod 6797501573803) := sq8_mod 5 (by norm_num1) hq0_12 (by norm_num1)
  have hne0 : (2 : ZMod 6797501573803) ^ 3398750786901 ≠ 1 := zmod_pow_ne_one hq0_13 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 6797501573803) ^ 4 = (16 : ZMod 6797501573803) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 6797501573803) ^ 32 = (4294967296 : ZMod 6797501573803) := sq8_mod 0 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 6797501573803) ^ 263 = (6376365759038 : ZMod 6797501573803) := sq8_mod 7 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 6797501573803) ^ 2110 = (126748258207 : ZMod 6797501573803) := sq8_mod 6 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 6797501573803) ^ 16881 = (897329108361 : ZMod 6797501573803) := sq8_mod 1 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 6797501573803) ^ 135054 = (5781416169869 : ZMod 6797501573803) := sq8_mod 6 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 6797501573803) ^ 1080433 = (203586596286 : ZMod 6797501573803) := sq8_mod 1 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (2 : ZMod 6797501573803) ^ 8643470 = (4526417871905 : ZMod 6797501573803) := sq8_mod 6 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (2 : ZMod 6797501573803) ^ 69147761 = (3183645432522 : ZMod 6797501573803) := sq8_mod 1 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (2 : ZMod 6797501573803) ^ 553182094 = (3615366014201 : ZMod 6797501573803) := sq8_mod 6 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (2 : ZMod 6797501573803) ^ 4425456753 = (4846949449778 : ZMod 6797501573803) := sq8_mod 1 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (2 : ZMod 6797501573803) ^ 35403654030 = (1407218534728 : ZMod 6797501573803) := sq8_mod 6 (by norm_num1) hq1_10 (by norm_num1)
  have hq1_12 : (2 : ZMod 6797501573803) ^ 283229232241 = (5932936754517 : ZMod 6797501573803) := sq8_mod 1 (by norm_num1) hq1_11 (by norm_num1)
  have hq1_13 : (2 : ZMod 6797501573803) ^ 2265833857934 = (5306719652888 : ZMod 6797501573803) := sq8_mod 6 (by norm_num1) hq1_12 (by norm_num1)
  have hne1 : (2 : ZMod 6797501573803) ^ 2265833857934 ≠ 1 := zmod_pow_ne_one hq1_13 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 6797501573803) ^ 6 = (64 : ZMod 6797501573803) := zmod_pow_small (by norm_num1)
  have hne2 : (2 : ZMod 6797501573803) ^ 6 ≠ 1 := zmod_pow_ne_one hq2_0 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 6797501573803 2 [2, 3, 1132916928967] (by decide) (by simpa using hf_14)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime1132916928967
private theorem prime9030884567723 : Nat.Prime 9030884567723 := by
  have hf_0 : (2 : ZMod 9030884567723) ^ 2 = (4 : ZMod 9030884567723) := zmod_pow_small (by norm_num1)
  have hf_1 : (2 : ZMod 9030884567723) ^ 16 = (65536 : ZMod 9030884567723) := sq8_mod 0 (by norm_num1) hf_0 (by norm_num1)
  have hf_2 : (2 : ZMod 9030884567723) ^ 131 = (1062843642116 : ZMod 9030884567723) := sq8_mod 3 (by norm_num1) hf_1 (by norm_num1)
  have hf_3 : (2 : ZMod 9030884567723) ^ 1051 = (4286355036728 : ZMod 9030884567723) := sq8_mod 3 (by norm_num1) hf_2 (by norm_num1)
  have hf_4 : (2 : ZMod 9030884567723) ^ 8410 = (5212002020296 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hf_3 (by norm_num1)
  have hf_5 : (2 : ZMod 9030884567723) ^ 67285 = (1800897818983 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hf_4 (by norm_num1)
  have hf_6 : (2 : ZMod 9030884567723) ^ 538282 = (1947007457480 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hf_5 (by norm_num1)
  have hf_7 : (2 : ZMod 9030884567723) ^ 4306261 = (1545332421476 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hf_6 (by norm_num1)
  have hf_8 : (2 : ZMod 9030884567723) ^ 34450090 = (8264265665180 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hf_7 (by norm_num1)
  have hf_9 : (2 : ZMod 9030884567723) ^ 275600725 = (4130253846706 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hf_8 (by norm_num1)
  have hf_10 : (2 : ZMod 9030884567723) ^ 2204805802 = (4600844364572 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hf_9 (by norm_num1)
  have hf_11 : (2 : ZMod 9030884567723) ^ 17638446421 = (606034171935 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hf_10 (by norm_num1)
  have hf_12 : (2 : ZMod 9030884567723) ^ 141107571370 = (3987869005236 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hf_11 (by norm_num1)
  have hf_13 : (2 : ZMod 9030884567723) ^ 1128860570965 = (71635177952 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hf_12 (by norm_num1)
  have hf_14 : (2 : ZMod 9030884567723) ^ 9030884567722 = (1 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hf_13 (by norm_num1)
  have hq0_0 : (2 : ZMod 9030884567723) ^ 1 = (2 : ZMod 9030884567723) := zmod_pow_small (by norm_num1)
  have hq0_1 : (2 : ZMod 9030884567723) ^ 8 = (256 : ZMod 9030884567723) := sq8_mod 0 (by norm_num1) hq0_0 (by norm_num1)
  have hq0_2 : (2 : ZMod 9030884567723) ^ 65 = (3750936743421 : ZMod 9030884567723) := sq8_mod 1 (by norm_num1) hq0_1 (by norm_num1)
  have hq0_3 : (2 : ZMod 9030884567723) ^ 525 = (3375683723312 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq0_2 (by norm_num1)
  have hq0_4 : (2 : ZMod 9030884567723) ^ 4205 = (3784762718247 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq0_3 (by norm_num1)
  have hq0_5 : (2 : ZMod 9030884567723) ^ 33642 = (8700613133781 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq0_4 (by norm_num1)
  have hq0_6 : (2 : ZMod 9030884567723) ^ 269141 = (7080361105567 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq0_5 (by norm_num1)
  have hq0_7 : (2 : ZMod 9030884567723) ^ 2153130 = (2260854198854 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq0_6 (by norm_num1)
  have hq0_8 : (2 : ZMod 9030884567723) ^ 17225045 = (4951201366577 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq0_7 (by norm_num1)
  have hq0_9 : (2 : ZMod 9030884567723) ^ 137800362 = (4405274249003 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq0_8 (by norm_num1)
  have hq0_10 : (2 : ZMod 9030884567723) ^ 1102402901 = (6493723066705 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq0_9 (by norm_num1)
  have hq0_11 : (2 : ZMod 9030884567723) ^ 8819223210 = (8138406442384 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq0_10 (by norm_num1)
  have hq0_12 : (2 : ZMod 9030884567723) ^ 70553785685 = (3571063528665 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq0_11 (by norm_num1)
  have hq0_13 : (2 : ZMod 9030884567723) ^ 564430285482 = (7403342491982 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq0_12 (by norm_num1)
  have hq0_14 : (2 : ZMod 9030884567723) ^ 4515442283861 = (9030884567722 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq0_13 (by norm_num1)
  have hne0 : (2 : ZMod 9030884567723) ^ 4515442283861 ≠ 1 := zmod_pow_ne_one hq0_14 (by norm_num1) (by norm_num1)
  have hq1_0 : (2 : ZMod 9030884567723) ^ 4 = (16 : ZMod 9030884567723) := zmod_pow_small (by norm_num1)
  have hq1_1 : (2 : ZMod 9030884567723) ^ 37 = (137438953472 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq1_0 (by norm_num1)
  have hq1_2 : (2 : ZMod 9030884567723) ^ 301 = (8698718760148 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq1_1 (by norm_num1)
  have hq1_3 : (2 : ZMod 9030884567723) ^ 2413 = (8179419203182 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq1_2 (by norm_num1)
  have hq1_4 : (2 : ZMod 9030884567723) ^ 19310 = (8426486248798 : ZMod 9030884567723) := sq8_mod 6 (by norm_num1) hq1_3 (by norm_num1)
  have hq1_5 : (2 : ZMod 9030884567723) ^ 154484 = (2460656242735 : ZMod 9030884567723) := sq8_mod 4 (by norm_num1) hq1_4 (by norm_num1)
  have hq1_6 : (2 : ZMod 9030884567723) ^ 1235877 = (8874878488338 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq1_5 (by norm_num1)
  have hq1_7 : (2 : ZMod 9030884567723) ^ 9887021 = (8942422447036 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq1_6 (by norm_num1)
  have hq1_8 : (2 : ZMod 9030884567723) ^ 79096172 = (1647271456136 : ZMod 9030884567723) := sq8_mod 4 (by norm_num1) hq1_7 (by norm_num1)
  have hq1_9 : (2 : ZMod 9030884567723) ^ 632769378 = (7609553337080 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq1_8 (by norm_num1)
  have hq1_10 : (2 : ZMod 9030884567723) ^ 5062155026 = (7275561134694 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq1_9 (by norm_num1)
  have hq1_11 : (2 : ZMod 9030884567723) ^ 40497240214 = (7656677129094 : ZMod 9030884567723) := sq8_mod 6 (by norm_num1) hq1_10 (by norm_num1)
  have hne1 : (2 : ZMod 9030884567723) ^ 40497240214 ≠ 1 := zmod_pow_ne_one hq1_11 (by norm_num1) (by norm_num1)
  have hq2_0 : (2 : ZMod 9030884567723) ^ 1 = (2 : ZMod 9030884567723) := zmod_pow_small (by norm_num1)
  have hq2_1 : (2 : ZMod 9030884567723) ^ 14 = (16384 : ZMod 9030884567723) := sq8_mod 6 (by norm_num1) hq2_0 (by norm_num1)
  have hq2_2 : (2 : ZMod 9030884567723) ^ 112 = (8100251845667 : ZMod 9030884567723) := sq8_mod 0 (by norm_num1) hq2_1 (by norm_num1)
  have hq2_3 : (2 : ZMod 9030884567723) ^ 899 = (6613771614427 : ZMod 9030884567723) := sq8_mod 3 (by norm_num1) hq2_2 (by norm_num1)
  have hq2_4 : (2 : ZMod 9030884567723) ^ 7199 = (1046407682139 : ZMod 9030884567723) := sq8_mod 7 (by norm_num1) hq2_3 (by norm_num1)
  have hq2_5 : (2 : ZMod 9030884567723) ^ 57595 = (6928099503153 : ZMod 9030884567723) := sq8_mod 3 (by norm_num1) hq2_4 (by norm_num1)
  have hq2_6 : (2 : ZMod 9030884567723) ^ 460762 = (6639627507759 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq2_5 (by norm_num1)
  have hq2_7 : (2 : ZMod 9030884567723) ^ 3686099 = (1296429124736 : ZMod 9030884567723) := sq8_mod 3 (by norm_num1) hq2_6 (by norm_num1)
  have hq2_8 : (2 : ZMod 9030884567723) ^ 29488795 = (1770380619016 : ZMod 9030884567723) := sq8_mod 3 (by norm_num1) hq2_7 (by norm_num1)
  have hq2_9 : (2 : ZMod 9030884567723) ^ 235910362 = (7965144686074 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq2_8 (by norm_num1)
  have hne2 : (2 : ZMod 9030884567723) ^ 235910362 ≠ 1 := zmod_pow_ne_one hq2_9 (by norm_num1) (by norm_num1)
  have hq3_0 : (2 : ZMod 9030884567723) ^ 1 = (2 : ZMod 9030884567723) := zmod_pow_small (by norm_num1)
  have hq3_1 : (2 : ZMod 9030884567723) ^ 8 = (256 : ZMod 9030884567723) := sq8_mod 0 (by norm_num1) hq3_0 (by norm_num1)
  have hq3_2 : (2 : ZMod 9030884567723) ^ 65 = (3750936743421 : ZMod 9030884567723) := sq8_mod 1 (by norm_num1) hq3_1 (by norm_num1)
  have hq3_3 : (2 : ZMod 9030884567723) ^ 521 = (210980232707 : ZMod 9030884567723) := sq8_mod 1 (by norm_num1) hq3_2 (by norm_num1)
  have hq3_4 : (2 : ZMod 9030884567723) ^ 4168 = (105486573673 : ZMod 9030884567723) := sq8_mod 0 (by norm_num1) hq3_3 (by norm_num1)
  have hq3_5 : (2 : ZMod 9030884567723) ^ 33346 = (7389566338341 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq3_4 (by norm_num1)
  have hq3_6 : (2 : ZMod 9030884567723) ^ 266770 = (6217862624304 : ZMod 9030884567723) := sq8_mod 2 (by norm_num1) hq3_5 (by norm_num1)
  have hq3_7 : (2 : ZMod 9030884567723) ^ 2134165 = (4959108117711 : ZMod 9030884567723) := sq8_mod 5 (by norm_num1) hq3_6 (by norm_num1)
  have hq3_8 : (2 : ZMod 9030884567723) ^ 17073326 = (1052282925244 : ZMod 9030884567723) := sq8_mod 6 (by norm_num1) hq3_7 (by norm_num1)
  have hne3 : (2 : ZMod 9030884567723) ^ 17073326 ≠ 1 := zmod_pow_ne_one hq3_8 (by norm_num1) (by norm_num1)
  apply prime_of_lucas 9030884567723 2 [2, 223, 38281, 528947] (by decide) (by simpa using hf_14)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime528947

private theorem ternary_cap {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P)
    (E : (2^a+1)*(1+3^5)*(∏p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) :
    ¬3^6 ∣ ∏p∈P,(p+1) := by
  intro budget
  have rhs := (Dvd.dvd.mul_left budget ((2^a+1)*(1+3^5)))
  rw [E] at rhs
  have exp : 3^5*3 ∣ 3^5*(2^(a+1)*∏p∈P,p) := by
    rw [show 3^5*(2^(a+1)*∏p∈P,p)=2^(a+1)*3^5*(∏p∈P,p) by ring]
    exact rhs
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^5) exp
  rcases Nat.prime_three.dvd_mul.mp hd with h | h
  · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  · obtain ⟨q,hm,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hm).1).mp dv) ▸ hm)


private theorem impossible118 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 2027224563713∈P) : False := by
  exact L.2.1 (c:=7) (L.2.2.2.2.2.2 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible160 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 2748779069441∈P) : False := by
  exact L.2.1 (c:=7) (L.2.2.2.2.2.2 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible250 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 4294967296001∈P) : False := by
  have h347 : 347∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  have h29 : 29∈P := L.1 h347 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {4294967296001, 23, 11, 5, 347, 29}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h347
    · exact h29
  · decide +kernel

private theorem impossible298 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 5119601016833∈P) : False := by
  have h12366186031 : 12366186031∈P := L.1 hq prime12366186031 (by decide) (by decide) (by decide)
  have h29 : 29∈P := L.1 h12366186031 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {5119601016833, 23, 11, 5, 29}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h29
  · decide +kernel

private theorem impossible340 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 5841155522561∈P) : False := by
  have h2609 : 2609∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {5841155522561, 23, 11, 5, 2609}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h2609
  · decide +kernel

private theorem impossible358 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 6150393167873∈P) : False := by
  have h11159 : 11159∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {6150393167873, 23, 11, 5, 11159}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h11159
  · decide +kernel

private theorem impossible394 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 6768868458497∈P) : False := by
  have h1128144743083 : 1128144743083∈P := L.1 hq prime1128144743083 (by decide) (by decide) (by decide)
  have h282036185771 : 282036185771∈P := L.1 h1128144743083 prime282036185771 (by decide) (by decide) (by decide)
  have h2136637771 : 2136637771∈P := L.1 h282036185771 prime2136637771 (by decide) (by decide) (by decide)
  have h131 : 131∈P := L.1 h2136637771 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=11) h131 h282036185771 (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible454 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 7799660609537∈P) : False := by
  exact L.2.1 (c:=7) (L.2.2.2.2.2.2 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible502 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 8624294330369∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible610 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 10479720202241∈P) : False := by
  have h41 : 41∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=7) h41 (L.2.2.2.2.2.2 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible622 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 10685878632449∈P) : False := by
  exact L.2.1 (c:=7) (L.2.2.2.2.2.2 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible700 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 12025908428801∈P) : False := by
  have h431 : 431∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {12025908428801, 23, 11, 431}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact h431
  · decide +kernel

private theorem impossible712 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 12232066859009∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible964 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 16561393893377∈P) : False := by
  apply L.2.2.2.2.2.1 {16561393893377, 23, 11, 5}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
  · decide +kernel

private theorem impossible994 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 17076789968897∈P) : False := by
  have h17 : 17∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.2.2.2.1 h17

private theorem impossible1078 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 18519898980353∈P) : False := by
  have h3086649830059 : 3086649830059∈P := L.1 hq prime3086649830059 (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h3086649830059 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1090 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 18726057410561∈P) : False := by
  have h1459 : 1459∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h1459 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1108 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 19035295055873∈P) : False := by
  have h1057516391993 : 1057516391993∈P := L.1 hq prime1057516391993 (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {19035295055873, 23, 11, 5, 1057516391993}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h1057516391993
  · decide +kernel

private theorem impossible1150 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 19756849561601∈P) : False := by
  have h179 : 179∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {19756849561601, 23, 11, 5, 179}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h179
  · decide +kernel

private theorem impossible1198 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 20581483282433∈P) : False := by
  have h17 : 17∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.2.2.2.1 h17

private theorem impossible1318 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 22643067584513∈P) : False := by
  have h290295738263 : 290295738263∈P := L.1 hq prime290295738263 (by decide) (by decide) (by decide)
  exact L.2.1 (c:=7) h290295738263 (L.2.2.2.2.2.2 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1324 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 22746146799617∈P) : False := by
  have h29 : 29∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {22746146799617, 23, 11, 5, 29}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h29
  · decide +kernel

private theorem impossible1360 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 23364622090241∈P) : False := by
  exact L.2.1 (c:=31) (L.2.2.2.2.2.2 61 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1444 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 24807731101697∈P) : False := by
  have h4134621850283 : 4134621850283∈P := L.1 hq prime4134621850283 (by decide) (by decide) (by decide)
  have h449 : 449∈P := L.1 h4134621850283 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {24807731101697, 23, 11, 5, 449}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h449
  · decide +kernel

private theorem impossible1492 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 25632364822529∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1540 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 26456998543361∈P) : False := by
  have h9241 : 9241∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  have h4621 : 4621∈P := L.1 h9241 (by norm_num1) (by decide) (by decide) (by decide)
  have h2311 : 2311∈P := L.1 h4621 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.2.1 (c:=17) h2311 (by norm_num1) (by decide) (by decide) (by decide)

private theorem impossible1588 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 27281632264193∈P) : False := by
  exact L.2.1 (c:=7) (L.2.2.2.2.2.2 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1594 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 27384711479297∈P) : False := by
  have h41 : 41∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {27384711479297, 23, 11, 5, 41}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h41
  · decide +kernel

private theorem impossible1618 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 27797028339713∈P) : False := by
  have h2179 : 2179∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h2179 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1684 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 28930899705857∈P) : False := by
  have h53 : 53∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {28930899705857, 23, 53}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact h53
  · decide +kernel

private theorem impossible1882 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 32332513804289∈P) : False := by
  apply L.2.2.2.2.2.1 {32332513804289, 23, 11}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
  · decide +kernel

private theorem impossible1948 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 33466385170433∈P) : False := by
  have h569603 : 569603∈P := L.1 hq prime569603 (by decide) (by decide) (by decide)
  exact L.2.1 (c:=7) h569603 (L.2.2.2.2.2.2 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1990 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 34187939676161∈P) : False := by
  apply L.2.2.2.2.2.1 {34187939676161, 23, 11, 5}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
  · decide +kernel

private theorem impossible2020 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 34703335751681∈P) : False := by
  have h29 : 29∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h29 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2038 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 35012573396993∈P) : False := by
  have h96911 : 96911∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {35012573396993, 23, 11, 5, 96911}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h96911
  · decide +kernel

private theorem impossible2062 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 35424890257409∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2122 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 36455682408449∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2134 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 36661840838657∈P) : False := by
  exact L.2.1 (c:=7) (L.2.2.2.2.2.2 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2164 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 37177236914177∈P) : False := by
  have h659 : 659∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h659 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2182 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 37486474559489∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2188 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 37589553774593∈P) : False := by
  have h1223 : 1223∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {37589553774593, 23, 11, 1223}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact h1223
  · decide +kernel

private theorem impossible2254 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 38723425140737∈P) : False := by
  have h271 : 271∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  have h17 : 17∈P := L.1 h271 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.2.2.2.1 h17

private theorem impossible2374 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 40785009442817∈P) : False := by
  have h6797501573803 : 6797501573803∈P := L.1 hq prime6797501573803 (by decide) (by decide) (by decide)
  have h1699375393451 : 1699375393451∈P := L.1 h6797501573803 prime1699375393451 (by decide) (by decide) (by decide)
  have h40009 : 40009∈P := L.1 h1699375393451 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h40009 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2398 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 41197326303233∈P) : False := by
  have h2819 : 2819∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h2819 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2494 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 42846593744897∈P) : False := by
  have h677 : 677∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {42846593744897, 23, 11, 5, 677}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h677
  · decide +kernel

private theorem impossible2500 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 42949672960001∈P) : False := by
  have h1386283 : 1386283∈P := L.1 hq prime1386283 (by decide) (by decide) (by decide)
  have h113 : 113∈P := L.1 h1386283 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=19) h113 hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2662 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 45732811767809∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2938 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 50474455662593∈P) : False := by
  have h79 : 79∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h79 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2944 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 50577534877697∈P) : False := by
  have h2347 : 2347∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  have h587 : 587∈P := L.1 h2347 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {50577534877697, 23, 11, 5, 587}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h587
  · decide +kernel

private theorem impossible3004 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 51608327028737∈P) : False := by
  have h101 : 101∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  have h17 : 17∈P := L.1 h101 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.2.2.2.1 h17

private theorem impossible3154 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 54185307406337∈P) : False := by
  have h9030884567723 : 9030884567723∈P := L.1 hq prime9030884567723 (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {54185307406337, 23, 11, 9030884567723}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact h9030884567723
  · decide +kernel

private theorem impossible3190 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 54803782696961∈P) : False := by
  have h3557 : 3557∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  have h593 : 593∈P := L.1 h3557 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {54803782696961, 23, 11, 593}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact h593
  · decide +kernel

private theorem impossible3232 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 55525337202689∈P) : False := by
  apply L.2.2.2.2.2.1 {55525337202689, 23, 11, 5}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
  · decide +kernel

private theorem impossible3262 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 56040733278209∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3292 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 56556129353729∈P) : False := by
  exact L.2.1 (c:=5) (L.2.2.2.2.2.2 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3310 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 56865366999041∈P) : False := by
  exact L.2.1 (c:=7) (L.2.2.2.2.2.2 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3430 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 58926951301121∈P) : False := by
  have h302833 : 302833∈P := L.1 hq prime302833 (by decide) (by decide) (by decide)
  exact L.2.1 (c:=7) h302833 (L.2.2.2.2.2.2 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3502 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 60163901882369∈P) : False := by
  apply L.2.2.2.2.2.1 {60163901882369, 23}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
  · decide +kernel

private theorem impossible3508 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 60266981097473∈P) : False := by
  have h11353 : 11353∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=7) h11353 (L.2.2.2.2.2.2 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3628 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 62328565399553∈P) : False := by
  have h66697 : 66697∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  have h33349 : 33349∈P := L.1 h66697 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=5) h33349 (L.2.2.2.2.2.2 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3640 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 62534723829761∈P) : False := by
  have h548550209033 : 548550209033∈P := L.1 hq prime548550209033 (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {62534723829761, 23, 11, 5, 548550209033}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h548550209033
  · decide +kernel

private theorem impossible3754 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 64493228916737∈P) : False := by
  have h188576692739 : 188576692739∈P := L.1 hq prime188576692739 (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {64493228916737, 23, 11, 188576692739}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact h188576692739
  · decide +kernel

private theorem impossible3784 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 65008624992257∈P) : False := by
  have h31079 : 31079∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=7) h31079 (L.2.2.2.2.2.2 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3838 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 65936337928193∈P) : False := by
  have h557 : 557∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.2.2.2.2.2.1 {65936337928193, 23, 11, 5, 557}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.2.2.2.2.2.2 23 (by decide))
    · exact (L.2.2.2.2.2.2 11 (by decide))
    · exact (L.2.2.2.2.2.2 5 (by decide))
    · exact h557
  · decide +kernel

private theorem impossible4030 {P : Finset ℕ} (L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P))) (hq : 69234872811521∈P) : False := by
  have h3359 : 3359∈P := L.1 hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.2.1 (c:=7) h3359 (L.2.2.2.2.2.2 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem eliminate {a q : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P) (h17 : 17∉P)
    (fixed : ∀p∈({5,7,11,13,19,23,31,61}:Finset ℕ), p∈P)
    (E : (2^a+1)*(1+3^5)*(∏p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) (hq : q∈P) :
    q∉([2027224563713, 2748779069441, 4294967296001, 5119601016833, 5841155522561, 6150393167873, 6768868458497, 7799660609537, 8624294330369, 10479720202241, 10685878632449, 12025908428801, 12232066859009, 16561393893377, 17076789968897, 18519898980353, 18726057410561, 19035295055873, 19756849561601, 20581483282433, 22643067584513, 22746146799617, 23364622090241, 24807731101697, 25632364822529, 26456998543361, 27281632264193, 27384711479297, 27797028339713, 28930899705857, 32332513804289, 33466385170433, 34187939676161, 34703335751681, 35012573396993, 35424890257409, 36455682408449, 36661840838657, 37177236914177, 37486474559489, 37589553774593, 38723425140737, 40785009442817, 41197326303233, 42846593744897, 42949672960001, 45732811767809, 50474455662593, 50577534877697, 51608327028737, 54185307406337, 54803782696961, 55525337202689, 56040733278209, 56556129353729, 56865366999041, 58926951301121, 60163901882369, 60266981097473, 62328565399553, 62534723829761, 64493228916737, 65008624992257, 65936337928193, 69234872811521] : List ℕ).toFinset := by
  obtain ⟨s1,_,s3,_,_,s6,_,kfree⟩ := facts hp (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have excl {p : ℕ} (h : p≠3) : p∉({3}:Finset ℕ) := fun m => h (Finset.mem_singleton.mp m)
  have L : ((∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P) ∧ (∀ {p q c : ℕ}, p ∈ P → q ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∣ q + 1 → p ≠ q → False) ∧ (∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c * c ∣ p + 1 → False) ∧ (∀ {p : ℕ}, p ∈ P → 61 ∣ p + 1 → False) ∧ (17 ∉ P) ∧ (∀ B : Finset ℕ, (∀ p ∈ B, p ∈ P) → 3 ^ 6 ∣ ∏ p ∈ B, (p + 1) → False) ∧ (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∈ P)) :=
    ⟨fun {p c} h hc h2 h3 hd => s1 c hc h2 (excl h3) p h hd,
     fun {p q c} h1 h2 hc c2 c3 d1 d2 ne => ne (s3 c hc c2 (excl c3) p h1 q h2 d1 d2),
     fun {p c} h hc h2 h3 => s6 c hc h2 (excl h3) p h,
     fun {p} h => kfree 61 (by decide) (by decide) (by decide) (by decide) p h,
     h17,
     fun B sub h => ternary_cap hp h3 E
       (h.trans (Finset.prod_dvd_prod_of_subset B P (fun p : ℕ => p + 1) sub)),
     fixed⟩
  intro hc; rw [List.mem_toFinset] at hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact impossible118 L hq
  · exact impossible160 L hq
  · exact impossible250 L hq
  · exact impossible298 L hq
  · exact impossible340 L hq
  · exact impossible358 L hq
  · exact impossible394 L hq
  · exact impossible454 L hq
  · exact impossible502 L hq
  · exact impossible610 L hq
  · exact impossible622 L hq
  · exact impossible700 L hq
  · exact impossible712 L hq
  · exact impossible964 L hq
  · exact impossible994 L hq
  · exact impossible1078 L hq
  · exact impossible1090 L hq
  · exact impossible1108 L hq
  · exact impossible1150 L hq
  · exact impossible1198 L hq
  · exact impossible1318 L hq
  · exact impossible1324 L hq
  · exact impossible1360 L hq
  · exact impossible1444 L hq
  · exact impossible1492 L hq
  · exact impossible1540 L hq
  · exact impossible1588 L hq
  · exact impossible1594 L hq
  · exact impossible1618 L hq
  · exact impossible1684 L hq
  · exact impossible1882 L hq
  · exact impossible1948 L hq
  · exact impossible1990 L hq
  · exact impossible2020 L hq
  · exact impossible2038 L hq
  · exact impossible2062 L hq
  · exact impossible2122 L hq
  · exact impossible2134 L hq
  · exact impossible2164 L hq
  · exact impossible2182 L hq
  · exact impossible2188 L hq
  · exact impossible2254 L hq
  · exact impossible2374 L hq
  · exact impossible2398 L hq
  · exact impossible2494 L hq
  · exact impossible2500 L hq
  · exact impossible2662 L hq
  · exact impossible2938 L hq
  · exact impossible2944 L hq
  · exact impossible3004 L hq
  · exact impossible3154 L hq
  · exact impossible3190 L hq
  · exact impossible3232 L hq
  · exact impossible3262 L hq
  · exact impossible3292 L hq
  · exact impossible3310 L hq
  · exact impossible3430 L hq
  · exact impossible3502 L hq
  · exact impossible3508 L hq
  · exact impossible3628 L hq
  · exact impossible3640 L hq
  · exact impossible3754 L hq
  · exact impossible3784 L hq
  · exact impossible3838 L hq
  · exact impossible4030 L hq

theorem ordinary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=5) :
    let P := (n.primeFactors.erase 2).erase 3
    (∀ p ∈ P, p.Prime ∧ p≠2) ∧ 3∉P ∧
    (∀ q : ℕ, q.Prime → q≠2 → q≠3 → (q∈P ↔ q∣n)) ∧
    (2^(padicValNat 2 n)+1)*(1+3^5)*(∏ p∈P,(p+1)) =
      2^(padicValNat 2 n+1)*3^5*(∏ p∈P,p) := by
  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun hh =>
      h3 ((hu r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have eq : (n.primeFactors.erase 2).filter (fun r => r∉({3}:Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by ext p; simp [and_comm]
  rw [eq] at hp E
  refine ⟨hp, Finset.notMem_erase _ _, ?_, E⟩
  intro q hq q2 q3
  simp [Nat.mem_primeFactors,hq,hn0,q2,q3]

private lemma le_max4_1 (a b c d x : ℕ) (h : x ≤ a) : x ≤ max (max a b) (max c d) := by omega
private lemma le_max4_2 (a b c d x : ℕ) (h : x ≤ b) : x ≤ max (max a b) (max c d) := by omega
private lemma le_max4_3 (a b c d x : ℕ) (h : x ≤ c) : x ≤ max (max a b) (max c d) := by omega
private lemma le_max4_4 (a b c d x : ℕ) (h : x ≤ d) : x ≤ max (max a b) (max c d) := by omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
  Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 17 ∣ n →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 46 + 1 ≤ q ∧ 2 ^ 35 ∣ q - 1 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    ((¬ 37 ∣ n ∧ 43 ∣ n) ∨ (37 ∣ n ∧ ¬ 43 ∣ n)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
  Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 17 ∣ n →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 46 + 1 ≤ q ∧ 2 ^ 35 ∣ q - 1 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    37 ∣ n →
    43 ∣ n →
    (73 ∣ n ∨ ¬ 367 ∣ n) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
  Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 17 ∣ n →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 46 + 1 ≤ q ∧ 2 ^ 35 ∣ q - 1 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    37 ∣ n →
    43 ∣ n →
    ¬ 73 ∣ n →
    367 ∣ n →
    ¬ 5503 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
  Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 17 ∣ n →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 46 + 1 ≤ q ∧ 2 ^ 35 ∣ q - 1 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    37 ∣ n →
    43 ∣ n →
    ¬ 73 ∣ n →
    367 ∣ n →
    5503 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1.H2 := by
  rintro ⟨A1, hH1⟩ ⟨A2, hH2⟩ ⟨A3, hH3⟩ ⟨A4, hH4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hu he h33 n17 known split witness
  obtain ⟨q, hqp, hqlo, hq3, hqbin, hqn⟩ := witness
  obtain ⟨hp, h3, memOrd, E⟩ := ordinary hn hu he
  have hqP : q ∈ (n.primeFactors.erase 2).erase 3 :=
    (memOrd q hqp (by omega) (by omega)).mpr hqn
  have h17P : 17 ∉ (n.primeFactors.erase 2).erase 3 :=
    fun h => n17 ((memOrd 17 (by decide) (by decide) (by decide)).mp h)
  have fixedP : ∀ t ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), t ∈ (n.primeFactors.erase 2).erase 3 := by
    have chk : ∀ t ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), t.Prime ∧ t ≠ 2 ∧ t ≠ 3 := by decide
    intro t ht
    obtain ⟨pt, h2, h3t⟩ := chk t ht
    exact (memOrd t pt h2 h3t).mpr (known t ht)
  have hq35 : 2 ^ 35 ∣ q - 1 := lifted h33 hqp hqlo hqbin
  have hq46 : 2 ^ 46 + 1 ≤ q := by
    rcases candidates h33 hqp hqlo hq3 hqbin with small | bound
    · exact (eliminate hp h3 h17P fixedP E hqP small).elim
    · have h2 : ¬ 2 ∣ q := fun hd => by
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hd
        omega
      have hne : q ≠ 4096 * 2 ^ 34 := fun heq => h2 (by rw [heq]; decide)
      change 4096 * 2 ^ 34 + 1 ≤ q
      omega
  have hw' : ∃ q : ℕ, q.Prime ∧ 2 ^ 46 + 1 ≤ q ∧ 2 ^ 35 ∣ q - 1 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n :=
    ⟨q, hqp, hq46, hq35, hq3, hqbin, hqn⟩
  by_cases h37 : 37 ∣ n
  · by_cases h43 : 43 ∣ n
    · by_cases h73 : 73 ∣ n
      · exact le_max4_2 A1 A2 A3 A4 _ (hH2 n hn hu he h33 n17 known hw' h37 h43 (Or.inl h73))
      · by_cases h367 : 367 ∣ n
        · by_cases h5503 : 5503 ∣ n
          · exact le_max4_4 A1 A2 A3 A4 _ (hH4 n hn hu he h33 n17 known hw' h37 h43 h73 h367 h5503)
          · exact le_max4_3 A1 A2 A3 A4 _ (hH3 n hn hu he h33 n17 known hw' h37 h43 h73 h367 h5503)
        · exact le_max4_2 A1 A2 A3 A4 _ (hH2 n hn hu he h33 n17 known hw' h37 h43 (Or.inr h367))
    · exact le_max4_1 A1 A2 A3 A4 _ (hH1 n hn hu he h33 n17 known hw' (Or.inr ⟨h37, h43⟩))
  · have h43 : 43 ∣ n := split.resolve_left h37
    exact le_max4_1 A1 A2 A3 A4 _ (hH1 n hn hu he h33 n17 known hw' (Or.inl ⟨h37, h43⟩))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1
