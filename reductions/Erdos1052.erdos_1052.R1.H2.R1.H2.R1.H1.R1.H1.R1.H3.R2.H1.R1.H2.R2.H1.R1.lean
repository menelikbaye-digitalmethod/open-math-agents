import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2
import Mathlib

-- Credit: @intellicoins1
/-!
The two possible direct seed primes force different large repeated primes.
The base-seed factors were located in FactorDB and are certified here by Lucas tests
and exact division. The spent factor of five at 19 excludes the quadratic
shift in the 143873 case. In the 110849 case the odd cofactor forces an additional
prime congruent to two modulo three of precisely the same order as the supplier.
The two tasks bound the remaining odd multiplier in these restricted cases.

The residue obstruction and repeated-prime argument are from Pasx71.
The prime congruent to two modulo three lemma and the balance equation are
from the merged 1052 reductions. Input on the seed-order data comes from saques.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H1_R1


private theorem negOne {p a : ℕ} (d : p ∣ 2^a+1) : (2 : ZMod p)^a = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

private theorem exactOrder {p l : ℕ} (hl : l.Prime) (hlt : 2<p)
    (hbase : p ∣ 2^(64*l)+1) (hsmall : ¬p ∣ 2^128-1) :
    orderOf (2 : ZMod p)=128*l := by
  have hneg := negOne hbase
  have once : (2 : ZMod p)^(64*l) ≠ 1 := by
    intro h
    have e : (2 : ZMod p) = 0 := by linear_combination hneg-h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast e)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := hl.pos; omega)
  · rw [show 128*l = (64*l)*2 by ring, pow_mul, hneg]; norm_num
  · intro q hq hdiv
    rcases hq.dvd_mul.mp hdiv with h|h
    · have h2 : q=2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q ∣ 2^7 from h))
      subst q
      simpa [show 128*l/2=64*l by omega] using once
    · have eq := (Nat.prime_dvd_prime_iff_eq hq hl).mp h
      subst q
      rw [Nat.mul_div_cancel _ hl.pos]
      intro h
      have em : (2^128 : ℕ) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast h)
      exact hsmall ((Nat.modEq_iff_dvd' (by decide : 1≤2^128)).mp em.symm)

private theorem residueSeed {r l a : ℕ} (hr : orderOf (2 : ZMod r)=128*l)
    (hrd : r ∣ 2^a+1) (ha : a%128=64) : ∃ t : ℕ, a=(64*l)*(2*t+1) := by
  have hd := negOne hrd
  have hh : (2 : ZMod r)^(2*a)=1 := by rw [mul_comm,pow_mul,hd]; norm_num
  have d := orderOf_dvd_of_pow_eq_one hh
  rw [hr] at d
  obtain ⟨t,dt⟩ := d
  have at' : a=(64*l)*t := by nlinarith only [dt]
  have todd : Odd t := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    have z : 128 ∣ a := ⟨l*k, by rw [at',hk]; ring⟩
    have := Nat.mod_eq_zero_of_dvd z
    omega
  obtain ⟨k,hk⟩ := todd
  exact ⟨k,by rw [at',hk]⟩

private theorem liftSeed {r l a : ℕ} (hr : orderOf (2 : ZMod r)=128*l)
    (hrd : r ∣ 2^a+1) (ha : a%128=64) : 2^(64*l)+1 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := residueSeed hr hrd ha
  rw [hk,show 2^(64*l*(2*k+1))=(2^(64*l))^(2*k+1) from pow_mul _ _ _]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (x:=2^(64*l)) (y:=1) (show Odd (2*k+1) from ⟨k,rfl⟩)

private theorem extra {r l a : ℕ} (hl : l.Prime) (hr : orderOf (2 : ZMod r)=128*l)
    (hrd : r ∣ 2^a+1) (ha : a%128=64) 
    (C : ℕ) (hc : C%3=2) (hC : C ∣ 2^(64*l)+1)
    (hc2 : ¬2 ∣ C) (hcr : ¬r ∣ C) (hc5 : ¬5 ∣ C)
    (hcsmall : C.Coprime (2^128-1)) :
    ∃ p : ℕ, p.Prime ∧ 2<p ∧ p%3=2 ∧ p≠r ∧ p≠5 ∧ p∣2^a+1 ∧
      orderOf (2 : ZMod p)=128*l := by
  obtain ⟨p,hp,dp,mp⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C hc
  have gt : 2<p := by have := hp.two_le; by_contra! h; exact hc2 (by simpa [show p=2 by omega] using dp)
  have base := dp.trans hC
  have dseed := liftSeed hr hrd ha
  refine ⟨p,hp,gt,mp,(fun e => hcr (e ▸ dp)),(fun e => hc5 (e ▸ dp)),base.trans dseed,
    exactOrder hl gt base ?_⟩
  exact hp.not_dvd_one ∘ fun d => hcsmall ▸ Nat.dvd_gcd dp d

private theorem directOrder {r l : ℕ} (hl : l.Prime)
    (gt : 2<r) (dv : r ∣ 2^(64*l)+1) (nd : ¬r∣2^128-1) :
    orderOf (2 : ZMod r)=128*l := exactOrder hl gt dv nd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem pair {r a : ℕ} (h : r=110849 ∨ r=143873) (hd : r ∣ 2^a+1) (ha : a%128=64) :
    ∃ p : ℕ, p.Prime ∧ 2<p ∧ p%3=2 ∧ p≠r ∧ p≠5 ∧ p∣2^a+1 ∧
      orderOf (2 : ZMod p)=orderOf (2 : ZMod r) := by
  rcases h with rfl|rfl
  · have ord : orderOf (2 : ZMod 110849)=128*433 := directOrder (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [ord]
    exact extra (l:=433) (by decide +kernel) ord hd ha ((2^(64*433)+1)/((2^64+1)*110849)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have ord : orderOf (2 : ZMod 143873)=128*281 := directOrder (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [ord]
    exact extra (l:=281) (by decide +kernel) ord hd ha ((2^(64*281)+1)/((2^64+1)*143873)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)




theorem lucas_from_factors (p g : ℕ) (L : List (ℕ × ℕ))
    (fac : p-1 = (L.map (fun z => z.1 ^ z.2)).prod)
    (one : (g : ZMod p)^(p-1)=1)
    (cert : ∀ z ∈ L, z.1.Prime ∧ (g : ZMod p)^((p-1)/z.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (g : ZMod p) one (fun q hq hd => ?_)
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hp,hn⟩ := cert z hz
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqx) ▸ hn

theorem prime_168211 : Nat.Prime 168211 := by
  refine lucas_from_factors 168211 15 [(2, 1), (3, 3), (5, 1), (7, 1), (89, 1)] (by decide) ?_ ?_
  · change (15 : ZMod 168211) ^ 168210 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 168211) ^ 84105 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 168211) ^ 56070 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 168211) ^ 33642 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 168211) ^ 24030 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 168211) ^ 1890 ≠ 1
      reduce_mod_char
      decide

theorem prime_15532267319 : Nat.Prime 15532267319 := by
  refine lucas_from_factors 15532267319 7 [(2, 1), (137, 1), (337, 1), (168211, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 15532267319) ^ 15532267318 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 15532267319) ^ 7766133659 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 15532267319) ^ 113374214 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 15532267319) ^ 46089814 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_168211, ?_⟩
      change (7 : ZMod 15532267319) ^ 92338 ≠ 1
      reduce_mod_char
      decide

theorem prime_31936490753 : Nat.Prime 31936490753 := by
  refine lucas_from_factors 31936490753 3 [(2, 8), (109, 1), (281, 1), (4073, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 31936490753) ^ 31936490752 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 31936490753) ^ 15968245376 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 31936490753) ^ 292995328 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 31936490753) ^ 113652992 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 31936490753) ^ 7841024 ≠ 1
      reduce_mod_char
      decide

theorem prime_15495486909988609 : Nat.Prime 15495486909988609 := by
  refine lucas_from_factors 15495486909988609 11 [(2, 8), (3, 2), (433, 1), (15532267319, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 15495486909988609) ^ 15495486909988608 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 15495486909988609) ^ 7747743454994304 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 15495486909988609) ^ 5165162303329536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 15495486909988609) ^ 35786343902976 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_15532267319, ?_⟩
      change (11 : ZMod 15495486909988609) ^ 997632 ≠ 1
      reduce_mod_char
      decide

open Finset

private theorem odd_multiple {r d e q : ℕ} (hm : e % (2*d) = d) (hd : q ∣ r^d+1) :
    q ∣ r^e+1 := by
  have he : e = d*(2*(e/(2*d))+1) := by
    calc
      e = e % (2*d) + 2*d*(e/(2*d)) := (Nat.mod_add_div e (2*d)).symm
      _ = d*(2*(e/(2*d))+1) := by rw [hm]; ring
  rw [he,pow_mul]
  have ho : Odd (2*(e/(2*d))+1) := ⟨_,rfl⟩
  have hh := Odd.nat_add_dvd_pow_add_pow (x := r^d) (y := 1) ho
  exact hd.trans (by simpa only [one_pow] using hh)



private theorem noFiveShift {q n : ℕ} {S : Finset ℕ} (hn : n≠0) (hp : q.Prime) (hq : q ∣ n)
    (h19 : 19 ∣ n) (hne : q≠19) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hs : ∀ p∈S,128≤p) (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n) :
    ¬5∣1+q^n.factorization q := by
  intro d
  have small (p : ℕ) (hpp : p.Prime) (np : p≠2) (lt : p<128) : ¬p^2∣n :=
    fun bad => (Nat.not_le_of_lt lt) (hs p ((hS p).mpr ⟨hpp,np,bad⟩))
  have lim := small 5 (by decide) (by decide) (by decide)
  have ex19 : n.factorization 19=1 := by
    have pr : Nat.Prime 19 := by decide
    have lo := (pr.dvd_iff_one_le_factorization hn).mp h19
    have hi := mt (pr.pow_dvd_iff_le_factorization hn).mpr (small 19 pr (by decide) (by decide))
    omega
  let f (p : ℕ) := 1+p^n.factorization p
  have sub : ({q,19} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_primeFactors]
    exact ⟨⟨hp,hq,hn⟩,by decide,h19,hn⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [prod_pair hne] at both
  change _ ∣ ∏p∈n.primeFactors,(1+p^n.factorization p) at both
  rw [bal] at both
  have other : 5 ∣ f 19 := by simp [f,ex19]
  have z : 5*5 ∣ 2*n := (mul_dvd_mul d other).trans both
  omega

private theorem binary_divides {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<padicValNat 2 n) : 2^padicValNat 2 n+1 ∣ 2*n := by
  have eqn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr ha,hn.2.ne'⟩
  rw [←eqn,Nat.add_comm]
  exact dvd_prod_of_mem (fun p => 1+p^n.factorization p) hmem

set_option maxRecDepth 65536 in
theorem companion_exponents {r n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h19 : 19∣n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hs : ∀ p∈S,128≤p)
    (gap : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
       q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (seed : r∣2^(padicValNat 2 n)+1) (res : padicValNat 2 n%128=64) :
    (r=110849 → 15495486909988609 ∈ S ∧ 8∣n.factorization 15495486909988609 ∧
      n.factorization 15495486909988609%64≠32) ∧
    (r=143873 → 31936490753 ∈ S ∧ 8∣n.factorization 31936490753 ∧
      n.factorization 31936490753%32≠16 ∧ n.factorization 31936490753%64≠32) := by
  let a := padicValNat 2 n
  have seedToN := binary_divides hn (by omega : 0 < padicValNat 2 n)
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have useP {p d : ℕ} (pp : p.Prime) (gt : p≠2) (fd : p∣2^d+1) (lift : 2^d+1∣2^a+1) : p∣n :=
    (pp.dvd_mul.mp (fd.trans (lift.trans seedToN))).resolve_left
      (fun h => gt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  have mem {p : ℕ} (pp : p.Prime) (gt : p≠2) (dv : p∣n) (mult : 8∣n.factorization p) : p∈S := by
    have lo := (pp.dvd_iff_one_le_factorization hn.2.ne').mp dv
    exact (hS p).mpr ⟨pp,gt,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  constructor
  · rintro rfl
    have ord : orderOf (2 : ZMod 110849)=128*433 := directOrder (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have dv := useP prime_15495486909988609 (by decide) (d:=64*433) (by decide +kernel) (liftSeed ord seed res)
    have ex := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2.residue_obstruction hn.2.ne' prime_15495486909988609 dv bal gap
    have h1 := ex 1 17 (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := ex 2 29 (by decide) (by decide) (by decide) (by decide +kernel)
    have h4 := ex 4 73 (by decide) (by decide) (by decide) (by decide +kernel)
    have h32 := ex 32 257 (by decide) (by decide) (by decide) (by decide +kernel)
    have mult : 8 ∣ n.factorization 15495486909988609 := by omega
    exact ⟨mem prime_15495486909988609 (by decide) dv mult,mult,h32⟩
  · rintro rfl
    have ord : orderOf (2 : ZMod 143873)=128*281 := directOrder (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have dv := useP prime_31936490753 (by decide) (d:=64*281) (by decide +kernel) (liftSeed ord seed res)
    have ex := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2.residue_obstruction hn.2.ne' prime_31936490753 dv bal gap
    have h1 := ex 1 1723 (by decide) (by decide) (by decide) (by decide +kernel)
    have h4 := ex 4 17 (by decide) (by decide) (by decide) (by decide +kernel)
    have h16 := ex 16 97 (by decide) (by decide) (by decide) (by decide +kernel)
    have h32 := ex 32 193 (by decide) (by decide) (by decide) (by decide +kernel)
    have no5 := noFiveShift hn.2.ne' prime_31936490753 dv h19 (by decide) hS hs bal
    have h2 : n.factorization 31936490753%4 ≠ 2 := by
      intro e
      exact no5 (by simpa only [Nat.add_comm] using odd_multiple (d:=2) (r:=31936490753) e (by decide : 5 ∣ 31936490753^2+1))
    have mult : 8 ∣ n.factorization 31936490753 := by omega
    exact ⟨mem prime_31936490753 (by decide) dv mult,mult,h16,h32⟩

private theorem repeated_if_three {n q : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n)
    (h9 : ¬9 ∣ n) (h25 : ¬25 ∣ n)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hq : q.Prime) (hd : q ∣ n) (hne : q ≠ 5) (hm : q % 3 = 2) : q^2 ∣ n := by
  have simple {p : ℕ} (hp : p.Prime) (h : p ∣ n) (hs : ¬p^2 ∣ n) : n.factorization p = 1 := by
    have lo := (hp.dvd_iff_one_le_factorization hn).mp h
    have hi := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
    omega
  by_contra hh
  have eq5 := simple (by norm_num : Nat.Prime 5) h5 h25
  have eqq := simple hq hd hh
  let f (p : ℕ) := 1+p^n.factorization p
  have sub : ({q,5} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_primeFactors]
    exact ⟨⟨hq,hd,hn⟩,by norm_num,h5,hn⟩
  have dvdP := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [prod_pair hne] at dvdP
  change _ ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at dvdP
  rw [balance] at dvdP
  have d1 : 3 ∣ f q := by dsimp [f]; rw [eqq,pow_one]; omega
  have d2 : 3 ∣ f 5 := by dsimp [f]; rw [eq5]; decide
  have d9 : 3*3 ∣ 2*n := (mul_dvd_mul d1 d2).trans dvdP
  omega


set_option maxRecDepth 65536 in
private theorem extraSupport {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5∣n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hs : ∀ p∈S,128≤p)
    (seed : 110849 ∣ 2^(padicValNat 2 n)+1) (res : padicValNat 2 n%128=64) :
    ∃ p ∈ S, p%3=2 ∧ p≠110849 ∧ p∣2^(padicValNat 2 n)+1 ∧ orderOf (2 : ZMod p)=55424 := by
  obtain ⟨p,hp,gt,mod3,ne,ne5,d,ord⟩ := pair (Or.inl rfl) seed res
  have bd := binary_divides hn (by omega : 0<padicValNat 2 n)
  have hd := (hp.dvd_mul.mp (d.trans bd)).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  have small (q : ℕ) (prime : q.Prime) (ne2 : q≠2) (lt : q<128) : ¬q^2∣n :=
    fun bad => (Nat.not_le_of_lt lt) (hs _ ((hS q).mpr ⟨prime,ne2,bad⟩))
  have sq := repeated_if_three hn.2.ne' h5 (small 3 (by decide) (by decide) (by decide))
    (small 5 (by decide) (by decide) (by decide)) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn) hp hd ne5 mod3
  have ordR : orderOf (2 : ZMod 110849)=128*433 :=
    directOrder (by decide) (by decide) (by decide +kernel) (by decide)
  exact ⟨p,(hS p).mpr ⟨hp,by omega,sq⟩,mod3,ne,d,ord.trans ordR⟩

/-- Bound the odd multiplier after the companion prime 15495486909988609 is forced. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → 110849 ∈ S →
      110849 ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      (64 ∣ n.factorization 110849 ∧ n.factorization 110849 % 256 ≠ 128 ∧
       (110849=110849 → n.factorization 110849 % 128 = 64 →
        163841 ∈ S ∧ ∃ p ∈ S, p%3=2 ∧ p≠163841 ∧ p≠110849 ∧ p≠67280421310721)) →
    15495486909988609 ∈ S → 8 ∣ n.factorization 15495486909988609 → n.factorization 15495486909988609%64≠32 →
    (∃ p ∈ S, p%3=2 ∧ p≠110849 ∧ p∣2^(padicValNat 2 n)+1 ∧ orderOf (2 : ZMod p)=55424) →
    ∀ t : ℕ, padicValNat 2 n = 27712*(2*t+1) → t ≤ T

/-- Bound the odd multiplier after the companion prime 31936490753 is forced. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → 143873 ∈ S →
      143873 ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      (64 ∣ n.factorization 143873 ∧ n.factorization 143873 % 256 ≠ 128 ∧
       (143873=110849 → n.factorization 143873 % 128 = 64 →
        163841 ∈ S ∧ ∃ p ∈ S, p%3=2 ∧ p≠163841 ∧ p≠110849 ∧ p≠67280421310721)) →
    31936490753 ∈ S → 8 ∣ n.factorization 31936490753 → (n.factorization 31936490753%32≠16 ∧ n.factorization 31936490753%64≠32) →
    ∀ t : ℕ, padicValNat 2 n = 17984*(2*t+1) → t ≤ T


set_option maxRecDepth 65536 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2.H1 := by
  intro h1 h2 r _ _ _ _ _ _ key
  rcases key with rfl|rfl
  · obtain ⟨T,bound⟩ := h1
    refine ⟨55424*T+27712,?_⟩
    intro n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128 orig
    have ord : orderOf (2 : ZMod 110849)=128*433 :=
      directOrder (by decide) (by decide) (by decide +kernel) (by decide)
    obtain ⟨t,ht⟩ := residueSeed ord hseed hres
    obtain ⟨mem,mult,ex⟩ := (companion_exponents hn h19 hS (fun p hp => (hs p hp).1) hgap hseed hres).1 rfl
    have ep := extraSupport hn h5 hS (fun p hp => (hs p hp).1) hseed hres
    have lim := bound n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128 orig mem mult ex ep t ht
    calc padicValNat 2 n = 55424*t+27712 := by rw [ht]; ring
         _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ lim) _
  · obtain ⟨T,bound⟩ := h2
    refine ⟨35968*T+17984,?_⟩
    intro n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128 orig
    have ord : orderOf (2 : ZMod 143873)=128*281 :=
      directOrder (by decide) (by decide) (by decide +kernel) (by decide)
    obtain ⟨t,ht⟩ := residueSeed ord hseed hres
    obtain ⟨mem,mult,ex⟩ := (companion_exponents hn h19 hS (fun p hp => (hs p hp).1) hgap hseed hres).2 rfl
    have lim := bound n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128 orig mem mult ex t ht
    calc padicValNat 2 n = 35968*t+17984 := by rw [ht]; ring
         _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ lim) _

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H1_R1
