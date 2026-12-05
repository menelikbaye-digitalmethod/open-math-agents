import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1
import Mathlib

/-! Sparse prime-power indices, direct prime sources and the remaining one-23 branch.
The equal-order prime pairs use the Aurifeuillian factorization and multiplicative
order lemmas identified in the comments below. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R2

open Finset

namespace Aurif

/- Source: Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.lean -/
set_option maxHeartbeats 1200000 in
theorem aurifeuillean_factorization {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) ∧
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) = 2 ^ (4 * k + 2) + 1 ∧
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle1 : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 := by omega
  refine ⟨hle, ?_, ?_⟩
  · have h1 : (2 : ℤ) ^ (4 * k + 2) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    zify [hle1]
    rw [h1]
    linear_combination -h2
  · apply Nat.coprime_of_dvd
    intro q hqp hqL hqM
    have h2k2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have hdiff : (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) - (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) =
        2 ^ (k + 2) := by omega
    have hq_diff : q ∣ 2 ^ (k + 2) := by
      rw [← hdiff]
      exact Nat.dvd_sub hqM hqL
    have hq2 : q = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow hq_diff)).resolve_left hqp.ne_one
    subst hq2
    have h2_pow1 : 2 ∣ 2 ^ (2 * k + 1) := by
      rw [show 2 * k + 1 = (2 * k) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    have h2_pow2 : 2 ∣ 2 ^ (k + 1) := by
      rw [pow_succ']
      exact dvd_mul_right 2 _
    have hqM' : 2 ∣ (2 ^ (2 * k + 1) + 2 ^ (k + 1)) + 1 := by rwa [add_right_comm]
    have h2_dvd_one : 2 ∣ 1 := (Nat.dvd_add_right (dvd_add h2_pow1 h2_pow2)).mp hqM'
    omega

/- Source: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.lean -/
set_option maxHeartbeats 1200000 in
theorem exponent_prime_avoids {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    ¬ q ∣ 4^(q^k)+1 := by
  let : Fact q.Prime := ⟨hp⟩
  have frob (j : ℕ) : (4:ZMod q)^(q^j)=4 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  intro d
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  rw [frob] at z
  have q5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at z ⊢; exact z)
  exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd (by decide) q5)

set_option maxHeartbeats 1200000 in
theorem primitive_layer {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    let a := 4^(q^k)
    let c := (a^q+1)/(a+1)
    1<c ∧ (a+1).Coprime c ∧ c%3=1 := by
  intro a c
  have qodd := hp.odd_of_ne_two (by omega : q≠2)
  have apos : 2 ≤ a := by
    have h:=Nat.pow_le_pow_right (by decide : 0<4) (Nat.pow_pos hp.pos : 1 ≤ q^k)
    simpa [a] using (show 2 ≤ 4^1 from by decide).trans h
  have div : a+1∣a^q+1 := by simpa using qodd.nat_add_dvd_pow_add_pow a 1
  have eq : (a+1)*c=a^q+1 := Nat.mul_div_cancel' div
  have large : 1<c := by
    have h2 := Nat.pow_le_pow_right (show 0<a by omega) (show 2≤q by omega)
    have hw : a+1 < a^q+1 := by nlinarith
    by_contra! small
    have back := Nat.mul_le_mul_left (a+1) small
    rw [eq,Nat.mul_one] at back
    omega
  refine ⟨large,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro r hr ra rc
    have nr : ¬r ∣ a := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr ra)
    have re : r≠2 := by
      rintro rfl
      exact nr ((by decide : 2∣4).trans (dvd_pow_self 4 (Nat.pow_pos hp.pos).ne'))
    let : Fact r.Prime := ⟨hr⟩
    have rq : r≠q := by rintro rfl; exact exponent_prime_avoids hr hq k ra
    have no : ¬r ∣ q := fun h => rq ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
    have lte := padicValNat.pow_add_pow (hr.odd_of_ne_two re) (y:=1) ra nr qodd
    rw [one_pow,padicValNat.eq_zero_of_not_dvd no,Nat.add_zero,←eq,
      padicValNat.mul (by omega : a+1≠0) (by omega : c≠0)] at lte
    have val := (padicValNat_dvd_iff_le (by omega : c≠0)).mp
      (show r^1∣c by simpa using rc)
    omega
  · have a3 : a≡1 [MOD 3] := by simpa only [one_pow] using
      (show 4≡1 [MOD 3] by decide).pow (q^k)
    have ap3 : a^q≡1 [MOD 3] := by simpa only [one_pow] using a3.pow q
    have s3 : (a+1)%3=2 := a3.add_right 1
    have t3 : (a^q+1)%3=2 := ap3.add_right 1
    have em := congrArg (fun x : ℕ => x%3) eq
    change ((a+1)*c)%3=(a^q+1)%3 at em
    rw [Nat.mul_mod,s3,t3] at em
    have : c%3=0 ∨ c%3=1 ∨ c%3=2 := by omega
    rcases this with h|h|h <;> simp_all

/- Source: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean -/
set_option maxHeartbeats 1200000 in
theorem layer_order {p j r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hnew : r ∣ 2^(2*(p^j*p))+1) (hold : ¬r ∣ 2^(2*(p^j))+1) :
    orderOf (2 : ZMod r) = 4*p^(j+1) := by
  let : Fact r.Prime := ⟨hr⟩
  have htwo : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  have hneg_ne : (-1 : ZMod r) ≠ 1 := fun h => htwo (by linear_combination -h)
  have hnewZ : (2 : ZMod r)^(2*(p^j*p)) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr hnew
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have holdZ : (2 : ZMod r)^(2*p^j) ≠ -1 := by
    intro h
    apply hold
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    rw [h]; simp
  let d := p^(j+1)
  have hneg : ((2 : ZMod r)^d)^2 = -1 := by rw [←pow_mul,mul_comm d,show d=p^j*p from pow_succ ..]; exact hnewZ
  have hpow : ((2 : ZMod r)^d)^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,hneg]; norm_num
  have h4 : orderOf ((2 : ZMod r)^d)=4 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · change ¬ ((2 : ZMod r)^d)^2=1
      rw [hneg]; exact hneg_ne
    · exact hpow
  have hd4 : 4 ∣ orderOf (2 : ZMod r) := h4 ▸ orderOf_pow_dvd (x:=(2 : ZMod r)) d
  obtain ⟨t,ht⟩ := hd4
  have ht' : t ∣ d := by
    apply (mul_dvd_mul_iff_left (by decide : (4 : ℕ) ≠ 0)).mp
    rw [←ht,orderOf_dvd_iff_pow_eq_one,mul_comm 4,pow_mul]
    exact hpow
  have htold : ¬ t ∣ p^j := by
    intro hdiv
    have ho : orderOf (2 : ZMod r) ∣ 4*p^j := ht ▸ Nat.mul_dvd_mul_left 4 hdiv
    have hsq : ((2 : ZMod r)^(2*p^j))^2=1 := by
      rw [←pow_mul,show 2*p^j*2=4*p^j by ring]
      exact orderOf_dvd_iff_pow_eq_one.mp ho
    rcases sq_eq_one_iff.mp hsq with h1 | hm
    · rw [←mul_assoc,pow_mul,h1,one_pow] at hnewZ
      exact hneg_ne hnewZ.symm
    · exact holdZ hm
  rw [ht,Nat.eq_prime_pow_of_dvd_least_prime_pow hp htold ht']


/- Source: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean -/
set_option maxHeartbeats 1200000 in
theorem layer_modulus {p j r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr2 : r≠2)
    (hnew : r ∣ 2^(2*(p^j*p))+1) (hold : ¬r ∣ 2^(2*p^j)+1) : 4*p^(j+1) ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  rw [←layer_order hp hr hr2 hnew hold]
  apply ZMod.orderOf_dvd_card_sub_one
  change ((2 : ℕ) : ZMod r) ≠ 0
  intro h
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h))

end Aurif

namespace Aurif

/-- Both coprime Aurifeuillean factors have a prime of full order at every prime-power index. -/
theorem primitive_pair {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (j : ℕ) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧
      r ∣ 4^(p^(j+1))+1 ∧ s ∣ 4^(p^(j+1))+1 ∧
      orderOf (2 : ZMod r) = 4*p^(j+1) ∧ orderOf (2 : ZMod s) = 4*p^(j+1) := by
  let b := 4^(p^j)
  let c := (b^p+1)/(b+1)
  have hpodd := hp.odd_of_ne_two (by omega : p≠2)
  have hdiv : b+1 ∣ b^p+1 := by simpa using hpodd.nat_add_dvd_pow_add_pow b 1
  have eq : (b+1)*c=b^p+1 := Nat.mul_div_cancel' hdiv
  have hc : (b+1).Coprime c := (primitive_layer hp h5 j).2.1
  obtain ⟨k, he⟩ := hpodd.pow (n:=j+1)
  have he' : p^j*p=2*k+1 := by simpa [pow_succ] using he
  have pj : 1 ≤ p^j := Nat.pow_pos hp.pos
  have big : 2*p^j < 2*k := by nlinarith [Nat.mul_le_mul_left (p^j) (show 6 ≤ p by omega)]
  have kpos : 1 ≤ k := by omega
  obtain ⟨_, fac, cop⟩ := aurifeuillean_factorization kpos
  let L := 2^(2*k+1)+1-2^(k+1)
  let H := 2^(2*k+1)+1+2^(k+1)
  have seedeq : b^p+1=2^(4*k+2)+1 := by
    change (4^(p^j))^p+1=_
    rw [←pow_mul, show (4:ℕ)=2^2 by decide,←pow_mul, he']
    congr 2; omega
  have ne : L*H=b^p+1 := fac.trans seedeq.symm
  have eb : 2^(2*p^j)=b := by rw [pow_mul]; rfl
  have t := Nat.pow_lt_pow_right (by decide : 1 < 2) big
  rw [eb] at t
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ 2*k by omega)
  have uu : 2^(2*k+1)=2*2^(2*k) := pow_succ' ..
  have bl : b+1<L := by dsimp [L]; omega
  have bh : b+1<H := bl.trans_le ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
  have prime_half {B : ℕ} (ds : B∣b^p+1) (hb : b+1<B) :
      ∃ r, r.Prime ∧ r∣B ∧ r∣b^p+1 ∧ orderOf (2 : ZMod r)=4*p^(j+1) := by
    have nc : ¬ B.Coprime c := by
      intro h
      rw [←eq] at ds
      exact (Nat.not_le_of_gt hb) (Nat.le_of_dvd (Nat.succ_pos b) (h.dvd_of_dvd_mul_right ds))
    obtain ⟨r,hr,rb,rc⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    have ro : ¬r∣b+1 := fun ro => hr.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp hc) ▸ Nat.dvd_gcd ro rc)
    have rs := rb.trans ds
    have identity : 2^(2*(p^j*p))+1=b^p+1 := by
      rw [pow_mul,pow_mul]; rfl
    have rs2 : r∣2^(2*(p^j*p))+1 := identity ▸ rs
    have re : r≠2 := by
      rintro rfl
      have hh : 2∣2^(2*(p^j*p)) := dvd_pow_self 2 (by positivity)
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right hh).mp rs2)
    exact ⟨r,hr,rb,rs,layer_order hp hr re rs2 (by rwa [eb])⟩
  obtain ⟨r,hr,rl,rn,rr⟩ := prime_half (ne ▸ dvd_mul_right L H) bl
  obtain ⟨s,hs,sh,sn,sr⟩ := prime_half (ne ▸ dvd_mul_left H L) bh
  have diff : r≠s := by
    rintro rfl
    exact hr.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp cop) ▸ Nat.dvd_gcd rl sh)
  exact ⟨r,s,hr,hs,diff,by simpa [b,pow_succ,pow_mul] using rn,
    by simpa [b,pow_succ,pow_mul] using sn,rr,sr⟩

end Aurif

open Finset

namespace Aurif

private theorem seed_lift {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a / 2) :
    4^d+1 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have oddprod : Odd (d*k) := Nat.odd_iff.mpr (by omega)
  have oddk : Odd k := (Nat.odd_mul.mp oddprod).2
  have eq : a = 2*(d*k) := by omega
  have peq : 2^a = (4^d)^k := by rw [eq,pow_mul,pow_mul]; rfl
  rw [peq]
  simpa only [one_pow] using oddk.nat_add_dvd_pow_add_pow (4^d) 1

/-- Each distinct prime-power index costs two distinct seed primes with matching order. -/
theorem seed_ledger {a : ℕ} (ha : a % 4 = 2) (I : Finset ℕ)
    (indices : ∀ d∈I, d ∣ a/2 ∧ ∃ p j : ℕ, p.Prime ∧ 5 < p ∧ d = p^(j+1)) :
    2*I.card ≤ ((2^a+1).primeFactors.filter
      (fun r => ∃ d ∈ I, orderOf (2 : ZMod r) = 4*d)).card := by
  classical
  let S := (2^a+1).primeFactors
  let W (d : ℕ) := S.filter (fun r => orderOf (2 : ZMod r) = 4*d)
  have two (d : ℕ) (hd : d∈I) : 2 ≤ (W d).card := by
    obtain ⟨da,p,j,hp,h5,rfl⟩ := indices d hd
    obtain ⟨r,s,hr,hs,ne,rd,sd,ro,so⟩ := primitive_pair hp h5 j
    have lift := seed_lift ha da
    apply one_lt_card.mpr
    exact ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,rd.trans lift,by positivity⟩,ro⟩,
      s,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs,sd.trans lift,by positivity⟩,so⟩,ne⟩
  have dis : (I : Set ℕ).PairwiseDisjoint W := by
    intro d hd e he ne
    apply Finset.disjoint_left.mpr
    intro r hr hs
    have h1 := (mem_filter.mp hr).2
    have h2 := (mem_filter.mp hs).2
    change orderOf (2 : ZMod r) = 4*d at h1
    change orderOf (2 : ZMod r) = 4*e at h2
    omega
  calc
    2*I.card = ∑ _d ∈ I, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ I, (W d).card := sum_le_sum two
    _ = (I.biUnion W).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card (by
      intro r hr
      obtain ⟨d,hd,hw⟩ := mem_biUnion.mp hr
      obtain ⟨hs,ho⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hs,d,hd,ho⟩)

end Aurif

private theorem not_three {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=23)
    (ha : padicValNat 2 n = 2*u) (hu : Odd u) (source : 103 ∣ n) : ¬3 ∣ u := by
  rintro ⟨k,hk⟩
  have ko : Odd k := (Nat.odd_mul.mp (hk ▸ hu)).2
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have sm : 103 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,source,hn.2.ne'⟩
  have es := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' unique).2 103 sm (by decide) (by decide)
  have tree : 13 ∣ 1+103^n.factorization 103 := by rw [es]; decide
  have seed : 13 ∣ 1+2^n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two,ha,hk,show 2*(3*k)=6*k by ring,pow_mul]
    exact (by decide : 13 ∣ 1+2^6).trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow 1 (2^6))
  have sq : 13*13 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ two,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨by decide,sm⟩), ← mul_assoc]
    exact Dvd.dvd.mul_right (mul_dvd_mul seed tree) _
  have dn : 13^2 ∣ n := (by decide : Nat.Coprime (13^2) 2).dvd_of_dvd_mul_left (by simpa only [pow_two] using sq)
  have impossible := (unique 13).mp ⟨by decide,by decide,dn⟩
  omega

theorem outside_edge {n u r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=23)
    (ha : padicValNat 2 n = 2*u) (hr : r ∈ n.primeFactors)
    (roff : r ∉ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ))
    (nobin : ¬ r ∣ 1+4^u) (norep : ¬ r ∣ 1+23^n.factorization 23) :
    ∃ s ∈ n.primeFactors, s ∉ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ) ∧
      r < s ∧ r ∣ s+1 := by
  let C : Finset ℕ := {2,3,5,7,13,23,103,367,733,823,4231,8191,8461}
  have num : ∀ k ∈ C, k ≠ 2 → k ≠ 23 → (k+1).primeFactors ⊆ C := by decide +kernel
  have rp := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have supplies : r ∣ ∏ s ∈ n.primeFactors, (1+s^n.factorization s) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact rd.mul_left 2
  obtain ⟨s,sm,src⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp supplies
  have s2 : s ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul] at src
    exact nobin src
  have s23 : s ≠ 23 := by rintro rfl; exact norep src
  have e := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' unique).2 s sm s2 s23
  rw [e,pow_one,add_comm] at src
  have sc : s ∉ C := fun h => roff (num s h s2 s23 (Nat.mem_primeFactors.mpr ⟨rp,src,by positivity⟩))
  have r2 : r ≠ 2 := by rintro rfl; exact roff (by decide)
  have sp := Nat.prime_of_mem_primeFactors sm
  have odd := Nat.odd_iff.mp (sp.odd_of_ne_two s2)
  have ro := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have le := Nat.le_of_dvd (by omega : 0<s+1) src
  have ne : r ≠ s := by
    intro eq
    have self : r ∣ r+1 := eq ▸ src
    exact rp.not_dvd_one (by simpa using Nat.dvd_sub self (dvd_refl r))
  exact ⟨s,sm,sc,by omega,src⟩

def H1 : Prop :=
  ∀ (n u : ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=23) →
    n.factorization 23 % 32 = 0 → padicValNat 2 n = 2*u → 12 ≤ u → Odd u →
    ((∃ p h : ℕ, p.Prime ∧ 2^21 ≤ p ∧ u=p^(h+1)) ∨
      ((u.divisors.erase 1).card:ℝ)*((1+Real.log (2*(u.minFac:ℝ)))/(4*u.minFac)) ≤ 1/65536) →
    1/20000 < ∑ r ∈ (n.primeFactors \ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ)) \ (1+4^u).primeFactors, (1:ℝ)/r

def H2 : Prop :=
  ∀ (n u : ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=23) →
    n.factorization 23%32=0 → padicValNat 2 n = 2*u → Odd u → ¬3 ∣ u →
    (2*u)%20 ≠ 10 → (2*u)%28 ≠ 14 →
    (∀ r ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), r ∣ n) →
    281 < u.minFac → (u.minFac%8=1 ∨ u.minFac%8=3) →
    (∀ r ∈ n.primeFactors, r ∉ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ) →
      r ∣ 1+4^u ∨ r ∣ 1+23^n.factorization 23) → u.minFac ≤ 7000

def H3 : Prop :=
  ∃ B : ℕ, ∀ (n u : ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=23) →
    n.factorization 23%32=0 → padicValNat 2 n = 2*u → Odd u → ¬3 ∣ u →
    (2*u)%20 ≠ 10 → (2*u)%28 ≠ 14 →
    (∀ r ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), r ∣ n) →
    281 < u.minFac → (u.minFac%8=1 ∨ u.minFac%8=3) →
    2^21 ≤ u.minFac →
    (∃ r ∈ n.primeFactors, r ∉ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ) ∧
      ¬r ∣ 1+4^u ∧ ¬r ∣ 1+23^n.factorization 23 ∧
      ∃ s ∈ n.primeFactors, s ∉ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ) ∧ r < s ∧ r ∣ s+1) →
    ((∑ r ∈ (n.primeFactors \ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ)) \ (1+4^u).primeFactors, (1:ℝ)/r) ≤ 1/20000 →
      (¬∃ p h : ℕ, p.Prime ∧ u=p^(h+1)) ∧
      1/65536 < ((u.divisors.erase 1).card:ℝ)*((1+Real.log (2*(u.minFac:ℝ)))/(4*u.minFac))) →
    (∀ I : Finset ℕ, (∀ d ∈ I, d ∣ u ∧ ∃ p j : ℕ, p.Prime ∧ 5<p ∧ d=p^(j+1)) →
      2*I.card ≤ ((2^(2*u)+1).primeFactors.filter
        (fun r => ∃ d ∈ I, orderOf (2 : ZMod r) = 4*d)).card) →
    u.minFac ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1.H1 := by
  classical
  rintro outside terminals ⟨B,remaining⟩
  refine ⟨max (2^21) B,?_⟩
  intro n hn unique e32 e20 e28 mod4 mandatory low res
  let u := padicValNat 2 n / 2
  have ha : padicValNat 2 n = 2*u := by dsimp [u]; omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have n3 : ¬ 3 ∣ u := not_three hn unique ha odd (mandatory 103 (by decide))
  change ¬3 ∣ padicValNat 2 n / 2 at n3
  simp only [if_neg n3] at low res ⊢
  change 281<u.minFac at low
  change u.minFac%8=1 ∨ u.minFac%8=3 at res
  change u.minFac ≤ _
  by_cases big : 2^21 ≤ u.minFac
  · have tall : 12 ≤ u := by have le := Nat.minFac_le odd.pos; omega
    rw [ha] at e20 e28
    by_cases all : ∀ r ∈ n.primeFactors, r ∉ ({2,3,5,7,13,23,103,367,733,823,4231,8191,8461}:Finset ℕ) →
        r ∣ 1+4^u ∨ r ∣ 1+23^n.factorization 23
    · have small := terminals n u hn unique e32 ha odd n3 e20 e28 mandatory low res all
      omega
    · push Not at all
      obtain ⟨r,rm,rC,nb,nz⟩ := all
      have edge := outside_edge hn unique ha rm rC nb nz
      apply le_trans (remaining n u hn unique e32 ha odd n3 e20 e28 mandatory low res big
        ⟨r,rm,rC,nb,nz,edge⟩ ?_ ?_) (le_max_right _ _)
      · intro small
        constructor
        · rintro ⟨p,k,hp,eq⟩
          have mp : u.minFac=p := by rw [eq,hp.pow_minFac (by omega)]
          exact (not_lt_of_ge small) (outside n u hn unique e32 ha tall odd (Or.inl ⟨p,k,hp,by omega,eq⟩))
        · by_contra! few
          exact (not_lt_of_ge small) (outside n u hn unique e32 ha tall odd (Or.inr few))
      · intro I indices
        apply Aurif.seed_ledger (by omega)
        simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using indices
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R2
