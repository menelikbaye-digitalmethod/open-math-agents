import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1

/-! Prime-power layers of an odd order quotient produce distinct primitive
prime factors even when the base plus one is divisible by that small prime. -/
namespace OMA.Erdos1052PrimePowerOrder
open Nat Finset

private theorem growth {x k:ℕ} (hx:4≤x) (hk:3≤k) : k*(x+1)<x^k+1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have sx: 16≤x^2 := by nlinarith
    nlinarith only [Nat.mul_le_mul_right x sx,hx,show x^3=x^2*x by ring]
  | succ k hk ih =>
    rw [pow_succ]
    have hkx : k*(x+1)≤x^k := by omega
    have lower : (k+1)*(x+1) ≤ k*(x+1)*x := by
      calc
        _ ≤ (k*x)*(x+1) := Nat.mul_le_mul_right (x+1) (by nlinarith only [hk, Nat.mul_le_mul_left k hx])
        _ = _ := by ring
    exact lt_add_one_of_le (lower.trans (Nat.mul_le_mul_right x hkx))

theorem prime_lift {x ell:ℕ} (hx:4≤x) (ep:ell.Prime) (eo:Odd ell) :
    ∃ z:ℕ,z.Prime ∧ z∣x^ell+1 ∧ ¬z∣x+1 ∧ orderOf (-(x:ZMod z))=ell ∧ ell<z := by
  have oddD : x+1∣x^ell+1 := by simpa using eo.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q,fac⟩:=oddD
  have el : 3≤ell := by have := ep.two_le;have := Nat.odd_iff.mp eo;omega
  have qbig : ell<Q := by
    by_contra! le
    have b:=growth hx el
    rw [fac] at b
    exact b.not_ge (by simpa only [Nat.mul_comm ell (x+1)] using Nat.mul_le_mul_left (x+1) le)
  have qpos : Q≠0 := by omega
  let : Fact ell.Prime := ⟨ep⟩
  have vp : padicValNat ell Q≤1 := by
    by_cases epd : ell ∣ x+1
    · have nx : ¬ell∣x := by
        intro hd
        have sub := Nat.dvd_sub epd hd
        have one : ell∣1 := by simpa using sub
        have := Nat.le_of_dvd one_pos one;omega
      have lte:=padicValNat.pow_add_pow (p:=ell) eo (x:=x) (y:=1) epd nx (n:=ell) eo
      have mul : padicValNat ell ((x+1)*Q)=padicValNat ell (x+1)+padicValNat ell Q :=
        padicValNat.mul (by omega) qpos
      rw [one_pow,fac,mul,padicValNat.self ep.one_lt] at lte
      omega
    · by_contra! yes
      have d : ell∣Q := by
        simpa only [pow_one] using (padicValNat_dvd_iff_le (p:=ell) qpos).mpr (show 1≤padicValNat ell Q by omega)
      have whole : ell∣x^ell+1 := fac ▸ dvd_mul_of_dvd_right d _
      have field := ZMod.pow_card (x:ZMod ell)
      apply epd
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr whole
      push_cast at e ⊢
      simpa only [field] using e
  have nodouble : ¬ell^2∣Q := fun h=>by
    have above := (padicValNat_dvd_iff_le (p:=ell) qpos).mp h
    omega
  have find : ∃ z:ℕ,z.Prime ∧ z∣Q ∧ z≠ell := by
    by_cases d : ell∣Q
    · obtain ⟨g,hg⟩:=d
      have g1 : 1<g := by
        by_contra! sm
        have := Nat.mul_le_mul_left ell sm
        rw [←hg,mul_one] at this;omega
      obtain ⟨z,zp,zd⟩:=Nat.exists_prime_and_dvd (n:=g) (by omega)
      refine ⟨z,zp,zd.trans (hg ▸ dvd_mul_left g ell),?_⟩
      rintro rfl
      exact nodouble (by rw [hg,pow_two];exact Nat.mul_dvd_mul_left _ zd)
    · obtain ⟨z,zp,zd⟩:=Nat.exists_prime_and_dvd (n:=Q) (by omega)
      exact ⟨z,zp,zd,fun eq=>d (eq ▸ zd)⟩
  obtain ⟨z,zp,zd,ne⟩:=find
  let : Fact z.Prime := ⟨zp⟩
  have whole : z∣x^ell+1 := fac ▸ dvd_mul_of_dvd_right zd _
  have geom : (Q:ℤ)=∑ i∈range ell, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x:ℤ)≠0 by positivity)
    have sum:=geom_sum_mul_neg (-(x:ℤ)) ell
    rw [eo.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at sum
    have eq : (x:ℤ)^ell+1=(x+1)*Q := by exact_mod_cast fac
    rw [sum];linarith
  have fresh : ¬z∣x+1 := by
    intro old
    have toZ:=congrArg (fun v:ℤ=>(v:ZMod z)) geom
    push_cast at toZ
    have z0 := (ZMod.natCast_eq_zero_iff _ _).mpr zd
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr old
    push_cast at e
    have one : -(x:ZMod z)=1 := by linear_combination -e
    rw [z0,one] at toZ
    have ell0 : (ell:ZMod z)=0 := by simpa using toZ.symm
    exact ne ((Nat.prime_dvd_prime_iff_eq zp ep).mp ((ZMod.natCast_eq_zero_iff _ _).mp ell0))
  have aa := (ZMod.natCast_eq_zero_iff _ _).mpr whole
  push_cast at aa
  have pow1 : (-(x:ZMod z))^ell=1 := by rw [eo.neg_pow];linear_combination -aa
  have sub : -(x:ZMod z)≠1 := by
    intro e; apply fresh;apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast;linear_combination -e
  have order := orderOf_eq_prime pow1 sub
  have nonzero : -(x:ZMod z)≠0 := by intro zz;rw [zz,zero_pow ep.ne_zero] at pow1;exact zero_ne_one pow1
  have div := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [order] at div
  have up := Nat.le_of_dvd (show 0<z-1 by have := zp.two_le;omega) div
  exact ⟨z,zp,whole,fresh,order,by omega⟩


theorem tower {x ell j : ℕ} (hx:2≤x) (ep:ell.Prime) (eo:Odd ell) (deep:2≤j) :
    ∃ z:ℕ,z.Prime ∧ z∣x^(ell^j)+1 ∧ ¬z∣x^(ell^(j-1))+1 ∧
      orderOf (-(x:ZMod z))=ell^j ∧ ell^j<z := by
  let k:=ell^(j-1)
  let y:=x^k
  have ke : ell^j=k*ell := by rw [←Nat.sub_add_cancel (by omega : 1≤j),pow_succ]
  have ko : Odd k := eo.pow
  have big : 4≤y := by
    have little : 2≤k := ep.two_le.trans (Nat.le_pow (show 0<j-1 by omega))
    have e : x^2≤x^k := Nat.pow_le_pow_right (by omega) little
    have xx : 4≤x^2 := by nlinarith
    exact xx.trans e
  obtain ⟨z,zp,whole,fresh,ord,_⟩:=prime_lift big ep eo
  let : Fact z.Prime := ⟨zp⟩
  have lifted : (-(x:ZMod z))^k=-(y:ZMod z) := by rw [ko.neg_pow]; simp [y,Nat.cast_pow]
  have yes : (-(x:ZMod z))^(ell^j)=1 := by rw [ke,pow_mul,lifted,←ord,pow_orderOf_eq_one]
  have no : (-(x:ZMod z))^k≠1 := by
    rw [lifted];intro e;apply fresh;apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast;linear_combination -e
  obtain ⟨t,tj,tw⟩:=(Nat.dvd_prime_pow ep).mp (orderOf_dvd_of_pow_eq_one yes)
  have tEq : t=j := by
    by_contra ne
    have d : orderOf (-(x:ZMod z))∣k := by rw [tw];exact pow_dvd_pow _ (by omega)
    exact no (orderOf_dvd_iff_pow_eq_one.mp d)
  have exactOrder : orderOf (-(x:ZMod z))=ell^j := by simpa [tEq] using tw
  have nz : -(x:ZMod z)≠0 := by intro h;rw [h,zero_pow (pow_ne_zero _ ep.ne_zero)] at yes;exact zero_ne_one yes
  have size:=ZMod.orderOf_dvd_card_sub_one nz
  rw [exactOrder] at size
  have le:=Nat.le_of_dvd (by have := zp.two_le;omega : 0<z-1) size
  exact ⟨z,zp,by rw [ke,pow_mul];exact whole,fresh,exactOrder,by omega⟩

theorem companion {a c d ell j : ℕ} {S:Finset ℕ} (cp:0<c) (dp:0<d) (da:d∣a)
    (odd:Odd (a/d)) (support:∀ p∈S,p.Prime) (balance:2^a+1∣c*∏ p∈S,p)
    (ep:ell.Prime) (eo:Odd ell) (deep:2≤j) (large:c≤ell^j) (factor:ell^j∣a/d) :
    ∃ z∈S, z∣2^a+1 ∧ orderOf (-(2^d:ZMod z))=ell^j ∧ ell^j<z := by
  obtain ⟨t,mul⟩:=factor
  have oddT : Odd t := odd.of_dvd_nat (mul ▸ dvd_mul_left t (ell^j))
  have eq : a=(d*ell^j)*t := by rw [←Nat.mul_div_cancel' da,mul,mul_assoc]
  obtain ⟨z,zp,div,_,order,huge⟩:=tower (Nat.le_pow dp) ep eo deep
  have expand : (2^d)^(ell^j)+1∣2^a+1 := by
    rw [eq,pow_mul,pow_mul]
    simpa only [one_pow] using oddT.nat_add_dvd_pow_add_pow ((2^d)^(ell^j)) 1
  have seed:=div.trans expand
  have sc : ¬z∣c := fun h=>(Nat.le_of_dvd cp h).not_gt (large.trans_lt huge)
  have prod := (zp.dvd_mul.mp (seed.trans balance)).resolve_left sc
  obtain ⟨p,sp,hp⟩:=(Prime.dvd_finsetProd_iff zp.prime _).mp prod
  have same: z=p := (Nat.prime_dvd_prime_iff_eq zp (support p sp)).mp hp
  exact ⟨z,same ▸ sp,seed,by simpa using order,huge⟩

end OMA.Erdos1052PrimePowerOrder

/-! A smooth order quotient is bounded unless it contains a high prime
power. Such a power produces another large prime in the 2-adic seed. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1

private theorem large_power {h M R : ℕ} (hp:0<h) (upper:M≤R) (rp:2≤R)
    (smooth:∀ p:ℕ,p.Prime → p∣h → p≤M) (large:R^(M+1)<h) :
    ∃ p∈h.primeFactors, 2≤h.factorization p ∧ R≤p^(h.factorization p) := by
  by_contra! no
  have small : ∀ p∈h.primeFactors, p≤M := fun p hp=>
    smooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have caps : ∀ p∈h.primeFactors, p^(h.factorization p)≤R := by
    intro p hp
    by_cases high:2≤h.factorization p
    · exact (no p hp high).le
    · have bound := (small p hp).trans upper
      interval_cases h.factorization p <;> simp_all [pow_zero,show 1≤R by omega]
  have sub : h.primeFactors⊆range (M+1) := fun p hp=>mem_range.mpr (Nat.lt_succ_of_le (small p hp))
  have cap_size : h.primeFactors.card≤M+1 := by simpa using Finset.card_le_card sub
  have prod : (∏ p ∈ h.primeFactors,p^(h.factorization p))≤∏ _ ∈ h.primeFactors,R :=
    Finset.prod_le_prod' caps
  rw [←Nat.prod_primeFactors_pow_factorization hp.ne',Finset.prod_const] at prod
  exact large.not_ge (prod.trans (Nat.pow_le_pow_right (by omega) cap_size))

/-- Bound the children for each fixed bound on the smooth order quotient. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ M T : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ q ∈ S, q ∣ 2^a+1 →
    (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
    a/(orderOf (2 : ZMod q)/2) ≤ T →
    ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
      p*r ∣ 1+q → min p r ≤ B

/-- Bound either child or the independent prime-power-order seed companion. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ M : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ q ∈ S, q ∣ 2^a+1 →
    (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
    ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
    let d := orderOf (2 : ZMod q)/2
    ∀ ell j z : ℕ, ell.Prime → ell≤M → 2≤j → max c 2≤ell^j → ell^j∣a/d →
      z∈S → z≠q → z∣2^a+1 → ¬z∣1+q → orderOf (-(2^d : ZMod z))=ell^j →
      min (min p r) z ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro short paired c hc powerful M
  obtain ⟨B₂,h₂⟩:=paired c hc powerful M
  let R:=max (max (max c 2) M) B₂
  have rtwo : 2≤R := (le_max_right c 2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have rM : M≤R := (le_max_right (max c 2) M).trans (le_max_left ..)
  have rc : max c 2≤R := (le_max_left (max c 2) M).trans (le_max_left ..)
  have rB : B₂≤R := le_max_right ..
  obtain ⟨B₁,h₁⟩:=short c hc powerful M (R^(M+1))
  refine ⟨max B₁ B₂,?_⟩
  intro a S b u ha hcard hsub prime heq q hq hseed smooth p r pp rp ps rs distinct pr
  let d:=orderOf (2 : ZMod q)/2
  have qne : q≠2 := by
    intro eq; exact (prime q hq).2 (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c)
  obtain ⟨dp,da,odd,_,qbase⟩:=half_order (by omega : 0<a) (prime q hq).1 qne hseed
  by_cases small : a/d≤R^(M+1)
  · exact (h₁ a S ha hcard hsub prime heq q hq hseed smooth small p r pp rp ps rs distinct pr).trans (le_max_left ..)
  have pos : 0<a/d := odd.pos
  obtain ⟨ell,mem,jdeep,size⟩:=large_power pos rM rtwo smooth (lt_of_not_ge small)
  let j:=(a/d).factorization ell
  have ep:=Nat.prime_of_mem_primeFactors mem
  have factor : ell^j∣a/d := (ep.pow_dvd_iff_le_factorization pos.ne').mpr le_rfl
  have eo : Odd ell := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors mem)
  have full := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega : 0<a) hc S heq
  have budget : 2^a+1∣c*∏ p∈S,p := (dvd_mul_right ..).trans full
  obtain ⟨z,zs,zseed,zo,zb⟩ := OMA.Erdos1052PrimePowerOrder.companion hc.pos dp da odd
    (fun p hp=>(prime p hp).1) budget ep eo jdeep ((le_max_left c 2).trans (rc.trans size)) factor
  have neq : z≠q := by
    intro eq
    subst z
    have qzero := (ZMod.natCast_eq_zero_iff _ _).mpr qbase
    push_cast at qzero
    have h : -(2^d:ZMod q)=1 := by linear_combination -qzero
    rw [h,orderOf_one] at zo
    have := rtwo.trans (size.trans zo.ge)
    omega
  have no_shift := seed_prime_avoids_shift hc.pos (prime z zs).1 ((rc.trans size).trans_lt zb) zseed hq
    (fun p hp=>(prime p hp).1) full
  have bound := h₂ a S ha hcard hsub prime heq q hq hseed smooth p r pp rp ps rs distinct pr
    ell j z ep (smooth ell ep (Nat.dvd_of_mem_primeFactors mem)) jdeep (rc.trans size) factor zs neq zseed no_shift zo
  have bigger : B₂<z := (rB.trans size).trans_lt zb
  exact (by omega : min p r≤B₂).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1
