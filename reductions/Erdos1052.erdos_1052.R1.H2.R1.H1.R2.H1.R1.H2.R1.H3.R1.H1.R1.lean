import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Orders of prime divisors of a unitary component bound the possible supplying exponents. The local odd-base primitive-divisor lemmas below are from the merged reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R4. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H1_R1
open Finset Polynomial
open scoped Classical BigOperators

private theorem root_of_factor {p k z : ℕ} (hp : p.Prime)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic k ℤ)).natAbs) :
    IsRoot (cyclotomic k (ZMod p)) (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (z : ZMod p) = Int.castRingHom (ZMod p) (z : ℤ) := by simp
  rw [IsRoot.def, ← map_cyclotomic_int k (ZMod p), eval_map, hcast,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.1
  exact_mod_cast hd

private theorem double_cyclo_dvd {d z : ℕ} (hd : 0 < d) (hz : 1 < z) :
    (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs ∣ z^d+1 := by
  have hmem : d ∈ (2*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have h' := map_dvd (evalRingHom (z : ℤ)) h
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h'
  have hz' : (1:ℤ) < z := by exact_mod_cast hz
  have hne : (z : ℤ)^d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hz' hd.ne'))
  have he : (z : ℤ)^(2*d)-1 = ((z:ℤ)^d-1)*((z:ℤ)^d+1) := by rw [mul_comm 2 d,pow_mul]; ring
  rw [he] at h'
  have hv := (mul_dvd_mul_iff_left hne).mp h'
  have heval : (z : ℤ)^d + 1 = ((z^d+1 : ℕ) : ℤ) := by push_cast; rfl
  rw [heval] at hv
  exact Int.natAbs_dvd_natAbs.mpr hv

private theorem odd_factor {z d : ℕ} (hz : 3 ≤ z) (hzodd : Odd z) (hd : 1 < d) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs := by
  let v := (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs
  have hv : 2 < v := by
    have h := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := z) (by omega) (by omega)
    dsimp [v]
    omega
  by_cases ht : 2 ∣ v
  · have evenD : Even d := by
      by_contra h
      have ho : Odd d := Nat.not_even_iff_odd.mp h
      obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd.ne'
      have hr2 : r ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hrd))
      have hnot {q : ℕ} (hq : q.Prime) (k : ℕ) : q^k ≠ 2*d := by
        intro he
        have h2 : 2 ∣ q^k := he ▸ dvd_mul_right 2 d
        have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h2)
        have hdr : r ∣ q^k := he ▸ hrd.mul_left 2
        have hqr := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdr)
        omega
      have hroot := root_of_factor Nat.prime_two ht
      have hz1 : (z : ZMod 2) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact Nat.odd_iff.mp hzodd
      rw [hz1, IsRoot.def,eval_one_cyclotomic_not_prime_pow hnot] at hroot
      exact one_ne_zero hroot
    obtain ⟨k,hk⟩ := evenD
    have he : z^d % 4 = 1 := by
      have hz2 : z^2 %4=1 := by obtain ⟨j,hj⟩ := hzodd; rw [hj]; ring_nf; omega
      rw [hk, ← two_mul, pow_mul,Nat.pow_mod,hz2,one_pow]; decide
    have hno : ¬4 ∣ v := fun he' => by
      have h4 := he'.trans (double_cyclo_dvd (d := d) (z := z) (by omega) (by omega))
      omega
    obtain ⟨w,hw⟩ := ht
    obtain ⟨p,hp,hdw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
    have hdv : p ∣ v := hw ▸ hdw.mul_left 2
    refine ⟨p,hp,?_,hdv⟩
    rintro rfl
    exact hno (by omega)
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    exact ⟨p,hp,fun h => ht (h ▸ hp'), hp'⟩

private theorem cyclo_order {z N p : ℕ} (hp : p.Prime) (hN : N≠0)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic N ℤ)).natAbs) :
    orderOf (z : ZMod p) = ordCompl[p] N := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((ordCompl[p] N : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hN)
  have h := root_of_factor hp hd
  have eq : p^N.factorization p * ordCompl[p] N = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hr := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R:=ZMod p)
    (p:=p) (k:=N.factorization p) (m:=ordCompl[p] N) (μ:=(z:ZMod p))).mp (by rw [eq]; exact h)
  exact hr.eq_orderOf.symm

private theorem other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
    (hN : N≠0) (hpz : ¬p∣z) (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) (hrN : r∣N) :
    r<p := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) hrN
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  rw [← cyclo_order hp hN hd] at hv
  have hpm : orderOf (z : ZMod p) ∣ p-1 := ZMod.orderOf_dvd_card_sub_one
    (mt (CharP.cast_eq_zero_iff _ _ _).1 hpz)
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (hv.trans hpm)
  omega

private theorem exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
    (hp : p.Prime) (ho : Odd p) (hpN : p∣N)
    (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) :
    ((eval (z:ℤ) (cyclotomic N ℤ)).natAbs).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := N/p
  have keq : k*p=N := Nat.div_mul_cancel hpN
  have hk : 0<k := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hklt : k<N := by rw [←keq]; exact lt_mul_of_one_lt_right hk hp.one_lt
  have hkdiv : k∣N := keq ▸ dvd_mul_right k p
  let x := z^k
  have hx : 1<x := one_lt_pow₀ hz hk.ne'
  have horder : orderOf (z:ZMod p) ∣ k := by
    rw [cyclo_order hp hN.ne' hd,← Nat.ordCompl_div_of_dvd hp hpN]
    exact Nat.ordCompl_dvd _ _
  have hxg : (x:ZMod p)=1 := by simpa [x] using (orderOf_dvd_iff_pow_eq_one.mp horder)
  have hsub : p∣x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hx.le,Nat.cast_one,hxg,sub_self])
  have hxn : ¬ p∣x := fun h => by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact one_ne_zero (hxg ▸ this)
  have val := padicValNat.pow_sub_pow ho hx hsub hxn (n:=p) hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have D := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hkdiv,hklt⟩)
  have E := map_dvd (evalRingHom (z:ℤ)) D
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at E
  have ex1 : (z:ℤ)^k-1=((x-1:ℕ):ℤ) := by rw [Nat.cast_sub hx.le]; push_cast; rfl
  have ex2 : (z:ℤ)^N-1=((x^p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_one,←keq,pow_mul]
    push_cast
    rfl
  rw [ex1,ex2] at E
  have dd := Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at dd
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have vpos : V≠0 := by
    have le := sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) (by omega : 1<N) (by omega)
    change z-1<V at le; omega
  have xn : x^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp.ne_zero)
  have g := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.sub_ne_zero_of_lt hx) vpos) xn).mpr dd p
  rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hx) vpos,Finsupp.add_apply] at g
  rw [Nat.factorization_def _ hp,Nat.factorization_def (x^p-1) hp,val] at g
  change V.factorization p ≤ 1
  omega

/-- Bang's primitive-divisor theorem in the odd-base, even-index range required here. -/
private theorem primitive_odd_shift {z e : ℕ} (hz : 3≤z) (ho : Odd z) (he : 2≤e) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣z^e+1 ∧ orderOf (z : ZMod p)=2*e := by
  let N := 2*e
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have hN : 1<N := by dsimp [N]; omega
  have hD : V∣z^e+1 := double_cyclo_dvd (by omega) (by omega)
  have nz (p : ℕ) (hp : p.Prime) (hd : p∣V) : ¬p∣z := by
    intro hpz
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpz (by omega : e≠0))).mpr (hd.trans hD))
  by_contra! bad
  have all (p : ℕ) (hp : p.Prime) (hd : p∣V) : p∣N := by
    by_contra hpN
    have hp2 : p≠2 := fun eq => hpN (eq ▸ dvd_mul_right 2 e)
    have o := cyclo_order hp hN.ne_zero hd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hpN)] at o
    exact bad p hp hp2 (hd.trans hD) o
  obtain ⟨r,hr,hr2,hrd⟩ := odd_factor hz ho (by omega : 1<e)
  have rV : r∣V := hrd
  have rn := all r hr rV
  have uniq (p : ℕ) (hp : p.Prime) (hpV : p∣V) : p=r := by
    by_contra ne
    have a := other_index_prime hp hr (Ne.symm ne) hN.ne_zero (nz _ hp hpV) hpV rn
    have b := other_index_prime hr hp ne hN.ne_zero (nz _ hr rV) rV (all p hp hpV)
    omega
  have once := exceptional_once (by omega : 1<z) hN.le hr (hr.odd_of_ne_two hr2) rn rV
  have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=z) hN (by omega)
  change (z-1)^N.totient<V at hb
  have v0 : V≠0 := by omega
  have dv : V∣r := by
    rw [← Nat.factorization_le_iff_dvd v0 hr.ne_zero]
    intro p
    by_cases hp : p.Prime
    · by_cases h : p∣V
      · rw [uniq p hp h,hr.factorization_self]; exact once
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have t := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd rn)
  rw [Nat.totient_prime hr] at t
  have A : r ≤ 2^(r-1) := by have := (r-1).lt_two_pow_self; have := hr.pos; omega
  have B : 2^(r-1) ≤ (z-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) t).trans (Nat.pow_le_pow_left (by omega) _)
  have := Nat.le_of_dvd hr.pos dv
  omega

private theorem odd_component {n z a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (cop : a.Coprime 2) (dvd : a ∣ z^(n.factorization z)+1) :
    a ∣ n := by
  have component := Finset.dvd_prod_of_mem (fun x : ℕ => 1+x^(n.factorization x)) hz
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.add_comm 1] at component
  exact cop.dvd_of_dvd_mul_left (dvd.trans component)

private theorem order_witness {n z p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (z3 : 3 ≤ z) (zo : Odd z) (large : 2 ≤ d)
    (pd : p ∣ d) (liftD : z^d+1 ∣ z^(n.factorization z)+1) :
    ∃ q ∈ n.primeFactors, orderOf (z : ZMod q) = 2*d ∧ 2*p ∣ q-1 := by
  obtain ⟨q,qp,q2,factor,ord⟩ := primitive_odd_shift z3 zo large
  have cop := (Nat.coprime_primes qp Nat.prime_two).mpr q2
  have qn := odd_component hn hz cop (factor.trans liftD)
  letI : Fact q.Prime := ⟨qp⟩
  have nz : ¬ q ∣ z := by
    intro dz
    exact qp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow dz (by omega : d ≠ 0))).mpr factor)
  have groupOrder : orderOf (z : ZMod q) ∣ q-1 :=
    ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 nz)
  rw [ord] at groupOrder
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩, ord,
    (Nat.mul_dvd_mul_left 2 pd).trans groupOrder⟩

/-- Each admissible divisor gives a different prime: the order of the same base recovers the divisor. -/
theorem order_capacity {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (z3 : 3 ≤ z) (zo : Odd z) (pp : p.Prime) :
    (((n.factorization z).divisors.filter (fun d => p ∣ d ∧ Odd (n.factorization z / d))).card ≤ (n.primeFactors.filter (fun q => 2*p ∣ q-1)).card) := by
  classical
  let e := n.factorization z
  let D := e.divisors.filter (fun d => p ∣ d ∧ Odd (e/d))
  let Q := n.primeFactors.filter (fun q => 2*p ∣ q-1)
  change D.card ≤ Q.card
  have find (d : ℕ) (hd : d ∈ D) : ∃ q ∈ Q, orderOf (z : ZMod q) = 2*d := by
    obtain ⟨mem,pd,odd⟩ := Finset.mem_filter.mp hd
    have dv := (Nat.mem_divisors.mp mem).1
    have dp := Nat.pos_of_mem_divisors mem
    have eq : d*(e/d)=e := Nat.mul_div_cancel' dv
    have incl : z^d+1 ∣ z^e+1 := by
      calc
        z^d+1 ∣ (z^d)^(e/d)+1 := by
          simpa only [one_pow] using (odd.nat_add_dvd_pow_add_pow (x := z^d) (y := 1))
        _ = z^e+1 := by rw [← pow_mul, eq]
    obtain ⟨q,hq,ord,dq⟩ := order_witness hn hz z3 zo (pp.two_le.trans (Nat.le_of_dvd dp pd)) pd incl
    exact ⟨q,Finset.mem_filter.mpr ⟨hq,dq⟩,ord⟩
  choose! w good order using find
  apply Finset.card_le_card_of_injOn w (fun d hd => good d hd)
  intro a ha b hb eq
  have oa := order a ha
  rw [eq] at oa
  have dbl := oa.symm.trans (order b hb)
  omega

private theorem classify_source {n z p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (hz : z ∈ S) (pp : p.Prime) (p2 : p ≠ 2) (pe : p ∣ n.factorization z)
    (hit : p ∣ z^(n.factorization z)+1) :
    p ∈ S ∧ ((∃ z ∈ S, ∃ b : ℕ, n.factorization z = p * 2^b ∧
        p ∣ z^(2^b) + 1 ∧ 2^(b+1) ∣ p-1) ∨ (∃ z ∈ S, ∃ d s : ℕ, s.Prime ∧ Odd s ∧ p ∣ d ∧ d < n.factorization z ∧
        n.factorization z = d*s ∧ p ∣ z^(n.factorization z)+1 ∧ (((n.factorization z).divisors.filter (fun d => p ∣ d ∧ Odd (n.factorization z / d))).card ≤ (n.primeFactors.filter (fun q => 2*p ∣ q-1)).card) ∧
        ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
        orderOf (z : ZMod q) = 2*d ∧ orderOf (z : ZMod r) = 2*n.factorization z ∧
        2*p ∣ q-1 ∧ 2*p ∣ r-1)) := by
  obtain ⟨zp,z2,zsq⟩ := (hs z).mp hz
  have zd := (dvd_pow_self z (by decide : (2 : ℕ) ≠ 0)).trans zsq
  have zn := Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩
  have ep := zp.factorization_pos_of_dvd hn.2.ne' zd
  have cop := (Nat.coprime_primes pp Nat.prime_two).mpr p2
  have sq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.square_shift_of_dvd_exponent pp p2 pe hit
  refine ⟨(hs p).mpr ⟨pp,p2,odd_component hn zn (cop.pow_left 2) sq⟩,?_⟩
  obtain ⟨m,em⟩ := pe
  rcases m.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨b,mb⟩ | ⟨s,sp,sm,so⟩
  · left
    have shape : n.factorization z = p * 2^b := em.trans (congrArg (p * ·) mb)
    letI : Fact p.Prime := ⟨pp⟩
    have small : p ∣ z^(2^b)+1 := by
      have cast := (ZMod.natCast_eq_zero_iff (z^(n.factorization z)+1) p).mpr hit
      rw [shape, Nat.mul_comm p, pow_mul] at cast
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.pow_card] using cast
    obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 small
    exact ⟨z,hz,b,shape,small,k,by rw [hk, Nat.add_sub_cancel, Nat.mul_comm]⟩
  · right
    obtain ⟨k,mk⟩ := sm
    let d := p*k
    have shape : n.factorization z = d*s := by rw [em,mk]; dsimp [d]; ac_rfl
    have dp : 0 < d := by
      by_contra! bad
      have dz : d=0 := by omega
      rw [shape,dz,zero_mul] at ep
      exact (Nat.lt_irrefl 0) ep
    have pd : p ∣ d := dvd_mul_right p k
    have big : 2 ≤ d := pp.two_le.trans (Nat.le_of_dvd dp pd)
    have lt : d < n.factorization z := by
      rw [shape]
      simpa using Nat.mul_lt_mul_of_pos_left sp.one_lt dp
    have divides : z^d+1 ∣ z^(n.factorization z)+1 := by
      calc
        z^d+1 ∣ (z^d)^s+1 := by
          simpa only [one_pow] using (so.nat_add_dvd_pow_add_pow (x := z^d) (y := 1))
        _ = z^(n.factorization z)+1 := by rw [← pow_mul, ← shape]
    have z3 : 3 ≤ z := by have := zp.two_le; omega
    obtain ⟨q,hq,oq,dq⟩ := order_witness hn zn z3 (zp.odd_of_ne_two z2) big pd divides
    have pe' : p ∣ n.factorization z := ⟨m,em⟩
    obtain ⟨r,hr,orr,dr⟩ := order_witness hn zn z3 (zp.odd_of_ne_two z2)
      (big.trans lt.le) pe' (dvd_refl _)
    have neq : q ≠ r := by
      rintro rfl
      have dbl := oq.symm.trans orr
      omega
    exact ⟨z,hz,d,s,sp,so,pd,lt,shape,hit,order_capacity hn zn z3 (zp.odd_of_ne_two z2) pp,q,hq,r,hr,neq,oq,orr,dq,dr⟩

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => (∃ z ∈ S, ∃ b : ℕ, n.factorization z = p * 2^b ∧
        p ∣ z^(2^b) + 1 ∧ 2^(b+1) ∣ p-1))).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => (∃ z ∈ S, ∃ d s : ℕ, s.Prime ∧ Odd s ∧ p ∣ d ∧ d < n.factorization z ∧
        n.factorization z = d*s ∧ p ∣ z^(n.factorization z)+1 ∧ (((n.factorization z).divisors.filter (fun d => p ∣ d ∧ Odd (n.factorization z / d))).card ≤ (n.primeFactors.filter (fun q => 2*p ∣ q-1)).card) ∧
        ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
        orderOf (z : ZMod q) = 2*d ∧ orderOf (z : ZMod r) = 2*n.factorization z ∧
        2*p ∣ q-1 ∧ 2*p ∣ r-1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨A+B,?_⟩
  intro n hn nonsq S hs dense
  let R := S.filter (fun p => (∃ z ∈ S, ∃ b : ℕ, n.factorization z = p * 2^b ∧
        p ∣ z^(2^b) + 1 ∧ 2^(b+1) ∣ p-1))
  let T := S.filter (fun p => (∃ z ∈ S, ∃ d s : ℕ, s.Prime ∧ Odd s ∧ p ∣ d ∧ d < n.factorization z ∧
        n.factorization z = d*s ∧ p ∣ z^(n.factorization z)+1 ∧ (((n.factorization z).divisors.filter (fun d => p ∣ d ∧ Odd (n.factorization z / d))).card ≤ (n.primeFactors.filter (fun q => 2*p ∣ q-1)).card) ∧
        ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
        orderOf (z : ZMod q) = 2*d ∧ orderOf (z : ZMod r) = 2*n.factorization z ∧
        2*p ∣ q-1 ∧ 2*p ∣ r-1))
  have boundR : R.card ≤ A := ha n hn nonsq S hs dense
  have boundT : T.card ≤ B := hb n hn nonsq S hs dense
  apply le_trans (Finset.card_le_card (t := R ∪ T) ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add boundR boundT))
  intro p hp
  obtain ⟨z,hz,hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨pf,p2,pe⟩ := Finset.mem_filter.mp hp
  have hit : p ∣ z^(n.factorization z)+1 := by simpa only [Nat.add_comm 1] using Nat.dvd_of_mem_primeFactors pf
  obtain ⟨mem,options⟩ := classify_source hn hs hz (Nat.prime_of_mem_primeFactors pf) p2 pe hit
  rcases options with rigid | two
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,rigid⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,two⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H1_R1
