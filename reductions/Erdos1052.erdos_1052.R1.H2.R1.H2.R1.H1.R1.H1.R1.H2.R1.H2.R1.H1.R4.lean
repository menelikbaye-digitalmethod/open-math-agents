import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Let a be the exponent of two in a unitary perfect number in the 19423 branch of
#24201. A uniform bound on a follows from two inputs. First, bound the divisors of a
coprime to 2^a+1. Then, for each fixed common prime p which is one modulo three,
bound its multiplicity in a. The latter bound may depend on p and the first bound.

For every positive even a, let Q be the prime divisors of 2^a+1 that are two modulo
three. The sum of their multiplicities in a is strictly smaller than the size of Q.
Each prime-power layer forces a fresh prime with a distinct multiplicative order.
After removing the largest prime from the supported part of a, all smaller primes
still divide the new power plus one. Induction on the number of distinct primes
therefore restores a uniform bound on that whole part.

The reconstruction theorem holds more generally for even a and bounded multiplicity of
three in n, provided that the number of repeated odd prime bases is at most each such
prime. The component divisibility argument is from #39881. The lifting-the-exponent
and multiplicative-order identities are checked using Mathlib. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R4

namespace Arithmetic
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

theorem quotientValuation {p x h c : ℕ} (pr : p.Prime) (op : Odd p) (pd : p∣x+1)
    (oh : Odd h) (eq : x^h+1=(x+1)*c) : padicValNat p c=padicValNat p h := by
  have : Fact p.Prime := ⟨pr⟩
  have nx : ¬p∣x := fun d=>pr.not_dvd_one ((Nat.dvd_add_right d).mp pd)
  have nc : c≠0 := by intro e; rw [e,mul_zero] at eq; exact Nat.succ_ne_zero _ eq
  have lte := padicValNat.pow_add_pow op pd nx oh
  rw [one_pow,eq,padicValNat.mul (Nat.succ_ne_zero x) nc] at lte
  exact Nat.add_left_cancel lte

theorem negPowOne {x q h : ℕ} (oh : Odd h) : (-(x:ZMod q))^h=1 ↔ q∣x^h+1 := by
  rw [oh.neg_pow,←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  constructor <;> intro e <;> linear_combination -e

theorem oddPrimeOfResidue {m : ℕ} (res : m%3=2) :
    ∃p : ℕ,p.Prime ∧ p∣m ∧ p%3=2 ∧ Odd (padicValNat p m) := by
  have nz : m≠0 := by omega
  by_contra! absent
  have term (p : ℕ) (mem : p∈m.primeFactors) : (p:ZMod 3)^m.factorization p=1 := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have notZero : p%3≠0 := by
      intro h
      have d := (Nat.dvd_of_mod_eq_zero h).trans dv
      have r := Nat.mod_eq_zero_of_dvd d
      omega
    by_cases r : p%3=1
    · have cast : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,r]; rfl
      rw [cast,one_pow]
    have r2 : p%3=2 := by omega
    have no := absent p pr dv r2
    have ev : Even (m.factorization p) := by
      rcases Nat.even_or_odd (m.factorization p) with he|ho
      · exact he
      · exact False.elim (no (by simpa only [←Nat.factorization_def _ pr] using ho))
    obtain ⟨j,hj⟩ := ev
    have cast : (p:ZMod 3)=2 := by rw [←ZMod.natCast_mod p 3,r2]; rfl
    have sq : (2:ZMod 3)^2=1 := by decide
    rw [hj,←two_mul,pow_mul,cast,sq,one_pow]
  have cv : (m:ZMod 3)=∏p∈m.primeFactors, (p:ZMod 3)^m.factorization p := by
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun a : ℕ => (a:ZMod 3)) (Nat.prod_primeFactors_pow_factorization nz)
  rw [Finset.prod_eq_one term,←ZMod.natCast_mod m 3,res] at cv
  contradiction

theorem freshOddPrime {x z : ℕ} (zp : z.Prime) (oz : Odd z) (zr : z%3=2)
    (ev : Even x) (xr : x%3=1) (zd : z∣x+1) :
    ∃q : ℕ,q.Prime ∧ q%3=2 ∧ q∣x^z+1 ∧ ¬q∣x+1 ∧ q≠z ∧ Odd (padicValNat q (x^z+1)) := by
  have baseDiv : x+1∣x^z+1 := by simpa only [one_pow] using oz.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c,eq⟩ := baseDiv
  have c0 : c≠0 := by intro e; rw [e,mul_zero] at eq; exact Nat.succ_ne_zero _ eq
  have lc := quotientValuation zp oz zd oz eq
  rw [padicValNat.self zp.one_lt] at lc
  have vc : c.factorization z=1 := by simpa only [Nat.factorization_def _ zp] using lc
  have zc : z∣c := Nat.dvd_of_factorization_pos (by rw [vc]; decide)
  obtain ⟨d,cd⟩ := zc
  have notZd : ¬z∣d := by
    intro dv
    have sq : z^2∣c := by
      rw [cd,pow_two]
      exact Nat.mul_dvd_mul_left z dv
    have highVal :=  (zp.pow_dvd_iff_le_factorization c0).mp sq
    omega
  have left : (x^z+1)%3=2 := by rw [Nat.add_mod,Nat.pow_mod,xr,one_pow]; decide
  have xr1 : (x+1)%3=2 := by omega
  rw [eq,Nat.mul_mod,xr1] at left
  have cr : c%3=1 := by omega
  rw [cd,Nat.mul_mod,zr] at cr
  have dr : d%3=2 := by omega
  obtain ⟨q,qp,qd,qr,qodd⟩ := oddPrimeOfResidue dr
  have qz : q≠z := fun e=>notZd (e ▸ qd)
  have qc : q∣c := qd.trans (cd ▸ dvd_mul_left d z)
  have qfull : q∣x^z+1 := qc.trans (eq ▸ dvd_mul_left c (x+1))
  have q2 : q≠2 := fun e=>(ev.pow_of_ne_zero zp.ne_zero).add_one.not_two_dvd_nat (e ▸ qfull)
  have notBase : ¬q∣x+1 := by
    intro qbase
    have v := quotientValuation qp (Nat.odd_iff.mpr (qp.eq_two_or_odd.resolve_left q2)) qbase oz eq
    have nm : ¬q∣z := fun dv=>qz ((Nat.prime_dvd_prime_iff_eq qp zp).mp dv)
    rw [padicValNat.eq_zero_of_not_dvd nm] at v
    have pos := qp.factorization_pos_of_dvd c0 qc
    rw [Nat.factorization_def _ qp,v] at pos
    omega
  refine ⟨q,qp,qr,qfull,notBase,qz,?_⟩
  have d0 : d≠0 := by omega
  have nzq : ¬q∣z := fun dv=>qz ((Nat.prime_dvd_prime_iff_eq qp zp).mp dv)
  have : Fact q.Prime := ⟨qp⟩
  rw [eq,padicValNat.mul (Nat.succ_ne_zero x) c0,padicValNat.eq_zero_of_not_dvd notBase,zero_add,
    cd,padicValNat.mul zp.ne_zero d0,padicValNat.eq_zero_of_not_dvd nzq,zero_add]
  exact qodd

theorem primitiveOddLayer {x z : ℕ} (zp : z.Prime) (oz : Odd z) (zr : z%3=2)
    (ev : Even x) (xr : x%3=1) (zd : z∣x+1) (j : ℕ) :
    ∃q : ℕ,q.Prime ∧ q%3=2 ∧ q∣x^(z^(j+1))+1 ∧ ¬q∣x^(z^j)+1 ∧
      orderOf (-(x:ZMod q))=z^(j+1) ∧ z^(j+1)∣q-1 ∧ Odd (padicValNat q (x^(z^(j+1))+1)) := by
  have oj : Odd (z^j) := oz.pow
  have div : x+1∣x^(z^j)+1 := by simpa only [one_pow] using oj.nat_add_dvd_pow_add_pow x 1
  have res : x^(z^j)%3=1 := by rw [Nat.pow_mod,xr,one_pow]; decide
  obtain ⟨q,qp,qr,dv,miss,_,qodd⟩ := freshOddPrime zp oz zr (ev.pow_of_ne_zero (pow_ne_zero _ zp.ne_zero)) res (zd.trans div)
  rw [←pow_mul,←pow_succ] at dv qodd
  have : Fact z.Prime := ⟨zp⟩
  have : Fact q.Prime := ⟨qp⟩
  have top := (negPowOne (x:=x) (q:=q) (oz.pow : Odd (z^(j+1)))).mpr dv
  have bottom := mt (negPowOne (x:=x) (q:=q) oj).mp miss
  have oe := orderOf_eq_prime_pow bottom top
  have nz : -(x:ZMod q)≠0 := by
    intro e
    rw [e,zero_pow (pow_ne_zero _ zp.ne_zero)] at top
    exact zero_ne_one top
  have bound := ZMod.orderOf_dvd_card_sub_one nz
  exact ⟨q,qp,qr,dv,miss,oe,oe ▸ bound,qodd⟩

theorem orderInRoot {x t p : ℕ} (pp : p.Prime) (ot : Odd t) (pd : p∣x^t+1) :
    orderOf (-(x:ZMod p)) ∣ t ∧ Odd (orderOf (-(x:ZMod p))) ∧
    orderOf (-(x:ZMod p)) ∣ p-1 ∧ orderOf (-(x:ZMod p)) < p := by
  have : Fact p.Prime := ⟨pp⟩
  have top := (negPowOne ot).mpr pd
  have dv := orderOf_dvd_of_pow_eq_one top
  have odd : Odd (orderOf (-(x:ZMod p))) := by
    obtain ⟨v,hv⟩ := dv
    exact (Nat.odd_mul.mp (hv ▸ ot)).1
  have nz : -(x:ZMod p)≠0 := by
    intro e
    rw [e,zero_pow ot.pos.ne'] at top
    exact zero_ne_one top
  have bd := ZMod.orderOf_dvd_card_sub_one nz
  have lim := Nat.le_of_dvd (Nat.sub_pos_of_lt pp.one_lt) bd
  exact ⟨dv,odd,bd,lt_of_le_of_lt lim (Nat.sub_lt pp.pos (by decide : 0<1))⟩

theorem rootInclusion {x t d : ℕ} (ot : Odd t) (dt : d∣t) : x^d+1∣x^t+1 := by
  obtain ⟨u,hu⟩ := dt
  have ou : Odd u := (Nat.odd_mul.mp (hu ▸ ot)).2
  rw [hu,pow_mul]
  simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow (x^d) 1

theorem layerLabelsUnique {x z r i j D : ℕ} (zp : z.Prime) (rp : r.Prime)
    (posZ : 0<orderOf (-(x:ZMod z))) (lessZ : orderOf (-(x:ZMod z))<z)
    (posR : 0<orderOf (-(x:ZMod r))) (lessR : orderOf (-(x:ZMod r))<r)
    (zi : z^(i+1)∣D) (zr : D∣orderOf (-(x:ZMod z))*z^(i+1))
    (rj : r^(j+1)∣D) (rr : D∣orderOf (-(x:ZMod r))*r^(j+1)) :
    z=r ∧ i=j := by
  have compare {p q b h l : ℕ} (pp : p.Prime) (qp : q.Prime) (bp : 0<b) (small : b<q)
      (lb : p^(h+1)∣D) (ub : D∣b*q^(l+1)) : p≤q := by
    have pv : p∣b*q^(l+1) := ((dvd_pow_self p (Nat.succ_ne_zero h)).trans lb).trans ub
    rcases pp.dvd_mul.mp pv with first|last
    · exact (Nat.le_of_dvd bp first).trans small.le
    · exact ((Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow last)).le
  have zeq := le_antisymm (compare zp rp posR lessR zi rr) (compare rp zp posZ lessZ rj zr)
  subst r
  have co : z.Coprime (orderOf (-(x:ZMod z))) :=
    zp.coprime_iff_not_dvd.mpr (fun h=>Nat.not_le_of_gt lessZ (Nat.le_of_dvd posZ h))
  have left : z^(i+1)∣z^(j+1) := (co.pow_left _).dvd_of_dvd_mul_left (zi.trans rr)
  have right : z^(j+1)∣z^(i+1) := (co.pow_left _).dvd_of_dvd_mul_left (rj.trans zr)
  have il := (Nat.pow_dvd_pow_iff_le_right zp.one_lt).mp left
  have jl := (Nat.pow_dvd_pow_iff_le_right zp.one_lt).mp right
  exact ⟨rfl,by omega⟩

theorem rootValuationAt {x t p : ℕ} (pp : p.Prime) (op : Odd p) (ot : Odd t) (pd : p∣x^t+1) :
    padicValNat p (x^t+1)=padicValNat p (x^orderOf (-(x:ZMod p))+1)+padicValNat p t := by
  have : Fact p.Prime := ⟨pp⟩
  let d := orderOf (-(x:ZMod p))
  obtain ⟨dt,od,_,small⟩ := orderInRoot pp ot pd
  obtain ⟨u,hu⟩ := dt
  have ou : Odd u := (Nat.odd_mul.mp (hu ▸ ot)).2
  have base : p∣x^d+1 := (negPowOne od).mp (pow_orderOf_eq_one _)
  have nc : ¬p∣x^d := fun hd=>pp.not_dvd_one ((Nat.dvd_add_right hd).mp base)
  have np : ¬p∣d := fun hd=>Nat.not_le_of_gt small (Nat.le_of_dvd od.pos hd)
  have mult : padicValNat p t=padicValNat p u := by
    rw [hu,padicValNat.mul od.pos.ne' ou.pos.ne',padicValNat.eq_zero_of_not_dvd np,zero_add]
  have lte := padicValNat.pow_add_pow op base nc ou
  rw [one_pow,←pow_mul] at lte
  rw [mult,hu]
  exact lte

set_option maxHeartbeats 500000 in
theorem orderOddLayer {x t z : ℕ} (zp : z.Prime) (oz : Odd z) (zr : z%3=2)
    (ev : Even x) (xr : x%3=1) (ot : Odd t) (zd : z∣x^t+1)
    (j : ℕ) (limit : j<t.factorization z) :
    ∃q : ℕ,q.Prime ∧ q%3=2 ∧ q∣x^t+1 ∧
      z^(j+1)∣orderOf (-(x:ZMod q)) ∧
      orderOf (-(x:ZMod q))∣orderOf (-(x:ZMod z))*z^(j+1) ∧
      orderOf (-(x:ZMod q))∣q-1 ∧ Odd (padicValNat q (x^orderOf (-(x:ZMod q))+1)) := by
  let d := orderOf (-(x:ZMod z))
  obtain ⟨dt,od,_,dz⟩ := orderInRoot zp ot zd
  have dv : z∣x^d+1 := (negPowOne od).mp (pow_orderOf_eq_one _)
  have cop : z.Coprime d := zp.coprime_iff_not_dvd.mpr (fun h=>Nat.not_le_of_gt dz (Nat.le_of_dvd od.pos h))
  have jt := (zp.pow_dvd_iff_le_factorization ot.pos.ne').mpr (by omega : j+1≤t.factorization z)
  have full : d*z^(j+1)∣t := (cop.pow_left (j+1)).symm.mul_dvd_of_dvd_of_dvd dt jt
  have xdr : x^d%3=1 := by rw [Nat.pow_mod,xr,one_pow]; decide
  obtain ⟨q,qp,qr,qd,_,qo,qsize,qodd⟩ := primitiveOddLayer zp oz zr (ev.pow_of_ne_zero od.pos.ne') xdr dv j
  have qbase : q∣x^(d*z^(j+1))+1 := by simpa only [pow_mul] using qd
  have qroot := qbase.trans (rootInclusion ot full)
  have changeBase : -((x^d:ℕ):ZMod q)=(-(x:ZMod q))^d := by rw [od.neg_pow,Nat.cast_pow]
  have lo : z^(j+1)∣orderOf (-(x:ZMod q)) := by
    rw [←qo,changeBase]
    exact orderOf_pow_dvd d
  have upper := orderOf_dvd_of_pow_eq_one ((negPowOne (od.mul (oz.pow : Odd (z^(j+1))))).mpr qbase)
  have lt : z<q := by
    have d1 := (dvd_pow_self z (Nat.succ_ne_zero j)).trans qsize
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt qp.one_lt) d1) (Nat.sub_lt qp.pos (by decide))
  have notD : ¬q∣d*z^(j+1) := by
    intro qdv
    rcases qp.dvd_mul.mp qdv with small|same
    · exact Nat.not_le_of_gt (dz.trans lt) (Nat.le_of_dvd od.pos small)
    · exact lt.ne' ((Nat.prime_dvd_prime_iff_eq qp zp).mp (qp.dvd_of_dvd_pow same))
  have q2 : q≠2 := by
    intro ee
    exact (ev.pow_of_ne_zero (od.mul (oz.pow : Odd (z^(j+1)))).pos.ne').add_one.not_two_dvd_nat (ee ▸ qbase)
  have val := rootValuationAt qp (Nat.odd_iff.mpr (qp.eq_two_or_odd.resolve_left q2))
    (od.mul (oz.pow : Odd (z^(j+1)))) qbase
  change padicValNat q (x^(d*z^(j+1))+1)=padicValNat q (x^orderOf (-(x:ZMod q))+1)+padicValNat q (d*z^(j+1)) at val
  have zero : padicValNat q (d*z^(j+1))=0 := padicValNat.eq_zero_of_not_dvd notD
  have valFinal := val.trans ((congrArg (fun s : ℕ => padicValNat q (x^orderOf (-(x:ZMod q))+1)+s) zero).trans (Nat.add_zero _))
  have oq : Odd (padicValNat q (x^(d*z^(j+1))+1)) := by simpa only [pow_mul] using qodd
  rw [valFinal] at oq
  exact ⟨q,qp,qr,qroot,lo,upper,(orderInRoot qp ot qroot).2.2.1,oq⟩

set_option maxHeartbeats 750000 in
theorem countLayers {x t : ℕ} (ev : Even x) (xr : x%3=1) (ot : Odd t) :
    let Q := (x^t+1).primeFactors.filter (fun q=>q%3=2)
    let B := (x+1).primeFactors.filter (fun z=>z%3=2 ∧ Odd (padicValNat z (x+1)))
    let O := Q.filter (fun q=>Odd (padicValNat q (x^orderOf (-(x:ZMod q))+1)))
    B.card + ∑z∈Q,t.factorization z ≤ O.card := by
  classical
  dsimp only
  let Q := (x^t+1).primeFactors.filter (fun q=>q%3=2)
  let B := (x+1).primeFactors.filter (fun z=>z%3=2 ∧ Odd (padicValNat z (x+1)))
  let O := Q.filter (fun q=>Odd (padicValNat q (x^orderOf (-(x:ZMod q))+1)))
  change B.card + ∑z∈Q,t.factorization z ≤ O.card
  have data (z : ℕ) (hz : z∈Q) : z.Prime ∧ z∣x^t+1 ∧ z%3=2 ∧ Odd z := by
    obtain ⟨part,rz⟩ := Finset.mem_filter.mp hz
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp part
    have z2 : z≠2 := fun h=>(ev.pow_of_ne_zero ot.pos.ne').add_one.not_two_dvd_nat (h ▸ dv)
    exact ⟨pr,dv,rz,Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left z2)⟩
  have base (p : ℕ) (hp : p∈B) : p∈O ∧ orderOf (-(x:ZMod p))=1 := by
    obtain ⟨mp,res,odd⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mp
    have ox := (negPowOne (x:=x) (q:=p) (show Odd (1:ℕ) by decide)).mpr (by simpa only [pow_one] using dv)
    rw [pow_one] at ox
    have one := orderOf_eq_one_iff.mpr ox
    have dr : p∣x^t+1 := dv.trans (by simpa only [pow_one] using (rootInclusion (x:=x) ot (one_dvd t)))
    have pq : p∈Q := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dr,Nat.succ_ne_zero _⟩,res⟩
    exact ⟨Finset.mem_filter.mpr ⟨pq,by simpa only [one,pow_one] using odd⟩,one⟩
  let I : Finset ((z : ℕ) × ℕ) := Q.sigma (fun z=>Finset.range (t.factorization z))
  have lift (u : (z : ℕ) × ℕ) (hu : u∈I) :
      ∃q : ℕ,q∈O ∧ q∉B ∧ u.1^(u.2+1)∣orderOf (-(x:ZMod q)) ∧
        orderOf (-(x:ZMod q))∣orderOf (-(x:ZMod u.1))*u.1^(u.2+1) := by
    obtain ⟨hz,lim⟩ := Finset.mem_sigma.mp hu
    obtain ⟨zp,zd,zr,oz⟩ := data _ hz
    obtain ⟨q,pp,r,dv,lo,hi,_,odd⟩ := orderOddLayer zp oz zr ev xr ot zd u.2 (Finset.mem_range.mp lim)
    have qin : q∈Q := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dv,Nat.succ_ne_zero _⟩,r⟩
    have nb : q∉B := by
      intro qb
      rw [(base q qb).2] at lo
      exact zp.not_dvd_one ((dvd_pow_self u.1 (Nat.succ_ne_zero u.2)).trans lo)
    exact ⟨q,Finset.mem_filter.mpr ⟨qin,odd⟩,nb,lo,hi⟩
  let w (u : (z : ℕ) × ℕ) := if h : u∈I then (lift u h).choose else 0
  have spec (u : (z : ℕ) × ℕ) (h : u∈I) : w u∈O ∧ w u∉B ∧
      u.1^(u.2+1)∣orderOf (-(x:ZMod (w u))) ∧
      orderOf (-(x:ZMod (w u)))∣orderOf (-(x:ZMod u.1))*u.1^(u.2+1) := by
    have e : w u=(lift u h).choose := by dsimp only [w]; rw [dif_pos h]
    rw [e]
    exact (lift u h).choose_spec
  have inj : Set.InjOn w I := by
    intro u hu v hv same
    obtain ⟨pu,du,_,_⟩ := data u.1 (Finset.mem_sigma.mp hu).1
    obtain ⟨pv,dv,_,_⟩ := data v.1 (Finset.mem_sigma.mp hv).1
    have ou := orderInRoot pu ot du
    have ov := orderInRoot pv ot dv
    have us := (spec u hu).2.2
    have vs := (spec v hv).2.2
    rw [same] at us
    have labels := layerLabelsUnique pu pv ou.2.1.pos ou.2.2.2 ov.2.1.pos ov.2.2.2 us.1 us.2 vs.1 vs.2
    rcases u with ⟨z,i⟩
    rcases v with ⟨r,j⟩
    change z=r ∧ i=j at labels
    rcases labels with ⟨rfl,rfl⟩
    rfl
  have size : I.card≤(O \ B).card := Finset.card_le_card_of_injOn w
    (fun u h=>Finset.mem_sdiff.mpr ⟨(spec u h).1,(spec u h).2.1⟩) inj
  have sub : B⊆O := fun p hp=>(base p hp).1
  have bound := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset sub] at size
  have count : I.card=∑z∈Q,t.factorization z := by simp only [I,Finset.card_sigma,Finset.card_range]
  omega

set_option maxHeartbeats 750000 in
theorem countEscapes {x t : ℕ} (ev : Even x) (xr : x%3=1) (ot : Odd t) :
    let Q := (x^t+1).primeFactors.filter (fun q=>q%3=2)
    let B := (x+1).primeFactors.filter (fun z=>z%3=2 ∧ Odd (padicValNat z (x+1)))
    let U := Q.filter (fun q=>¬q∣t ∧ Odd (padicValNat q (x^t+1)))
    0<B.card ∧ B.card + ∑z∈Q,(t.factorization z-1) ≤ U.card := by
  classical
  dsimp only
  let Q := (x^t+1).primeFactors.filter (fun q=>q%3=2)
  let B := (x+1).primeFactors.filter (fun z=>z%3=2 ∧ Odd (padicValNat z (x+1)))
  let O := Q.filter (fun q=>Odd (padicValNat q (x^orderOf (-(x:ZMod q))+1)))
  let C := Q.filter (fun q=>q∣t)
  let U := Q.filter (fun q=>¬q∣t ∧ Odd (padicValNat q (x^t+1)))
  change 0<B.card ∧ B.card + ∑z∈Q,(t.factorization z-1) ≤ U.card
  have basePos : 0<B.card := by
    obtain ⟨z,pr,pd,res,po⟩ := oddPrimeOfResidue (show (x+1)%3=2 by omega)
    exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,pd,Nat.succ_ne_zero x⟩,res,po⟩⟩
  have packing := countLayers ev xr ot
  change B.card + ∑z∈Q,t.factorization z ≤ O.card at packing
  have union : O⊆C∪U := by
    intro p hp
    obtain ⟨inQ,odd⟩ := Finset.mem_filter.mp hp
    by_cases ct : p∣t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inQ,ct⟩)
    have part := (Finset.mem_filter.mp inQ).1
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp part
    have p2 : p≠2 := fun h=>(ev.pow_of_ne_zero ot.pos.ne').add_one.not_two_dvd_nat (h ▸ pd)
    have val := rootValuationAt pr (Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left p2)) ot pd
    have zero : padicValNat p t=0 := padicValNat.eq_zero_of_not_dvd ct
    have ve := val.trans ((congrArg (fun v : ℕ => padicValNat p (x^orderOf (-(x:ZMod p))+1)+v) zero).trans (Nat.add_zero _))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inQ,ct,by rwa [ve]⟩)
  have cr := (Finset.card_le_card union).trans (Finset.card_union_le C U)
  have sum : ∑z∈Q,t.factorization z = C.card + ∑z∈Q,(t.factorization z-1) := by
    have split (z : ℕ) (hz : z∈Q) : t.factorization z = (if z∣t then 1 else 0) + (t.factorization z-1) := by
      by_cases zd : z∣t
      · have zp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hz).1).1
        have pos := zp.factorization_pos_of_dvd ot.pos.ne' zd
        rw [if_pos zd]
        omega
      · rw [if_neg zd,Nat.factorization_eq_zero_of_not_dvd zd]
    rw [Finset.sum_congr rfl split,Finset.sum_add_distrib]
    simp [C]
  exact ⟨basePos,by omega⟩

set_option maxHeartbeats 500000 in
theorem evenExponentBound {a : ℕ} (positive : 0<a) (even : Even a) :
    let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
    let U := Q.filter (fun q=>¬q∣a ∧ Odd (padicValNat q (2^a+1)))
    1 + ∑q∈Q,(a.factorization q-1) ≤ U.card := by
  classical
  let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
  let U := Q.filter (fun q=>¬q∣a ∧ Odd (padicValNat q (2^a+1)))
  change 1 + ∑q∈Q,(a.factorization q-1) ≤ U.card
  obtain ⟨k,t,ot,rep⟩ := Nat.exists_eq_two_pow_mul_odd positive.ne'
  have low : 1≤k := by
    by_contra! bad
    have kz : k=0 := by omega
    have val : a=t := by simpa [kz] using rep
    obtain ⟨v,hv⟩ := even
    obtain ⟨u,hu⟩ := ot
    omega
  let x := (2:ℕ)^(2^k)
  have same : x^t=2^a := by rw [rep,pow_mul]
  have xEven : Even x := even_two.pow_of_ne_zero (pow_ne_zero _ two_ne_zero)
  have x3 : x%3=1 := by
    obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
    dsimp [x]
    rw [hi,pow_succ',pow_mul,Nat.pow_mod]
    norm_num
  have ⟨base,sz⟩ := countEscapes xEven x3 ot
  rw [same] at sz
  have factor (q : ℕ) (hq : q∈Q) : a.factorization q=t.factorization q ∧ (q∣a ↔ q∣t) := by
    obtain ⟨p,_,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1
    have qd := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
    have q2 : q≠2 := fun e=>(even_two.pow_of_ne_zero positive.ne').add_one.not_two_dvd_nat (e ▸ qd)
    have noP : ¬q∣2^k := fun d=>q2 ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp (p.dvd_of_dvd_pow d))
    constructor
    · rw [rep,Nat.factorization_mul (pow_ne_zero _ two_ne_zero) ot.pos.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd noP,zero_add]
    · rw [rep]
      exact ⟨fun dv=>(p.dvd_mul.mp dv).resolve_left noP,fun dv=>dv.trans (dvd_mul_left t (2^k))⟩
  have sum : ∑q∈Q,(a.factorization q-1) = ∑q∈Q,(t.factorization q-1) := by
    exact Finset.sum_congr rfl (fun q h=>by rw [(factor q h).1])
  have us : Q.filter (fun q=>¬q∣t ∧ Odd (padicValNat q (2^a+1)))=U := by
    apply Finset.filter_congr
    intro q mem
    rw [(factor q mem).2]
  change (((x+1).primeFactors.filter (fun z=>z%3=2 ∧ Odd (padicValNat z (x+1)))).card +
    ∑z∈Q,(t.factorization z-1) ≤ (Q.filter (fun q=>¬q∣t ∧ Odd (padicValNat q (2^a+1)))).card) at sz
  rw [us,←sum] at sz
  exact (Nat.add_le_add_right (by omega : 1≤((x+1).primeFactors.filter (fun z=>z%3=2 ∧ Odd (padicValNat z (x+1)))).card) _).trans sz

theorem evenExponentEscape {a : ℕ} (positive : 0<a) (even : Even a) :
    ∃q : ℕ,q.Prime ∧ q%3=2 ∧ q∣2^a+1 ∧ ¬q∣a ∧ Odd (padicValNat q (2^a+1)) := by
  classical
  let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
  let U := Q.filter (fun q=>¬q∣a ∧ Odd (padicValNat q (2^a+1)))
  have sz := evenExponentBound positive even
  change 1+ ∑q∈Q,(a.factorization q-1) ≤ U.card at sz
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0<U.card)
  obtain ⟨qr,nt,odd⟩ := Finset.mem_filter.mp hq
  obtain ⟨part,r⟩ := Finset.mem_filter.mp qr
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp part
  exact ⟨q,pr,r,dv,nt,odd⟩

set_option maxHeartbeats 500000 in
theorem totalValuationBound {a : ℕ} (positive : 0<a) (even : Even a) :
    let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
    1+∑q∈Q,a.factorization q ≤ Q.card := by
  classical
  let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
  let U := Q.filter (fun q=>¬q∣a ∧ Odd (padicValNat q (2^a+1)))
  let C := Q.filter (fun q=>q∣a)
  have count := evenExponentBound positive even
  change 1+ ∑q∈Q,(a.factorization q-1) ≤ U.card at count
  have dis : Disjoint C U := Finset.disjoint_left.mpr
    (fun p hp hu=>(Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hp).2)
  have incl : C∪U⊆Q := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cap := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis] at cap
  have sum : ∑q∈Q,a.factorization q = C.card + ∑q∈Q,(a.factorization q-1) := by
    have split (q : ℕ) (hq : q∈Q) : a.factorization q = (if q∣a then 1 else 0)+(a.factorization q-1) := by
      by_cases dq : q∣a
      · have pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
        have pos := pr.factorization_pos_of_dvd positive.ne' dq
        rw [if_pos dq]
        omega
      · rw [if_neg dq,Nat.factorization_eq_zero_of_not_dvd dq]
    rw [Finset.sum_congr rfl split,Finset.sum_add_distrib]
    simp [C]
  change 1+∑q∈Q,a.factorization q ≤ Q.card
  omega

theorem componentValuation {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (r2 : r≠2) :
    ∑p∈n.primeFactors, (1+p^n.factorization p).factorization r = n.factorization r := by
  obtain ⟨pos,eq⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at eq
  have ntwo : ¬r∣2 := fun h=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  rw [←Nat.factorization_prod_apply (fun p (_ : p∈n.primeFactors) => Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos (p^n.factorization p))),eq]
  simp only [Nat.factorization_mul (by decide : (2:ℕ)≠0) pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ntwo,zero_add]

set_option maxHeartbeats 600000 in
theorem unrestrictedCount {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n)
    (even : Even (n.factorization 2)) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    let a := n.factorization 2
    let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
    1+∑q∈Q,a.factorization q ≤ S.card+n.factorization 3 := by
  classical
  let a := n.factorization 2
  let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
  let C := Q.filter (fun q=>¬q^2∣n)
  let g (p : ℕ) := (1+p^n.factorization p).factorization 3
  have n0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have pos := Nat.prime_two.factorization_pos_of_dvd n0 n2
  have odd : Odd ((2:ℕ)^a+1) := (even_two.pow_of_ne_zero pos.ne').add_one
  have root : 2^a+1∣n :=
    component_divisor hn Nat.prime_two n2 (Nat.coprime_two_right.mpr odd) (dvd_refl _)
  have transfer (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 ∧ p∣n ∧ p%3=2 := by
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨pr,fun e=>odd.not_two_dvd_nat (e ▸ dv),dv.trans root,r⟩
  have csub : C⊆n.primeFactors := by
    intro p hp
    obtain ⟨pr,_,dv,_⟩ := transfer p (Finset.mem_filter.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨pr,dv,n0⟩
  have one (p : ℕ) (hp : p∈C) : 1≤g p := by
    obtain ⟨hq,no⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,_,dv,r⟩ := transfer p hq
    have up := mt (pr.pow_dvd_iff_le_factorization n0).mpr no
    have lo := pr.factorization_pos_of_dvd n0 dv
    have e : n.factorization p=1 := by omega
    dsimp [g]
    rw [e,pow_one]
    exact Nat.prime_three.factorization_pos_of_dvd (by omega : 1+p≠0) (by omega)
  have rank : C.card≤n.factorization 3 := by
    calc
      C.card = ∑_p∈C, (1:ℕ) := by simp
      _ ≤ ∑p∈C,g p := Finset.sum_le_sum one
      _ ≤ ∑p∈n.primeFactors,g p := Finset.sum_le_sum_of_subset_of_nonneg csub (fun _ _ _=>Nat.zero_le _)
      _ = _ := componentValuation hn Nat.prime_three (by decide)
  have both : Q⊆S∪C := by
    intro p hp
    obtain ⟨pr,p2,_,_⟩ := transfer p hp
    by_cases sq : p^2∣n
    · exact Finset.mem_union_left _ ((hS p).mpr ⟨pr,p2,sq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,sq⟩)
  have count := totalValuationBound pos even
  change 1+∑q∈Q,a.factorization q ≤ Q.card at count
  exact count.trans (((Finset.card_le_card both).trans (Finset.card_union_le S C)).trans (Nat.add_le_add_left rank _))

theorem primePreimage {q p x : ℕ} (qp : q.Prime) (pp : p.Prime) (op : Odd p) (le : q≤p)
    (dv : q∣x^p+1) : q∣x+1 := by
  have : Fact q.Prime := ⟨qp⟩
  by_cases same : q=p
  · subst p
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card] at dv
    simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one] using dv
  have top := (negPowOne op).mpr dv
  have nz : -(x:ZMod q)≠0 := by intro e; rw [e,zero_pow pp.ne_zero] at top; exact zero_ne_one top
  have bound := ZMod.orderOf_dvd_card_sub_one nz
  have order := orderOf_dvd_of_pow_eq_one top
  have one : orderOf (-(x:ZMod q))=1 := by
    rcases (Nat.dvd_prime pp).mp order with yes|no
    · exact yes
    · rw [no] at bound
      have b := Nat.le_of_dvd (Nat.sub_pos_of_lt qp.one_lt) bound
      omega
  have nt := orderOf_eq_one_iff.mp one
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
  linear_combination -nt

theorem primePowerPreimage {q p x : ℕ} (qp : q.Prime) (pp : p.Prime) (odd : Odd p) (le : q≤p)
    (e : ℕ) (dv : q∣x^(p^e)+1) : q∣x+1 := by
  induction e with
  | zero => simpa only [pow_zero,pow_one] using dv
  | succ i ih =>
    rw [pow_succ,pow_mul] at dv
    exact ih (primePreimage qp pp odd le dv)

set_option maxHeartbeats 650000 in
theorem pointwiseRestoration (X L : ℕ) (f : ℕ → ℕ) : ∃K : ℕ, ∀x m : ℕ, 0<x → x≤X → Odd m →
    (∀p : ℕ,p.Prime → p∣m → p∣x^m+1 ∧ m.factorization p≤f p) → m.primeFactors.card≤L → m≤K := by
  classical
  induction L with
  | zero =>
    refine ⟨1,?_⟩
    intro x m xpos xle om ret card
    by_contra! high
    obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
    have live := Finset.card_pos.mpr (show m.primeFactors.Nonempty from
      ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pm,om.pos.ne'⟩⟩)
    omega
  | succ L ih =>
    obtain ⟨K,previous⟩ := ih
    let P:=X^K+1
    let E:=∑q∈Finset.range (P+1),f q
    refine ⟨max 1 (K*P^E),?_⟩
    intro x m xpos xle om ret card
    by_cases one : m=1
    · simpa only [one] using le_max_left 1 (K*P^E)
    obtain ⟨v,vp,vd⟩ := Nat.exists_prime_and_dvd one
    have nonempty : m.primeFactors.Nonempty := ⟨v,Nat.mem_primeFactors.mpr ⟨vp,vd,om.pos.ne'⟩⟩
    let p:=m.primeFactors.max' nonempty
    have pm : p∈m.primeFactors := Finset.max'_mem _ _
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
    let e:=m.factorization p
    let u:=m/(p^e)
    have eq : p^e*u=m := Nat.ordProj_mul_ordCompl_eq_self m p
    have um : u∣m := Nat.ordCompl_dvd m p
    have exp : 0<e := pp.factorization_pos_of_dvd om.pos.ne' pd
    have uOdd : Odd u := (Nat.odd_mul.mp (eq.symm ▸ om)).2
    have op : Odd p := by
      by_contra h
      rcases Nat.even_or_odd p with he|ho
      · exact om.not_two_dvd_nat (he.two_dvd.trans pd)
      · exact h ho
    have inherited (q : ℕ) (qp : q.Prime) (qm : q∣m) : q∣x^u+1 := by
      have le : q≤p := Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨qp,qm,om.pos.ne'⟩)
      apply primePowerPreimage qp pp op le e
      rw [←pow_mul,Nat.mul_comm u,eq]
      exact (ret q qp qm).1
    have sub : u.primeFactors⊆m.primeFactors.erase p := by
      intro q h
      obtain ⟨qp,qu,_⟩ := Nat.mem_primeFactors.mp h
      have ne : q≠p := by intro same; rw [same] at qu; exact Nat.not_dvd_ordCompl pp om.pos.ne' qu
      exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨qp,qu.trans um,om.pos.ne'⟩⟩
    have lc := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem pm] at lc
    have uk := previous x u xpos xle uOdd (by
      intro q qp qu
      have qm := qu.trans um
      have mono : u.factorization q ≤ m.factorization q := (Nat.factorization_le_iff_dvd uOdd.pos.ne' om.pos.ne').mpr um q
      exact ⟨inherited q qp qm,mono.trans (ret q qp qm).2⟩) (by omega)
    have pb := Nat.le_of_dvd (Nat.succ_pos (x^u)) (inherited p pp pd)
    have bc := (Nat.pow_le_pow_left xle u).trans (Nat.pow_le_pow_right (xpos.trans_le xle) uk)
    have pl : p≤P := by dsimp [P]; omega
    have ef : f p≤E := Finset.single_le_sum (f:=f) (fun q _=>Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le pl))
    have el : e≤E := (ret p pp pd).2.trans ef
    have power : p^e≤P^E := (Nat.pow_le_pow_left pl e).trans (Nat.pow_le_pow_right (Nat.succ_pos _) el)
    calc
      m = u*p^e := eq.symm.trans (Nat.mul_comm _ _)
      _ ≤ K*P^E := Nat.mul_le_mul uk power
      _ ≤ _ := le_max_right _ _

theorem sharedExponentSquare {a p : ℕ} (pr : p.Prime) (od : Odd p) (pa : p∣a) (pd : p∣2^a+1) :
    p^2 ∣ 2^a+1 := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨b,hb⟩ := pa
  let x := (2:ℕ)^b
  have eq : (2:ℕ)^a=x^p := by rw [hb,Nat.mul_comm p, pow_mul]
  have px : p∣x^p+1 := by simpa only [eq] using pd
  have base : p∣x+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card] at px
    simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one] using px
  have nx : ¬p∣x := fun dv=>pr.not_dvd_one ((Nat.dvd_add_right dv).mp base)
  have lte := padicValNat.pow_add_pow od base nx od
  rw [one_pow,padicValNat.self pr.one_lt] at lte
  have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero x) base
  rw [Nat.factorization_def _ pr] at pos
  change 0<padicValNat p (x+1) at pos
  rw [eq]
  apply (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (x^p))).mpr
  rw [Nat.factorization_def _ pr]
  change 2≤padicValNat p (x^p+1)
  omega

theorem splitSupport {a c : ℕ} (a0 : a≠0) :
    ∃b m : ℕ, a=b*m ∧ b.Coprime c ∧ ∀p : ℕ,p.Prime → p∣m → p∣c := by
  classical
  let P := a.primeFactors
  let M := P.filter (fun p=>p∣c)
  let B := P.filter (fun p=>¬p∣c)
  let m := ∏p∈M,p^a.factorization p
  let b := ∏p∈B,p^a.factorization p
  have both : m*b=a := (Finset.prod_filter_mul_prod_filter_not P (fun p=>p∣c) (fun p=>p^a.factorization p)).trans
    (Nat.prod_primeFactors_pow_factorization a0).symm
  refine ⟨b,m,both.symm.trans (Nat.mul_comm m b),?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p pp pb pc
    obtain ⟨v,vm,pv⟩ := (pp.prime.dvd_finsetProd_iff (fun v : ℕ=>v^a.factorization v)).mp pb
    have vp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp vm).1).1
    have same := (Nat.prime_dvd_prime_iff_eq pp vp).mp (pp.dvd_of_dvd_pow pv)
    exact (Finset.mem_filter.mp vm).2 (same ▸ pc)
  · intro p pp pm
    obtain ⟨v,vm,pv⟩ := (pp.prime.dvd_finsetProd_iff (fun v : ℕ=>v^a.factorization v)).mp pm
    have vp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp vm).1).1
    have same := (Nat.prime_dvd_prime_iff_eq pp vp).mp (pp.dvd_of_dvd_pow pv)
    rw [same]
    exact (Finset.mem_filter.mp vm).2

theorem firstReturning {x m : ℕ} (om : Odd m) (nontrivial : m≠1)
    (ret : ∀q : ℕ,q.Prime → q∣m → q∣x^m+1) : ∃p : ℕ,p.Prime ∧ p∣m ∧ p∣x+1 := by
  let p:=m.minFac
  have pp : p.Prime := Nat.minFac_prime nontrivial
  have pm : p∣m := Nat.minFac_dvd m
  obtain ⟨dt,od,_,small⟩ := orderInRoot pp om (ret p pp pm)
  have one : orderOf (-(x:ZMod p))=1 := by
    by_contra other
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd other
    have pl : p≤r := Nat.minFac_le_of_dvd rp.two_le (rd.trans dt)
    have lim := Nat.le_of_dvd od.pos rd
    omega
  have pow := orderOf_eq_one_iff.mp one
  refine ⟨p,pp,pm,?_⟩
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
  linear_combination -pow

set_option maxHeartbeats 750000 in
theorem boundedAfterAdmissibleSplit (B V : ℕ) (E : ℕ→ℕ) : ∃A : ℕ, ∀ {n : ℕ} {S : Finset ℕ},
    Erdos1052.IsUnitaryPerfect n → 2∣n → Even (n.factorization 2) → n.factorization 3≤V →
    (∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) → (∀q∈S,S.card≤q) →
    (∀b : ℕ,b∣n.factorization 2 → b.Coprime (2^n.factorization 2+1) → b≤B) →
    (∀q∈S,q%3=1 → q∣n.factorization 2 → q∣2^n.factorization 2+1 → (n.factorization 2).factorization q≤E q) →
    n.factorization 2≤A := by
  classical
  let H := 2^B+1
  obtain ⟨K,restore⟩ := pointwiseRestoration (2^B) H (fun q=>max (H+V) (E q))
  refine ⟨max B (B*K),?_⟩
  intro n S hn n2 even three hS adm outside mult
  let a := n.factorization 2
  have n0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have apos : 0<a := Nat.prime_two.factorization_pos_of_dvd n0 n2
  have oddRoot : Odd (2^a+1) := (even_two.pow_of_ne_zero apos.ne').add_one
  have root : 2^a+1∣n := component_divisor hn Nat.prime_two n2
    (Nat.coprime_two_right.mpr oddRoot) (dvd_refl _)
  obtain ⟨b,m,rep,bc,support⟩ := splitSupport (c:=2^a+1) apos.ne'
  have bd : b∣a := ⟨m,rep⟩
  have md : m∣a := rep ▸ dvd_mul_left m b
  have bl := outside b bd bc
  have mOdd : Odd m := by
    rcases Nat.even_or_odd m with h|h
    · exact False.elim (oddRoot.not_two_dvd_nat (support 2 Nat.prime_two h.two_dvd))
    · exact h
  by_cases one : m=1
  · have ab : a=b := by simpa only [one,mul_one] using rep
    exact (ab ▸ bl).trans (le_max_left _ _)
  have expo : ((2:ℕ)^b)^m=2^a := by rw [rep,pow_mul]
  have root3 : (2^a+1)%3=2 := by
    obtain ⟨j,hj⟩ := even
    change (2^n.factorization 2+1)%3=2
    rw [hj,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have xbd : (2:ℕ)^b≤2^B := Nat.pow_le_pow_right (by decide) bl
  let Q := (2^a+1).primeFactors.filter (fun q=>q%3=2)
  let T := m.primeFactors
  have Tinfo {q : ℕ} (hq : q∈T) : q.Prime ∧ q≠2 ∧ q∣a ∧ q∣2^a+1 ∧ q∈S := by
    obtain ⟨pr,qm,_⟩ := Nat.mem_primeFactors.mp hq
    have q2 : q≠2 := fun h=>mOdd.not_two_dvd_nat (h ▸ qm)
    have qr := support q pr qm
    have qa := qm.trans md
    have sq := sharedExponentSquare pr (Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left q2)) qa qr
    exact ⟨pr,q2,qa,qr,(hS q).mpr ⟨pr,q2,sq.trans root⟩⟩
  have allT : T⊆S := fun q h=>(Tinfo h).2.2.2.2
  obtain ⟨p,pp,pm,pb⟩ := firstReturning (x:=2^b) mOdd one (fun q qp qm=>by rw [expo]; exact support q qp qm)
  have pin : p∈T := Nat.mem_primeFactors.mpr ⟨pp,pm,mOdd.pos.ne'⟩
  have size := adm p (allT pin)
  have pmax := Nat.le_of_dvd (Nat.succ_pos (2^b)) pb
  have sh : S.card≤H := by dsimp [H]; omega
  have mv (p : ℕ) : m.factorization p≤a.factorization p := (Nat.factorization_le_iff_dvd mOdd.pos.ne' apos.ne').mpr md p
  have packed := unrestrictedCount hn n2 even hS
  change 1+∑q∈Q,a.factorization q ≤ S.card+n.factorization 3 at packed
  have mBound := restore (2^b) m (Nat.two_pow_pos b) xbd mOdd (by
    intro q pr qm
    have mem : q∈T := Nat.mem_primeFactors.mpr ⟨pr,qm,mOdd.pos.ne'⟩
    obtain ⟨_,_,qa,qr,qs⟩ := Tinfo mem
    refine ⟨by rwa [expo],?_⟩
    by_cases r2 : q%3=2
    · have inQ : q∈Q := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,qr,Nat.succ_ne_zero _⟩,r2⟩
      have single := Finset.single_le_sum (f:=fun z=>a.factorization z) (fun z _=>Nat.zero_le _) inQ
      exact (mv q).trans ((show a.factorization q≤H+V by omega).trans (le_max_left _ _))
    · have notZero : q%3≠0 := by
        intro zero
        have stop := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero zero).trans qr)
        omega
      exact (mv q).trans ((mult q qs (by omega) qa qr).trans (le_max_right _ _))
    ) ((Finset.card_le_card allT).trans sh)
  change a ≤ max B (B*K)
  rw [rep]
  exact (Nat.mul_le_mul bl mBound).trans (le_max_right _ _)

end Arithmetic

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
     Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    ∀ d : ℕ, d ∣ a → d.Coprime (2^a+1) → d ≤ B

def H2 : Prop := ∀ B p : ℕ, ∃ E : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
     Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d : ℕ, d ∣ a → d.Coprime (2^a+1) → d ≤ B) →
    p ∈ S → p%3=1 → p ∣ a → p ∣ 2^a+1 → a.factorization p ≤ E

section
set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨B,external⟩ localBounds
  choose E perPrime using localBounds B
  obtain ⟨A,recover⟩ := Arithmetic.boundedAfterAdmissibleSplit B 1 E
  refine ⟨A,?_⟩
  intro n hn nonSq S hS admissible rate h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin minS h8191 h7933 h19423 gap
  have ep : n.factorization 2=padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have n2 : 2∣n := Nat.dvd_of_factorization_pos (by rw [ep]; exact (lt_of_lt_of_le (by decide : 0<48) h48).ne')
  have simple {p : ℕ} (pr : p.Prime) (p2 : p≠2) (lo : p<25000) : ¬p^2∣n :=
    fun sq=>Nat.not_le_of_gt lo (minS p ((hS p).mpr ⟨pr,p2,sq⟩))
  have ext := external n hn nonSq S hS admissible rate h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin minS h8191 h7933 h19423 gap
  have factor (p : ℕ) := perPrime p n hn nonSq S hS admissible rate h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin minS h8191 h7933 h19423 gap ext
  rw [←ep] at ext factor ⊢
  have eo : Even (n.factorization 2) :=
    even_iff_two_dvd.mpr ((by decide : 2∣4).trans (ep.symm ▸ h4))
  have v3 : n.factorization 3≤1 := by
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have up := mt (Nat.prime_three.pow_dvd_iff_le_factorization n0).mpr
      (simple Nat.prime_three (by decide) (by decide))
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge up)
  exact recover hn n2 eo v3 hS
    (fun p hp=>le_trans (Nat.le_add_right S.card 3) (admissible p hp).2) ext factor

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R4
