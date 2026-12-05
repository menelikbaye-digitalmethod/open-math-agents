import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3
import Mathlib

/-!
Each repeated odd component contributes a prime at its full multiplicative
order, twice the component exponent. We prove the required odd-base case
of the classical Bang-Zsigmondy theorem from cyclotomic evaluation and LTE.
A prime of exponent one can receive only one contribution. A repeated
recipient can receive at most its exponent, so the final step asks only
about recipients whose exponents exceed the bound on their number.
-/
-- uses note #228570
-- uses note #228571
-- uses note #228573
-- uses note #214289
-- uses note #214293
-- uses note #214296
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4
open Finset Polynomial
open scoped Classical

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    4 ≤ S.card → (S.filter (fun r => ∃ p∈R, r ∣ p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p)).card ≤ A

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    4 ≤ S.card → (R.filter (fun r => ∃ p∈R, r ∣ p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p)).card ≤ B

def H3 : Prop := ∀ B : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    4 ≤ S.card → (R.filter (fun r => ∃ p∈R, r ∣ p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p)).card ≤ B →
    ∀ r∈R, B<n.factorization r → (R.filter (fun p => r ∣ p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p)).card ≤ D

theorem root_of_factor {p k z : ℕ} (hp : p.Prime)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic k ℤ)).natAbs) :
    IsRoot (cyclotomic k (ZMod p)) (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (z : ZMod p) = Int.castRingHom (ZMod p) (z : ℤ) := by simp
  rw [IsRoot.def, ← map_cyclotomic_int k (ZMod p), eval_map, hcast,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.1
  exact_mod_cast hd

theorem double_cyclo_dvd {d z : ℕ} (hd : 0 < d) (hz : 1 < z) :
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

theorem odd_factor {z d : ℕ} (hz : 3 ≤ z) (hzodd : Odd z) (hd : 1 < d) :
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

theorem cyclo_order {z N p : ℕ} (hp : p.Prime) (hN : N≠0)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic N ℤ)).natAbs) :
    orderOf (z : ZMod p) = ordCompl[p] N := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((ordCompl[p] N : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hN)
  have h := root_of_factor hp hd
  have eq : p^N.factorization p * ordCompl[p] N = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hr := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R:=ZMod p)
    (p:=p) (k:=N.factorization p) (m:=ordCompl[p] N) (μ:=(z:ZMod p))).mp (by rw [eq]; exact h)
  exact hr.eq_orderOf.symm

theorem other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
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

theorem exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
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
theorem primitive_odd_shift {z e : ℕ} (hz : 3≤z) (ho : Odd z) (he : 2≤e) :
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H1 := by
  classical
  intro hs hr hmulti
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := hr
  obtain ⟨D,hD⟩ := hmulti B
  refine ⟨(A+B)*max (max B D) 1,?_⟩
  intro n hn four
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
  let edge := fun p r : ℕ => r ∣ p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p
  let hit := fun r => ∃ p∈R, edge p r
  have balance := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have fac := balance.2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at fac
  have find (p : ℕ) (hp : p∈R) : ∃ r∈n.primeFactors, r≠2 ∧ edge p r := by
    obtain ⟨hp',hn2,he⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hp'
    have ep := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp')
    obtain ⟨r,rp,r2,d,o⟩ := primitive_odd_shift (by have := pr.two_le; omega)
      (pr.odd_of_ne_two hn2) (show 2≤n.factorization p by omega)
    have dn := d.trans (show p^n.factorization p+1∣2*n by
      have h := dvd_prod_of_mem (fun x => 1+x^n.factorization x) hp'
      rwa [fac,add_comm 1] at h)
    have rn := (rp.dvd_mul.mp dn).resolve_left (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩,r2,d,o⟩
  choose! g gm g2 ge using find
  have wa := hA n hn four
  have wb := hB n hn four
  change (S.filter hit).card ≤ A at wa
  change (R.filter hit).card ≤ B at wb
  have sub : R.image g ⊆ (S.filter hit) ∪ (R.filter hit) := by
    intro r h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have mark : hit (g p) := ⟨p,hp,ge p hp⟩
    by_cases eq : n.factorization (g p)=1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨gm p hp,g2 p hp,eq⟩,mark⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨gm p hp,g2 p hp,eq⟩,mark⟩)
  have freq (r : ℕ) (hh : r∈R.image g) : (R.filter (fun p => g p=r)).card ≤ max (max B D) 1 := by
    obtain ⟨z,hz,hgr⟩ := mem_image.mp hh
    have hm : r∈n.primeFactors := hgr ▸ gm z hz
    have hn2 : r≠2 := hgr ▸ g2 z hz
    have rp := Nat.prime_of_mem_primeFactors hm
    let G := R.filter (fun p => g p=r)
    have subR : G ⊆ n.primeFactors := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
    have powdv : r^G.card∣∏ p∈G,(1+p^n.factorization p) := by
      rw [←prod_const]
      apply prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨pr,e⟩ := mem_filter.mp hp
      rw [add_comm 1]
      exact e ▸ (ge p pr).1
    have div := powdv.trans (Finset.prod_dvd_prod_of_subset _ _ _ subR)
    rw [fac] at div
    have basic := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp
      ((((Nat.coprime_primes rp Nat.prime_two).mpr hn2).pow_left G.card).dvd_of_dvd_mul_left div)
    by_cases sm : n.factorization r=1
    · exact basic.trans (sm ▸ le_max_right _ _)
    by_cases low : n.factorization r≤B
    · exact basic.trans (low.trans ((le_max_left _ _).trans (le_max_left _ _)))
    have multi := hD n hn four wb r (mem_filter.mpr ⟨hm,hn2,sm⟩) (by omega)
    change (R.filter (fun p => edge p r)).card ≤ D at multi
    refine (card_le_card (show G ⊆ R.filter (fun p => edge p r) from ?_)).trans
      (multi.trans ((le_max_right _ _).trans (le_max_left _ _)))
    intro p hp
    obtain ⟨pr,eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨pr,eq ▸ ge p pr⟩
  change R.card ≤ _
  calc R.card = ∑ r∈R.image g,(R.filter (fun p => g p=r)).card := card_eq_sum_card_image g R
       _ ≤ ∑ _r∈R.image g,max (max B D) 1 := sum_le_sum freq
       _ = (R.image g).card * max (max B D) 1 := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add wa wb)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4
