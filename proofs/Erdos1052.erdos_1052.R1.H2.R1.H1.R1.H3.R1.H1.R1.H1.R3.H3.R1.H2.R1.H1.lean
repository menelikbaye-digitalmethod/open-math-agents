import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1
import Mathlib

-- The odd-base primitive-divisor proof is from futurum-dev PR 48074.
-- The even-base extension and the combined shift bound are proved below.

/-! Odd factors of component exponents via the primitive-divisor theorem. -/
namespace CoreBoundary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

theorem unused_le_leaves (P : Finset ℕ)
    (uniq : ∀ c ∈ P, ∀ p ∈ P, ∀ t ∈ P, c ∣ p+1 → c ∣ t+1 → p=t) :
    (P.filter (fun c => ∀ p ∈ P, ¬c ∣ p+1)).card ≤
    (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card := by
  classical
  let U := P.filter (fun c => ∀ p ∈ P, ¬c ∣ p+1)
  let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
  have supply (p : ℕ) (hp : p ∈ P \ L) : ∃ c ∈ P, c ∣ p+1 := by
    by_contra! h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  choose! g gm gd using supply
  have count : (P \ L).card ≤ (P \ U).card := by
    apply card_le_card_of_injOn g
    · intro p hp
      exact mem_sdiff.mpr ⟨gm p hp,fun h => (mem_filter.mp h).2 p (mem_sdiff.mp hp).1 (gd p hp)⟩
    · intro i hi j hj eq
      exact uniq _ (gm i hi) _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1 (gd i hi)
        (eq.symm ▸ gd j hj)
  have left := card_sdiff_add_card_eq_card (show U ⊆ P from filter_subset _ _)
  have right := card_sdiff_add_card_eq_card (show L ⊆ P from filter_subset _ _)
  change U.card ≤ L.card
  omega

theorem shift_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    ((insert 2 S).biUnion (fun r => (r^n.factorization r+1).primeFactors.erase 2)) ⊆
      S ∪ P.filter (fun c => ∀ p ∈ P, ¬c ∣ p+1) := by
  classical
  intro P c hc
  obtain ⟨r,hr,hd⟩ := mem_biUnion.mp hc
  obtain ⟨hc2,hcf⟩ := mem_erase.mp hd
  obtain ⟨pc,dvdshift,_⟩ := Nat.mem_primeFactors.mp hcf
  have rpf : r ∈ n.primeFactors := by
    rcases mem_insert.mp hr with rfl | hr'
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    · have rp := (hS r).mp hr'
      exact Nat.mem_primeFactors.mpr ⟨rp.1,(dvd_pow_self r (by decide : 2 ≠ 0)).trans rp.2.2,hn.2.ne'⟩
  rw [add_comm] at dvdshift
  have hcn := dvd_of_dvd_two_mul (cop2 pc hc2) (dvd_two_mul_of_src hn rpf dvdshift)
  by_cases hrpt : c ∈ S
  · exact mem_union_left _ hrpt
  apply mem_union_right
  have hcP : c ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨hc2,Nat.mem_primeFactors.mpr ⟨pc,hcn,hn.2.ne'⟩⟩,hrpt⟩
  refine mem_filter.mpr ⟨hcP,?_⟩
  intro p hp hit
  obtain ⟨hpf,hpS⟩ := mem_filter.mp hp
  obtain ⟨hp2,hpn⟩ := mem_erase.mp hpf
  have pp := Nat.prime_of_mem_primeFactors hpn
  have ep := fact_pos hpn
  have en : ¬2 ≤ n.factorization p := fun h => hpS ((hS p).mpr ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have div : c ∣ 1+p^n.factorization p := by rwa [show n.factorization p=1 by omega,pow_one,add_comm]
  have ne : r ≠ p := by
    rintro rfl
    exact (mem_insert.mp hr).elim hp2 hpS
  have sq := two_src hn rpf hpn ne dvdshift div
  exact hrpt ((hS c).mpr ⟨pc,hc2,(pc.pow_dvd_iff_le_factorization hn.2.ne').mpr (le_fact_of_sq hn.2.ne' pc hc2 sq)⟩)

theorem shifts_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    ((insert 2 S).biUnion (fun r => (r^n.factorization r+1).primeFactors.erase 2)).card ≤
      S.card + (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card := by
  classical
  intro P
  exact (card_le_card (shift_support hn S hS)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (unused_le_leaves P (simple_unique hn hS)) _))
end CoreBoundary

namespace CoreOrders
open Polynomial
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
theorem primitive_odd_shift {z e : ℕ} (hz : 3≤z) (he : 2≤e) :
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
  have oddPrime : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ V := by
    by_cases ho : Odd z
    · exact odd_factor hz ho (by omega)
    · have even := Nat.not_odd_iff_even.mp ho
      have vbig := sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) hN (by omega)
      change z-1<V at vbig
      obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd (show V ≠ 1 by omega)
      refine ⟨r,hr,?_,hrv⟩
      rintro rfl
      exact nz 2 Nat.prime_two hrv (even_iff_two_dvd.mp even)
  obtain ⟨r,hr,hr2,hrd⟩ := oddPrime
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

-- An odd quotient preserves each full-order prime, and distinct indices give distinct primes.
def oddQuotientIndices (e : ℕ) : Finset ℕ :=
  e.divisors.filter (fun d => 2≤d ∧ Odd (e/d))

theorem many_primitive_factors {z e : ℕ} (hz : 3≤z) :
    (oddQuotientIndices e).card ≤
      ((z^e+1).primeFactors.filter (fun r => r≠2 ∧ ∃ d∈oddQuotientIndices e,
        orderOf (z:ZMod r)=2*d)).card := by
  classical
  have find (d : ℕ) (hd : d∈oddQuotientIndices e) : ∃ r : ℕ,
      r.Prime ∧ r≠2 ∧ r∣z^e+1 ∧ orderOf (z:ZMod r)=2*d := by
    obtain ⟨dm,dl,odd⟩ := Finset.mem_filter.mp hd
    obtain ⟨r,rp,r2,rd,rr⟩ := primitive_odd_shift hz dl
    have dd := (Nat.mem_divisors.mp dm).1
    have shift : z^d+1∣z^e+1 := by
      have spec := @Odd.nat_add_dvd_pow_add_pow (z^d) 1 (e/d) odd
      simpa [←pow_mul,Nat.mul_div_cancel' dd] using spec
    exact ⟨r,rp,r2,rd.trans shift,rr⟩
  choose! g gpr g2 gdiv gord using find
  apply Finset.card_le_card_of_injOn g
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨gpr d hd,gdiv d hd,by positivity⟩,
      g2 d hd,d,hd,gord d hd⟩
  · intro i hi j hj eq
    have oi := gord i hi
    have oj := gord j hj
    rw [eq] at oi
    omega

theorem odd_order_size {z e : ℕ} (hz : 3≤z) :
    (oddQuotientIndices e).card ≤ ((z^e+1).primeFactors.erase 2).card := by
  exact (many_primitive_factors hz).trans (Finset.card_le_card fun p hp =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1,(Finset.mem_filter.mp hp).1⟩)

end CoreOrders


namespace CoreBoundary
open Finset
theorem valuation_indices {e l : ℕ} (he : 0 < e) (hl : l.Prime) (hodd : l ≠ 2) :
    e.factorization l ≤ (e.divisors.filter (fun d => 2 ≤ d ∧ Odd (e/d))).card := by
  classical
  let v := e.factorization l
  let b := ordCompl[l] e
  have hb : 0 < b := Nat.ordCompl_pos _ he.ne'
  have heq : l^v*b=e := Nat.ordProj_mul_ordCompl_eq_self e l
  let f (i : ℕ) := b*l^(i+1)
  rw [← card_range (e.factorization l)]
  apply card_le_card_of_injOn f
  · intro i hi
    have hv : i+1 ≤ v := mem_range.mp hi
    have fac : e=f i*l^(v-(i+1)) := by
      rw [←heq]
      dsimp only [f]
      rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hv,Nat.mul_comm]
    have hf : 0<f i := Nat.mul_pos hb (pow_pos hl.pos _)
    have ge : 2 ≤ f i := by
      change 2 ≤ b*l^(i+1)
      exact hl.two_le.trans ((Nat.le_pow (Nat.succ_pos i)).trans (Nat.le_mul_of_pos_left _ hb))
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,fac⟩,he.ne'⟩,ge,?_⟩
    rw [fac,Nat.mul_div_cancel_left _ hf]
    exact (hl.odd_of_ne_two hodd).pow
  · intro i _ j _ eq
    have eq' := Nat.eq_of_mul_eq_mul_left hb eq
    exact Nat.add_right_cancel ((Nat.pow_right_injective hl.one_lt) eq')

end CoreBoundary

namespace CoreBoundary
open Finset

theorem binary_valuation {a l : ℕ} (ha : 0 < a) (hl : l.Prime) (hl2 : l ≠ 2) :
    a.factorization l ≤ ((2^a+1).primeFactors.erase 2).card + 1 := by
  by_cases hdiv : l ∣ a
  · let b := a/l
    have eq : l*b=a := Nat.mul_div_cancel' hdiv
    have hb : 0<b := Nat.div_pos (Nat.le_of_dvd ha hdiv) hl.pos
    have zbig : 3 ≤ 2^l := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hl.two_le
      change 2^2 ≤ 2^l at h
      omega
    have bound := (valuation_indices hb hl hl2).trans (CoreOrders.odd_order_size (e:=b) zbig)
    rw [←pow_mul,eq] at bound
    have val := congrArg (fun n : ℕ => n.factorization l) eq
    change (l*b).factorization l=a.factorization l at val
    rw [Nat.factorization_mul hl.ne_zero hb.ne',Finsupp.add_apply,hl.factorization_self] at val
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]

theorem component_valuations {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    let w := (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card
    ∀ r ∈ insert 2 S, ∀ l : ℕ, l.Prime → l ≠ 2 →
      (n.factorization r).factorization l ≤ S.card+w+(if r=2 then 1 else 0) := by
  classical
  intro P w r hr l hl hl2
  have sub : (r^n.factorization r+1).primeFactors.erase 2 ⊆
      (insert 2 S).biUnion (fun s => (s^n.factorization s+1).primeFactors.erase 2) :=
    fun c hc => mem_biUnion.mpr ⟨r,hr,hc⟩
  have cap := (card_le_card sub).trans (shifts_bound hn S hS)
  change ((r^n.factorization r+1).primeFactors.erase 2).card ≤ S.card+w at cap
  by_cases h : r=2
  · subst r
    have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
    simpa using (binary_valuation ha hl hl2).trans (Nat.add_le_add_right cap 1)
  · have rp := (hS r).mp ((mem_insert.mp hr).resolve_left h)
    have rd : r ∣ n := (dvd_pow_self r (by decide : 2≠0)).trans rp.2.2
    have hpos := rp.1.factorization_pos_of_dvd hn.2.ne' rd
    have rb : 3 ≤ r := by have := rp.1.two_le; omega
    simpa only [if_neg h,Nat.add_zero] using
      ((valuation_indices hpos hl hl2).trans (CoreOrders.odd_order_size rb)).trans cap

end CoreBoundary

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1.H1 := fun n hn S hS => CoreBoundary.component_valuations hn S hS
