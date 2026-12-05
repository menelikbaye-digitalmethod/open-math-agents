import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1
import Mathlib

/-! A companion prime in the cyclotomic factor supplying the exceptional prime yields three cases. If the companion divides the order, it is its largest prime divisor. Otherwise the two primes have the same order. In that case an even valuation in the exponent forces a second supplier.

Credit: @btrinos. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1

open Finset Polynomial

private lemma reduce_eval (s : ℕ) (x : ℤ) (r : ℕ) :
    (((cyclotomic s ℤ).eval x : ℤ) : ZMod r) =
      (cyclotomic s (ZMod r)).eval (x : ZMod r) := by
  have eq := eval_map_apply (p:=cyclotomic s ℤ) (f:=Int.castRingHom (ZMod r)) x
  simpa only [map_cyclotomic,Int.coe_castRingHom] using eq.symm

private lemma eval_neg_one {s : ℕ} (hs : 2<s) (odd : Odd s) :
    (cyclotomic s ℤ).eval (-1) = 1 := by
  have m : s∈s.divisors.erase 1 := mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩
  have dv := dvd_prod_of_mem (cyclotomic · ℤ) m
  rw [prod_cyclotomic_eq_geom_sum (by omega)] at dv
  have one := eval_dvd (x:=(-1:ℤ)) dv
  simpa [eval_finsetSum,neg_one_geom_sum,show ¬Even s from Nat.not_even_iff_odd.mpr odd] using
    (Int.eq_one_of_dvd_one (cyclotomic_pos hs (-1:ℤ)).le (by
      simpa [eval_finsetSum,neg_one_geom_sum,show ¬Even s from Nat.not_even_iff_odd.mpr odd] using one))

private lemma odd_factor {k : ℕ} (res : k%3=2) :
    ∃ r∈k.primeFactors,r%3=2 ∧ Odd (k.factorization r) := by
  by_contra! no
  have kn : k≠0 := by omega
  have val : (k : ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff ..).mpr res
  have prod := congrArg (Nat.cast : ℕ→ZMod 3) (Nat.prod_primeFactors_pow_factorization kn)
  push_cast at prod
  have all (r : ℕ) (m : r∈k.primeFactors) : (r:ZMod 3)^k.factorization r=1 := by
    have not0 : r%3≠0 := by
      intro h
      have dvd := (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors m)
      omega
    by_cases h : r%3=2
    · have even := Nat.not_odd_iff_even.mp (no r m h)
      have eq : (r : ZMod 3)=-1 := by
        calc
          (r : ZMod 3)=(2:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr h
          _ = _ := by decide
      rw [eq,even.neg_one_pow]
    · have eq : (r : ZMod 3)=(1:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr (by change r%3=1; omega)
      simp [eq]
  rw [prod_eq_one all,val] at prod
  exact (by decide : (1:ZMod 3)≠2) prod.symm

theorem layer {p q e s : ℕ} (hp : p%3=1) (po : Odd p) (qp : q.Prime) (qm : q%3=2)
    (eo : Odd e) (sd : s∣e) (hs : 2<s) (sOrder : orderOf (-(p:ZMod q))=s)
    (sq : ¬q^2∣p^e+1) :
    ∃ F r : ℕ, F=((cyclotomic s ℤ).eval (-(p:ℤ))).natAbs ∧ F∣p^e+1 ∧ F%3=1 ∧ q∣F ∧ r.Prime ∧ r≠2 ∧ r≠q ∧ r%3=2 ∧
      Odd (F.factorization r) ∧ r∣F ∧ (r∣s ∨ orderOf (-(p:ZMod r))=s) := by
  letI : Fact q.Prime := ⟨qp⟩
  have so : Odd s := by
    obtain ⟨k,hk⟩ := sd
    exact (Nat.odd_mul.mp (hk ▸ eo)).1
  let z := (cyclotomic s ℤ).eval (-(p:ℤ))
  let F := z.toNat
  have pos : 0<z := cyclotomic_pos hs _
  have castF : (F:ℤ)=z := Int.toNat_of_nonneg pos.le
  have reduce (r : ℕ) : (F:ZMod r)=(cyclotomic s (ZMod r)).eval (-(p:ZMod r)) := by
    have a := congrArg (Int.cast : ℤ → ZMod r) castF
    simpa [z,reduce_eval] using a
  have F1 : F%3=1 := by
    have h : (p:ZMod 3)=(1:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr hp
    have one := reduce_eval s (-1) 3
    rw [eval_neg_one hs so] at one
    have o : (F:ZMod 3)=(1:ℕ) := by rw [reduce,h]; simpa using one.symm
    exact (ZMod.natCast_eq_natCast_iff ..).mp o
  have fd : F∣p^e+1 := by
    have dv := eval_dvd (x:=-(p:ℤ)) (cyclotomic.dvd_X_pow_sub_one s ℤ)
    have first : z ∣ (-(p:ℤ))^s-1 := by simpa [z] using dv
    obtain ⟨k,hk⟩ := sd
    have next : (-(p:ℤ))^s-1 ∣ (-(p:ℤ))^e-1 := by
      rw [hk,pow_mul]; exact sub_one_dvd_pow_sub_one _ _
    have final := first.trans next
    rw [eo.neg_pow,show -(p:ℤ)^e-1= -((p:ℤ)^e+1) by ring,Int.dvd_neg,←castF] at final
    exact_mod_cast final
  have charok {r : ℕ} (no : ¬r∣s) : NeZero (s : ZMod r) :=
    ⟨fun h => no ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have qnz : -(p:ZMod q)≠0 := by
    rintro h
    rw [h] at sOrder
    simp at sOrder
    omega
  have div := ZMod.orderOf_dvd_card_sub_one qnz
  rw [sOrder] at div
  have nodiv : ¬q∣s := by
    intro h
    have posq : 0<q-1 := by have := qp.two_le; omega
    have le := Nat.le_of_dvd posq (h.trans div)
    omega
  haveI := charok nodiv
  have root : (cyclotomic s (ZMod q)).IsRoot (-(p:ZMod q)) :=
    isRoot_cyclotomic_iff.mpr (sOrder ▸ IsPrimitiveRoot.orderOf _)
  have qd : q∣F := (ZMod.natCast_eq_zero_iff _ _).mp ((reduce q).trans root)
  obtain ⟨k,fk⟩ := qd
  have kn : k≠0 := by intro h; simp [fk,h] at F1
  have kr : k%3=2 := by rw [fk,Nat.mul_mod,qm] at F1; omega
  obtain ⟨r,m,rm,odd⟩ := odd_factor kr
  have rp := Nat.prime_of_mem_primeFactors m
  have rd := Nat.dvd_of_mem_primeFactors m
  have ne : r≠q := by
    intro eq
    subst r
    apply sq
    exact (show q^2 ∣ F by rw [fk,pow_two]; exact Nat.mul_dvd_mul_left _ rd).trans fd
  have rf : r∣F := fk ▸ rd.mul_left _
  have order : r∣s ∨ orderOf (-(p:ZMod r))=s := by
    by_cases d : r∣s
    · exact Or.inl d
    · letI : Fact r.Prime := ⟨rp⟩
      letI := charok d
      have z0 : (cyclotomic s (ZMod r)).IsRoot (-(p:ZMod r)) :=
        (reduce r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr rf)
      exact Or.inr (isRoot_cyclotomic_iff.mp z0).eq_orderOf.symm
  have n2 : r≠2 := by
    rintro rfl
    rcases order with d|h
    · have := Nat.odd_iff.mp so; omega
    · have eq : (p:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp po)
      rw [eq,show -(1:ZMod 2)=1 by decide,orderOf_one] at h; omega
  have v : F.factorization r=k.factorization r := by
    rw [fk,Nat.factorization_mul qp.ne_zero kn,Finsupp.add_apply,qp.factorization,Finsupp.single_apply]
    simp [ne,Ne.symm ne]
  have absF : F=z.natAbs := by rw [←castF,Int.natAbs_natCast]
  exact ⟨F,r,absF,fd,F1,⟨k,fk⟩,rp,n2,ne,rm,v ▸ odd,rf,order⟩

lemma supply_val {p e r s : ℕ} (rr : r.Prime) (eo : Odd e) (se : s∣e) (re : ¬r∣e)
    (ord : orderOf (-(p:ZMod r))=s) : (p^e+1).factorization r=(((cyclotomic s ℤ).eval (-(p:ℤ))).natAbs).factorization r := by
  letI : Fact r.Prime := ⟨rr⟩
  have ep : 0<e := eo.pos
  have zv := congrArg (Polynomial.eval (-(p:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one ep ℤ)
  have zi : ∏ d∈e.divisors, (cyclotomic d ℤ).eval (-(p:ℤ)) = -((p:ℤ)^e+1) := by
    rw [show -((p:ℤ)^e+1)= -(p:ℤ)^e-1 by ring]
    simpa [eval_prod,eo.neg_pow] using zv
  have total : ∏ d∈e.divisors,((cyclotomic d ℤ).eval (-(p:ℤ))).natAbs = p^e+1 := by
    have m := congrArg Int.natAbs zi
    rw [show (∏ d∈e.divisors,(cyclotomic d ℤ).eval (-(p:ℤ))).natAbs=∏ d∈e.divisors,((cyclotomic d ℤ).eval (-(p:ℤ))).natAbs from
      map_prod Int.natAbsHom _ _] at m
    rw [Int.natAbs_neg,show (p:ℤ)^e+1=((p^e+1:ℕ):ℤ) by push_cast; rfl,Int.natAbs_natCast] at m
    exact m
  have nz (d : ℕ) (m : d∈e.divisors) : ((cyclotomic d ℤ).eval (-(p:ℤ))).natAbs≠0 := by
    exact (prod_ne_zero_iff.mp (show ∏ j∈e.divisors,((cyclotomic j ℤ).eval (-(p:ℤ))).natAbs≠0 by rw [total]; omega)) d m
  have none (d : ℕ) (m : d∈e.divisors.erase s) : (((cyclotomic d ℤ).eval (-(p:ℤ))).natAbs).factorization r=0 := by
    obtain ⟨ne,mem⟩ := mem_erase.mp m
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    letI : NeZero (d:ZMod r) := ⟨fun h => re (((ZMod.natCast_eq_zero_iff _ _).mp h).trans (Nat.mem_divisors.mp mem).1)⟩
    have iz : (r:ℤ) ∣ (cyclotomic d ℤ).eval (-(p:ℤ)) := Int.natAbs_dvd_natAbs.mp (by simpa using dv)
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr iz
    have mapped := eval_map_apply (p:=cyclotomic d ℤ) (f:=Int.castRingHom (ZMod r)) (-(p:ℤ))
    have root : (cyclotomic d (ZMod r)).IsRoot (-(p:ZMod r)) := by
      simpa only [IsRoot.def,map_cyclotomic,Int.coe_castRingHom,Int.cast_neg,Int.cast_natCast] using mapped.trans zero
    exact ne ((isRoot_cyclotomic_iff.mp root).eq_orderOf.trans ord)
  rw [←total,Nat.factorization_prod_apply nz,←Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨se,ep.ne'⟩),sum_eq_zero none,add_zero]

theorem another_supplier {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (r2 : r≠2)
    (m : p∈n.primeFactors) (even : Even (n.factorization r))
    (odd : Odd ((p^n.factorization p+1).factorization r)) :
    ∃ t∈n.primeFactors,t≠p ∧ r∣1+t^n.factorization t := by
  by_contra! no
  have empty (t : ℕ) (mt : t∈n.primeFactors.erase p) : (1+t^n.factorization t).factorization r=0 :=
    Nat.factorization_eq_zero_of_not_dvd (no t (mem_erase.mp mt).2 (mem_erase.mp mt).1)
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have count := congrArg (fun x : ℕ => x.factorization r) bal
  change (∏ t∈n.primeFactors,(1+t^n.factorization t)).factorization r=(2*n).factorization r at count
  rw [Nat.factorization_prod_apply (fun t _ => by positivity),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,if_neg (Ne.symm r2),zero_add,
      ←Finset.add_sum_erase _ _ m,sum_eq_zero empty,add_zero,add_comm 1] at count
  exact (Nat.not_even_iff_odd.mpr odd) (count ▸ even)

lemma order_without_char {p r s : ℕ} (rp : r.Prime) (sp : 0<s) (dv : r∣((cyclotomic s ℤ).eval (-(p:ℤ))).natAbs) :
    orderOf (-(p:ZMod r))=ordCompl[r] s := by
  letI : Fact r.Prime := ⟨rp⟩
  have nz := Nat.not_dvd_ordCompl rp sp.ne'
  letI : NeZero ((ordCompl[r] s : ℕ):ZMod r) := ⟨fun h => nz ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have iz : (r:ℤ)∣(cyclotomic s ℤ).eval (-(p:ℤ)) := Int.natAbs_dvd_natAbs.mp (by simpa using dv)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr iz
  have mapped := eval_map_apply (p:=cyclotomic s ℤ) (f:=Int.castRingHom (ZMod r)) (-(p:ℤ))
  have root : (cyclotomic s (ZMod r)).IsRoot (-(p:ZMod r)) := by
    simpa only [IsRoot.def,map_cyclotomic,Int.coe_castRingHom,Int.cast_neg,Int.cast_natCast] using mapped.trans zero
  have prod := Nat.ordProj_mul_ordCompl_eq_self s r
  change r^(s.factorization r)*ordCompl[r] s=s at prod
  rw [←prod] at root
  exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root).eq_orderOf.symm

lemma largest {s r : ℕ} (rp : r.Prime) (rd : r∣s) (mdiv : ordCompl[r] s∣r-1) :
    ∀ l∈s.primeFactors,l≤r := by
  intro l m
  have prime := Nat.prime_of_mem_primeFactors m
  have dvd := Nat.dvd_of_mem_primeFactors m
  rw [←Nat.ordProj_mul_ordCompl_eq_self s r] at dvd
  rcases prime.dvd_mul.mp dvd with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq prime rp).mp (prime.dvd_of_dvd_pow h)).le
  · have := Nat.le_of_dvd (show 0<r-1 by have := rp.two_le; omega) (h.trans mdiv)
    omega

lemma lifted_val {p r e s : ℕ} (rp : r.Prime) (r2 : r≠2) (eo : Odd e) (spos : 0<s)
    (sd : s∣e) (rs : ¬r∣s) (ord : orderOf (-(p:ZMod r))=s) :
    (p^e+1).factorization r=(((cyclotomic s ℤ).eval (-(p:ℤ))).natAbs).factorization r + e.factorization r := by
  letI : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,hk⟩ := sd
  have ⟨so,ko⟩ := Nat.odd_mul.mp (hk ▸ eo)
  have base := supply_val rp so (dvd_refl s) rs ord
  have hpow := pow_orderOf_eq_one (x:=-(p:ZMod r))
  rw [ord,so.neg_pow] at hpow
  have plus : r∣p^s+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hpow
  have not : ¬r∣p^s := fun h => rp.not_dvd_one ((Nat.dvd_add_right h).mp plus)
  have lte := padicValNat.pow_add_pow (p:=r) (x:=p^s) (y:=1) (rp.odd_of_ne_two r2) plus not ko
  simp only [one_pow,←pow_mul,←hk] at lte
  have valK : e.factorization r=k.factorization r := by
    rw [hk,Nat.factorization_mul spos.ne' ko.pos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd rs,zero_add]
  rw [←base,valK]
  simpa only [Nat.factorization_def _ rp] using lte

theorem paired {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q∈n.primeFactors) (q3 : q%3=2) (qe : n.factorization q=1)
    (uniq : ∀ r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (pm : p∈n.primeFactors) (p3 : p%3=1) (po : Odd (n.factorization p))
    (qd : q∣p^n.factorization p+1) (nonlin : ¬q∣p+1) :
    let s := orderOf (-(p:ZMod q))
    2<s ∧ s∣n.factorization p ∧ s∣q-1 ∧
      ∃ r∈n.primeFactors,r≠2 ∧ r≠p ∧ r≠q ∧ r%3=2 ∧
        Even (n.factorization r) ∧ r^2∣n ∧ r∣p^n.factorization p+1 ∧
        ((r∣s ∧ orderOf (-(p:ZMod r))=ordCompl[r] s ∧ ordCompl[r] s∣r-1 ∧ ∀ l∈s.primeFactors,l≤r)
         ∨ (¬r∣s ∧ orderOf (-(p:ZMod r))=s ∧ s∣r-1 ∧ Odd ((n.factorization p).factorization r))
         ∨ (¬r∣s ∧ orderOf (-(p:ZMod r))=s ∧ s∣r-1 ∧ Even ((n.factorization p).factorization r) ∧
             ∃ t∈n.primeFactors,t≠p ∧ t≠r ∧ r∣1+t^n.factorization t)) := by
  intro s
  have pp := Nat.prime_of_mem_primeFactors pm
  have qp := Nat.prime_of_mem_primeFactors qm
  have pod := pp.odd_of_ne_two (by omega)
  have q2 : q≠2 := by rintro rfl; apply nonlin; have := Nat.odd_iff.mp pod; omega
  letI : Fact q.Prime := ⟨qp⟩
  let e := n.factorization p
  have ez : 0<e := po.pos
  have z : (p:ZMod q)^e+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,e] using (ZMod.natCast_eq_zero_iff _ _).mpr qd
  have pow1 : (-(p:ZMod q))^e=1 := by rw [po.neg_pow]; linear_combination -z
  have se : s∣e := orderOf_dvd_of_pow_eq_one pow1
  have nz : -(p:ZMod q)≠0 := by intro h; rw [h,zero_pow ez.ne'] at pow1; exact zero_ne_one pow1
  have so : Odd s := by obtain ⟨k,h⟩ := se; exact (Nat.odd_mul.mp (h ▸ (show Odd e from po))).1
  have s1 : s≠1 := by
    intro h
    have eq := orderOf_eq_one_iff.mp h
    apply nonlin
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast; linear_combination -eq
  have hs : 2<s := by have := Nat.odd_iff.mp so; omega
  have supply (t : ℕ) (h : t∈n.primeFactors) : 1+t^n.factorization t∣2*n :=
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn) ▸ dvd_prod_of_mem _ h
  have shift : p^e+1∣2*n := by simpa only [add_comm,e] using supply p pm
  have sq : ¬q^2∣p^e+1 := by
    intro dv
    have hcop := ((qp.odd_of_ne_two q2).coprime_two_right.pow_left 2)
    have small := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp (hcop.dvd_of_dvd_mul_left (dv.trans shift))
    omega
  obtain ⟨F,r,Fdef,fd,_,_,rp,r2,rq,r3,fr,rf,ord⟩ :=
    layer p3 pod qp q3 po se hs rfl sq
  have rd := rf.trans fd
  have rn := (rp.dvd_mul.mp (rd.trans shift)).resolve_left (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
  have mr := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
  have even : Even (n.factorization r) := by
    apply Nat.not_odd_iff_even.mp
    intro h; exact rq (uniq r mr r3 (Nat.odd_iff.mp h))
  have rpos := rp.factorization_pos_of_dvd hn.2.ne' rn
  have square := (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (show 2≤n.factorization r by have := Nat.even_iff.mp even; omega)
  refine ⟨hs,se,ZMod.orderOf_dvd_card_sub_one nz,r,mr,r2,by omega,rq,r3,even,square,rd,?_⟩
  letI : Fact r.Prime := ⟨rp⟩
  change F=((cyclotomic s ℤ).eval (-(p:ℤ))).natAbs at Fdef
  have eo := order_without_char rp (by omega : 0<s) (Fdef ▸ rf : r∣((cyclotomic s ℤ).eval (-(p:ℤ))).natAbs)
  have nn : -(p:ZMod r)≠0 := by
    intro h
    have hp0 := neg_eq_zero.mp h
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    push_cast at eq
    rw [hp0,zero_pow ez.ne',zero_add] at eq
    exact one_ne_zero eq
  have od := ZMod.orderOf_dvd_card_sub_one nn
  by_cases rs : r∣s
  · rw [eo] at od
    exact Or.inl ⟨rs,eo,od,largest rp rs od⟩
  have same := ord.resolve_left rs
  rw [same] at od
  by_cases er : Odd (e.factorization r)
  · exact Or.inr (Or.inl ⟨rs,same,od,er⟩)
  have ev := Nat.not_odd_iff_even.mp er
  have val := lifted_val rp r2 po (by omega) se rs same
  have tax : Odd ((p^n.factorization p+1).factorization r) := by
    rw [val,←Fdef]
    exact fr.add_even ev
  obtain ⟨t,mt,tp,dt⟩ := another_supplier hn rp r2 pm even tax
  refine Or.inr (Or.inr ⟨rs,same,od,ev,t,mt,tp,?_,dt⟩)
  rintro rfl
  have powdiv := dvd_pow_self t (Nat.ne_of_gt (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors mt) hn.2.ne' (Nat.dvd_of_mem_primeFactors mt)))
  exact rp.not_dvd_one ((Nat.dvd_add_left powdiv).mp dt)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (r ∣ s ∧ orderOf (-(p : ZMod r)) = ordCompl[r] s ∧ ordCompl[r] s ∣ r-1 ∧ ∀ l ∈ s.primeFactors, l ≤ r)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Odd ((n.factorization p).factorization r))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Even ((n.factorization p).factorization r) ∧
            ∃ t ∈ n.primeFactors, t ≠ p ∧ t ≠ r ∧ r ∣ 1+t^n.factorization t)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn S hS card bad three parity ex cover
  obtain ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,mem,nonlin,old⟩ := ex
  have res := paired hn mq q3 qe uniq mp p3 (Nat.odd_iff.mpr pe) (by simpa only [add_comm] using qd) nonlin
  obtain ⟨hs,se,sq,r,mr,r2,rp,rq,r3,even,square,rd,cases⟩ := res
  have inS := (hS r).mpr ⟨Nat.prime_of_mem_primeFactors mr,r2,square⟩
  rcases cases with h|h|h
  · have hb := hA n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,mem,nonlin,old,
       hs,se,sq,r,inS,rp,rq,r3,even,rd,h⟩ cover
    omega
  · have hb := hB n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,mem,nonlin,old,
       hs,se,sq,r,inS,rp,rq,r3,even,rd,h⟩ cover
    omega
  · have hb := hC n hn S hS card bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,mem,nonlin,old,
       hs,se,sq,r,inS,rp,rq,r3,even,rd,h⟩ cover
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1
