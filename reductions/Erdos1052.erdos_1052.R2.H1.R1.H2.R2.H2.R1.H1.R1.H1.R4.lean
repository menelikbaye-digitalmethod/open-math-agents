import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1

/-!
# Escape paths for mixed prime suppliers

For unitary perfect n, follow the odd prime divisors of each factor 1+q^e.
Every repeated odd prime supplied by 2 or by a simple prime has a path to a
simple prime or to a repeated prime whose suppliers are all odd and repeated.

The obstruction is arithmetic. For any nonempty set of distinct odd q ≥ 3,
the product of the odd parts of 1+q^e cannot divide the product of q^(e−1)
when every e ≥ 2. Reserving one incoming valuation at every vertex therefore
forces an outgoing edge. The two hypotheses ask for a uniform bound according
to whether a simple prime is reachable. The bound itself remains open.
-/

namespace MultiSupplier
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)


theorem total {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : q≠2) :
    ∑ p∈(n.primeFactors.filter (fun u => q∣1+u^n.factorization u)),((1+p^n.factorization p)).factorization q=n.factorization q := by
  classical
  obtain ⟨pos,prod⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod pos.ne'] at prod
  have eqn := congrArg (fun v : ℕ => v.factorization q) prod
  have nz (p : ℕ) : (1+p^n.factorization p)≠0 := by simp
  change (∏ p∈n.primeFactors,(1+p^n.factorization p)).factorization q=(2*n).factorization q at eqn
  have full : ∑ p∈n.primeFactors,((1+p^n.factorization p)).factorization q=n.factorization q := by
    simpa only [Nat.factorization_prod_apply (fun p _ => nz p),
      Nat.factorization_mul (by decide : (2:ℕ)≠0) pos.ne',Finsupp.add_apply,
      Nat.prime_two.factorization,Finsupp.single_apply,if_neg (Ne.symm odd),zero_add] using eqn
  rw [←full]
  apply sum_subset (filter_subset ..)
  intro x xm absent
  exact Nat.factorization_eq_zero_of_not_dvd (fun d => absent (mem_filter.mpr ⟨xm,d⟩))

theorem pos {n q x : ℕ} (pr : q.Prime) (xm : x∈(n.primeFactors.filter (fun u => q∣1+u^n.factorization u))) : 1≤((1+x^n.factorization x)).factorization q :=
  pr.factorization_pos_of_dvd (by simp) (mem_filter.mp xm).2

end MultiSupplier

namespace MixedRows

theorem odd_split {q e : ℕ} (qo : Odd q) (eo : Odd e) :
    ∃ t : ℕ, Odd t ∧ q^e+1=(q+1)*t := by
  obtain ⟨a,qa⟩ := qo
  obtain ⟨k,rfl⟩ := eo
  induction k with
  | zero => exact ⟨1,odd_one,by simp⟩
  | succ k ih =>
    obtain ⟨t,⟨h,th⟩,et⟩ := ih
    let v:=q^(2*k+1)
    refine ⟨2*a*v+t,⟨a*v+h,by rw [th];ring⟩,?_⟩
    have ex : 2*(k+1)+1=(2*k+1)+2 := by omega
    rw [ex,pow_add]
    change v*q^2+1=(q+1)*(2*a*v+t)
    have tval : (q+1)*t=v+1 := et.symm
    calc
      v*q^2+1 = (q+1)*(2*a*v)+(v+1) := by rw [qa];ring
      _ = (q+1)*(2*a*v+t) := by rw [mul_add,tval]

end MixedRows

namespace MixedStrongRows
theorem alternatives {q e : ℕ} (qo : Odd q) :
    ordProj[2] (q^e+1)=2 ∨
    ∃ k : ℕ, q+1=ordProj[2] (q^e+1)*k ∧ ¬2∣k := by
  rcases Nat.even_or_odd e with ev|od
  · left
    obtain ⟨h,eh⟩ := ev
    obtain ⟨a,qa⟩ := qo
    have modq : q^2%4=1 := by
      rw [qa,show (2*a+1)^2 = 4*(a^2+a)+1 by ring]
      omega
    have ex : e=2*h := by omega
    have qm : (q^e+1)%4=2 := by
      rw [ex,pow_mul,Nat.add_mod,Nat.pow_mod,modq,one_pow]
      decide
    have notfour : ¬2^2∣q^e+1 := by omega
    have htwo : 2∣q^e+1 := by omega
    have nz : q^e+1≠0 := by omega
    have lower := Nat.prime_two.factorization_pos_of_dvd nz htwo
    have upper := mt (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr notfour
    rw [show (q^e+1).factorization 2=1 by omega,pow_one]
  · right
    obtain ⟨t,todd,eqn⟩ := MixedRows.odd_split qo od
    rw [eqn,Nat.factorization_mul (by omega) (by obtain ⟨j,h⟩ := todd;omega),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd todd.not_two_dvd_nat,add_zero]

    refine ⟨ordCompl[2] (q+1),Nat.ordProj_mul_ordCompl_eq_self (q+1) 2 |>.symm,?_⟩
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)

theorem proper {q e : ℕ} (qo : Odd q) (large : 5≤q)
    (neq : ordProj[2] (q^e+1)≠q+1) : 3*ordProj[2] (q^e+1)≤q+1 := by
  rcases alternatives (e:=e) qo with h|⟨k,h,ko⟩
  · rw [h]; omega
  · have val : 3≤k := by
      by_contra! small
      interval_cases k <;> simp_all
    calc
      _ = ordProj[2] (q^e+1)*3 := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul_left _ val
      _ = _ := h.symm
end MixedStrongRows

namespace MixedMersenne
open Finset

theorem bound {T : Finset ℕ} {L k : ℕ} (form : L=2^k) (size : 3≤L)
    (mers : ∀ q∈T,∃ j : ℕ,q+1=2^j) (big : ∀ q∈T,L≤q+1) :
    (∏ q∈T, ((q:ℚ)+1)/q) ≤ (L:ℚ)/(L-2) := by
  classical
  induction h : T.card using Nat.strong_induction_on generalizing T L k with
  | h n ih =>
    have ll : (3:ℚ)≤L := by exact_mod_cast size
    by_cases ne : T.Nonempty
    · let p:=T.min' ne
      have pm : p∈T := min'_mem ..
      obtain ⟨j,pj⟩ := mers p pm
      have lp := big p pm
      have left : ((p:ℚ)+1)/p ≤ (L:ℚ)/(L-1) := by
        have a : (L:ℚ)≤p+1 := by exact_mod_cast lp
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith only [a]
      have rest (q : ℕ) (qm : q∈T.erase p) : 2*L≤q+1 := by
        have ord := min'_le T q (mem_of_mem_erase qm)
        have diff := ne_of_mem_erase qm
        change p≤q at ord
        obtain ⟨b,qb⟩ := mers q (mem_of_mem_erase qm)
        have rise : (2:ℕ)^j<2^b := by rw [←pj,←qb];omega
        have jb := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp rise
        have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤b by omega)
        rw [pow_succ,←pj,←qb] at hpow
        omega
      have fewer : (T.erase p).card<n := by rw [←h];exact card_erase_lt_of_mem pm
      have later := ih _ fewer (T:=T.erase p) (L:=2*L) (k:=k+1)
        (by rw [form,pow_succ];ring) (by omega) (fun q qm => mers q (mem_of_mem_erase qm)) rest rfl
      rw [←mul_prod_erase T (fun q : ℕ => ((q:ℚ)+1)/q) pm]
      have pn : 0≤∏ q∈T.erase p, ((q:ℚ)+1)/q := prod_nonneg (fun q _ => by positivity)
      have estimate := mul_le_mul left later pn (div_nonneg (by positivity) (by linarith))
      apply estimate.trans
      push_cast
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
      nlinarith only [ll]
    · rw [not_nonempty_iff_eq_empty.mp ne,prod_empty]
      exact (one_le_div (by linarith)).mpr (by linarith)

theorem small {T : Finset ℕ} (mers : ∀ q∈T,∃ j : ℕ,q+1=2^j)
    (large : ∀ q∈T,5≤q) : (∏ q∈T,((q:ℚ)+1)/q)≤4/3 := by
  have big (q : ℕ) (qm : q∈T) : 8≤q+1 := by
    obtain ⟨j,eqn⟩ := mers q qm
    have ql := large q qm
    have pow : (2:ℕ)^2<2^j := by omega
    have rise := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp pow
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤j by omega)
    omega
  have h := bound (k:=3) (L:=8) (by decide) (by decide) mers big
  exact h.trans (by norm_num)

end MixedMersenne

namespace MixedStrongObstruction
open Finset

private theorem ratio {q e : ℕ} (large : 3≤q) (expo : 2≤e) :
    (q^(e-1):ℚ)/(ordCompl[2] (q^e+1):ℕ) < (ordProj[2] (q^e+1):ℕ)/(q:ℚ) := by
  have pos : 0 < ordCompl[2] (q^e+1) := Nat.ordCompl_pos _ (by omega)
  have h := Nat.ordProj_mul_ordCompl_eq_self (q^e+1) 2
  have ht : ((ordProj[2] (q^e+1):ℕ):ℚ)*((ordCompl[2] (q^e+1):ℕ):ℚ)=(q:ℚ)^e+1 := by exact_mod_cast h
  have eqn : (q:ℚ)^(e-1)*q=(q:ℚ)^e := by
    rw [←pow_succ,show e-1+1=e by omega]
  apply (div_lt_div_iff₀ (by exact_mod_cast pos) (by exact_mod_cast (show 0<q by omega))).mpr
  linarith only [eqn,ht]

/-- The odd parts of the outputs cannot all fit in the remaining input powers. -/
theorem cannot_divide {T : Finset ℕ} (ne : T.Nonempty) (e : ℕ→ℕ)
    (large : ∀ q∈T,3≤q) (odd : ∀ q∈T,Odd q) (big : ∀ q∈T,2≤e q) :
    ¬(∏ q∈T,ordCompl[2] (q^(e q)+1)) ∣ ∏ q∈T,q^(e q-1) := by
  classical
  let A := fun q => ordCompl[2] (q^(e q)+1)
  let B := fun q => q^(e q-1)
  let D := fun q => ordProj[2] (q^(e q)+1)
  let f := fun q => ((B q:ℕ):ℚ)/(A q:ℕ)
  let weight := fun q : ℕ => if D q=q+1 then ((q:ℚ)+1)/q else 1
  have ap (q : ℕ) : 0<A q := Nat.ordCompl_pos _ (by omega)
  have non (q : ℕ) : 0≤f q := by dsimp [f];positivity
  have bound (q : ℕ) (qm : q∈T) : f q<(D q:ℕ)/(q:ℚ) := by
    simpa [f,B,A,D] using ratio (large q qm) (big q qm)
  have five (q : ℕ) (qm : q∈T) (diff : q≠3) : 5≤q := by
    obtain ⟨j,hj⟩ := odd q qm
    have := large q qm
    omega
  have cheap (q : ℕ) (qm : q∈T) (diff : q≠3) (neq : D q≠q+1) : f q < 2/5 := by
    have rat : (3:ℚ)*(D q:ℕ)≤q+1 := by
      exact_mod_cast MixedStrongRows.proper (odd q qm) (five q qm diff) neq
    have ql : (5:ℚ)≤q := by exact_mod_cast five q qm diff
    have c : (D q:ℕ)/(q:ℚ)≤2/5 := by
      apply (div_le_iff₀ (by linarith : (0:ℚ)<q)).mpr
      linarith
    exact (bound q qm).trans_le c
  have plain (V : Finset ℕ) (sub : V⊆T) (out : 3∉V) : ∏ q∈V,f q≤4/3 := by
    let M:=V.filter (fun q => D q=q+1)
    have row (q : ℕ) (qm : q∈V) : f q≤weight q := by
      by_cases ex : D q=q+1
      · have h := (bound q (sub qm)).le
        simpa [weight,ex] using h
      · dsimp only [weight]
        rw [if_neg ex]
        linarith only [cheap q (sub qm) (fun e => out (e ▸ qm)) ex]
    have cmp := prod_le_prod (s:=V) (fun q _ => non q) row
    have identity : (∏ q∈V,weight q)=∏ q∈M,((q:ℚ)+1)/q := by
      dsimp [M,weight]
      rw [prod_filter]
    rw [identity] at cmp
    exact cmp.trans (MixedMersenne.small
      (fun q m => ⟨(q^(e q)+1).factorization 2,(mem_filter.mp m).2.symm⟩)
      (fun q m => five q (sub (mem_filter.mp m).1) (fun e => out (e ▸ (mem_filter.mp m).1))))
  have dthree : D 3∣4 := by
    rcases MixedStrongRows.alternatives (e:=e 3) (by decide : Odd 3) with eqn|⟨k,eqn,_⟩
    · change ordProj[2] (3^(e 3)+1)∣4
      rw [eqn]
      decide
    · exact ⟨k,eqn⟩
  have ceiling (V : Finset ℕ) (sub : V⊆T) : ∏ q∈V,f q≤16/9 := by
    by_cases m : 3∈V
    · have d := Nat.le_of_dvd (by decide : 0<4) dthree
      have h := bound 3 (sub m)
      have cast : ((D 3:ℕ):ℚ)≤4 := by exact_mod_cast d
      have h3 : f 3≤4/3 := by norm_num at h; linarith
      have rest := plain (V.erase 3) ((erase_subset ..).trans sub) (Finset.notMem_erase 3 V)
      have le := mul_le_mul h3 rest (prod_nonneg (fun p _ => non p)) (by norm_num)
      rw [mul_prod_erase V f m] at le
      exact le.trans (by norm_num)
    · exact (plain V sub m).trans (by norm_num)
  rintro ⟨k,hk⟩
  have val : (∏ q∈T,f q)=(k:ℚ) := by
    change ∏ q∈T,((B q:ℕ):ℚ)/(A q:ℕ)=(k:ℚ)
    rw [prod_div_distrib]
    have hk' : (∏ q∈T, ((B q:ℕ):ℚ))=(∏ q∈T,((A q:ℕ):ℚ))*(k:ℚ) := by exact_mod_cast hk
    have pp : (0:ℚ)<∏ q∈T,((A q:ℕ):ℚ) := prod_pos (fun q _ => by exact_mod_cast ap q)
    apply (div_eq_iff pp.ne').mpr
    simpa [mul_comm] using hk'
  have high := ceiling T (Subset.rfl)
  rw [val] at high
  have one : k=1 := by
    have positive : (0:ℚ)<∏ q∈T,f q := by
      apply prod_pos
      intro q qm
      have bp : 0<B q := pow_pos (by have := large q qm;omega) _
      exact div_pos (by exact_mod_cast bp) (by exact_mod_cast ap q)
    rw [val] at positive
    have kpos : 0<k := by exact_mod_cast positive
    have klt : (k:ℚ)<2 := by linarith
    have kn : k<2 := by exact_mod_cast klt
    omega
  by_cases ex : ∀ q∈T,D q=q+1
  · have row (q : ℕ) (qm : q∈T) : 1<f q := by
      have pn : 1<B q := one_lt_pow₀ (by have := large q qm;omega : 1<q) (by have := big q qm;omega)
      have eqn := Nat.ordProj_mul_ordCompl_eq_self (q^(e q)+1) 2
      change D q*A q=q^(e q)+1 at eqn
      rw [ex q qm] at eqn
      have be : B q*q=q^(e q) := by
        dsimp only [B]
        rw [←pow_succ,show e q-1+1=e q by have := big q qm;omega]
      have cmp : A q<B q := by
        apply Nat.lt_of_mul_lt_mul_left (a:=q+1)
        rw [eqn,mul_comm (q+1),Nat.mul_add,be,mul_one]
        omega
      exact (one_lt_div (by exact_mod_cast ap q : (0:ℚ)<A q)).mpr (by exact_mod_cast cmp)
    have greater := prod_lt_prod_of_nonempty (s:=T) (f:=fun _ => (1:ℚ))
      (fun _ _ => by norm_num) row ne
    simp only [prod_const_one,val,one,Nat.cast_one,lt_self_iff_false] at greater
  · push Not at ex
    obtain ⟨q,qm,bad⟩ := ex
    by_cases three : q=3
    · subst q
      have leD : D 3≤2 := by
        obtain ⟨k,h⟩ := dthree
        have kd : 2≤k := by
          by_contra! low
          interval_cases k <;> simp_all
        have mul := Nat.mul_le_mul_left (D 3) kd
        omega
      have h := bound 3 qm
      have dc : ((D 3:ℕ):ℚ)≤2 := by exact_mod_cast leD
      have h3 : f 3≤2/3 := by norm_num at h; linarith
      have rest := plain (T.erase 3) (erase_subset ..) (Finset.notMem_erase 3 T)
      have le := mul_le_mul h3 rest (prod_nonneg (fun p _ => non p)) (by norm_num)
      rw [mul_prod_erase T f qm,val,one] at le
      norm_num at le
    · have rest := ceiling (T.erase q) (erase_subset ..)
      have le := mul_le_mul (cheap q qm three bad).le rest (prod_nonneg (fun p _ => non p)) (by norm_num)
      rw [mul_prod_erase T f qm,val,one] at le
      norm_num at le

end MixedStrongObstruction

namespace MixedCapacity
open Finset MultiSupplier

theorem single_reserved {n s p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (sp : s.Prime) (s2 : s≠2) (pm : p∈(n.primeFactors.filter (fun u => s∣1+u^n.factorization u))) (T : Finset ℕ)
    (sub : T⊆n.primeFactors) (pout : p∉T) :
    (∑ q∈T,((1+q^n.factorization q)).factorization s)≤n.factorization s-1 := by
  classical
  let V := T.filter (fun q => s∣(1+q^n.factorization q))
  let F := fun q => ((1+q^n.factorization q)).factorization s
  have same : ∑ q∈V,F q=∑ q∈T,F q := by
    apply sum_subset (filter_subset ..)
    intro q qm no
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => no (mem_filter.mpr ⟨qm,d⟩))
  have subset : insert p V⊆(n.primeFactors.filter (fun u => s∣1+u^n.factorization u)) := by
    intro q qm
    rcases mem_insert.mp qm with rfl|v
    · exact pm
    · exact mem_filter.mpr ⟨sub (mem_filter.mp v).1,(mem_filter.mp v).2⟩
  have ub := sum_le_sum_of_subset_of_nonneg (f:=F) subset (fun _ _ _ => Nat.zero_le _)
  have out : p∉V := fun m => pout (mem_filter.mp m).1
  rw [sum_insert out,same] at ub
  have eqn : ∑ q∈(n.primeFactors.filter (fun u => s∣1+u^n.factorization u)),F q=n.factorization s := total h s2
  have hp : 1≤F p := pos sp pm
  change ∑ q∈T,F q≤n.factorization s-1
  omega

theorem closed_divides {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (sub : T⊆n.primeFactors) (odd : ∀ q∈T,q≠2)
    (supply : ∀ s∈T,∃ p∈(n.primeFactors.filter (fun u => s∣1+u^n.factorization u)),p∉T)
    (closed : ∀ q∈T,∀ s : ℕ,s.Prime → s≠2 → s∣(1+q^n.factorization q) → s∈T) :
    (∏ q∈T,ordCompl[2] ((1+q^n.factorization q))) ∣ ∏ q∈T,q^(n.factorization q-1) := by
  classical
  let A := fun q => ordCompl[2] ((1+q^n.factorization q))
  let B := fun q => q^(n.factorization q-1)
  have ap (q : ℕ) : 0<A q := Nat.ordCompl_pos _ (by simp)
  have bp (q : ℕ) (qm : q∈T) : 0<B q := pow_pos (Nat.prime_of_mem_primeFactors (sub qm)).pos _
  change (∏ q∈T,A q)∣∏ q∈T,B q
  apply (Nat.factorization_le_iff_dvd (prod_pos (fun q _ => ap q)).ne' (prod_pos bp).ne').mp
  intro s
  rw [Nat.factorization_prod_apply (fun q _ => (ap q).ne')]
  by_cases inside : s∈T
  · obtain ⟨p,pm,out⟩ := supply s inside
    have pr := Nat.prime_of_mem_primeFactors (sub inside)
    have le := single_reserved h pr (odd s inside) pm T sub out
    have one : s^(n.factorization s-1)∣∏ q∈T,B q := dvd_prod_of_mem B inside
    have cap := (pr.pow_dvd_iff_le_factorization (prod_pos bp).ne').mp one
    refine (sum_le_sum (g:=fun q => ((1+q^n.factorization q)).factorization s) ?_).trans (le.trans cap)
    intro q qm
    exact (Nat.factorization_le_iff_dvd (ap q).ne' (by simp)).mpr
      (Nat.ordCompl_dvd ((1+q^n.factorization q)) 2) s
  · have zero : ∑ q∈T,(A q).factorization s=0 := by
      apply sum_eq_zero
      intro q qm
      by_cases sp : s.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro d
        by_cases se : s=2
        · subst s
          exact (Nat.not_dvd_ordCompl Nat.prime_two (by simp : (1+q^n.factorization q)≠0)) d
        · exact inside (closed q qm s sp se (d.trans (Nat.ordCompl_dvd _ _)))
      · exact Nat.factorization_eq_zero_of_not_prime _ sp
    rw [zero]
    exact Nat.zero_le _

end MixedCapacity

namespace MixedReach
open Finset

theorem leave {C S : Finset ℕ} (f : ℕ→ℕ→Prop)
    (cut : ∀ T⊆C,T.Nonempty → ∃ a∈T,∃ b∈S,b∉T ∧ f a b)
    {q : ℕ} (qm : q∈C) :
    ∃ b∈S,b∉C ∧ Relation.ReflTransGen (fun a s => a∈C ∧ f a s) q b := by
  classical
  let E := fun a s => a∈C ∧ f a s
  let T := C.filter (fun s => Relation.ReflTransGen E q s)
  have qT : q∈T := mem_filter.mpr ⟨qm,Relation.ReflTransGen.refl⟩
  obtain ⟨a,am,b,bm,out,ab⟩ := cut T (filter_subset ..) ⟨q,qT⟩
  obtain ⟨ac,reach⟩ := mem_filter.mp am
  have final : Relation.ReflTransGen E q b := reach.tail ⟨ac,ab⟩
  exact ⟨b,bm,fun bc => out (mem_filter.mpr ⟨bc,final⟩),final⟩

end MixedReach

namespace MixedStrongGraph
open Finset MultiSupplier

theorem cut {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ} (ne : T.Nonempty)
    (sub : T⊆n.primeFactors) (large : ∀ q∈T,3≤q) (exp : ∀ q∈T,2≤n.factorization q)
    (supply : ∀ q∈T,∃ p∈(n.primeFactors.filter (fun u => q∣1+u^n.factorization u)),p∉T) :
    ∃ q∈T,∃ s∈n.primeFactors,s∉T ∧ s≠2 ∧ s∣1+q^n.factorization q := by
  classical
  by_contra no
  have oq (q : ℕ) (qm : q∈T) : q≠2 := by have h:=large q qm;omega
  have capped := MixedCapacity.closed_divides unit T sub oq supply (fun q qm s sp s2 div => by
    by_contra outside
    obtain ⟨pos,total⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect unit
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod pos.ne'] at total
    have all := div.trans (dvd_prod_of_mem (fun z : ℕ => 1+z^n.factorization z) (sub qm))
    change s∣∏ p∈n.primeFactors,(1+p^n.factorization p) at all
    rw [total] at all
    have sn : s∣n := (sp.dvd_mul.mp all).resolve_left
      (fun d => s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp d))
    exact no ⟨q,qm,s,Nat.mem_primeFactors.mpr ⟨sp,sn,pos.ne'⟩,outside,s2,div⟩)
  exact MixedStrongObstruction.cannot_divide ne (fun q => n.factorization q) large
    (fun q qm => (Nat.prime_of_mem_primeFactors (sub qm)).odd_of_ne_two (oq q qm)) exp
    (by simpa only [add_comm 1] using capped)

theorem path {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) {C : Finset ℕ}
    (sub : C⊆n.primeFactors) (large : ∀ q∈C,3≤q) (exp : ∀ q∈C,2≤n.factorization q)
    (supply : ∀ q∈C,∃ p∈(n.primeFactors.filter (fun u => q∣1+u^n.factorization u)),p∉C) {q : ℕ} (qm : q∈C) :
    ∃ s∈n.primeFactors,s∉C ∧ s≠2 ∧
      Relation.ReflTransGen (fun a b => a∈C ∧ b≠2 ∧ b∣1+a^n.factorization a) q s := by
  have cuts (T : Finset ℕ) (tc : T⊆C) (ne : T.Nonempty) :
      ∃ a∈T,∃ b∈n.primeFactors.erase 2,b∉T ∧ b≠2 ∧ b∣1+a^n.factorization a := by
    obtain ⟨a,am,b,bm,out,b2,ba⟩ := cut unit ne (tc.trans sub) (fun p h => large p (tc h))
      (fun p h => exp p (tc h)) (fun p h => by
        obtain ⟨x,xm,no⟩ := supply p (tc h)
        exact ⟨x,xm,fun xt => no (tc xt)⟩)
    exact ⟨a,am,b,mem_erase.mpr ⟨b2,bm⟩,out,b2,ba⟩
  obtain ⟨s,sm,out,reach⟩ := MixedReach.leave (fun a b => b≠2 ∧ b∣1+a^n.factorization a) cuts qm
  exact ⟨s,mem_of_mem_erase sm,out,(mem_erase.mp sm).1,reach⟩

end MixedStrongGraph

namespace MixedCubic

/-- A positive polynomial value of residue one and size at most q²+1 cannot return to its donor. -/
theorem no_small_return {p q u : ℕ} (large : 4≤q) (incoming : 2*q∣p+1) (cap : u≤q) :
    ¬p∣q*u+1 := by
  rintro ⟨s,eqn⟩
  have qi : q∣p+1 := (dvd_mul_left q 2).trans incoming
  have mult : q∣(p+1)*s := dvd_mul_of_dvd_left qi s
  have id : (p+1)*s=q*u+(s+1) := by rw [Nat.add_mul,←eqn];omega
  rw [id] at mult
  have out : q∣s+1 := (Nat.dvd_add_iff_right (dvd_mul_right q u)).mpr mult
  have plen := Nat.le_of_dvd (by omega : 0<p+1) incoming
  have slen := Nat.le_of_dvd (by omega : 0<s+1) out
  have pmin : 2*q-1≤p := by omega
  have smin : q-1 ≤ s := by omega
  have lower := Nat.mul_le_mul pmin smin
  have upper := Nat.mul_le_mul_left q cap
  obtain ⟨a,qa⟩ : ∃ a,q=a+4 := ⟨q-4,by omega⟩
  rw [qa,show 2*(a+4)-1=2*a+7 by omega,show a+4-1=a+3 by omega] at lower
  rw [qa] at eqn upper
  nlinarith only [eqn,lower,upper,Nat.zero_le a,Nat.zero_le (a^2)]

theorem no_return {p q : ℕ} (pr : p.Prime) (large : 4≤q) (incoming : 2*q∣p+1) :
    ¬p∣q^3+1 := by
  intro bad
  have id : q^3+1=(q+1)*(q*(q-1)+1) := by
    obtain ⟨a,qa⟩ : ∃ a,q=a+1 := ⟨q-1,by omega⟩
    rw [qa,Nat.add_sub_cancel]
    ring
  rw [id] at bad
  rcases pr.dvd_mul.mp bad with small|next
  · have plen := Nat.le_of_dvd (by omega : 0<p+1) incoming
    have bound := Nat.le_of_dvd (by omega : 0<q+1) small
    omega
  · exact no_small_return large incoming (Nat.sub_le ..) next

end MixedCubic

namespace MixedReciprocity

private theorem minus_one {a b : ℕ} (d : b∣a+1) :
    jacobiSym (a:ℤ) b = jacobiSym (-1) b := by
  have hz : (b:ℤ)∣(a:ℤ)+1 := by exact_mod_cast d
  have eqn : (-1:ℤ) ≡ (a:ℤ) [ZMOD (b:ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa using hz)
  exact jacobiSym.mod_left' eqn.symm

/-- An odd divisor congruent to minus one modulo an odd base cannot also divide a
power of that base plus one unless the divisor is one modulo four. -/
theorem return_mod_four {q p e : ℕ} (qo : Odd q) (po : Odd p)
    (incoming : q∣p+1) (returning : p∣q^e+1) : p%4=1 := by
  have qp := Nat.odd_iff.mp qo
  have pp := Nat.odd_iff.mp po
  by_contra bad
  have three : p%4=3 := by omega
  have pq := minus_one incoming
  rw [jacobiSym.at_neg_one qo] at pq
  have qpos : jacobiSym (q:ℤ) p = 1 := by
    by_cases c : q%4=1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four c po,pq,ZMod.χ₄_nat_one_mod_four c]
    · have q3 : q%4=3 := by omega
      rw [jacobiSym.quadratic_reciprocity_three_mod_four q3 three,pq,ZMod.χ₄_nat_three_mod_four q3]
      norm_num
  have out := minus_one returning
  rw [Nat.cast_pow,jacobiSym.pow_left,qpos,one_pow,jacobiSym.at_neg_one po,
    ZMod.χ₄_nat_three_mod_four three] at out
  norm_num at out

/-- With an odd exponent, the base of a return must also be one modulo four. -/
theorem base_mod_four {q p e : ℕ} (qo : Odd q) (po : Odd p) (eo : Odd e)
    (incoming : q∣p+1) (returning : p∣q^e+1) : q%4=1 := by
  have p1 := return_mod_four qo po incoming returning
  have eqn := jacobiSym.quadratic_reciprocity_one_mod_four' qo p1
  have pq := minus_one incoming
  have out := minus_one returning
  rw [Nat.cast_pow,jacobiSym.pow_left,eqn,pq,jacobiSym.at_neg_one qo,
    jacobiSym.at_neg_one po,ZMod.χ₄_nat_one_mod_four p1] at out
  by_contra bad
  have odd := Nat.odd_iff.mp qo
  have q3 : q%4=3 := by omega
  rw [ZMod.χ₄_nat_three_mod_four q3,eo.neg_one_pow] at out
  norm_num at out

end MixedReciprocity

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R4
open Finset
def H1 : Prop :=
  ∃ Q1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let C := R.filter (fun a => ∃ p∈n.primeFactors,(p=2 ∨ p∈S) ∧ a∣1+p^n.factorization p)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ∣ p + 1) →
      (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)) →
    (∀ p∈S,2*q∣p+1 → p∣q^n.factorization q+1 →
      4≤n.factorization q ∧ p%4=1 ∧ (Odd (n.factorization q) → q%4=1)) →
    (∃ s∈S,Relation.ReflTransGen (fun a b : ℕ => a∈C ∧ b≠2 ∧ b∣1+a^n.factorization a) q s) → q ≤ Q1

def H2 : Prop :=
  ∃ Q2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let C := R.filter (fun a => ∃ p∈n.primeFactors,(p=2 ∨ p∈S) ∧ a∣1+p^n.factorization p)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ∣ p + 1) →
      (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)) →
    (∀ p∈S,2*q∣p+1 → p∣q^n.factorization q+1 →
      4≤n.factorization q ∧ p%4=1 ∧ (Odd (n.factorization q) → q%4=1)) →
    ¬(∃ s∈S,Relation.ReflTransGen (fun a b : ℕ => a∈C ∧ b≠2 ∧ b∣1+a^n.factorization a) q s) →
    (∃ s∈R,s≠q ∧ (∀ p∈n.primeFactors,(p=2 ∨ p∈S) → ¬s∣1+p^n.factorization p) ∧ Relation.ReflTransGen (fun a b : ℕ => a∈C ∧ b≠2 ∧ b∣1+a^n.factorization a) q s) → q ≤ Q2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,fun n unit => ?_⟩
  dsimp only
  intro four q qr large expo incoming external
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
  let C := R.filter (fun a => ∃ p∈n.primeFactors,(p=2 ∨ p∈S) ∧ a∣1+p^n.factorization p)
  let E := fun a b : ℕ => a∈C ∧ b≠2 ∧ b∣1+a^n.factorization a
  change q∈R at qr
  change ∃ p∈S,2*q∣p+1 at incoming
  have qc : q∈C := by
    obtain ⟨p,pm,div⟩ := incoming
    have pf := (Finset.mem_filter.mp pm).1
    have pe := (Finset.mem_filter.mp pm).2.2
    have ad := (dvd_mul_left q 2).trans div
    exact Finset.mem_filter.mpr ⟨qr,p,pf,Or.inr pm,by simpa [pe,Nat.add_comm] using ad⟩
  have sub : C⊆n.primeFactors := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have low (a : ℕ) (h : a∈C) : 3≤a := by
    have ap := (Nat.prime_of_mem_primeFactors (sub h)).two_le
    have diff := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
    omega
  have ae (a : ℕ) (h : a∈C) : 2≤n.factorization a := by
    have an := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2
    have af := sub h
    have ap := (Nat.prime_of_mem_primeFactors af).factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors af)
    omega
  have source (a : ℕ) (h : a∈C) : ∃ p∈(n.primeFactors.filter (fun u => a∣1+u^n.factorization u)),p∉C := by
    obtain ⟨p,pf,kind,d⟩ := (Finset.mem_filter.mp h).2
    refine ⟨p,Finset.mem_filter.mpr ⟨pf,d⟩,fun pc => ?_⟩
    obtain ⟨_,p2,pe⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp pc).1
    rcases kind with even|simple
    · exact p2 even
    · exact pe (Finset.mem_filter.mp simple).2.2
  have noreturn (lo : n.factorization q≤3) (p : ℕ) (pm : p∈S) (d : 2*q∣p+1) :
      ¬p∣q^n.factorization q+1 := by
    have split : n.factorization q=2 ∨ n.factorization q=3 := by omega
    rcases split with two|three
    · rw [two]
      simpa only [pow_two] using MixedCubic.no_small_return (by omega : 4≤q) d (le_refl q)
    · rw [three]
      exact MixedCubic.no_return (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp pm).1) (by omega) d
  have return_constraints (p : ℕ) (pm : p∈S) (d : 2*q∣p+1) (ret : p∣q^n.factorization q+1) :
      4≤n.factorization q ∧ p%4=1 ∧ (Odd (n.factorization q) → q%4=1) := by
    obtain ⟨pf,p2,_⟩ := Finset.mem_filter.mp pm
    obtain ⟨qf,q2,_⟩ := Finset.mem_filter.mp qr
    have po := (Nat.prime_of_mem_primeFactors pf).odd_of_ne_two p2
    have qo := (Nat.prime_of_mem_primeFactors qf).odd_of_ne_two q2
    have inc := (dvd_mul_left q 2).trans d
    exact ⟨Nat.lt_of_not_ge (fun le => noreturn le p pm d ret),
      MixedReciprocity.return_mod_four qo po inc ret,
      fun odd => MixedReciprocity.base_mod_four qo po odd inc ret⟩
  by_cases ending : ∃ s∈S,Relation.ReflTransGen E q s
  · exact (hA n unit four q qr large expo incoming external return_constraints ending).trans (le_max_left _ _)
  obtain ⟨s,sm,out,s2,path⟩ := MixedStrongGraph.path unit sub low ae source qc
  have se : n.factorization s≠1 := fun eqn => ending ⟨s,Finset.mem_filter.mpr ⟨sm,s2,eqn⟩,path⟩
  have sr : s∈R := Finset.mem_filter.mpr ⟨sm,s2,se⟩
  have sq : s≠q := by
    rintro rfl
    exact out qc
  have terminal (p : ℕ) (pf : p∈n.primeFactors) (kind : p=2 ∨ p∈S) (d : s∣1+p^n.factorization p) :
      False := out (Finset.mem_filter.mpr ⟨sr,p,pf,kind,d⟩)
  exact (hB n unit four q qr large expo incoming external return_constraints ending ⟨s,sr,sq,terminal,path⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R4
