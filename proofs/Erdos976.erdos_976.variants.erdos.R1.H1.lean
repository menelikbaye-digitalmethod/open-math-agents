import OMAReductions.R_Erdos976_erdos_976_variants_erdos_R1
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.IntegralNormalization
/-! Proof of Tenenbaum's lower bound for Erdős Problem 976. -/
namespace Erdos976Proof
noncomputable section
private abbrev V := ℝ
alias mll := mul_le_mul_of_nonneg_left
alias mlr := mul_le_mul_of_nonneg_right
alias ddr := div_le_div_of_nonneg_right
alias dLl := div_le_div_of_nonneg_left
alias cn := Nat.cast_nonneg
alias ppf := Nat.prime_of_mem_primeFactors
alias dpf := Nat.dvd_of_mem_primeFactors
alias dmd := Nat.dvd_of_mem_divisors
alias nPos := Nat.pos_of_ne_zero
alias n1 := Nat.one_le_iff_ne_zero
alias nld := Nat.le_of_dvd
alias nmp := Nat.mem_primeFactors
alias nmd := Nat.mem_divisors
alias npf := Nat.prod_primeFactors_of_squarefree
alias npff := Nat.prod_primeFactors_pow_factorization
alias npl := Nat.pow_le_pow_left
alias npr := Nat.pow_le_pow_right
alias nmdC := Nat.mul_div_cancel'
alias nfl := Nat.floor_le
alias nlf := Nat.le_floor_iff
alias ncp := Nat.cast_pos
alias nc1 := Nat.cast_one
alias ncm := Nat.cast_mul
alias ncpr := Nat.coprime_primes
alias npd := Nat.prime_dvd_prime_iff_eq
alias nom := Nat.one_mem_divisors
alias nCr := Nat.Coprime.prod_right
alias sln := Finset.sum_le_sum_of_subset_of_nonneg
alias sls := Finset.sum_le_sum
alias sc := Finset.sum_congr
alias sN := Finset.sum_nonneg
alias sA := Finset.sum_add_distrib
alias sm := Finset.mul_sum
alias fsF := Finset.filter_subset
alias mf := Finset.mem_filter
alias mI := Finset.mem_Icc
alias mU := Finset.mem_univ
alias miS := Finset.mem_insert_self
alias miO := Finset.mem_insert_of_mem
alias pFm := Finset.prod_filter_mul_prod_filter_not
alias sFa := Finset.sum_filter_add_sum_filter_not
alias pDp := Finset.prod_dvd_prod_of_subset
alias cLc := Finset.card_le_card
alias sFt := Finset.sum_filter
alias sCt := Finset.sum_const
alias pIn := Finset.prod_insert
alias rn := Real.rpow_nonneg
alias rp := Real.rpow_pos_of_pos
alias rle := Real.rpow_le_rpow
alias rlex := Real.rpow_le_rpow_of_exponent_le
alias rnc := Real.rpow_natCast
alias rmul := Real.rpow_mul
alias rpa := Real.rpow_add
alias rp1 := Real.rpow_one
alias rpd := Real.rpow_def_of_pos
alias mn := mul_nonneg
alias dn := div_nonneg
alias pNn := pow_nonneg
alias lnn := Real.log_nonneg
alias lpos := Real.log_pos
alias ll1 := Real.log_le_sub_one_of_pos
alias lll := Real.log_le_log
alias eLe := Real.exp_le_exp
alias pL := pow_le_pow_left₀
alias lml := le_max_left
alias lmr := le_max_right
alias aOn := abs_of_nonneg
alias lTl := lt_of_lt_of_le
alias nSm := nsmul_eq_mul
alias dTr := dvd_trans
alias aLa := add_le_add
alias mLm := mul_le_mul
alias mCm := mul_comm
alias nZd := ne_zero_of_dvd_ne_zero
alias mNZ := mem_nonZeroDivisors_of_ne_zero
alias oDl := one_div_le_one_div_of_le
alias oRl := ENNReal.ofReal_le_ofReal
alias oRm := ENNReal.ofReal_mul
alias aNZ := Ideal.absNorm_eq_zero_iff
alias aN1 := Ideal.absNorm_eq_one_iff
alias aND := Ideal.absNorm_dvd_absNorm_of_le
alias aNP := Ideal.absNorm_pos_of_nonZeroDivisors
alias mSS := Ideal.mem_span_singleton_self
alias sSL := Ideal.span_singleton_le_iff_mem
alias uPn := UniqueFactorizationMonoid.prod_normalizedFactors
alias uDn := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
alias uPr := UniqueFactorizationMonoid.prime_of_normalized_factor
alias mR := Finset.mem_range
alias nML := Nat.mul_le_mul_left
alias nL2 := Nat.lt_two_pow_self
alias pLp := Finset.prod_le_prod
alias mTf := Multiset.mem_toFinset
alias lLt := lt_of_le_of_lt
alias lTr := le_trans
alias nC0 := Nat.cast_zero
alias nPD := Nat.pos_of_mem_divisors
alias aNS := Ideal.absNorm_span_natCast
alias lDi := le_div_iff₀
alias dMr := dvd_mul_of_dvd_right
alias dLr := Finset.disjoint_left
alias nCp := Nat.cast_pow
alias aSa := Finset.abs_sum_le_sum_abs
alias a1e := Real.add_one_le_exp
alias cBj := Finset.card_bij
alias fEz := Nat.factorization_eq_zero_of_not_dvd
alias rNa := Real.norm_eq_abs
alias nCe := Nat.card_coe_set_eq
alias fNe := Finset.not_nonempty_iff_eq_empty
alias aLe := abs_le
alias pCt := Finset.prod_const
alias sFw := Finset.sum_fiberwise_of_maps_to
alias dPm := Finset.dvd_prod_of_mem
alias oDm := one_div_mul_cancel
alias lMs := List.mem_cons_self
alias lMo := List.mem_cons_of_mem
alias oRp := ENNReal.ofReal_pow
alias nMc := Nat.mul_div_cancel_left
alias eOf := Filter.Eventually.of_forall
alias zIc := ZMod.intCast_zmod_eq_zero_iff_dvd
alias nMd := Nat.mul_dvd_mul_left
alias sIt := Finset.sum_Icc_succ_top
alias iCn := Int.cast_natCast
alias pLr := pow_le_pow_right₀
alias mIc := measurableSet_Icc
alias nFn := Nat.floor_natCast
alias dMR := dvd_mul_right
alias sNn := sub_nonneg
alias sPs := sub_pos
alias mSd := Finset.mem_sdiff
alias mMp := Finset.mem_map
section
open scoped BigOperators
open Polynomial Finset Filter Real
def z129 (f:ℤ[X]) (d:ℕ):ℕ:=((range d).filter fun r:ℕ=>(d:ℤ) ∣ f.eval (r:ℤ)).card
lemma z118 (f:ℤ[X]):z129 f 0=0:=by
 simp [z129]
lemma z121 (f:ℤ[X]):z129 f 1=1:=by
 simp [z129]
lemma z91 (f:ℤ[X]) {a b m:ℤ} (h:a ≡ b [ZMOD m]):f.eval a ≡ f.eval b [ZMOD m]:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq =>
  simp only [Polynomial.eval_add]
  exact hp.add hq
 | monomial n c =>
  simp only [Polynomial.eval_monomial]
  exact Int.ModEq.mul_left c (h.pow n)
lemma z72 (f:ℤ[X]) (d:ℕ) [NeZero d]:z129 f d=((Finset.univ:Finset (ZMod d)).filter fun x=>f.eval₂ (Int.castRingHom (ZMod d)) x=0).card:=by
 classical
 unfold z129
 refine cBj (fun r _=>(r:ZMod d)) ?_ ?_ ?_
 .
  intro r hr
  simp only [mf,mR,mU,true_and] at hr ⊢
  have h:=Polynomial.eval₂_hom (p:=f) (Int.castRingHom (ZMod d)) (r:ℤ)
  simp only [Int.coe_castRingHom,iCn] at h
  rw [h,zIc]
  exact hr.2
 .
  intro r₁ hr₁ r₂ hr₂ h
  simp only [mf,mR] at hr₁ hr₂
  have h1:((r₁:ZMod d)).val=r₁:=ZMod.val_natCast_of_lt hr₁.1
  have h2:((r₂:ZMod d)).val=r₂:=ZMod.val_natCast_of_lt hr₂.1
  rw [<-h1,<-h2,h]
 .
  intro x hx
  simp only [mf,mU,true_and] at hx
  refine ⟨x.val,?_,ZMod.natCast_zmod_val x⟩
  simp only [mf,mR]
  refine ⟨ZMod.val_lt x,?_⟩
  have h:=Polynomial.eval₂_hom (p:=f) (Int.castRingHom (ZMod d)) (x.val:ℤ)
  simp only [Int.coe_castRingHom,iCn,ZMod.natCast_zmod_val] at h
  rw [<-zIc,<-h]
  exact hx
lemma z85 (f:ℤ[X]) {a b:ℕ} (hab:a.Coprime b):z129 f (a*b)=z129 f a*z129 f b:=by
 classical
 rcases eq_or_ne a 0 with rfl | ha
 . simp [z129]
 rcases eq_or_ne b 0 with rfl | hb
 . simp [z129]
 have:NeZero a:=⟨ha⟩
 have:NeZero b:=⟨hb⟩
 have:NeZero (a*b):=⟨mul_ne_zero ha hb⟩
 rw [z72,z72,z72,<-card_product]
 let e:=ZMod.chineseRemainder hab
 let π₁:ZMod (a*b) →+* ZMod a:=(RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
 let π₂:ZMod (a*b) →+* ZMod b:=(RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
 have hcomp1:π₁.comp (Int.castRingHom (ZMod (a*b)))=Int.castRingHom (ZMod a):=by
  ext x;simp
 have hcomp2:π₂.comp (Int.castRingHom (ZMod (a*b)))=Int.castRingHom (ZMod b):=by
  ext x;simp
 refine cBj (fun x _=>e x) ?_ ?_ ?_
 .
  intro x hx
  simp only [mf,mU,true_and,mem_product] at hx ⊢
  constructor
  .
   have hmap:=Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (a*b))) π₁ x
   rw [hcomp1] at hmap
   change f.eval₂ (Int.castRingHom (ZMod a)) (π₁ x)=0
   rw [<-hmap,hx,map_zero]
  .
   have hmap:=Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (a*b))) π₂ x
   rw [hcomp2] at hmap
   change f.eval₂ (Int.castRingHom (ZMod b)) (π₂ x)=0
   rw [<-hmap,hx,map_zero]
 .
  intro x _ y _ hxy
  exact e.injective hxy
 .
  intro y hy
  simp only [mem_product,mf,mU,true_and] at hy
  refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
  simp only [mf,mU,true_and]
  apply e.injective
  rw [map_zero]
  ext
  .
   change π₁ (f.eval₂ (Int.castRingHom (ZMod (a*b))) (e.symm y))=0
   have hmap:=Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (a*b))) π₁ (e.symm y)
   rw [hcomp1] at hmap
   rw [hmap]
   have hval:π₁ (e.symm y)=y.1:=by
    change (e (e.symm y)).1=y.1
    rw [e.apply_symm_apply]
   rw [hval]
   exact hy.1
  .
   change π₂ (f.eval₂ (Int.castRingHom (ZMod (a*b))) (e.symm y))=0
   have hmap:=Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (a*b))) π₂ (e.symm y)
   rw [hcomp2] at hmap
   rw [hmap]
   have hval:π₂ (e.symm y)=y.2:=by
    change (e (e.symm y)).2=y.2
    rw [e.apply_symm_apply]
   rw [hval]
   exact hy.2
lemma z20 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree)
  {p:ℕ} (hp:p.Prime) :
  f.map (Int.castRingHom (ZMod p)) ≠ 0:=by
 intro hzero
 have hprim:f.IsPrimitive:=hf.isPrimitive (by omega)
 have hdvd:Polynomial.C (p:ℤ) ∣ f:=by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro n
  have hc:(f.map (Int.castRingHom (ZMod p))).coeff n=0:=by rw [hzero];simp
  rw [Polynomial.coeff_map,Int.coe_castRingHom,zIc] at hc
  exact hc
 have hunit:IsUnit (p:ℤ):=by
  have hcont:f.content=1:=hprim.content_eq_one
  have hcdvd:(p:ℤ) ∣ f.content:=by
   rw [Polynomial.dvd_content_iff_C_dvd]
   exact hdvd
  rw [hcont] at hcdvd
  exact isUnit_of_dvd_one hcdvd
 have hp1:p=1:=by
  have:=Int.isUnit_iff.mp hunit
  omega
 exact hp.ne_one hp1
lemma z40 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree)
  {p:ℕ} (hp:p.Prime) :
  z129 f p<=f.natDegree:=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 rw [z72]
 let fp:=f.map (Int.castRingHom (ZMod p))
 have hfp:fp ≠ 0:=z20 hf hd hp
 have hsub:((Finset.univ:Finset (ZMod p)).filter fun x =>
   f.eval₂ (Int.castRingHom (ZMod p)) x=0) ⊆ fp.roots.toFinset:=by
  intro x hx
  simp only [mf,mU,true_and,mTf,Polynomial.mem_roots hfp,Polynomial.IsRoot.def,fp,Polynomial.eval_map] at hx ⊢
  exact hx
 calc
  ((Finset.univ:Finset (ZMod p)).filter fun x =>
     f.eval₂ (Int.castRingHom (ZMod p)) x=0).card
   <= fp.roots.toFinset.card:=cLc hsub
  _<=fp.roots.card:=Multiset.toFinset_card_le _
  _<=fp.natDegree:=Polynomial.card_roots' fp
  _<=f.natDegree:=Polynomial.natDegree_map_le
lemma z114 (f:ℤ[X]) (a b:ℤ):∃ Q:ℤ,f.eval (a+b)=f.eval a+b*f.derivative.eval a+b^2*Q:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨Qp,hQp⟩:=hp
  obtain ⟨Qq,hQq⟩:=hq
  refine ⟨Qp+Qq,?_⟩
  simp only [Polynomial.eval_add,Polynomial.derivative_add]
  linarith
 | monomial n c =>
  cases n with
  | zero =>
   refine ⟨0,?_⟩
   simp
  | succ k =>
   have hpow:∃ R:ℤ,(a+b)^(k+1)=a^(k+1)+(k+1:ℤ)*b*a^k+b^2*R:=by
    clear c
    induction k with
    | zero =>
     exact ⟨0,by ring⟩
    | succ m ih =>
     obtain ⟨Rm,hRm⟩:=ih
     refine ⟨(a+b)*Rm+(m+1:ℤ)*a^m,?_⟩
     calc
      (a+b)^(m+2)
       = (a+b)*(a+b)^(m+1):=by ring
      _=(a+b)*(a^(m+1)+(m+1:ℤ)*b*a^m+b^2*Rm):=by rw [hRm]
      _=a^(m+2)+(m+2:ℤ)*b*a^(m+1)+b^2*((a+b)*Rm+(m+1:ℤ)*a^m):=by ring
   obtain ⟨R,hR⟩:=hpow
   refine ⟨c*R,?_⟩
   simp only [Polynomial.eval_monomial,Polynomial.derivative_monomial]
   push_cast at hR ⊢
   rw [hR]
   ring
lemma z62 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree):∃ (A B:ℤ[X]) (D:ℕ),0 < D/\A*f+B*f.derivative=Polynomial.C (D:ℤ):=by
 let fQ:ℚ[X]:=f.map (Int.castRingHom ℚ)
 have hfQ_irr:Irreducible fQ:=(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf
 have hdegQ:fQ.natDegree=f.natDegree:=Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective f
 have hfQ'_ne:fQ.derivative ≠ 0:=by
  intro h0
  have hdeg0:fQ.natDegree=0:=Polynomial.derivative_eq_zero.mp h0
  omega
 have hdeg'_lt:fQ.derivative.natDegree < fQ.natDegree :=
  Polynomial.natDegree_derivative_lt (by omega)
 have hcop:IsCoprime fQ fQ.derivative:=by
  refine hfQ_irr.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  have hle:=Polynomial.natDegree_le_of_dvd hdvd hfQ'_ne
  omega
 obtain ⟨Aq,Bq,hAB⟩:=hcop
 let denA:ℕ:=Aq.support.prod fun i=>(Aq.coeff i).den
 let denB:ℕ:=Bq.support.prod fun i=>(Bq.coeff i).den
 let D:ℕ:=denA*denB
 have hdenA_pos:0 < denA:=Finset.prod_pos fun i _=>(Aq.coeff i).pos
 have hdenB_pos:0 < denB:=Finset.prod_pos fun i _=>(Bq.coeff i).pos
 have hD_pos:0 < D:=mul_pos hdenA_pos hdenB_pos
 have hclear:∀ (P:ℚ[X]) (M:ℕ),(∀ i,(P.coeff i).den ∣ M)->∃ Pz:ℤ[X],Pz.map (Int.castRingHom ℚ)=Polynomial.C (M:ℚ)*P:=by
  intro P M hM
  refine ⟨∑ i∈P.support,Polynomial.monomial i (((P.coeff i).num)*((M/(P.coeff i).den:ℕ):ℤ)),?_⟩
  ext k
  simp only [Polynomial.coeff_map,Polynomial.coeff_C_mul,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.sum_ite_eq',Polynomial.mem_support_iff,Int.coe_castRingHom]
  by_cases hk:P.coeff k=0
  . simp [hk]
  .
   rw [if_pos hk]
   set q:ℚ:=P.coeff k
   have hdvd:q.den ∣ M:=hM k
   have hq:q*(q.den:ℚ)=(q.num:ℚ):=Rat.mul_den_eq_num q
   have hM_eq:(M:ℚ)=((M/q.den:ℕ):ℚ)*(q.den:ℚ):=by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
   calc
    (((q.num*((M/q.den:ℕ):ℤ)):ℤ):ℚ)
     = (q.num:ℚ)*((M/q.den:ℕ):ℚ):=by rw [Int.cast_mul,iCn]
    _=(q*(q.den:ℚ))*((M/q.den:ℕ):ℚ):=by rw [hq]
    _=((M/q.den:ℕ):ℚ)*(q.den:ℚ)*q:=by ring
    _=(M:ℚ)*q:=by rw [<-hM_eq]
 have hMA:∀ i,(Aq.coeff i).den ∣ D:=by
  intro i
  by_cases hi:i∈Aq.support
  . exact dvd_mul_of_dvd_left (dPm _ hi) denB
  .
   simp only [Polynomial.mem_support_iff,not_not] at hi
   simp [hi]
 have hMB:∀ i,(Bq.coeff i).den ∣ D:=by
  intro i
  by_cases hi:i∈Bq.support
  . exact dMr (dPm _ hi) denA
  .
   simp only [Polynomial.mem_support_iff,not_not] at hi
   simp [hi]
 obtain ⟨A,hA⟩:=hclear Aq D hMA
 obtain ⟨B,hB⟩:=hclear Bq D hMB
 refine ⟨A,B,D,hD_pos,?_⟩
 apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
 simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Int.coe_castRingHom,iCn,hA,hB]
 rw [<-Polynomial.derivative_map]
 change Polynomial.C (D:ℚ)*Aq*fQ+Polynomial.C (D:ℚ)*Bq*fQ.derivative=Polynomial.C (D:ℚ)
 calc
  Polynomial.C (D:ℚ)*Aq*fQ+Polynomial.C (D:ℚ)*Bq*fQ.derivative
   = Polynomial.C (D:ℚ)*(Aq*fQ+Bq*fQ.derivative):=by ring
  _=Polynomial.C (D:ℚ)*1:=by rw [hAB]
  _=Polynomial.C (D:ℚ):=mul_one _
lemma z15 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree):∃ C:ℕ,0 < C/\∀ p ν:ℕ,p.Prime->1<=ν->z129 f (p^ν)<=C:=by
 classical
 obtain ⟨A,B,D,hD_pos,hAB⟩:=z62 hf hd
 refine ⟨max f.natDegree (D^3),by positivity,?_⟩
 intro p ν hp hν
 by_cases hpD:¬ p ∣ D
 .
  have hle_p:z129 f (p^ν)<=z129 f p:=by
   unfold z129
   refine Finset.card_le_card_of_injOn (fun r=>r % p) ?_ ?_
   .
    intro r hr
    simp only [mem_coe,mf,mR] at hr ⊢
    refine ⟨Nat.mod_lt r hp.pos,?_⟩
    have h1:(p:ℤ) ∣ ((p^ν:ℕ):ℤ):=by
     exact_mod_cast dvd_pow_self p (by omega:ν ≠ 0)
    have h2:(p:ℤ) ∣ f.eval (r:ℤ):=dTr h1 hr.2
    have hcong:((r % p:ℕ):ℤ) ≡ (r:ℤ) [ZMOD (p:ℤ)]:=by
     rw [Int.ModEq,Int.natCast_emod,Int.emod_emod]
    have hfeq:f.eval ((r % p:ℕ):ℤ) ≡ f.eval (r:ℤ) [ZMOD (p:ℤ)]:=z91 f hcong
    exact Int.modEq_zero_iff_dvd.mp (hfeq.trans (Int.modEq_zero_iff_dvd.mpr h2))
   .
    intro r₁ hr₁ r₂ hr₂ hmod
    simp only [mem_coe,mf,mR] at hr₁ hr₂
    suffices h:∀ k ≤ ν,(p^k:ℤ) ∣ ((r₂:ℤ) - (r₁:ℤ)) by
     have hdvd:=h ν le_rfl
     have hzero:(r₂:ℤ) - (r₁:ℤ)=0:=by
      by_contra hne
      have hdvdN:p^ν ∣ ((r₂:ℤ) - (r₁:ℤ)).natAbs :=
       Int.ofNat_dvd_left.mp (by exact_mod_cast hdvd)
      have hle:=nld (Int.natAbs_pos.mpr hne) hdvdN
      omega
     omega
    intro k hk
    induction k with
    | zero=>simp only [pow_zero];exact one_dvd _
    | succ m ihm =>
     by_cases hm:m=0
     .
      subst hm
      simp only [zero_add,pow_one]
      have h1:(r₁:ℤ) ≡ (r₂:ℤ) [ZMOD (p:ℤ)]:=by
       rw [Int.ModEq];exact_mod_cast hmod
      exact Int.modEq_iff_dvd.mp h1
     .
      have hpm:(p^m:ℤ) ∣ ((r₂:ℤ) - (r₁:ℤ)):=ihm (by omega)
      obtain ⟨t,ht⟩:=hpm
      obtain ⟨Q,hQ⟩:=z114 f (r₁:ℤ) ((r₂:ℤ) - (r₁:ℤ))
      rw [add_sub_cancel] at hQ
      have hdvd_pm1:(p^(m+1):ℤ) ∣ (f.eval (r₂:ℤ) - f.eval (r₁:ℤ)):=by
       have hle:(p^(m+1):ℤ) ∣ ((p^ν:ℕ):ℤ):=by
        exact_mod_cast Nat.pow_dvd_pow p hk
       exact dvd_sub (dTr hle hr₂.2) (dTr hle hr₁.2)
      have hsq:(p^(m+1):ℤ) ∣ ((r₂:ℤ) - (r₁:ℤ))^2:=by
       rw [ht,mul_pow,<-pow_mul]
       exact dvd_mul_of_dvd_left (pow_dvd_pow (p:ℤ) (by omega:m+1<=m*2)) _
      have hlin:(p^(m+1):ℤ) ∣ ((r₂:ℤ) - (r₁:ℤ))*f.derivative.eval (r₁:ℤ):=by
       have heq:((r₂:ℤ) - (r₁:ℤ))*f.derivative.eval (r₁:ℤ)=(f.eval (r₂:ℤ) - f.eval (r₁:ℤ)) - ((r₂:ℤ) - (r₁:ℤ))^2*Q:=by linarith
       rw [heq]
       exact dvd_sub hdvd_pm1 (dvd_mul_of_dvd_left hsq Q)
      rw [ht,mul_assoc] at hlin
      have hpt:(p:ℤ) ∣ t*f.derivative.eval (r₁:ℤ):=by
       have hpm_ne:(p^m:ℤ) ≠ 0:=pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
       exact (mul_dvd_mul_iff_left hpm_ne).mp (by rwa [pow_succ] at hlin)
      have hderiv_ndvd:¬ (p:ℤ) ∣ f.derivative.eval (r₁:ℤ):=by
       intro hdp
       have hev:=congr_arg (Polynomial.eval (r₁:ℤ)) hAB
       simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hev
       have hf1:(p:ℤ) ∣ f.eval (r₁:ℤ) :=
        dTr (by exact_mod_cast dvd_pow_self p (by omega:ν ≠ 0)) hr₁.2
       have hD_dvd:(p:ℤ) ∣ (D:ℤ):=by
        rw [<-hev]
        exact dvd_add (dMr hf1 _) (dMr hdp _)
       exact hpD (Int.ofNat_dvd.mp hD_dvd)
      have hp_prime_int:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
      have hpt':(p:ℤ) ∣ t:=(hp_prime_int.dvd_or_dvd hpt).resolve_right hderiv_ndvd
      obtain ⟨u,rfl⟩:=hpt'
      rw [ht,pow_succ]
      exact ⟨u,by ring⟩
  exact (hle_p.trans (z40 hf hd hp)).trans (lml _ _)
 .
  push Not at hpD
  let e:=D.factorization p
  have he_pos:1<=e:=Nat.Prime.factorization_pos_of_dvd hp hD_pos.ne' hpD
  have hpe_dvd:p^e ∣ D:=Nat.ordProj_dvd D p
  have hpe1_ndvd:¬ p^(e+1) ∣ D:=by
   intro h
   have hle:=(hp.pow_dvd_iff_le_factorization hD_pos.ne').mp h
   omega
  have hbound_pow:p^(2*e+1)<=D^3:=by
   have hle1:p^e<=D:=nld hD_pos hpe_dvd
   have hle2:p<=D:=nld hD_pos hpD
   calc
    p^(2*e+1)=(p^e)^2*p:=by ring
    _<=D^2*D:=Nat.mul_le_mul (npl hle1 2) hle2
    _=D^3:=by ring
  suffices hle:z129 f (p^ν)<=p^(2*e+1) by
   exact (hle.trans hbound_pow).trans (lmr _ _)
  by_cases hν_small:ν<=2*e+1
  .
   calc
    z129 f (p^ν)<=(range (p^ν)).card:=Finset.card_filter_le _ _
    _=p^ν:=card_range _
    _<=p^(2*e+1):=npr hp.pos hν_small
  .
   have hν_gt:2*e+1 < ν:=by omega
   let S:=(range (p^ν)).filter fun r:ℕ=>((p^ν:ℕ):ℤ) ∣ f.eval (r:ℤ)
   change S.card<=p^(2*e+1)
   have hsum:S.card=∑ a∈range (p^(e+1)),(S.filter fun r=>r % p^(e+1)=a).card:=by
    rw [<-Finset.card_biUnion]
    .
     congr 1
     ext r
     simp only [Finset.mem_biUnion,mR,mf]
     exact ⟨fun hr=>⟨r % p^(e+1),Nat.mod_lt r (pow_pos hp.pos _),hr,rfl⟩,fun ⟨_,_,hr,_⟩=>hr⟩
    .
     intro a _ b _ hab
     dsimp only [Function.onFun]
     rw [dLr]
     intro r hr1 hr2
     simp only [mf] at hr1 hr2
     exact hab (hr1.2.symm.trans hr2.2)
   rw [hsum]
   calc
    ∑ a∈range (p^(e+1)),(S.filter fun r=>r % p^(e+1)=a).card
     <= ∑ _a∈range (p^(e+1)),p^e:=by
      refine sls fun a _=>?_
      let Sa:=S.filter fun r=>r % p^(e+1)=a
      change Sa.card<=p^e
      by_cases hne:Sa.Nonempty
      .
       obtain ⟨r₀,hr₀⟩:=hne
       have hdiv_inj:∀ r∈Sa,(p^(ν - e):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=by
        intro r hr
        by_cases hreq:r=r₀
        . simp [hreq]
        .
         have hneZ:(r:ℤ) - (r₀:ℤ) ≠ 0:=by omega
         let diffN:=((r:ℤ) - (r₀:ℤ)).natAbs
         have hdiffN_pos:0 < diffN:=Int.natAbs_pos.mpr hneZ
         let m:=diffN.factorization p
         have hm_ge:e+1<=m:=by
          have hmod_eq:r % p^(e+1)=r₀ % p^(e+1):=by
           have h1:=(mf.mp hr).2
           have h2:=(mf.mp hr₀).2
           exact h1.trans h2.symm
          have hcong:(r₀:ℤ) ≡ (r:ℤ) [ZMOD (p^(e+1):ℤ)]:=by
           rw [Int.ModEq];exact_mod_cast hmod_eq.symm
          have hdvdZ:(p^(e+1):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=Int.modEq_iff_dvd.mp hcong
          have hdvdN:p^(e+1) ∣ diffN:=by
           have hcast:((p^(e+1):ℕ):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=by exact_mod_cast hdvdZ
           exact Int.ofNat_dvd_left.mp hcast
          exact (hp.pow_dvd_iff_le_factorization hdiffN_pos.ne').mp hdvdN
         suffices hle:ν - e<=m by
          have hdvdN:p^(ν - e) ∣ diffN:=(hp.pow_dvd_iff_le_factorization hdiffN_pos.ne').mpr hle
          have hcast:((p^(ν - e):ℕ):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=Int.ofNat_dvd_left.mpr hdvdN
          exact_mod_cast hcast
         by_contra hlt
         push Not at hlt
         obtain ⟨Q,hQ⟩:=z114 f (r₀:ℤ) ((r:ℤ) - (r₀:ℤ))
         rw [add_sub_cancel] at hQ
         have hr_dvd:((p^ν:ℕ):ℤ) ∣ f.eval (r:ℤ):=(mf.mp (mf.mp hr).1).2
         have hr₀_dvd:((p^ν:ℕ):ℤ) ∣ f.eval (r₀:ℤ):=(mf.mp (mf.mp hr₀).1).2
         have hme1_le:m+e+1<=ν:=by omega
         have hpm_dvd:(p^m:ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=by
          have h1:p^m ∣ diffN:=Nat.ordProj_dvd diffN p
          have hcast:((p^m:ℕ):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=Int.ofNat_dvd_left.mpr h1
          exact_mod_cast hcast
         have hpm1_ndvd:¬ (p^(m+1):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=by
          intro h1
          have hcast:((p^(m+1):ℕ):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=by exact_mod_cast h1
          have h2:p^(m+1) ∣ diffN:=Int.ofNat_dvd_left.mp hcast
          have h3:=(hp.pow_dvd_iff_le_factorization hdiffN_pos.ne').mp h2
          omega
         have hlin:(p^(m+e+1):ℤ) ∣ ((r:ℤ) - (r₀:ℤ))*f.derivative.eval (r₀:ℤ):=by
          have hdiff_f:(p^(m+e+1):ℤ) ∣ (f.eval (r:ℤ) - f.eval (r₀:ℤ)):=by
           have hpow:(p^(m+e+1):ℤ) ∣ ((p^ν:ℕ):ℤ):=by
            exact_mod_cast Nat.pow_dvd_pow p hme1_le
           exact dvd_sub (dTr hpow hr_dvd) (dTr hpow hr₀_dvd)
          have hsq:(p^(m+e+1):ℤ) ∣ ((r:ℤ) - (r₀:ℤ))^2:=by
           obtain ⟨t,ht⟩:=hpm_dvd
           rw [ht,mul_pow,<-pow_mul]
           exact dvd_mul_of_dvd_left (pow_dvd_pow (p:ℤ) (by omega:m+e+1<=m*2)) _
          have heq:((r:ℤ) - (r₀:ℤ))*f.derivative.eval (r₀:ℤ)=(f.eval (r:ℤ) - f.eval (r₀:ℤ)) - ((r:ℤ) - (r₀:ℤ))^2*Q:=by linarith
          rw [heq]
          exact dvd_sub hdiff_f (dvd_mul_of_dvd_left hsq Q)
         obtain ⟨u,hu⟩:=hpm_dvd
         have hpu:¬ (p:ℤ) ∣ u:=by
          intro hdiv
          obtain ⟨w,rfl⟩:=hdiv
          apply hpm1_ndvd
          rw [hu,pow_succ]
          exact ⟨w,by ring⟩
         rw [hu,mul_assoc] at hlin
         have hpe1_dvd_u:(p^(e+1):ℤ) ∣ u*f.derivative.eval (r₀:ℤ):=by
          have hpm_ne:(p^m:ℤ) ≠ 0:=pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hpow_split:(p^(m+e+1):ℤ)=(p^m:ℤ)*(p^(e+1):ℤ):=by
           rw [<-pow_add];ring_nf
          rw [hpow_split] at hlin
          exact (mul_dvd_mul_iff_left hpm_ne).mp hlin
         have hcop_u:IsCoprime (p^(e+1):ℤ) u:=by
          have hp_int:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
          have hcop1:IsCoprime (p:ℤ) u:=hp_int.coprime_iff_not_dvd.mpr hpu
          exact hcop1.pow_left
         have hderiv_dvd:(p^(e+1):ℤ) ∣ f.derivative.eval (r₀:ℤ):=hcop_u.dvd_of_dvd_mul_left hpe1_dvd_u
         have hev:=congr_arg (Polynomial.eval (r₀:ℤ)) hAB
         simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hev
         have hf0_dvd:(p^(e+1):ℤ) ∣ f.eval (r₀:ℤ) :=
          dTr (by exact_mod_cast Nat.pow_dvd_pow p (by omega:e+1<=ν)) hr₀_dvd
         have hD_dvd:(p^(e+1):ℤ) ∣ (D:ℤ):=by
          rw [<-hev]
          exact dvd_add (dMr hf0_dvd _) (dMr hderiv_dvd _)
         exact hpe1_ndvd (by exact_mod_cast hD_dvd)
       calc
        Sa.card<=(range (p^e)).card:=by
          refine Finset.card_le_card_of_injOn (fun r=>r/p^(ν - e)) ?_ ?_
          .
           intro r hr
           simp only [mem_coe,mR]
           have hr_lt:r < p^ν:=mR.mp (mf.mp (mf.mp hr).1).1
           rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
           rw [<-pow_add,show e+(ν - e)=ν by omega]
           exact hr_lt
          .
           intro r₁ hr₁ r₂ hr₂ hq
           have hd1:=hdiv_inj r₁ hr₁
           have hd2:=hdiv_inj r₂ hr₂
           have hd12:(p^(ν - e):ℤ) ∣ ((r₁:ℤ) - (r₂:ℤ)):=by
            have:(r₁:ℤ) - (r₂:ℤ)=((r₁:ℤ) - (r₀:ℤ)) - ((r₂:ℤ) - (r₀:ℤ)):=by ring
            rw [this]
            exact dvd_sub hd1 hd2
           have hmod12:r₁ % p^(ν - e)=r₂ % p^(ν - e):=by
            have hZ:(r₁:ℤ) % (p^(ν - e):ℤ)=(r₂:ℤ) % (p^(ν - e):ℤ):=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd12)
            exact_mod_cast hZ
           dsimp only at hq
           have h1:=Nat.div_add_mod r₁ (p^(ν - e))
           have h2:=Nat.div_add_mod r₂ (p^(ν - e))
           rw [hq,hmod12] at h1
           omega
        _=p^e:=card_range _
      .
       rw [fNe.mp hne]
       simp
    _=p^(e+1)*p^e:=by simp
    _=p^(2*e+1):=by rw [<-pow_add];ring_nf
lemma z60 (f:ℤ[X]) {M:ℕ} (hM:0 < M) (N:ℕ):(N/M)*z129 f M<=((Icc 1 N).filter fun n:ℕ=>(M:ℤ) ∣ f.eval (n:ℤ)).card/\((Icc 1 N).filter fun n:ℕ=>(M:ℤ) ∣ f.eval (n:ℤ)).card<=(N/M+1)*z129 f M:=by
 classical
 let P:ℕ->Prop:=fun n=>(M:ℤ) ∣ f.eval (n:ℤ)
 have hper:∀ k r:ℕ,P (k*M+r) ↔ P r:=by
  intro k r
  simp only [P]
  have hcong:((k*M+r:ℕ):ℤ) ≡ (r:ℤ) [ZMOD (M:ℤ)]:=by
   rw [Int.modEq_iff_dvd]
   refine ⟨-(k:ℤ),?_⟩
   push_cast;ring
  have hev:=z91 f hcong
  constructor <;> intro h
  . exact Int.modEq_zero_iff_dvd.mp (hev.symm.trans (Int.modEq_zero_iff_dvd.mpr h))
  . exact Int.modEq_zero_iff_dvd.mp (hev.trans (Int.modEq_zero_iff_dvd.mpr h))
 have hshift:∀ a:ℕ,((Ioc a (a+M)).filter P).card=z129 f M:=by
  intro a
  unfold z129
  refine cBj (fun n _=>n % M) ?_ ?_ ?_
  .
   intro n hn
   simp only [mf,mem_Ioc,mR] at hn ⊢
   refine ⟨Nat.mod_lt n hM,?_⟩
   have h:=(hper (n/M) (n % M)).mp
   rw [Nat.div_add_mod' n M] at h
   exact h hn.2
  .
   intro n₁ hn₁ n₂ hn₂ hmod
   simp only [mf,mem_Ioc] at hn₁ hn₂
   have h1:=Nat.div_add_mod n₁ M
   have h2:=Nat.div_add_mod n₂ M
   have hq:n₁/M=n₂/M:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    .
     have:M*(n₁/M+1)<=M*(n₂/M):=nML M hlt
     nlinarith [hn₁.1.1,hn₁.1.2,hn₂.1.1,hn₂.1.2]
    .
     have:M*(n₂/M+1)<=M*(n₁/M):=nML M hgt
     nlinarith [hn₁.1.1,hn₁.1.2,hn₂.1.1,hn₂.1.2]
   rw [hq,hmod] at h1
   omega
  .
   intro r hr
   simp only [mf,mR] at hr
   let q:=if r<=a % M then a/M+1 else a/M
   refine ⟨q*M+r,?_,?_⟩
   .
    simp only [mf,mem_Ioc]
    have hda:=Nat.div_add_mod a M
    have hmod_lt:a % M < M:=Nat.mod_lt a hM
    have hcomm1:(a/M)*M=M*(a/M):=mCm _ _
    have hcomm2:(a/M+1)*M=M*(a/M)+M:=by ring
    refine ⟨⟨?_,?_⟩,(hper q r).mpr hr.2⟩
    . dsimp [q];split_ifs <;> omega
    . dsimp [q];split_ifs <;> omega
   . rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr.1]
 have hblock:∀ K:ℕ,((Icc 1 (K*M)).filter P).card=K*z129 f M:=by
  intro K
  induction K with
  | zero=>simp
  | succ k ih =>
   have hpart:Icc 1 ((k+1)*M)=Icc 1 (k*M) ∪ Ioc (k*M) (k*M+M):=by
    ext n
    simp only [mI,mem_union,mem_Ioc]
    have:(k+1)*M=k*M+M:=by ring
    omega
   have hdisj:Disjoint (Icc 1 (k*M)) (Ioc (k*M) (k*M+M)):=by
    rw [dLr]
    intro n hn1 hn2
    simp only [mI,mem_Ioc] at hn1 hn2
    omega
   rw [hpart,Finset.filter_union,Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),ih,hshift (k*M)]
   ring
 have hle1:(N/M)*M<=N:=Nat.div_mul_le_self N M
 have hle2:N<=(N/M+1)*M:=by
  have:=Nat.div_add_mod N M
  have:=Nat.mod_lt N hM
  nlinarith
 constructor
 .
  rw [<-hblock (N/M)]
  exact cLc (Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right hle1))
 .
  rw [<-hblock (N/M+1)]
  exact cLc (Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right hle2))
end
section
open scoped BigOperators nonZeroDivisors
open Polynomial Finset Filter Real Ideal NumberField
def z117 (K:Type*) [Field K] [NumberField K] (n:ℕ):ℕ:=Nat.card {I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=n}
lemma z96 (K:Type*) [Field K] [NumberField K]:z117 K 0=0:=by
 unfold z117
 have:IsEmpty {I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=0}:=⟨fun ⟨I,hI⟩=>Ideal.absNorm_ne_zero_of_nonZeroDivisors I hI⟩
 exact Nat.card_of_isEmpty
lemma z98 (K:Type*) [Field K] [NumberField K]:z117 K 1=1:=by
 unfold z117
 have:Unique {I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=1} :=
  {
   default:=⟨1,by simp [Ideal.one_eq_top]⟩
   uniq:=fun ⟨I,hI⟩=>by
    ext1
    apply Subtype.ext
    exact (aN1.mp hI).trans Ideal.one_eq_top.symm }
 exact Nat.card_unique
lemma z45 (K:Type*) [Field K] [NumberField K]
  {a b:ℕ} (hab:a.Coprime b) :
  z117 K (a*b)=z117 K a*z117 K b:=by
 rcases eq_or_ne a 0 with rfl | ha
 . simp [z96]
 rcases eq_or_ne b 0 with rfl | hb
 . simp [z96]
 unfold z117
 rw [<-Nat.card_prod]
 have hcop_span:Ideal.span {(a:𝓞 K)} ⊔ Ideal.span {(b:𝓞 K)}=⊤:=by
  rw [Ideal.eq_top_iff_one]
  have hbez:=Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at hbez
  have h1:((a:ℤ)*Nat.gcdA a b+(b:ℤ)*Nat.gcdB a b:𝓞 K)=1:=by
   exact_mod_cast hbez.symm
  rw [<-h1]
  refine Submodule.add_mem_sup ?_ ?_
  .
   rw [Ideal.mem_span_singleton]
   exact ⟨(Nat.gcdA a b:𝓞 K),by push_cast;ring⟩
  .
   rw [Ideal.mem_span_singleton]
   exact ⟨(Nat.gcdB a b:𝓞 K),by push_cast;ring⟩
 have hcop_of_le:∀ (A B:Ideal (𝓞 K)),(a:𝓞 K)∈A->(b:𝓞 K)∈B->A ⊔ B=⊤:=by
  intro A B hA hB
  rw [eq_top_iff,<-hcop_span]
  exact sup_le_sup (sSL _ |>.mpr hA)
   (sSL _ |>.mpr hB)
 refine Nat.card_congr ?_
 refine
  {
   toFun:=fun ⟨I,hI⟩ =>
    let Ia:Ideal (𝓞 K):=(I:Ideal (𝓞 K)) ⊔ Ideal.span {(a:𝓞 K)}
    let Ib:Ideal (𝓞 K):=(I:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)}
    have hIa_ne:Ia ≠ ⊥:=by
     intro hbot
     have:(a:𝓞 K)∈(⊥:Ideal (𝓞 K)):=hbot ▸ Ideal.mem_sup_right (mSS _)
     simp only [Ideal.mem_bot,Nat.cast_eq_zero] at this
     exact ha this
    have hIb_ne:Ib ≠ ⊥:=by
     intro hbot
     have:(b:𝓞 K)∈(⊥:Ideal (𝓞 K)):=hbot ▸ Ideal.mem_sup_right (mSS _)
     simp only [Ideal.mem_bot,Nat.cast_eq_zero] at this
     exact hb this
    have hcop_ab:Ia ⊔ Ib=⊤:=hcop_of_le Ia Ib
     (Ideal.mem_sup_right (mSS _))
     (Ideal.mem_sup_right (mSS _))
    have hprod:Ia*Ib=(I:Ideal (𝓞 K)):=by
     apply le_antisymm
     .
      rw [Ideal.mul_sup,Ideal.sup_mul,Ideal.sup_mul]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right) (sup_le Ideal.mul_le_left ?_)
      rw [Ideal.span_singleton_mul_span_singleton,sSL]
      have:=Ideal.absNorm_mem (I:Ideal (𝓞 K))
      rw [hI,ncm] at this
      exact this
     .
      rw [Ideal.mul_eq_inf_of_isCoprime (isCoprime_iff_sup_eq.mpr hcop_ab)]
      exact le_inf le_sup_left le_sup_left
    have hnorm_prod:absNorm Ia*absNorm Ib=a*b:=by
     rw [<-map_mul,hprod,hI]
    have hdvd_a:absNorm Ia ∣ a^Module.finrank ℤ (𝓞 K):=by
     rw [<-aNS]
     exact aND le_sup_right
    have hdvd_b:absNorm Ib ∣ b^Module.finrank ℤ (𝓞 K):=by
     rw [<-aNS]
     exact aND le_sup_right
    have hcop_pow:(a^Module.finrank ℤ (𝓞 K)).Coprime (b^Module.finrank ℤ (𝓞 K)):=hab.pow _ _
    have hcop_Na_b:(absNorm Ia).Coprime b:=(hcop_pow.coprime_dvd_left hdvd_a).coprime_dvd_right (dvd_pow_self b (Module.finrank_pos.ne'))
    have hcop_Nb_a:(absNorm Ib).Coprime a:=(hcop_pow.symm.coprime_dvd_left hdvd_b).coprime_dvd_right (dvd_pow_self a (Module.finrank_pos.ne'))
    have hNa_dvd_a:absNorm Ia ∣ a:=hcop_Na_b.dvd_of_dvd_mul_right (hnorm_prod ▸ dMR _ _)
    have hNb_dvd_b:absNorm Ib ∣ b:=hcop_Nb_a.dvd_of_dvd_mul_left (hnorm_prod ▸ dvd_mul_left _ _)
    have hNa_eq:absNorm Ia=a:=by
     have hle1:=nld (nPos ha) hNa_dvd_a
     have hle2:=nld (nPos hb) hNb_dvd_b
     nlinarith [nPos ha,nPos hb]
    have hNb_eq:absNorm Ib=b:=by
     have hpos:0 < a:=nPos ha
     rw [hNa_eq] at hnorm_prod
     exact Nat.eq_of_mul_eq_mul_left hpos hnorm_prod
    (⟨⟨Ia,mNZ hIa_ne⟩,hNa_eq⟩,⟨⟨Ib,mNZ hIb_ne⟩,hNb_eq⟩)
   invFun:=fun ⟨⟨Ia,hIa⟩,⟨Ib,hIb⟩⟩ =>
    ⟨Ia*Ib,by
     change absNorm ((Ia:Ideal (𝓞 K))*(Ib:Ideal (𝓞 K)))=a*b
     rw [map_mul,hIa,hIb]⟩
   left_inv:=fun ⟨I,hI⟩=>by
    apply Subtype.ext
    apply Subtype.ext
    change ((I:Ideal (𝓞 K)) ⊔ Ideal.span {(a:𝓞 K)})*((I:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)})=(I:Ideal (𝓞 K))
    have hcop_ab:((I:Ideal (𝓞 K)) ⊔ Ideal.span {(a:𝓞 K)}) ⊔
      ((I:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)})=⊤ :=
     hcop_of_le _ _ (Ideal.mem_sup_right (mSS _))
      (Ideal.mem_sup_right (mSS _))
    apply le_antisymm
    .
     rw [Ideal.mul_sup,Ideal.sup_mul,Ideal.sup_mul]
     refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right) (sup_le Ideal.mul_le_left ?_)
     rw [Ideal.span_singleton_mul_span_singleton,sSL]
     have:=Ideal.absNorm_mem (I:Ideal (𝓞 K))
     rw [hI,ncm] at this
     exact this
    .
     rw [Ideal.mul_eq_inf_of_isCoprime (isCoprime_iff_sup_eq.mpr hcop_ab)]
     exact le_inf le_sup_left le_sup_left
   right_inv:=fun ⟨⟨Ia,hIa⟩,⟨Ib,hIb⟩⟩=>by
    have ha_mem:(a:𝓞 K)∈(Ia:Ideal (𝓞 K)):=hIa ▸ Ideal.absNorm_mem _
    have hb_mem:(b:𝓞 K)∈(Ib:Ideal (𝓞 K)):=hIb ▸ Ideal.absNorm_mem _
    have hIa_b:(Ia:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)}=⊤:=hcop_of_le _ _ ha_mem (mSS _)
    have hIb_a:(Ib:Ideal (𝓞 K)) ⊔ Ideal.span {(a:𝓞 K)}=⊤:=by
     rw [sup_comm]
     exact hcop_of_le _ _ (mSS _) hb_mem
    ext:1
    .
     apply Subtype.ext;apply Subtype.ext
     change (Ia:Ideal (𝓞 K))*(Ib:Ideal (𝓞 K)) ⊔ Ideal.span {(a:𝓞 K)}=(Ia:Ideal (𝓞 K))
     apply le_antisymm
     . exact sup_le Ideal.mul_le_left (sSL _ |>.mpr ha_mem)
     .
      calc
       (Ia:Ideal (𝓞 K))=(Ia:Ideal (𝓞 K))*⊤:=(Ideal.mul_top _).symm
       _=(Ia:Ideal (𝓞 K))*((Ib:Ideal (𝓞 K)) ⊔ Ideal.span {(a:𝓞 K)}):=by rw [hIb_a]
       _=(Ia:Ideal (𝓞 K))*(Ib:Ideal (𝓞 K)) ⊔ (Ia:Ideal (𝓞 K))*Ideal.span {(a:𝓞 K)}:=Ideal.mul_sup _ _ _
       _<=(Ia:Ideal (𝓞 K))*(Ib:Ideal (𝓞 K)) ⊔ Ideal.span {(a:𝓞 K)}:=sup_le_sup_left Ideal.mul_le_right _
    .
     apply Subtype.ext;apply Subtype.ext
     change (Ia:Ideal (𝓞 K))*(Ib:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)}=(Ib:Ideal (𝓞 K))
     apply le_antisymm
     . exact sup_le Ideal.mul_le_right (sSL _ |>.mpr hb_mem)
     .
      calc
       (Ib:Ideal (𝓞 K))=⊤*(Ib:Ideal (𝓞 K)):=(Ideal.top_mul _).symm
       _=((Ia:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)})*(Ib:Ideal (𝓞 K)):=by rw [hIa_b]
       _=(Ia:Ideal (𝓞 K))*(Ib:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)}*(Ib:Ideal (𝓞 K)):=Ideal.sup_mul _ _ _
       _<=(Ia:Ideal (𝓞 K))*(Ib:Ideal (𝓞 K)) ⊔ Ideal.span {(b:𝓞 K)}:=sup_le_sup_left Ideal.mul_le_left _ }
lemma z42 (K:Type*) [Field K] [NumberField K]
  {p:ℕ} (hp:p.Prime) (k:ℕ) :
  z117 K (p^k)<=(k+1)^Module.finrank ℚ K:=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 let Pset:Finset (Ideal (𝓞 K)):=(UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p:𝓞 K)})).toFinset
 have hspan_ne:Ideal.span {(p:𝓞 K)} ≠ 0:=by
  rw [Submodule.zero_eq_bot]
  exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
 have hPset_card:Pset.card<=Module.finrank ℚ K:=by
  have hprod_dvd:(∏ P∈Pset,P) ∣ Ideal.span {(p:𝓞 K)}:=by
   have hfac:=associated_iff_eq.mp (uPn hspan_ne)
   rw [<-hfac]
   have hsub:Pset.val<=UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p:𝓞 K)}):=Multiset.dedup_le _
   obtain ⟨r,hr⟩:=Multiset.le_iff_exists_add.mp hsub
   rw [hr,Multiset.prod_add,Finset.prod_val]
   exact dMR _ _
  have hnorm_le:absNorm (∏ P∈Pset,P)<=absNorm (Ideal.span {(p:𝓞 K)}) :=
   nld (by rw [aNS];exact pow_pos hp.pos _)
    (aND (Ideal.le_of_dvd hprod_dvd))
  rw [map_prod,aNS] at hnorm_le
  have hfinrank:Module.finrank ℤ (𝓞 K)=Module.finrank ℚ K:=NumberField.RingOfIntegers.rank K
  rw [hfinrank] at hnorm_le
  have hp_le_prod:p^Pset.card<=∏ P∈Pset,absNorm P:=by
   rw [<-pCt]
   refine Finset.prod_le_prod' fun P hP=>?_
   have hP_mem:=mTf.mp hP
   have hP_irr:=UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP_mem
   have hP_ne_top:P ≠ ⊤:=fun htop =>
    hP_irr.not_isUnit (by rw [htop,<-Ideal.one_eq_top];exact isUnit_one)
   have hP_dvd:P ∣ Ideal.span {(p:𝓞 K)}:=uDn hP_mem
   have hP_norm_dvd:absNorm P ∣ p^Module.finrank ℚ K:=by
    rw [<-hfinrank,<-aNS]
    exact aND (Ideal.le_of_dvd hP_dvd)
   obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow hp).mp hP_norm_dvd
   rcases eq_or_ne j 0 with rfl | hj0
   . simp at hj;exact (hP_ne_top hj).elim
   . rw [hj];exact Nat.le_self_pow hj0 p
  have hpow_le:p^Pset.card<=p^Module.finrank ℚ K:=hp_le_prod.trans hnorm_le
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
 let S:={I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=p^k}
 have hmem_Pset:∀ (I:S) (P:Ideal (𝓞 K)),P∈UniqueFactorizationMonoid.normalizedFactors (I.1:Ideal (𝓞 K))->P∈Pset:=by
  intro ⟨I,hI⟩ P hP
  rw [mTf]
  have hP_prime:Prime P:=uPr P hP
  have hP_dvd_I:P ∣ (I:Ideal (𝓞 K)):=uDn hP
  have hpk_mem:(p:𝓞 K)^k∈(I:Ideal (𝓞 K)):=by
   have:=Ideal.absNorm_mem (I:Ideal (𝓞 K))
   rw [hI,nCp] at this
   exact this
  have hI_dvd_pk:(I:Ideal (𝓞 K)) ∣ Ideal.span {(p:𝓞 K)}^k:=by
   rw [Ideal.span_singleton_pow,Ideal.dvd_iff_le,sSL]
   exact hpk_mem
  have hP_dvd_pk:P ∣ Ideal.span {(p:𝓞 K)}^k:=dTr hP_dvd_I hI_dvd_pk
  have hP_dvd_p:P ∣ Ideal.span {(p:𝓞 K)}:=hP_prime.dvd_of_dvd_pow hP_dvd_pk
  have hnormP:normalize P=P:=UniqueFactorizationMonoid.normalize_normalized_factor _ hP
  rw [<-hnormP]
  exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hP_prime.ne_zero hspan_ne).mp hP_dvd_p |> fun hle =>
    Multiset.mem_of_le hle (by
     rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible]
     exact Multiset.mem_singleton_self _)
 have hcount_lt:∀ (I:S) (P:Pset),(UniqueFactorizationMonoid.normalizedFactors (I.1:Ideal (𝓞 K))).count P.1 < k+1:=by
  intro ⟨I,hI⟩ ⟨P,hP⟩
  set c:=(UniqueFactorizationMonoid.normalizedFactors (I.1:Ideal (𝓞 K))).count P
  have hI_ne:(I:Ideal (𝓞 K)) ≠ 0:=mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have hPc_dvd:P^c ∣ (I:Ideal (𝓞 K)):=by
   have hle:Multiset.replicate c P<=UniqueFactorizationMonoid.normalizedFactors (I:Ideal (𝓞 K)):=Multiset.le_count_iff_replicate_le.mp le_rfl
   obtain ⟨r,hr⟩:=Multiset.le_iff_exists_add.mp hle
   have hfac:=associated_iff_eq.mp (uPn hI_ne)
   rw [<-hfac,hr,Multiset.prod_add,Multiset.prod_replicate]
   exact dMR _ _
  have hP_mem:=mTf.mp hP
  have hP_irr:=UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP_mem
  have hP_ne_top:P ≠ ⊤:=fun htop =>
   hP_irr.not_isUnit (by rw [htop,<-Ideal.one_eq_top];exact isUnit_one)
  have hP_dvd_p:P ∣ Ideal.span {(p:𝓞 K)}:=uDn hP_mem
  have hP_norm_ge_p:p<=absNorm P:=by
   have hfinrank:Module.finrank ℤ (𝓞 K)=Module.finrank ℚ K:=NumberField.RingOfIntegers.rank K
   have hdvd:absNorm P ∣ p^Module.finrank ℚ K:=by
    rw [<-hfinrank,<-aNS]
    exact aND (Ideal.le_of_dvd hP_dvd_p)
   obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow hp).mp hdvd
   rcases eq_or_ne j 0 with rfl | hj0
   . simp at hj;exact (hP_ne_top hj).elim
   . rw [hj];exact Nat.le_self_pow hj0 p
  have hnorm_le:p^c<=p^k:=by
   calc
    p^c<=(absNorm P)^c:=npl hP_norm_ge_p c
    _=absNorm (P^c):=(map_pow _ _ _).symm
    _<=absNorm (I:Ideal (𝓞 K)):=nld (aNP I)
      (aND (Ideal.le_of_dvd hPc_dvd))
    _=p^k:=hI
  have hc_le:c<=k:=(Nat.pow_le_pow_iff_right hp.one_lt).mp hnorm_le
  omega
 let φ:S->(Pset->Fin (k+1)):=fun I P =>
  ⟨(UniqueFactorizationMonoid.normalizedFactors (I.1:Ideal (𝓞 K))).count P.1,hcount_lt I P⟩
 have hφ_inj:Function.Injective φ:=by
  intro I₁ I₂ heq
  have hI₁_ne:(I₁.1:Ideal (𝓞 K)) ≠ 0:=mem_nonZeroDivisors_iff_ne_zero.mp I₁.1.2
  have hI₂_ne:(I₂.1:Ideal (𝓞 K)) ≠ 0:=mem_nonZeroDivisors_iff_ne_zero.mp I₂.1.2
  have hfac_eq:UniqueFactorizationMonoid.normalizedFactors (I₁.1:Ideal (𝓞 K))=UniqueFactorizationMonoid.normalizedFactors (I₂.1:Ideal (𝓞 K)):=by
   ext P
   by_cases hP:P∈Pset
   . exact congr_arg (fun g=>(g ⟨P,hP⟩).val) heq
   .
    have h1:P ∉ UniqueFactorizationMonoid.normalizedFactors (I₁.1:Ideal (𝓞 K)) :=
     fun hm=>hP (hmem_Pset I₁ P hm)
    have h2:P ∉ UniqueFactorizationMonoid.normalizedFactors (I₂.1:Ideal (𝓞 K)):=fun hm=>hP (hmem_Pset I₂ P hm)
    rw [Multiset.count_eq_zero.mpr h1,Multiset.count_eq_zero.mpr h2]
  have h1:=associated_iff_eq.mp (uPn hI₁_ne)
  have h2:=associated_iff_eq.mp (uPn hI₂_ne)
  apply Subtype.ext;apply Subtype.ext
  rw [<-h1,<-h2,hfac_eq]
 have:Finite (Pset->Fin (k+1)):=inferInstance
 have hle:Nat.card S<=Nat.card (Pset->Fin (k+1)):=Nat.card_le_card_of_injective φ hφ_inj
 calc
  z117 K (p^k)=Nat.card S:=rfl
  _<=Nat.card (Pset->Fin (k+1)):=hle
  _=(k+1)^Pset.card:=by simp
  _<=(k+1)^Module.finrank ℚ K:=npr (by omega) hPset_card
lemma z0 {f:ℤ[X]} (hf:Irreducible f) (hd:2<=f.natDegree):∃ (K:Type) (_:Field K) (_:NumberField K) (D1:ℕ),0 < D1/\Module.finrank ℚ K=f.natDegree/\∀ p:ℕ,p.Prime->¬ p ∣ D1->z117 K p=z129 f p:=by
 classical
 let f₁:ℤ[X]:=f.integralNormalization
 have hf_ne:f ≠ 0:=hf.ne_zero
 have hf₁_monic:f₁.Monic:=Polynomial.monic_integralNormalization hf_ne
 let fQ:ℚ[X]:=f.map (Int.castRingHom ℚ)
 let f₁Q:ℚ[X]:=f₁.map (Int.castRingHom ℚ)
 have hf₁Q_monic:f₁Q.Monic:=hf₁_monic.map _
 have hfQ_irr:Irreducible fQ:=(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf
 have hdegQ:fQ.natDegree=f.natDegree:=Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective f
 have hf₁Q_eq:∃ (e:ℚ[X] ≃ₐ[ℚ] ℚ[X]) (a:ℚ),a ≠ 0/\e f₁Q=Polynomial.C (a^(f.natDegree - 1))*fQ/\(e f₁Q).natDegree=f₁Q.natDegree:=by
  let a:ℚ:=(f.leadingCoeff:ℚ)
  have ha:a ≠ 0:=by
   dsimp [a]
   exact_mod_cast (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  let:Invertible a:=invertibleOfNonzero ha
  let e:=Polynomial.algEquivCMulXAddC a (0:ℚ)
  refine ⟨e,a,ha,?_,?_⟩
  .
   apply Polynomial.funext
   intro x
   change (f₁Q.comp (Polynomial.C a*Polynomial.X+Polynomial.C 0)).eval x=(Polynomial.C (a^(f.natDegree - 1))*fQ).eval x
   simp only [map_zero,add_zero,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,f₁Q,fQ,Polynomial.eval_map]
   exact Polynomial.integralNormalization_eval₂_leadingCoeff_mul (p:=f) (by omega)
    (Int.castRingHom ℚ) x
  .
   change (f₁Q.comp (Polynomial.C a*Polynomial.X+Polynomial.C 0)).natDegree=f₁Q.natDegree
   rw [map_zero,add_zero,Polynomial.natDegree_comp,Polynomial.natDegree_C_mul_X _ ha,mul_one]
 obtain ⟨e_alg,a_lc,ha_lc,he_eq,he_deg⟩:=hf₁Q_eq
 have hf₁Q_irr:Irreducible f₁Q:=by
  apply (MulEquiv.irreducible_iff e_alg.toMulEquiv).mp
  change Irreducible (e_alg f₁Q)
  rw [he_eq]
  have hunit:IsUnit (Polynomial.C (a_lc^(f.natDegree - 1)):ℚ[X]):=Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha_lc))
  exact (irreducible_isUnit_mul hunit).mpr hfQ_irr
 have hf₁Q_deg:f₁Q.natDegree=f.natDegree:=by
  rw [<-he_deg,he_eq,Polynomial.natDegree_C_mul (pow_ne_zero _ ha_lc),hdegQ]
 have:Fact (Irreducible f₁Q):=⟨hf₁Q_irr⟩
 let K:Type:=AdjoinRoot f₁Q
 let pb:PowerBasis ℚ K:=AdjoinRoot.powerBasis hf₁Q_irr.ne_zero
 have:NumberField K :=
  {
   to_charZero:=inferInstance
   to_finiteDimensional:=Module.Finite.of_basis pb.basis }
 have hfinrank:Module.finrank ℚ K=f.natDegree:=by
  rw [pb.finrank,AdjoinRoot.powerBasis_dim,hf₁Q_deg]
 let α:K:=AdjoinRoot.root f₁Q
 have hα_int:IsIntegral ℤ α:=by
  refine ⟨f₁,hf₁_monic,?_⟩
  have hcomp:(algebraMap ℤ K)=(algebraMap ℚ K).comp (Int.castRingHom ℚ):=by ext x;simp
  rw [hcomp,<-Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root f₁Q
 let θ:𝓞 K:=⟨α,hα_int⟩
 have hminpoly_Q:minpoly ℚ α=f₁Q:=by
  have hroot:Polynomial.aeval α f₁Q=0:=by
   rw [Polynomial.aeval_def]
   exact AdjoinRoot.eval₂_root f₁Q
  exact (minpoly.eq_of_irreducible_of_monic hf₁Q_irr hroot hf₁Q_monic).symm
 have hminpoly_Z:minpoly ℤ θ=f₁:=by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have h1:minpoly ℤ θ=minpoly ℤ α:=(minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K) θ).symm
  have h2:minpoly ℚ α=(minpoly ℤ α).map (algebraMap ℤ ℚ):=minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int
  rw [h1]
  exact h2.symm.trans hminpoly_Q
 have hexp_ne:RingOfIntegers.exponent θ ≠ 0:=by
  let bZ:=Module.Free.chooseBasis ℤ (𝓞 K)
  let M:ℕ:=Finset.univ.prod fun i =>
   Finset.univ.prod fun j:Fin pb.dim=>((pb.basis.repr ((bZ i:𝓞 K):K) j).den)
  have hM_pos:0 < M:=Finset.prod_pos fun i _=>Finset.prod_pos fun j _=>(pb.basis.repr _ j).pos
  have hM_mem:∀ x:𝓞 K,(M:𝓞 K)*x∈Algebra.adjoin ℤ ({θ}:Set (𝓞 K)):=by
   intro x
   have hx_eq:x=∑ i,bZ.repr x i • bZ i:=(bZ.sum_repr x).symm
   rw [hx_eq,sm]
   refine Subalgebra.sum_mem _ fun i _=>?_
   rw [mul_smul_comm]
   refine Subalgebra.smul_mem _ ?_ _
   have hbi:((bZ i:𝓞 K):K)=∑ j:Fin pb.dim,pb.basis.repr ((bZ i:𝓞 K):K) j • α^(j:ℕ):=by
    have h:=(pb.basis.sum_repr ((bZ i:𝓞 K):K)).symm
    have hgen:pb.gen=α:=AdjoinRoot.powerBasis_gen hf₁Q_irr.ne_zero
    simpa [pb.basis_eq_pow,hgen] using h
   have hM_bi:(((M:𝓞 K)*bZ i:𝓞 K):K)=∑ j:Fin pb.dim,(((pb.basis.repr ((bZ i:𝓞 K):K) j).num*((M/(pb.basis.repr ((bZ i:𝓞 K):K) j).den:ℕ):ℤ):ℤ):K)*α^(j:ℕ):=by
    have hmul_coe:(((M:𝓞 K)*bZ i:𝓞 K):K)=(M:K)*((bZ i:𝓞 K):K):=by
     push_cast;rfl
    rw [hmul_coe]
    conv_lhs=>rw [hbi]
    rw [sm]
    refine sc rfl fun j _=>?_
    rw [Algebra.smul_def,<-mul_assoc]
    congr 1
    set q:=pb.basis.repr ((bZ i:𝓞 K):K) j
    have hdvd1:q.den ∣ Finset.univ.prod fun j':Fin pb.dim =>
      (pb.basis.repr ((bZ i:𝓞 K):K) j').den :=
     dPm (fun j':Fin pb.dim=>(pb.basis.repr ((bZ i:𝓞 K):K) j').den)
      (mU j)
    have hdvd2:(Finset.univ.prod fun j':Fin pb.dim =>
      (pb.basis.repr ((bZ i:𝓞 K):K) j').den) ∣ M :=
     dPm (fun i'=>Finset.univ.prod fun j':Fin pb.dim =>
      (pb.basis.repr ((bZ i':𝓞 K):K) j').den) (mU i)
    have hdvd:q.den ∣ M:=dTr hdvd1 hdvd2
    have hq:(M:ℚ)*q=((q.num*((M/q.den:ℕ):ℤ):ℤ):ℚ):=by
     have hqmul:q*(q.den:ℚ)=(q.num:ℚ):=Rat.mul_den_eq_num q
     have hM_eq:(M:ℚ)=((M/q.den:ℕ):ℚ)*(q.den:ℚ):=by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
     calc
      (M:ℚ)*q=((M/q.den:ℕ):ℚ)*(q*(q.den:ℚ)):=by rw [hM_eq];ring
      _=((M/q.den:ℕ):ℚ)*(q.num:ℚ):=by rw [hqmul]
      _=((q.num*((M/q.den:ℕ):ℤ):ℤ):ℚ):=by rw [Int.cast_mul,iCn];ring
    have hcast:=congr_arg (algebraMap ℚ K) hq
    rw [map_mul,map_natCast,map_intCast] at hcast
    exact hcast
   have hmem_adjoin:∑ j:Fin pb.dim,(((pb.basis.repr ((bZ i:𝓞 K):K) j).num*((M/(pb.basis.repr ((bZ i:𝓞 K):K) j).den:ℕ):ℤ):ℤ):𝓞 K)*θ^(j:ℕ) ∈
     Algebra.adjoin ℤ ({θ}:Set (𝓞 K)):=by
    refine Subalgebra.sum_mem _ fun j _=>Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
     (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton θ)) _)
   have heq_O:(M:𝓞 K)*bZ i=∑ j:Fin pb.dim,(((pb.basis.repr ((bZ i:𝓞 K):K) j).num*((M/(pb.basis.repr ((bZ i:𝓞 K):K) j).den:ℕ):ℤ):ℤ):𝓞 K)*θ^(j:ℕ):=by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    change (((M:𝓞 K)*bZ i:𝓞 K):K)=_
    rw [hM_bi,map_sum]
    refine sc rfl fun j _=>?_
    rw [map_mul,map_intCast,map_pow]
    rfl
   rw [heq_O]
   exact hmem_adjoin
  have hM_cond:(M:𝓞 K)∈conductor ℤ θ:=by
   rw [mem_conductor_iff]
   intro y
   simpa [mCm] using hM_mem y
  have hM_under:(M:ℤ)∈(conductor ℤ θ).under ℤ:=by
   rw [Ideal.mem_comap]
   simpa using hM_cond
  have hunder_ne:(conductor ℤ θ).under ℤ ≠ ⊥:=by
   intro hbot
   rw [hbot,Ideal.mem_bot] at hM_under
   exact hM_pos.ne' (Int.ofNat_eq_zero.mp hM_under)
  rw [RingOfIntegers.exponent]
  exact mt aNZ.mp hunder_ne
 let D1:ℕ:=f.leadingCoeff.natAbs*RingOfIntegers.exponent θ
 have hD₁_pos:0 < D1:=mul_pos (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))
   (nPos hexp_ne)
 refine ⟨K,inferInstance,inferInstance,D1,hD₁_pos,hfinrank,?_⟩
 intro p hp hpD₁
 have hp_lc:¬ p ∣ f.leadingCoeff.natAbs:=fun h=>hpD₁ (dvd_mul_of_dvd_left h _)
 have hp_exp:¬ p ∣ RingOfIntegers.exponent θ:=fun h=>hpD₁ (dMr h _)
 have:Fact p.Prime:=⟨hp⟩
 have h1:z117 K p=Nat.card {Q:RingOfIntegers.monicFactorsMod θ p // Q.1.natDegree=1}:=by
  unfold z117
  let eKD:=NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp
  have hStep1:Nat.card {I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=p}=Nat.card {P:Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K) // Ideal.inertiaDeg (P:Ideal (𝓞 K)) ℤ=1}:=by
   refine Nat.card_congr ?_
   refine
    {
     toFun:=fun ⟨I,hI⟩ =>
      have hI_prime:(I:Ideal (𝓞 K)).IsPrime :=
       Ideal.isPrime_of_irreducible_absNorm (by rw [hI];exact (Nat.irreducible_iff_nat_prime p).mpr hp)
      have hI_over:(I:Ideal (𝓞 K)).LiesOver (Ideal.span {(p:ℤ)}):=by
       constructor
       have h:=Ideal.span_singleton_absNorm (I:=(I:Ideal (𝓞 K))) (by rw [hI];exact hp)
       rw [hI] at h
       exact h
      have hI_mem:(I:Ideal (𝓞 K))∈Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K):=⟨hI_prime,hI_over⟩
      have hdeg:Ideal.inertiaDeg (I:Ideal (𝓞 K)) ℤ=1:=by
       have hpow:p^Ideal.inertiaDeg (I:Ideal (𝓞 K)) ℤ=absNorm (I:Ideal (𝓞 K)):=Ideal.pow_inertiaDeg p (I:Ideal (𝓞 K))
       rw [hI] at hpow
       have hpow':p^Ideal.inertiaDeg (I:Ideal (𝓞 K)) ℤ=p^1:=by simpa using hpow
       exact Nat.pow_right_injective hp.two_le hpow'
      ⟨⟨(I:Ideal (𝓞 K)),hI_mem⟩,hdeg⟩
     invFun:=fun ⟨P,hdeg⟩ =>
      have hP_prime:(P:Ideal (𝓞 K)).IsPrime:=P.2.1
      have hP_over:(P:Ideal (𝓞 K)).LiesOver (Ideal.span {(p:ℤ)}):=P.2.2
      have hP_ne_bot:(P:Ideal (𝓞 K)) ≠ ⊥:=by
       intro hbot
       have hp_mem:(p:ℤ)∈Ideal.span {(p:ℤ)}:=mSS _
       rw [hP_over.over,Ideal.under_def,hbot,Ideal.mem_comap,Ideal.mem_bot,map_natCast,Nat.cast_eq_zero] at hp_mem
       exact hp.ne_zero hp_mem
      have hnorm:absNorm (P:Ideal (𝓞 K))=p:=by
       have hpow:p^Ideal.inertiaDeg (P:Ideal (𝓞 K)) ℤ=absNorm (P:Ideal (𝓞 K)):=Ideal.pow_inertiaDeg p (P:Ideal (𝓞 K))
       rw [hdeg,pow_one] at hpow
       exact hpow.symm
      ⟨⟨(P:Ideal (𝓞 K)),mNZ hP_ne_bot⟩,hnorm⟩
     left_inv:=fun ⟨I,_⟩=>by apply Subtype.ext;apply Subtype.ext;rfl
     right_inv:=fun ⟨P,_⟩=>by apply Subtype.ext;apply Subtype.ext;rfl }
  rw [hStep1]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv eKD fun P=>?_
  have h:=NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp_exp (eKD P).2
  rw [Equiv.symm_apply_apply] at h
  rw [h]
 rw [h1]
 let f₁p:(ZMod p)[X]:=f₁.map (Int.castRingHom (ZMod p))
 have hf₁p_ne:f₁p ≠ 0:=Polynomial.map_monic_ne_zero hf₁_monic
 have h2:Nat.card {Q:RingOfIntegers.monicFactorsMod θ p // Q.1.natDegree=1}=((Finset.univ:Finset (ZMod p)).filter fun x=>f₁p.eval x=0).card:=by
  have hcard_eq:Nat.card {Q:RingOfIntegers.monicFactorsMod θ p // Q.1.natDegree=1}=((RingOfIntegers.monicFactorsMod θ p).filter fun Q=>Q.natDegree=1).card:=by
   rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Finset.card_filter]
   exact Finset.sum_coe_sort (RingOfIntegers.monicFactorsMod θ p) (fun Q=>if Q.natDegree=1 then 1 else 0)
  rw [hcard_eq]
  refine cBj (fun Q _=>-(Q.coeff 0)) ?_ ?_ ?_
  .
   intro Q hQ
   simp only [mf,mTf,mU,true_and,RingOfIntegers.monicFactorsMod,hminpoly_Z] at hQ ⊢
   have hQ_norm:=(Polynomial.mem_normalizedFactors_iff hf₁p_ne).mp hQ.1
   have hQ_monic:Q.Monic:=hQ_norm.2.1
   have hQ_eq:Q=Polynomial.X - Polynomial.C (-(Q.coeff 0)):=by
    ext n
    cases n with
    | zero=>simp
    | succ k =>
     cases k with
     | zero =>
      simp only [Polynomial.coeff_sub,Polynomial.coeff_X,Polynomial.coeff_C,Nat.reduceEqDiff,↓reduceIte,sub_zero]
      have hlc:=hQ_monic.leadingCoeff
      rw [Polynomial.leadingCoeff,hQ.2] at hlc
      exact hlc
     | succ m =>
      simp only [Polynomial.coeff_sub,Polynomial.coeff_X,Polynomial.coeff_C]
      have hlt:Q.natDegree < m+2:=by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
   have hdvd:Polynomial.X - Polynomial.C (-(Q.coeff 0)) ∣ f₁p:=hQ_eq ▸ hQ_norm.2.2
   exact Polynomial.dvd_iff_isRoot.mp hdvd
  .
   intro Q₁ hQ₁ Q₂ hQ₂ heq
   simp only [mf,mTf,RingOfIntegers.monicFactorsMod,hminpoly_Z] at hQ₁ hQ₂
   have hQ₁_norm:=(Polynomial.mem_normalizedFactors_iff hf₁p_ne).mp hQ₁.1
   have hQ₂_norm:=(Polynomial.mem_normalizedFactors_iff hf₁p_ne).mp hQ₂.1
   have hQ₁_monic:Q₁.Monic:=hQ₁_norm.2.1
   have hQ₂_monic:Q₂.Monic:=hQ₂_norm.2.1
   have h0:Q₁.coeff 0=Q₂.coeff 0:=neg_inj.mp heq
   ext n
   cases n with
   | zero=>exact h0
   | succ k =>
    cases k with
    | zero =>
     have h1:=hQ₁_monic.leadingCoeff;rw [Polynomial.leadingCoeff,hQ₁.2] at h1
     have h2:=hQ₂_monic.leadingCoeff;rw [Polynomial.leadingCoeff,hQ₂.2] at h2
     exact h1.trans h2.symm
    | succ m =>
     rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Q₁.natDegree < m+2),Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Q₂.natDegree < m+2)]
  .
   intro x hx
   simp only [mf,mU,true_and] at hx
   refine ⟨Polynomial.X - Polynomial.C x,?_,by simp⟩
   simp only [mf,mTf,RingOfIntegers.monicFactorsMod,hminpoly_Z]
   refine ⟨(Polynomial.mem_normalizedFactors_iff hf₁p_ne).mpr ?_,Polynomial.natDegree_X_sub_C x⟩
   exact ⟨Polynomial.irreducible_X_sub_C x,Polynomial.monic_X_sub_C x,Polynomial.dvd_iff_isRoot.mpr hx⟩
 rw [h2,z72]
 have hlc_ne:((f.leadingCoeff:ZMod p)) ≠ 0:=by
  intro hzero
  rw [zIc] at hzero
  exact hp_lc (Int.ofNat_dvd_left.mp hzero)
 let c:ZMod p:=(f.leadingCoeff:ZMod p)
 refine cBj (fun x _=>c⁻¹*x) ?_ ?_ ?_
 .
  intro x hx
  simp only [mf,mU,true_and] at hx ⊢
  have hmul:=Polynomial.integralNormalization_eval₂_leadingCoeff_mul (p:=f) (by omega)
   (Int.castRingHom (ZMod p)) (c⁻¹*x)
  have hlc:(Int.castRingHom (ZMod p)) f.leadingCoeff=c:=rfl
  rw [hlc,<-mul_assoc,mul_inv_cancel₀ hlc_ne,one_mul] at hmul
  have hx':f₁.eval₂ (Int.castRingHom (ZMod p)) x=0:=by
   simpa [f₁p,Polynomial.eval_map] using hx
  rw [hx'] at hmul
  have hpow_ne:c^(f.natDegree - 1) ≠ 0:=pow_ne_zero _ hlc_ne
  exact (mul_eq_zero.mp hmul.symm).resolve_left hpow_ne
 .
  intro x _ y _ hxy
  exact mul_left_cancel₀ (inv_ne_zero hlc_ne) hxy
 .
  intro y hy
  simp only [mf,mU,true_and] at hy
  refine ⟨c*y,?_,by rw [<-mul_assoc,inv_mul_cancel₀ hlc_ne,one_mul]⟩
  simp only [mf,mU,true_and]
  have hmul:=Polynomial.integralNormalization_eval₂_leadingCoeff_mul (p:=f) (by omega)
   (Int.castRingHom (ZMod p)) y
  have hlc:(Int.castRingHom (ZMod p)) f.leadingCoeff=c:=rfl
  rw [hlc] at hmul
  rw [show f₁p.eval (c*y)=f₁.eval₂ (Int.castRingHom (ZMod p)) (c*y) by
   simp [f₁p,Polynomial.eval_map],hmul,hy,mul_zero]
end
section
open scoped BigOperators nonZeroDivisors ENNReal Real Pointwise Classical
open Finset Filter Real Ideal NumberField MeasureTheory NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
lemma z43 {E:Type*} [NormedAddCommGroup E] [NormedSpace V E]
  {S:Set E} {x y:E} (hx:x∈S) (hy:y ∉ S) :
  ∃ z∈frontier S,‖x - z‖<=‖y - x‖/\‖y - z‖<=‖y - x‖:=by
 let γ:V->E:=fun t=>x+t • (y - x)
 have hγ_cont:Continuous γ:=by fun_prop
 let A:Set V:={t∈Set.Icc (0:V) 1 | γ t∈S}
 have h0A:(0:V)∈A:=⟨⟨le_rfl,zero_le_one⟩,by simpa [γ] using hx⟩
 have hA_ne:A.Nonempty:=⟨0,h0A⟩
 have hA_bdd:BddAbove A:=⟨1,fun t ht=>ht.1.2⟩
 let t₀:V:=sSup A
 have ht₀_ge:0<=t₀:=le_csSup hA_bdd h0A
 have ht₀_le:t₀<=1:=csSup_le hA_ne fun t ht=>ht.1.2
 refine ⟨γ t₀,?_,?_,?_⟩
 .
  rw [frontier_eq_closure_inter_closure]
  constructor
  .
   rw [Metric.mem_closure_iff]
   intro ε hε
   obtain ⟨δ,hδ_pos,hδ⟩:=Metric.continuous_iff.mp hγ_cont t₀ ε hε
   by_cases h0:t₀=0
   .
    refine ⟨γ 0,by simpa [γ] using hx,?_⟩
    rw [h0,dist_self];exact hε
   .
    have ht₀_pos:0 < t₀:=lt_of_le_of_ne ht₀_ge (Ne.symm h0)
    have hlt:t₀ - min (δ/2) (t₀/2) < t₀:=by
     have:0 < min (δ/2) (t₀/2):=lt_min (half_pos hδ_pos) (half_pos ht₀_pos)
     linarith
    obtain ⟨t,htA,ht_gt⟩:=exists_lt_of_lt_csSup hA_ne hlt
    refine ⟨γ t,htA.2,?_⟩
    rw [dist_comm]
    apply hδ
    have ht_le:t<=t₀:=le_csSup hA_bdd htA
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht_le)]
    linarith [min_le_left (δ/2) (t₀/2)]
  .
   rw [Metric.mem_closure_iff]
   intro ε hε
   by_cases h1:t₀=1
   .
    refine ⟨y,hy,?_⟩
    have hγ1:γ t₀=y:=by simp [γ,h1]
    rw [hγ1,dist_self];exact hε
   .
    have ht₀_lt:t₀ < 1:=lt_of_le_of_ne ht₀_le h1
    obtain ⟨δ,hδ_pos,hδ⟩:=Metric.continuous_iff.mp hγ_cont t₀ ε hε
    let t:=min 1 (t₀+δ/2)
    have ht_gt:t₀ < t:=lt_min ht₀_lt (by linarith)
    have ht_notA:t ∉ A:=fun htA=>not_lt_of_ge (le_csSup hA_bdd htA) ht_gt
    have hγt_notS:γ t ∉ S:=fun hS=>ht_notA ⟨⟨lTr ht₀_ge ht_gt.le,min_le_left _ _⟩,hS⟩
    refine ⟨γ t,hγt_notS,?_⟩
    rw [dist_comm]
    apply hδ
    rw [Real.dist_eq,abs_of_pos (sPs.mpr ht_gt)]
    linarith [min_le_right (1:V) (t₀+δ/2)]
 .
  have hsub:x - γ t₀=(-t₀) • (y - x):=by simp [γ,neg_smul]
  rw [hsub,_root_.norm_smul,rNa,abs_neg,aOn ht₀_ge]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le
 .
  have hsub:y - γ t₀=(1 - t₀) • (y - x):=by simp [γ,sub_smul];abel
  rw [hsub,_root_.norm_smul,rNa,aOn (sNn.mpr ht₀_le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
lemma z101 {δ a b:V} (hδ:0 < δ) (ha:δ<=a) (hb:δ<=b) :
  |log a - log b| <= |a - b| / δ:=by
 wlog hab:a<=b generalizing a b
 .
  rw [abs_sub_comm (log a),abs_sub_comm a]
  exact this hb ha (le_of_not_ge hab)
 rcases eq_or_lt_of_le hab with rfl | hlt
 . simp
 have hcont:ContinuousOn log (Set.Icc a b):=Real.continuousOn_log.mono fun x hx=>ne_of_gt (lTl hδ (lTr ha hx.1))
 have hderiv:∀ x∈Set.Ioo a b,HasDerivAt log x⁻¹ x:=fun x hx =>
  Real.hasDerivAt_log (ne_of_gt (lTl hδ (lTr ha hx.1.le)))
 obtain ⟨c,hc,hmv⟩:=exists_hasDerivAt_eq_slope log (fun x=>x⁻¹) hlt hcont hderiv
 have hc_ge:δ<=c:=lTr ha hc.1.le
 have hlog_eq:log b - log a=c⁻¹*(b - a):=by
  have hne:b - a ≠ 0:=sub_ne_zero.mpr hlt.ne'
  rw [eq_div_iff hne] at hmv;linarith
 rw [abs_sub_comm,abs_sub_comm a b,hlog_eq,aOn (mn (inv_nonneg.mpr (lTr hδ.le hc_ge)) (sNn.mpr hab)),aOn (sNn.mpr hab),div_eq_inv_mul]
 exact mlr (inv_anti₀ hδ hc_ge) (sNn.mpr hab)
lemma z78 (K:Type*) [Field K] [NumberField K] (w:InfinitePlace K) (x y:mixedSpace K) :
  |normAtPlace w x - normAtPlace w y| <= ‖x - y‖:=by
 have h1:|normAtPlace w x - normAtPlace w y| <= normAtPlace w (x - y):=by
  by_cases hw:w.IsReal
  .
   rw [normAtPlace_apply_of_isReal hw,normAtPlace_apply_of_isReal hw,normAtPlace_apply_of_isReal hw]
   exact abs_norm_sub_norm_le _ _
  .
   have hwc:w.IsComplex:=not_isReal_iff_isComplex.mp hw
   rw [normAtPlace_apply_of_isComplex hwc,normAtPlace_apply_of_isComplex hwc,normAtPlace_apply_of_isComplex hwc]
   exact abs_norm_sub_norm_le _ _
 have h2:normAtPlace w (x - y)<=‖x - y‖:=by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w'=>normAtPlace w' (x - y)) (mU w)
 exact h1.trans h2
lemma z24 (K:Type*) [Field K] [NumberField K] (I:InfinitePlace K->Set V) (hI:∀ w,MeasurableSet (I w)):volume (normAtAllPlaces ⁻¹' (expMapBasis '' Set.univ.pi I):Set (mixedSpace K))=2^nrRealPlaces K*(NNReal.pi:ℝ≥0∞)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*(Module.finrank ℚ K:ℝ≥0∞)*(∫⁻ x in Set.univ.pi I,ENNReal.ofReal (exp (x w₀*Module.finrank ℚ K))):=by
 let s:Set (realSpace K):=Set.univ.pi I
 have hs:MeasurableSet s:=MeasurableSet.univ_pi hI
 have hA_meas:MeasurableSet (normAtAllPlaces ⁻¹' (expMapBasis '' s):Set (mixedSpace K)):=by
  refine MeasurableSet.preimage ?_ (continuous_normAtAllPlaces K).measurable
  exact MeasurableSet.image_of_continuousOn_injOn hs (continuous_expMapBasis K).continuousOn
   (injective_expMapBasis K).injOn
 have hA_pre:normAtAllPlaces ⁻¹' (normAtAllPlaces '' (normAtAllPlaces ⁻¹' (expMapBasis '' s):Set (mixedSpace K)))=normAtAllPlaces ⁻¹' (expMapBasis '' s):=by
  rw [normAtAllPlaces_image_preimage_expMapBasis]
 rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral hA_pre hA_meas,normAtAllPlaces_image_preimage_expMapBasis,setLIntegral_expMapBasis_image hs (by fun_prop)]
 simp_rw [ENNReal.inv_mul_cancel_right (Finset.prod_ne_zero_iff.mpr fun _ _=>ENNReal.ofReal_ne_zero_iff.mpr (expMapBasis_pos _ _)) (ENNReal.prod_ne_top fun _ _=>ENNReal.ofReal_ne_top)]
 rw [oRm zero_le_two,mul_pow,ENNReal.ofReal_ofNat,
  <- ENNReal.inv_pow,ENNReal.coe_nnreal_eq,NNReal.coe_real_pi]
 have h2ne:(2:ℝ≥0∞)^nrComplexPlaces K ≠ 0:=pow_ne_zero _ two_ne_zero
 have h2top:(2:ℝ≥0∞)^nrComplexPlaces K ≠ ⊤:=ENNReal.pow_ne_top ENNReal.ofNat_ne_top
 calc
  2^nrRealPlaces K*(2^nrComplexPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K) *
    ((2^nrComplexPlaces K)⁻¹*ENNReal.ofReal (regulator K)*↑(Module.finrank ℚ K)*∫⁻ x in s,ENNReal.ofReal (exp (x w₀*↑(Module.finrank ℚ K))))
   = 2^nrRealPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K*(2^nrComplexPlaces K*(2^nrComplexPlaces K)⁻¹)*ENNReal.ofReal (regulator K)*↑(Module.finrank ℚ K)*∫⁻ x in s,ENNReal.ofReal (exp (x w₀*↑(Module.finrank ℚ K))):=by ring
  _=2^nrRealPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*↑(Module.finrank ℚ K)*∫⁻ x in s,ENNReal.ofReal (exp (x w₀*↑(Module.finrank ℚ K))):=by
    rw [ENNReal.mul_inv_cancel h2ne h2top,mul_one]
lemma z89 (K:Type*) [Field K] [NumberField K] (I:InfinitePlace K->Set V) (_hI:∀ w,MeasurableSet (I w)):(∫⁻ x in Set.univ.pi I,ENNReal.ofReal (exp (x w₀*Module.finrank ℚ K)))=(∫⁻ t in I w₀,ENNReal.ofReal (exp (t*Module.finrank ℚ K)))*∏ w∈Finset.univ.erase w₀,volume (I w):=by
 rw [volume_pi,Measure.restrict_pi_pi,lintegral_eq_lmarginal_univ 0,lmarginal_erase' _ (by fun_prop) (mU w₀)]
 simp_rw [Function.update_self,lmarginal,lintegral_const,Measure.pi_univ,Measure.restrict_apply_univ]
 congr 1
 exact Finset.prod_coe_sort (Finset.univ.erase w₀) (fun w=>volume (I w))
lemma z48 (K:Type*) [Field K] [NumberField K]
  {M:V} (hM:0<=M) (b:InfinitePlace K->V) (hb0:∀ w,0<=b w) (hbM:∀ w,b w<=M) :
  volume (normAtAllPlaces ⁻¹' (Set.univ.pi fun w=>Set.Icc 0 (b w)):Set (mixedSpace K))<=ENNReal.ofReal (2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K*∏ w:InfinitePlace K,b w):=by
 let S:Set (mixedSpace K):=normAtAllPlaces ⁻¹' (Set.univ.pi fun w=>Set.Icc 0 (b w))
 have hmeas:MeasurableSet S:=(MeasurableSet.univ_pi fun _=>mIc).preimage (continuous_normAtAllPlaces K).measurable
 have hnonneg:∀ x∈Set.univ.pi (fun w=>Set.Icc (0:V) (b w)),∀ w,0<=x w:=fun x hx w=>(hx w (Set.mem_univ _)).1
 have hpre:normAtAllPlaces ⁻¹' (normAtAllPlaces '' S)=S:=by
  rw [normAtAllPlaces_image_preimage_of_nonneg hnonneg]
 rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral hpre hmeas,normAtAllPlaces_image_preimage_of_nonneg hnonneg]
 have hle_int:∫⁻ x in Set.univ.pi (fun w=>Set.Icc (0:V) (b w)),∏ w:{w:InfinitePlace K // IsComplex w},ENNReal.ofReal (x w.1)<=∫⁻ _ in Set.univ.pi (fun w=>Set.Icc (0:V) (b w)),ENNReal.ofReal (M^nrComplexPlaces K):=by
  refine setLIntegral_mono' (MeasurableSet.univ_pi fun _=>mIc) fun x hx=>?_
  rw [<-ENNReal.ofReal_prod_of_nonneg (fun w _=>hnonneg x hx w.1)]
  refine oRl ?_
  calc
   ∏ w:{w:InfinitePlace K // IsComplex w},x w.1
    <= ∏ _w:{w:InfinitePlace K // IsComplex w},M:=pLp (fun w _=>hnonneg x hx w.1) fun w _=>(hx w.1 (Set.mem_univ _)).2.trans (hbM w.1)
   _=M^nrComplexPlaces K:=by simp [nrComplexPlaces]
 have hstep:2^nrRealPlaces K*ENNReal.ofReal (2*π)^nrComplexPlaces K*∫⁻ x in Set.univ.pi (fun w=>Set.Icc (0:V) (b w)),∏ w:{w:InfinitePlace K // IsComplex w},ENNReal.ofReal (x w.1)<=2^nrRealPlaces K*ENNReal.ofReal (2*π)^nrComplexPlaces K*(ENNReal.ofReal (M^nrComplexPlaces K)*volume (Set.univ.pi (fun w=>Set.Icc (0:V) (b w)))):=by
  rw [<-setLIntegral_const]
  gcongr
 refine hstep.trans ?_
 rw [volume_pi_pi]
 simp_rw [Real.volume_Icc,sub_zero]
 rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by simp,
  <- ENNReal.ofReal_prod_of_nonneg (fun w _=>hb0 w),
  <- oRp (by positivity:(0:V)<=2*π),
  <- oRp (by positivity:(0:V)<=2),
  <- oRm (by positivity),<-oRm (by positivity),
  <- oRm (by positivity)]
 refine oRl ?_
 ring_nf;rfl
lemma z113 (K:Type*) [Field K] [NumberField K] {η:V} (hη0:0 < η) (hη1:η<=1):volume (normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w =>
   if w=w₀ then Set.Icc (-η) η else Set.Icc (-η) (1+η))):Set (mixedSpace K)) <=
   ENNReal.ofReal (2^nrRealPlaces K*π^nrComplexPlaces K*regulator K*(Module.finrank ℚ K:V)*(2*exp (Module.finrank ℚ K:V)*3^(Fintype.card (InfinitePlace K) - 1)*η)):=by
 let d:ℕ:=Module.finrank ℚ K
 let I:InfinitePlace K->Set V:=fun w=>if w=w₀ then Set.Icc (-η) η else Set.Icc (-η) (1+η)
 have hI:∀ w,MeasurableSet (I w):=fun w=>by dsimp [I];split_ifs <;> exact mIc
 change volume (normAtAllPlaces ⁻¹' (expMapBasis '' Set.univ.pi I):Set (mixedSpace K))<=_
 rw [z24 K I hI,z89 K I hI]
 dsimp only [I]
 rw [if_pos rfl]
 have hprod_rest:(∏ w∈Finset.univ.erase (w₀:InfinitePlace K),volume (if w=w₀ then Set.Icc (-η) η else Set.Icc (-η) (1+η)))=ENNReal.ofReal ((1+2*η)^(Fintype.card (InfinitePlace K) - 1)):=by
  have hcongr:∀ w∈Finset.univ.erase (w₀:InfinitePlace K),volume (if w=w₀ then Set.Icc (-η) η else Set.Icc (-η) (1+η))=ENNReal.ofReal (1+2*η):=by
   intro w hw
   rw [if_neg (Finset.ne_of_mem_erase hw),Real.volume_Icc]
   congr 1;ring
  rw [prod_congr rfl hcongr,pCt,card_erase_of_mem (mU (w₀:InfinitePlace K)),Finset.card_univ,oRp (by positivity)]
 rw [hprod_rest]
 have hint_le:(∫⁻ t in Set.Icc (-η) η,ENNReal.ofReal (exp (t*(d:V))))<=ENNReal.ofReal (2*exp (d:V)*η):=by
  calc
   ∫⁻ t in Set.Icc (-η) η,ENNReal.ofReal (exp (t*(d:V)))
    <= ∫⁻ _ in Set.Icc (-η) η,ENNReal.ofReal (exp (d:V)):=by
     refine setLIntegral_mono' mIc fun t ht=>oRl ?_
     exact eLe.mpr (by nlinarith [ht.2])
   _=ENNReal.ofReal (exp (d:V))*volume (Set.Icc (-η) η):=setLIntegral_const _ _
   _=ENNReal.ofReal (exp (d:V))*ENNReal.ofReal (2*η):=by
     rw [Real.volume_Icc];congr 2;ring
   _=ENNReal.ofReal (2*exp (d:V)*η):=by
     rw [<-oRm (Real.exp_nonneg _)];congr 1;ring
 have hstep:2^nrRealPlaces K*(NNReal.pi:ℝ≥0∞)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*(d:ℝ≥0∞)*((∫⁻ t in Set.Icc (-η) η,ENNReal.ofReal (exp (t*(d:V))))*ENNReal.ofReal ((1+2*η)^(Fintype.card (InfinitePlace K) - 1)))<=2^nrRealPlaces K*(NNReal.pi:ℝ≥0∞)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*(d:ℝ≥0∞)*(ENNReal.ofReal (2*exp (d:V)*η)*ENNReal.ofReal (3^(Fintype.card (InfinitePlace K) - 1))):=by
  have h12:ENNReal.ofReal ((1+2*η)^(Fintype.card (InfinitePlace K) - 1))<=ENNReal.ofReal (3^(Fintype.card (InfinitePlace K) - 1)) :=
   oRl (pL (by positivity) (by linarith) _)
  gcongr
 refine hstep.trans ?_
 have hreg:=(regulator_pos K).le
 rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by simp,ENNReal.coe_nnreal_eq,NNReal.coe_real_pi,
  <- oRp (by positivity:(0:V)<=2),
  <- oRp (by positivity:(0:V)<=π),
  <- ENNReal.ofReal_natCast d,
  <- oRm (by positivity),<-oRm (by positivity),
  <- oRm (by positivity),<-oRm (by positivity),
  <- oRm (by positivity)]
 refine oRl ?_
 dsimp [d];ring_nf;rfl
lemma z111 (K:Type*) [Field K] [NumberField K]
  {w₁:InfinitePlace K} (hw₁:w₁ ≠ w₀) {η a b:V} (hη0:0 < η) (hη1:η<=1) (hba:b - a=2*η) :
  volume (normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w =>
   if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc a b else Set.Icc (-η) (1+η))) :
   Set (mixedSpace K)) <=
   ENNReal.ofReal (2^nrRealPlaces K*π^nrComplexPlaces K*regulator K*(Module.finrank ℚ K:V)*((exp (Module.finrank ℚ K:V)/(Module.finrank ℚ K:V))*(2*η)*3^(Fintype.card (InfinitePlace K) - 1))):=by
 let d:ℕ:=Module.finrank ℚ K
 have hd_posR:(0:V) < (d:V):=ncp.mpr Module.finrank_pos
 let I:InfinitePlace K->Set V:=fun w =>
  if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc a b else Set.Icc (-η) (1+η)
 have hI:∀ w,MeasurableSet (I w):=fun w=>by
  dsimp [I];split_ifs <;> first | exact measurableSet_Iic | exact mIc
 change volume (normAtAllPlaces ⁻¹' (expMapBasis '' Set.univ.pi I):Set (mixedSpace K))<=_
 rw [z24 K I hI,z89 K I hI]
 dsimp only [I]
 rw [if_pos rfl]
 have hint:(∫⁻ t in Set.Iic η,ENNReal.ofReal (exp (t*(d:V))))<=ENNReal.ofReal (exp (d:V)/(d:V)):=by
  have hcomm:∀ t:V,t*(d:V)=(d:V)*t:=fun t=>mCm t (d:V)
  simp_rw [hcomm]
  rw [<-ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hd_posR η) (eOf fun _=>Real.exp_nonneg _),integral_exp_mul_Iic hd_posR η]
  exact oRl (ddr (eLe.mpr (by nlinarith)) hd_posR.le)
 have hprod_rest:(∏ w∈Finset.univ.erase (w₀:InfinitePlace K),volume (if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc a b else Set.Icc (-η) (1+η)))<=ENNReal.ofReal ((2*η)*3^(Fintype.card (InfinitePlace K) - 1)):=by
  have hw₁_mem:w₁∈Finset.univ.erase (w₀:InfinitePlace K):=mem_erase.mpr ⟨hw₁,mU _⟩
  rw [<-Finset.mul_prod_erase (Finset.univ.erase (w₀:InfinitePlace K)) _ hw₁_mem,if_neg hw₁,if_pos rfl,Real.volume_Icc,hba]
  have hrest:(∏ w∈(Finset.univ.erase (w₀:InfinitePlace K)).erase w₁,volume (if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc a b else Set.Icc (-η) (1+η)))<=ENNReal.ofReal (3^(Fintype.card (InfinitePlace K) - 1)):=by
   have hcongr:∀ w∈(Finset.univ.erase (w₀:InfinitePlace K)).erase w₁,volume (if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc a b else Set.Icc (-η) (1+η))=ENNReal.ofReal (1+2*η):=by
    intro w hw
    have hne1:w ≠ w₁:=Finset.ne_of_mem_erase hw
    have hne0:w ≠ w₀:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    rw [if_neg hne0,if_neg hne1,Real.volume_Icc];congr 1;ring
   rw [prod_congr rfl hcongr,pCt,<-oRp (by positivity)]
   refine oRl ?_
   have hcard_le:((Finset.univ.erase (w₀:InfinitePlace K)).erase w₁).card<=Fintype.card (InfinitePlace K) - 1:=by
    have:=cLc (Finset.erase_subset w₁ (Finset.univ.erase (w₀:InfinitePlace K)))
    simpa [card_erase_of_mem (mU (w₀:InfinitePlace K))] using this
   calc
    (1+2*η)^((Finset.univ.erase (w₀:InfinitePlace K)).erase w₁).card
     <= 3^((Finset.univ.erase (w₀:InfinitePlace K)).erase w₁).card:=pL (by positivity) (by linarith) _
    _<=3^(Fintype.card (InfinitePlace K) - 1):=pLr (by norm_num) hcard_le
  rw [oRm (by positivity:(0:V)<=2*η)]
  exact mll hrest zero_le
 have hstep:2^nrRealPlaces K*(NNReal.pi:ℝ≥0∞)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*(d:ℝ≥0∞)*((∫⁻ t in Set.Iic η,ENNReal.ofReal (exp (t*(d:V))))*∏ w∈Finset.univ.erase (w₀:InfinitePlace K),volume (if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc a b else Set.Icc (-η) (1+η)))<=2^nrRealPlaces K*(NNReal.pi:ℝ≥0∞)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*(d:ℝ≥0∞)*(ENNReal.ofReal (exp (d:V)/(d:V))*ENNReal.ofReal ((2*η)*3^(Fintype.card (InfinitePlace K) - 1))):=by
  gcongr
 refine hstep.trans ?_
 have hreg:=(regulator_pos K).le
 rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by simp,ENNReal.coe_nnreal_eq,NNReal.coe_real_pi,
  <- oRp (by positivity:(0:V)<=2),
  <- oRp (by positivity:(0:V)<=π),
  <- ENNReal.ofReal_natCast d,
  <- oRm (by positivity),<-oRm (by positivity),
  <- oRm (by positivity),<-oRm (by positivity),
  <- oRm (by positivity)]
 refine oRl ?_
 dsimp [d];ring_nf;rfl
lemma z2 (K:Type*) [Field K] [NumberField K]:∃ C:V,0 < C/\∀ ε:V,0 < ε->ε<=1->volume (Metric.cthickening ε (frontier (normLeOne K)))<=ENNReal.ofReal (C*sqrt ε):=by
 have hbdd_cl:Bornology.IsBounded (closure (normLeOne K)):=(isBounded_normLeOne K).closure
 obtain ⟨M₀,hM₀⟩:=isBounded_iff_forall_norm_le.mp hbdd_cl
 let M:V:=max M₀ 1+2
 have hM_pos:1<=M:=by dsimp [M];linarith [lmr M₀ 1]
 let L:=(completeBasis K).equivFunL
 let C_L:V:=‖L.toContinuousLinearMap‖+1
 have hCL_pos:0 < C_L:=by positivity
 let α:V:=8*C_L
 have hα_pos:0 < α:=by positivity
 let d:ℕ:=Module.finrank ℚ K
 have hd_posR:(0:V) < (d:V):=ncp.mpr Module.finrank_pos
 have hreg:=(regulator_pos K).le
 let BigBox:Set (mixedSpace K):=normAtAllPlaces ⁻¹' (Set.univ.pi fun _:InfinitePlace K=>Set.Icc 0 M)
 let C_big:V:=2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K*M^Fintype.card (InfinitePlace K)
 have hBigBox_vol:volume BigBox<=ENNReal.ofReal C_big:=by
  have h:=z48 K (by positivity:(0:V)<=M) (fun _=>M)
   (fun _=>by positivity) (fun _=>le_rfl)
  simpa [BigBox,C_big] using h
 let C_case1:V:=(Fintype.card (InfinitePlace K):V)*(2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K*(2*M^Fintype.card (InfinitePlace K)))
 let K_reg:V:=2^nrRealPlaces K*π^nrComplexPlaces K*regulator K*(d:V)
 let r_card:ℕ:=Fintype.card (InfinitePlace K) - 1
 let C_slab0:V:=K_reg*(2*exp (d:V)*3^r_card*α)
 let C_slab1:V:=K_reg*(2*(Fintype.card (InfinitePlace K):V)*(exp (d:V)/(d:V))*(2*α)*3^r_card)
 let C_total:V:=max (C_big*max 4 α) (C_case1+C_slab0+C_slab1)+1
 have hC_total_pos:0 < C_total:=by
  have:0<=C_big*max 4 α:=by positivity
  linarith [lml (C_big*max 4 α) (C_case1+C_slab0+C_slab1)]
 refine ⟨C_total,hC_total_pos,?_⟩
 intro ε hε_pos hε_le1
 let δ:V:=sqrt ε
 have hδ_pos:0 < δ:=sqrt_pos.mpr hε_pos
 have hδ_le1:δ<=1:=Real.sqrt_le_one.mpr hε_le1
 have hδ_sq:δ^2=ε:=sq_sqrt hε_pos.le
 have hex_y:∀ x∈Metric.cthickening ε (frontier (normLeOne K)),∃ y∈frontier (normLeOne K),‖x - y‖ < 2*ε:=by
  intro x hx
  have hfr_ne:(frontier (normLeOne K)).Nonempty:=by
   by_contra hempty
   rw [Set.not_nonempty_iff_eq_empty] at hempty
   rw [hempty,Metric.cthickening_empty] at hx
   exact hx
  have hinf_le:Metric.infDist x (frontier (normLeOne K))<=ε:=by
   rw [Metric.infDist_eq_iInf]
   have hle:=Metric.mem_cthickening_iff.mp hx
   have htoReal:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
   rw [ENNReal.toReal_ofReal hε_pos.le] at htoReal
   rwa [<-Metric.infDist_eq_iInf]
  obtain ⟨y,hy,hdist⟩:=(Metric.infDist_lt_iff hfr_ne).mp (by linarith:Metric.infDist x (frontier (normLeOne K)) < 2*ε)
  exact ⟨y,hy,by rwa [dist_eq_norm] at hdist⟩
 have hsub_Big:Metric.cthickening ε (frontier (normLeOne K)) ⊆ BigBox:=by
  intro x hx
  obtain ⟨y,hy_fr,hdist⟩:=hex_y x hx
  have hy_norm:‖y‖<=M₀:=hM₀ y (frontier_subset_closure hy_fr)
  have hx_norm:‖x‖<=M:=by
   calc
    ‖x‖=‖y+(x - y)‖:=by abel_nf
    _<=‖y‖+‖x - y‖:=norm_add_le _ _
    _<=M:=by dsimp [M];linarith [lml M₀ 1]
  intro w _
  refine ⟨normAtPlace_nonneg w x,?_⟩
  calc
   normAtPlace w x<=‖x‖:=by
     rw [norm_eq_sup'_normAtPlace]
     exact Finset.le_sup' (fun w'=>normAtPlace w' x) (mU w)
   _<=M:=hx_norm
 by_cases hregime:4*ε > δ\/α*δ > 1
 .
  have hmax_pos:0 < max 4 α:=lTl (by norm_num) (lml 4 α)
  have hδ_ge:1<=max 4 α*δ:=by
   rcases hregime with h1 | h2
   .
    have h4:1<=4*δ:=by nlinarith [hδ_sq]
    have:4*δ<=max 4 α*δ:=mlr (lml 4 α) hδ_pos.le
    linarith
   .
    have:α*δ<=max 4 α*δ:=mlr (lmr 4 α) hδ_pos.le
    linarith
  have hBig_le:C_big<=C_total*δ:=by
   have h1:C_big*max 4 α<=C_total:=by
    linarith [lml (C_big*max 4 α) (C_case1+C_slab0+C_slab1)]
   calc
    C_big=C_big*1:=(mul_one _).symm
    _<=C_big*(max 4 α*δ):=mll hδ_ge (by positivity)
    _=(C_big*max 4 α)*δ:=by ring
    _<=C_total*δ:=mlr h1 hδ_pos.le
  exact (measure_mono hsub_Big).trans (hBigBox_vol.trans (oRl hBig_le))
 push Not at hregime
 obtain ⟨h4ε,hη_le1⟩:=hregime
 let η:V:=α*δ
 have hη_pos:0 < η:=mul_pos hα_pos hδ_pos
 let Box1 (w:InfinitePlace K):Set (mixedSpace K):=normAtAllPlaces ⁻¹' (Set.univ.pi fun w'=>Set.Icc 0 (if w'=w then 2*δ else M))
 let Slab0:Set (mixedSpace K):=normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w =>
   if w=w₀ then Set.Icc (-η) η else Set.Icc (-η) (1+η)))
 let SlabL (w₁:InfinitePlace K):Set (mixedSpace K):=normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w =>
   if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc (-η) η else Set.Icc (-η) (1+η)))
 let SlabR (w₁:InfinitePlace K):Set (mixedSpace K):=normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w =>
   if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc (1 - η) (1+η) else Set.Icc (-η) (1+η)))
 have hcover:Metric.cthickening ε (frontier (normLeOne K)) ⊆
   (⋃ w:InfinitePlace K,Box1 w) ∪ Slab0 ∪
   (⋃ w₁:{w:InfinitePlace K // w ≠ w₀},SlabL w₁.1) ∪
   (⋃ w₁:{w:InfinitePlace K // w ≠ w₀},SlabR w₁.1):=by
  intro x hx
  have hx_Big:x∈BigBox:=hsub_Big hx
  by_cases hcase1:∃ w:InfinitePlace K,normAtPlace w x<=2*δ
  .
   obtain ⟨w,hw⟩:=hcase1
   left;left;left
   refine Set.mem_iUnion.mpr ⟨w,?_⟩
   intro w' _
   dsimp only
   split_ifs with hww'
   . subst hww';exact ⟨normAtPlace_nonneg w' x,hw⟩
   . exact hx_Big w' (Set.mem_univ _)
  .
   push Not at hcase1
   obtain ⟨y,hy_fr,hdist⟩:=hex_y x hx
   have hy_gt:∀ w:InfinitePlace K,δ < normAtPlace w y:=by
    intro w
    have hdiff:=(z78 K w x y).trans hdist.le
    have hsub:=(le_abs_self (normAtPlace w x - normAtPlace w y)).trans hdiff
    linarith [hcase1 w]
   have hx_pos:∀ w,0 < normAtAllPlaces x w:=fun w=>lt_trans (by positivity) (hcase1 w)
   have hy_pos:∀ w,0 < normAtAllPlaces y w:=fun w=>lt_trans hδ_pos (hy_gt w)
   let u:realSpace K:=expMapBasis.symm (normAtAllPlaces x)
   let v:realSpace K:=expMapBasis.symm (normAtAllPlaces y)
   have hu_eq:expMapBasis u=normAtAllPlaces x:=expMapBasis.right_inv (Set.mem_univ_pi.mpr hx_pos)
   have hv_eq:expMapBasis v=normAtAllPlaces y:=expMapBasis.right_inv (Set.mem_univ_pi.mpr hy_pos)
   have hv_cl:v∈closure (paramSet K):=by
    have hy_comp:normAtAllPlaces y∈compactSet K:=closure_normLeOne_subset K (frontier_subset_closure hy_fr)
    have hy_ne0:normAtAllPlaces y ≠ 0:=fun h0=>by
     have:=hy_pos w₀;rw [h0] at this;exact lt_irrefl 0 this
    obtain ⟨v',hv',hv'eq⟩:=compactSet_eq_union_aux₁ hy_ne0 hy_comp
    have:v'=v:=(injective_expMapBasis K) (hv'eq.trans hv_eq.symm)
    rwa [<-this]
   have hv_not_int:v ∉ interior (paramSet K):=fun hv_int =>
    hy_fr.2 (subset_interior_normLeOne K ⟨v,hv_int,hv_eq⟩)
   have huv_bound:∀ w:InfinitePlace K,|u w - v w| <= η:=by
    have hu_def:u=L.toContinuousLinearMap (expMap.symm (normAtAllPlaces x)):=rfl
    have hv_def:v=L.toContinuousLinearMap (expMap.symm (normAtAllPlaces y)):=rfl
    have hexp_diff:‖expMap.symm (normAtAllPlaces x) - expMap.symm (normAtAllPlaces y)‖<=4*δ:=by
     rw [pi_norm_le_iff_of_nonneg (by positivity)]
     intro w
     simp only [Pi.sub_apply,expMap_symm_apply,normAtAllPlaces_apply,rNa,<-mul_sub]
     rw [abs_mul,aOn (cn _)]
     have hmult_le:(w.mult:V)<=2:=by
      unfold InfinitePlace.mult;split_ifs <;> norm_num
     have hlog:|log (normAtPlace w x) - log (normAtPlace w y)| <=
       |normAtPlace w x - normAtPlace w y| / δ :=
      z101 hδ_pos (by linarith [hcase1 w]) (hy_gt w).le
     have hdiff:|normAtPlace w x - normAtPlace w y| <= 2*ε:=(z78 K w x y).trans hdist.le
     have hstep:|log (normAtPlace w x) - log (normAtPlace w y)| <= 2*δ:=by
      calc
       |log (normAtPlace w x) - log (normAtPlace w y)|
        <= (2*ε)/δ:=hlog.trans (ddr hdiff hδ_pos.le)
       _<=2*δ:=by rw [div_le_iff₀ hδ_pos];nlinarith [hδ_sq]
     nlinarith
    have hnorm_uv:‖u - v‖<=η:=by
     rw [hu_def,hv_def,<-map_sub]
     calc
      ‖L.toContinuousLinearMap (expMap.symm (normAtAllPlaces x) - expMap.symm (normAtAllPlaces y))‖
       <= ‖L.toContinuousLinearMap‖*‖expMap.symm (normAtAllPlaces x) - expMap.symm (normAtAllPlaces y)‖:=L.toContinuousLinearMap.le_opNorm _
      _<=C_L*(4*δ):=mLm (by linarith) hexp_diff (norm_nonneg _) hCL_pos.le
      _<=η:=by dsimp [η,α];nlinarith
    intro w
    calc
     |u w - v w| = ‖(u - v) w‖:=by simp [rNa]
     _<=‖u - v‖:=norm_le_pi_norm (u - v) w
     _<=η:=hnorm_uv
   rw [closure_paramSet,Set.mem_univ_pi] at hv_cl
   rw [interior_paramSet,Set.mem_univ_pi] at hv_not_int
   have hv0:v w₀<=0:=by simpa using hv_cl w₀
   have hvw:∀ w,w ≠ w₀->0<=v w/\v w<=1:=fun w hw=>by simpa [hw] using hv_cl w
   have hu0:u w₀<=η:=by linarith [(aLe.mp (huv_bound w₀)).2]
   have huw:∀ w,w ≠ w₀->-η<=u w/\u w<=1+η:=fun w hw=>by
    have h1:=aLe.mp (huv_bound w);have h2:=hvw w hw;constructor <;> linarith
   push Not at hv_not_int
   obtain ⟨w₁,hw₁⟩:=hv_not_int
   by_cases hw₁_eq:w₁=w₀
   .
    subst hw₁_eq
    simp only [↓reduceIte,Set.mem_Iio,not_lt] at hw₁
    have hv0_eq:v w₀=0:=le_antisymm hv0 hw₁
    left;left;right
    refine ⟨u,?_,hu_eq⟩
    intro w _;dsimp only
    split_ifs with hww₀
    .
     subst hww₀
     have:=aLe.mp (huv_bound w₀);rw [hv0_eq,sub_zero] at this;exact this
    . exact huw w hww₀
   .
    simp only [hw₁_eq,↓reduceIte,Set.mem_Ioo,not_and_or,not_lt] at hw₁
    rcases hw₁ with hle0 | hge1
    .
     have hv1_eq:v w₁=0:=le_antisymm hle0 (hvw w₁ hw₁_eq).1
     left;right
     refine Set.mem_iUnion.mpr ⟨⟨w₁,hw₁_eq⟩,⟨u,?_,hu_eq⟩⟩
     intro w _;dsimp only
     split_ifs with h1 h2
     . subst h1;exact hu0
     .
      subst h2
      have:=aLe.mp (huv_bound w);rw [hv1_eq,sub_zero] at this;exact this
     . exact huw w h1
    .
     have hv1_eq:v w₁=1:=le_antisymm (hvw w₁ hw₁_eq).2 hge1
     right
     refine Set.mem_iUnion.mpr ⟨⟨w₁,hw₁_eq⟩,⟨u,?_,hu_eq⟩⟩
     intro w _;dsimp only
     split_ifs with h1 h2
     . subst h1;exact hu0
     .
      subst h2
      have:=aLe.mp (huv_bound w);rw [hv1_eq] at this;constructor <;> linarith
     . exact huw w h1
 have hvol_Box1:∀ w:InfinitePlace K,volume (Box1 w)<=ENNReal.ofReal (2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K*(2*M^Fintype.card (InfinitePlace K))*δ):=by
  intro w
  have h2δ_le_M:2*δ<=M:=by dsimp [M];linarith [lmr M₀ 1]
  have h:=z48 K (by positivity:(0:V)<=M)
   (fun w'=>if w'=w then 2*δ else M)
   (fun w'=>by split_ifs <;> positivity)
   (fun w'=>by split_ifs <;> linarith)
  refine h.trans (oRl ?_)
  have hprod:(∏ w':InfinitePlace K,if w'=w then 2*δ else M)<=2*M^Fintype.card (InfinitePlace K)*δ:=by
   rw [<-Finset.mul_prod_erase Finset.univ _ (mU w),if_pos rfl]
   have hcongr:∀ w'∈Finset.univ.erase w,(if w'=w then 2*δ else M)=M:=fun w' hw'=>if_neg (Finset.ne_of_mem_erase hw')
   rw [prod_congr rfl hcongr,pCt,card_erase_of_mem (mU w),Finset.card_univ]
   have hpow:M^(Fintype.card (InfinitePlace K) - 1)<=M^Fintype.card (InfinitePlace K):=pLr hM_pos (Nat.sub_le _ _)
   nlinarith
  have hc:0<=2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K:=by positivity
  nlinarith [mll hprod hc]
 have hvol_Slab0:volume Slab0<=ENNReal.ofReal (C_slab0*δ):=by
  refine (z113 K hη_pos hη_le1).trans (oRl ?_)
  dsimp [C_slab0,K_reg,r_card,d,η];ring_nf;rfl
 have hvol_SlabLR:∀ (w₁:InfinitePlace K) (a b:V),w₁ ≠ w₀->b - a=2*η->volume (normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w =>
    if w=w₀ then Set.Iic η else if w=w₁ then Set.Icc a b else Set.Icc (-η) (1+η))) :
    Set (mixedSpace K)) <=
   ENNReal.ofReal (K_reg*((exp (d:V)/(d:V))*(2*η)*3^r_card)):=by
  intro w₁ a b hw₁ hba
  refine (z111 K hw₁ hη_pos hη_le1 hba).trans (oRl ?_)
  dsimp [K_reg,r_card,d];rfl
 have hvol_union1:volume (⋃ w:InfinitePlace K,Box1 w)<=ENNReal.ofReal (C_case1*δ):=by
  calc
   volume (⋃ w:InfinitePlace K,Box1 w)
    <= ∑' w:InfinitePlace K,volume (Box1 w):=measure_iUnion_le _
   _=∑ w:InfinitePlace K,volume (Box1 w):=tsum_fintype _
   _<=∑ _w:InfinitePlace K,ENNReal.ofReal (2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K*(2*M^Fintype.card (InfinitePlace K))*δ):=sls fun w _=>hvol_Box1 w
   _=ENNReal.ofReal (C_case1*δ):=by
     rw [sCt,Finset.card_univ,nSm,
      <- ENNReal.ofReal_natCast,<-oRm (cn _)]
     congr 1;dsimp [C_case1];ring
 have hvol_unionLR:∀ (S:{w:InfinitePlace K // w ≠ w₀}->Set (mixedSpace K)),(∀ w₁,volume (S w₁)<=ENNReal.ofReal (K_reg*((exp (d:V)/(d:V))*(2*η)*3^r_card)))->volume (⋃ w₁,S w₁)<=ENNReal.ofReal (C_slab1/2*δ):=by
  intro S hS
  calc
   volume (⋃ w₁,S w₁)
    <= ∑' w₁,volume (S w₁):=measure_iUnion_le _
   _=∑ w₁,volume (S w₁):=tsum_fintype _
   _<=∑ _w₁:{w:InfinitePlace K // w ≠ w₀},ENNReal.ofReal (K_reg*((exp (d:V)/(d:V))*(2*η)*3^r_card)):=sls fun w₁ _=>hS w₁
   _<=ENNReal.ofReal (C_slab1/2*δ):=by
     rw [sCt,Finset.card_univ,nSm,
      <- ENNReal.ofReal_natCast,<-oRm (cn _)]
     refine oRl ?_
     have hcard_le:(Fintype.card {w:InfinitePlace K // w ≠ w₀}:V)<=(Fintype.card (InfinitePlace K):V):=by exact_mod_cast Fintype.card_subtype_le _
     have hcoeff:0<=K_reg*((exp (d:V)/(d:V))*(2*(α*δ))*3^r_card):=by positivity
     have hmul:=mlr hcard_le hcoeff
     dsimp [C_slab1,η] at hmul ⊢
     linarith
 have hvol_L:=hvol_unionLR (fun w₁=>SlabL w₁.1) fun w₁=>hvol_SlabLR w₁.1 (-η) η w₁.2 (by ring)
 have hvol_R:=hvol_unionLR (fun w₁=>SlabR w₁.1) fun w₁=>hvol_SlabLR w₁.1 (1 - η) (1+η) w₁.2 (by ring)
 calc
  volume (Metric.cthickening ε (frontier (normLeOne K)))
   <= volume ((⋃ w,Box1 w) ∪ Slab0 ∪ (⋃ w₁:{w // w ≠ w₀},SlabL w₁.1) ∪ (⋃ w₁:{w // w ≠ w₀},SlabR w₁.1)):=measure_mono hcover
  _<=volume (⋃ w,Box1 w)+volume Slab0+volume (⋃ w₁:{w // w ≠ w₀},SlabL w₁.1)+volume (⋃ w₁:{w // w ≠ w₀},SlabR w₁.1):=by
    refine (measure_union_le _ _).trans (aLa ?_ le_rfl)
    refine (measure_union_le _ _).trans (aLa ?_ le_rfl)
    exact measure_union_le _ _
  _<=ENNReal.ofReal (C_case1*δ)+ENNReal.ofReal (C_slab0*δ)+ENNReal.ofReal (C_slab1/2*δ)+ENNReal.ofReal (C_slab1/2*δ):=aLa (aLa (aLa hvol_union1 hvol_Slab0) hvol_L) hvol_R
  _=ENNReal.ofReal ((C_case1+C_slab0+C_slab1)*δ):=by
    have hC1_nn:0<=C_case1*δ:=by positivity
    have hCS0_nn:0<=C_slab0*δ:=by positivity
    have hCS1_nn:0<=C_slab1/2*δ:=by positivity
    rw [<-ENNReal.ofReal_add hC1_nn hCS0_nn,
     <- ENNReal.ofReal_add (add_nonneg hC1_nn hCS0_nn) hCS1_nn,
     <- ENNReal.ofReal_add (add_nonneg (add_nonneg hC1_nn hCS0_nn) hCS1_nn) hCS1_nn]
    congr 1;ring
  _<=ENNReal.ofReal (C_total*δ):=by
    refine oRl (mlr ?_ hδ_pos.le)
    linarith [lmr (C_big*max 4 α) (C_case1+C_slab0+C_slab1)]
end
section
open scoped BigOperators Classical Pointwise Real NNReal ENNReal nonZeroDivisors
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units
lemma z131 {E:Type*} [NormedAddCommGroup E] [NormedSpace V E]
  {S:Set E} {x z:E} (hx:x∈S) (hz:z ∉ S) :
  ∃ p∈frontier S,‖z - p‖<=‖z - x‖/\‖x - p‖<=‖z - x‖:=by
 let A:Set V:={t | t∈Set.Icc (0:V) 1/\x+t • (z - x)∈S}
 have h0_mem:(0:V)∈A:=⟨⟨le_rfl,zero_le_one⟩,by simpa using hx⟩
 have hA_ne:A.Nonempty:=⟨0,h0_mem⟩
 have hA_bdd:BddAbove A:=⟨1,fun t ht=>ht.1.2⟩
 let t₀:V:=sSup A
 have ht₀_ge0:0<=t₀:=le_csSup hA_bdd h0_mem
 have ht₀_le1:t₀<=1:=csSup_le hA_ne fun t ht=>ht.1.2
 let p:E:=x+t₀ • (z - x)
 have hp_cl:p∈closure S:=by
  rcases eq_or_lt_of_le ht₀_ge0 with ht0 | ht0_pos
  .
   have hp_eq:p=x:=by dsimp [p];rw [<-ht0,zero_smul,add_zero]
   rw [hp_eq]
   exact subset_closure hx
  .
   rw [Metric.mem_closure_iff]
   intro ε hε
   let δ:V:=ε/(‖z - x‖+1)
   have hδ_pos:0 < δ:=div_pos hε (by positivity)
   obtain ⟨t,htA,ht_gt⟩:=exists_lt_of_lt_csSup hA_ne (show t₀ - δ < t₀ by linarith)
   have ht_le:t<=t₀:=le_csSup hA_bdd htA
   refine ⟨x+t • (z - x),htA.2,?_⟩
   rw [dist_eq_norm]
   have hdiff:p - (x+t • (z - x))=(t₀ - t) • (z - x):=by
    dsimp [p];rw [sub_smul];abel
   rw [hdiff,_root_.norm_smul,rNa,aOn (sNn.mpr ht_le)]
   have hsub_lt:t₀ - t < δ:=by linarith
   calc
    (t₀ - t)*‖z - x‖<=δ*‖z - x‖ :=
      mlr hsub_lt.le (norm_nonneg _)
    _ < δ*(‖z - x‖+1):=mul_lt_mul_of_pos_left (by linarith) hδ_pos
    _=ε:=div_mul_cancel₀ ε (by positivity)
 have hp_not_int:p ∉ interior S:=by
  intro hp_int
  have hp_mem:p∈S:=interior_subset hp_int
  have ht₀_lt1:t₀ < 1:=by
   rcases eq_or_lt_of_le ht₀_le1 with h1 | hlt
   .
    exfalso
    have hp_eq:p=z:=by dsimp [p];rw [h1,one_smul];abel
    exact hz (hp_eq ▸ hp_mem)
   . exact hlt
  obtain ⟨r,hr_pos,hr_ball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
  let δ:V:=min ((1 - t₀)/2) (r/(2*(‖z - x‖+1)))
  have hδ_pos:0 < δ:=lt_min (by linarith) (div_pos hr_pos (by positivity))
  let t₁:V:=t₀+δ
  have ht₁_mem:t₁∈A:=by
   refine ⟨⟨by linarith,by linarith [min_le_left ((1 - t₀)/2) (r/(2*(‖z - x‖+1)))]⟩,?_⟩
   apply hr_ball
   rw [Metric.mem_ball,dist_eq_norm]
   have hdiff:(x+t₁ • (z - x)) - p=δ • (z - x):=by
    dsimp [p,t₁];rw [add_smul];abel
   rw [hdiff,_root_.norm_smul,rNa,aOn hδ_pos.le]
   have hδ_le:δ<=r/(2*(‖z - x‖+1)):=min_le_right _ _
   calc
    δ*‖z - x‖<=(r/(2*(‖z - x‖+1)))*‖z - x‖ :=
      mlr hδ_le (norm_nonneg _)
    _ < (r/(2*(‖z - x‖+1)))*(2*(‖z - x‖+1)) :=
      mul_lt_mul_of_pos_left (by linarith [norm_nonneg (z - x)]) (div_pos hr_pos (by positivity))
    _=r:=div_mul_cancel₀ r (by positivity)
  have ht₁_le:t₁<=t₀:=le_csSup hA_bdd ht₁_mem
  linarith
 refine ⟨p,⟨hp_cl,hp_not_int⟩,?_,?_⟩
 .
  have h1:z - p=(1 - t₀) • (z - x):=by dsimp [p];rw [sub_smul,one_smul];abel
  rw [h1,_root_.norm_smul,rNa,aOn (sNn.mpr ht₀_le1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
 .
  have h2:x - p=(-t₀) • (z - x):=by dsimp [p];rw [neg_smul];abel
  rw [h2,_root_.norm_smul,rNa,abs_neg,aOn ht₀_ge0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le1
lemma z65 {E:Type*} [NormedAddCommGroup E] [NormedSpace V E]
  {r R:V} (hr:0 < r) (hR:0<=R) (A:Set E) :
  Metric.cthickening R (r • A) ⊆ r • Metric.cthickening (R/r) A:=by
 intro z hz
 rcases A.eq_empty_or_nonempty with rfl | hA_ne
 . simp [Metric.cthickening_empty] at hz
 rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
 rw [Metric.mem_cthickening_iff] at hz ⊢
 have hinf_le:Metric.infDist z (r • A)<=R:=by
  rw [Metric.infDist,<-ENNReal.toReal_ofReal hR]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
 have hinf_inv:Metric.infDist (r⁻¹ • z) A<=R/r:=by
  refine le_of_forall_pos_lt_add fun δ hδ=>?_
  have hrA_ne:(r • A).Nonempty:=hA_ne.smul_set
  have hlt:Metric.infDist z (r • A) < R+r*δ:=by nlinarith
  obtain ⟨w,hw,hdist⟩:=(Metric.infDist_lt_iff hrA_ne).mp hlt
  obtain ⟨y,hy,rfl⟩:=Set.mem_smul_set.mp hw
  have hdist_inv:dist (r⁻¹ • z) y < R/r+δ:=by
   rw [dist_eq_norm] at hdist ⊢
   have heq:r⁻¹ • z - y=r⁻¹ • (z - r • y):=by
    rw [smul_sub,inv_smul_smul₀ hr.ne']
   rw [heq,_root_.norm_smul,rNa,aOn (inv_nonneg.mpr hr.le)]
   calc
    r⁻¹*‖z - r • y‖ < r⁻¹*(R+r*δ):=mul_lt_mul_of_pos_left hdist (inv_pos.mpr hr)
    _=R/r+δ:=by field_simp [hr.ne']
  exact lLt (Metric.infDist_le_dist_of_mem hy) hdist_inv
 have hne_top:Metric.infEDist (r⁻¹ • z) A ≠ ⊤:=Metric.infEDist_ne_top hA_ne
 rw [<-ENNReal.ofReal_toReal hne_top]
 exact oRl (by simpa [Metric.infDist] using hinf_inv)
lemma z18 (K:Type*) [Field K] [NumberField K] (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (hthick:∃ C:V,0 < C/\∀ ε:V,0 < ε->ε<=1->volume (Metric.cthickening ε (frontier (normLeOne K)))<=ENNReal.ofReal (C*Real.sqrt ε)):∃ C_err:V,0 < C_err/\∀ t:V,1<=t ->
   |(Nat.card ({x:mixedSpace K | x∈fundamentalCone K/\mixedEmbedding.norm x<=t} ∩ (mixedEmbedding.idealLattice K I:Set (mixedSpace K)):Set (mixedSpace K)):V) - (volume.real (normLeOne K)/ZLattice.covolume (mixedEmbedding.idealLattice K I) volume)*t| <= C_err*t^(1 - 1/(2*(Module.finrank ℚ K:V))):=by
 obtain ⟨C₀,hC₀_pos,hC₀⟩:=hthick
 let d:ℕ:=Module.finrank ℚ K
 have hd_pos:0 < d:=Module.finrank_pos
 have hd_posR:(0:V) < (d:V):=ncp.mpr hd_pos
 have hd_neR:(d:V) ≠ 0:=hd_posR.ne'
 have hexp_nn:0<=1 - 1/(2*(d:V)):=by
  have h1:(1:V)<=(d:V):=by exact_mod_cast hd_pos
  have h2:1/(2*(d:V))<=1/2:=by
   rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  linarith
 let L:Submodule ℤ (mixedSpace K):=mixedEmbedding.idealLattice K I
 let b:=fractionalIdealLatticeBasis K I
 have hspan:Submodule.span ℤ (Set.range b)=L:=span_idealLatticeBasis K I
 let F:Set (mixedSpace K):=ZSpan.fundamentalDomain b
 have hFD:IsAddFundamentalDomain L F volume:=fundamentalDomain_idealLattice K I
 have hcovol_pos:0 < ZLattice.covolume L volume:=ZLattice.covolume_pos L volume
 have hvolF_lt:volume F < ⊤:=(ZSpan.fundamentalDomain_isBounded b).measure_lt_top
 have hvolF_eq:volume F=ENNReal.ofReal (ZLattice.covolume L volume):=by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hFD,measureReal_def,ENNReal.ofReal_toReal hvolF_lt.ne]
 have hvol1_lt:volume (normLeOne K) < ⊤:=(isBounded_normLeOne K).measure_lt_top
 let R:V:=(∑ i,‖b i‖)+1
 have hR_ge1:1<=R:=by
  dsimp [R]
  have:0<=∑ i,‖b i‖:=sN fun i _=>norm_nonneg _
  linarith
 have hR_pos:0 < R:=lTl zero_lt_one hR_ge1
 have hF_norm:∀ y∈F,‖y‖<=R:=by
  intro y hy
  have h1:‖y‖<=∑ i,‖b i‖:=by
   rw [<-ZSpan.fract_eq_self.mpr hy]
   exact ZSpan.norm_fract_le b y
  dsimp [R];linarith
 let S (t:V):Set (mixedSpace K):={x | x∈fundamentalCone K/\mixedEmbedding.norm x<=t}
 have hS_eq:∀ t:V,0 < t->S t=(t^((1:V)/(d:V))) • normLeOne K:=by
  intro t ht
  let r:V:=t^((1:V)/(d:V))
  have hr_pos:0 < r:=rp ht _
  have hr_pow:r^d=t:=by
   dsimp [r]
   rw [<-rnc,<-rmul ht.le,oDm hd_neR,rp1]
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne']
  simp only [S,normLeOne,Set.mem_inter_iff,Set.mem_ofPred_eq,fundamentalCone.smul_mem_iff_mem (inv_ne_zero hr_pos.ne'),mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr hr_pos),inv_pow]
  constructor
  .
   rintro ⟨h1,h2⟩
   refine ⟨h1,?_⟩
   change (r^d)⁻¹*mixedEmbedding.norm x<=1
   rw [hr_pow,inv_mul_le_iff₀ ht,mul_one];exact h2
  .
   rintro ⟨h1,h2⟩
   refine ⟨h1,?_⟩
   change (r^d)⁻¹*mixedEmbedding.norm x<=1 at h2
   rwa [hr_pow,inv_mul_le_iff₀ ht,mul_one] at h2
 have hS_bdd:∀ t:V,0 < t->Bornology.IsBounded (S t):=by
  intro t ht
  rw [hS_eq t ht]
  obtain ⟨M,hM⟩:=isBounded_iff_forall_norm_le.mp (isBounded_normLeOne K)
  refine isBounded_iff_forall_norm_le.mpr ⟨(t^((1:V)/(d:V)))*max M 0,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [_root_.norm_smul,rNa,abs_of_pos (rp ht _)]
  exact mll ((hM y hy).trans (lml _ _))
   (rp ht _).le
 have hfin:∀ t:V,0 < t->(S t ∩ (L:Set (mixedSpace K))).Finite:=by
  intro t ht
  rw [<-hspan]
  exact ZSpan.setFinite_inter b (hS_bdd t ht)
 have hlarge:∀ t:V,R^d<=t ->
   |(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*t| <= (C₀*Real.sqrt R/ZLattice.covolume L volume)*t^(1 - 1/(2*(d:V))):=by
  intro t ht_ge
  have ht_pos:0 < t:=lTl (pow_pos hR_pos d) ht_ge
  let r:V:=t^((1:V)/(d:V))
  have hr_pos:0 < r:=rp ht_pos _
  have hr_pow:r^d=t:=by
   dsimp [r]
   rw [<-rnc,<-rmul ht_pos.le,oDm hd_neR,rp1]
  have hR_le_r:R<=r:=by
   have h1:(R^d:V)^((1:V)/(d:V))<=r :=
    rle (pNn hR_pos.le d) ht_ge (by positivity)
   rw [<-rnc,<-rmul hR_pos.le,mul_one_div_cancel hd_neR,rp1] at h1
   exact h1
  let A:Finset (mixedSpace K):=(hfin t ht_pos).toFinset
  have hA_card:(A.card:V)=(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V):=by
   congr 1
   rw [nCe,Set.ncard_eq_toFinset_card _ (hfin t ht_pos)]
  have hA_mem:∀ x,x∈A ↔ x∈S t/\x∈L:=by
   intro x;simp [A,Set.mem_inter_iff]
  let U:Set (mixedSpace K):=⋃ x∈A,x +ᵥ F
  let T:Set (mixedSpace K):=Metric.cthickening R (frontier (S t))
  have hvol_St:volume (S t)=ENNReal.ofReal (volume.real (normLeOne K)*t):=by
   rw [hS_eq t ht_pos,Measure.addHaar_smul_of_nonneg volume hr_pos.le,mixedEmbedding.finrank]
   change ENNReal.ofReal (r^d)*volume (normLeOne K)=_
   rw [hr_pow,<-ENNReal.ofReal_toReal hvol1_lt.ne,<-oRm ht_pos.le,mCm]
   rfl
  have hdisj:Set.PairwiseDisjoint (A:Set (mixedSpace K)) (fun x=>x +ᵥ F):=by
   intro x₁ hx₁ x₂ hx₂ hne
   dsimp only [Function.onFun]
   rw [Set.disjoint_left]
   intro z hz₁ hz₂
   have hx₁L:x₁∈Submodule.span ℤ (Set.range b):=hspan ▸ ((hA_mem x₁).mp hx₁).2
   have hx₂L:x₂∈Submodule.span ℤ (Set.range b):=hspan ▸ ((hA_mem x₂).mp hx₂).2
   obtain ⟨y₁,hy₁,rfl⟩:=Set.mem_vadd_set.mp hz₁
   obtain ⟨y₂,hy₂,heq⟩:=Set.mem_vadd_set.mp hz₂
   have h1:(⟨-x₁,neg_mem hx₁L⟩:Submodule.span ℤ (Set.range b)) +ᵥ (x₁ +ᵥ y₁)∈F:=by
    change (-x₁)+(x₁+y₁)∈F
    simpa [neg_add_cancel_left] using hy₁
   have h2:(⟨-x₂,neg_mem hx₂L⟩:Submodule.span ℤ (Set.range b)) +ᵥ (x₁ +ᵥ y₁)∈F:=by
    change (-x₂)+(x₁+y₁)∈F
    rw [vadd_eq_add,vadd_eq_add] at heq
    rw [<-heq]
    simpa [neg_add_cancel_left] using hy₂
   have huniq:=(ZSpan.exist_unique_vadd_mem_fundamentalDomain b (x₁ +ᵥ y₁)).unique h1 h2
   have hneg:-x₁=-x₂:=congrArg Subtype.val huniq
   exact hne (neg_injective hneg)
  have hvol_U:volume U=ENNReal.ofReal ((A.card:V)*ZLattice.covolume L volume):=by
   dsimp [U]
   rw [MeasureTheory.measure_biUnion_finset hdisj (fun x _=>(ZSpan.fundamentalDomain_measurableSet b).const_vadd x)]
   have htrans:∀ x∈A,volume (x +ᵥ F)=volume F:=fun x _=>measure_vadd volume x F
   rw [sc rfl htrans,sCt,nSm,hvolF_eq,
    <- ENNReal.ofReal_natCast,<-oRm (cn _)]
  have hvol_T:volume T<=ENNReal.ofReal (C₀*Real.sqrt R*t^(1 - 1/(2*(d:V)))):=by
   have hfr:frontier (S t)=r • frontier (normLeOne K):=by
    rw [hS_eq t ht_pos]
    exact (Homeomorph.smulOfNeZero r hr_pos.ne').image_frontier (normLeOne K) |>.symm
   have hsub_T:T ⊆ r • Metric.cthickening (R/r) (frontier (normLeOne K)):=by
    dsimp [T];rw [hfr]
    exact z65 hr_pos hR_pos.le (frontier (normLeOne K))
   have hε_pos:0 < R/r:=div_pos hR_pos hr_pos
   have hε_le1:R/r<=1:=(div_le_one hr_pos).mpr hR_le_r
   calc
    volume T
     <= volume (r • Metric.cthickening (R/r) (frontier (normLeOne K))):=measure_mono hsub_T
    _=ENNReal.ofReal (r^d)*volume (Metric.cthickening (R/r) (frontier (normLeOne K))):=by
      rw [Measure.addHaar_smul_of_nonneg volume hr_pos.le,mixedEmbedding.finrank]
    _<=ENNReal.ofReal t*ENNReal.ofReal (C₀*Real.sqrt (R/r)):=by
      rw [hr_pow]
      exact mll (hC₀ (R/r) hε_pos hε_le1) zero_le
    _=ENNReal.ofReal (t*(C₀*Real.sqrt (R/r))):=by
      rw [<-oRm ht_pos.le]
    _=ENNReal.ofReal (C₀*Real.sqrt R*t^(1 - 1/(2*(d:V)))):=by
      congr 1
      rw [Real.sqrt_div hR_pos.le]
      have hsqrt_r:Real.sqrt r=t^(1/(2*(d:V))):=by
       rw [Real.sqrt_eq_rpow]
       dsimp [r]
       rw [<-rmul ht_pos.le]
       congr 1;ring
      have hpow_div:t/t^(1/(2*(d:V)))=t^(1 - 1/(2*(d:V))):=by
       rw [Real.rpow_sub ht_pos,rp1]
      rw [hsqrt_r,<-hpow_div];ring
  have hSt_sub:S t ⊆ U ∪ T:=by
   intro z hz
   by_cases hzU:z∈U
   . exact Or.inl hzU
   .
    right
    let x:mixedSpace K:=(ZSpan.floor b z:mixedSpace K)
    have hxL:x∈L:=hspan ▸ (ZSpan.floor b z).2
    let y:mixedSpace K:=ZSpan.fract b z
    have hyF:y∈F:=ZSpan.fract_mem_fundamentalDomain b z
    have hzy:z=x +ᵥ y:=by
     dsimp [x,y,ZSpan.fract];simp
    have hx_notS:x ∉ S t:=by
     intro hxS
     have hxA:x∈A:=(hA_mem x).mpr ⟨hxS,hxL⟩
     exact hzU (Set.mem_biUnion hxA ⟨y,hyF,hzy.symm⟩)
    obtain ⟨p,hp_fr,_,hzp⟩:=z131 hz hx_notS
    have hzx:‖x - z‖<=R:=by
     have h1:x - z=-y:=by dsimp [x,y,ZSpan.fract];abel
     rw [h1,norm_neg];exact hF_norm y hyF
    have hdist_le:Metric.infDist z (frontier (S t))<=R :=
     (Metric.infDist_le_dist_of_mem hp_fr).trans (by rw [dist_eq_norm];exact hzp.trans hzx)
    rw [Metric.mem_cthickening_iff]
    have hne_top:Metric.infEDist z (frontier (S t)) ≠ ⊤:=Metric.infEDist_ne_top ⟨p,hp_fr⟩
    rw [<-ENNReal.ofReal_toReal hne_top]
    exact oRl (by simpa [Metric.infDist] using hdist_le)
  have hU_sub:U ⊆ S t ∪ T:=by
   intro z hz
   by_cases hzS:z∈S t
   . exact Or.inl hzS
   .
    right
    obtain ⟨x,hxA,hz'⟩:=Set.mem_iUnion₂.mp hz
    obtain ⟨y,hyF,rfl⟩:=Set.mem_vadd_set.mp hz'
    have hxS:x∈S t:=((hA_mem x).mp hxA).1
    obtain ⟨p,hp_fr,hzp,_⟩:=z131 hxS hzS
    have hdiff:(x +ᵥ y) - x=y:=by simp [vadd_eq_add]
    have hdist_le:Metric.infDist (x +ᵥ y) (frontier (S t))<=R:=(Metric.infDist_le_dist_of_mem hp_fr).trans
      (by rw [dist_eq_norm];exact hzp.trans (by rw [hdiff];exact hF_norm y hyF))
    rw [Metric.mem_cthickening_iff]
    have hne_top:Metric.infEDist (x +ᵥ y) (frontier (S t)) ≠ ⊤:=Metric.infEDist_ne_top ⟨p,hp_fr⟩
    rw [<-ENNReal.ofReal_toReal hne_top]
    exact oRl (by simpa [Metric.infDist] using hdist_le)
  have h1:volume (S t)<=volume U+volume T:=(measure_mono hSt_sub).trans (measure_union_le U T)
  have h2:volume U<=volume (S t)+volume T:=(measure_mono hU_sub).trans (measure_union_le (S t) T)
  have hT_nn:0<=C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=by positivity
  have hU_nn:0<=(A.card:V)*ZLattice.covolume L volume:=by positivity
  have hS_nn:0<=volume.real (normLeOne K)*t:=mn ENNReal.toReal_nonneg ht_pos.le
  have h1R:volume.real (normLeOne K)*t<=(A.card:V)*ZLattice.covolume L volume+C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=by
   have h1':=h1.trans (aLa le_rfl hvol_T)
   rw [hvol_St,hvol_U,<-ENNReal.ofReal_add hU_nn hT_nn] at h1'
   exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hU_nn hT_nn)).mp h1'
  have h2R:(A.card:V)*ZLattice.covolume L volume<=volume.real (normLeOne K)*t+C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=by
   have h2':=h2.trans (aLa le_rfl hvol_T)
   rw [hvol_U,hvol_St,<-ENNReal.ofReal_add hS_nn hT_nn] at h2'
   exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hS_nn hT_nn)).mp h2'
  have habs:|(A.card:V)*ZLattice.covolume L volume - volume.real (normLeOne K)*t| <= C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=aLe.mpr ⟨by linarith,by linarith⟩
  have hdiv:|((A.card:V)*ZLattice.covolume L volume - volume.real (normLeOne K)*t)/ZLattice.covolume L volume| <= C₀*Real.sqrt R*t^(1 - 1/(2*(d:V)))/ZLattice.covolume L volume:=by
   rw [abs_div,abs_of_pos hcovol_pos]
   exact ddr habs hcovol_pos.le
  rw [<-hA_card]
  have hrew:((A.card:V)*ZLattice.covolume L volume - volume.real (normLeOne K)*t)/ZLattice.covolume L volume=(A.card:V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*t:=by
   field_simp [hcovol_pos.ne']
  rw [hrew] at hdiv
  calc
   |(A.card:V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*t|
    <= C₀*Real.sqrt R*t^(1 - 1/(2*(d:V)))/ZLattice.covolume L volume:=hdiv
   _=(C₀*Real.sqrt R/ZLattice.covolume L volume)*t^(1 - 1/(2*(d:V))):=by ring
 let C_small:V:=(Nat.card (S (R^d) ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V)+(volume.real (normLeOne K)/ZLattice.covolume L volume)*(R^d)+1
 let C_big:V:=C₀*Real.sqrt R/ZLattice.covolume L volume
 let C_err:V:=max C_small C_big
 have hC_err_pos:0 < C_err:=by
  have:0 < C_small:=by
   dsimp [C_small]
   have h1:(0:V)<=volume.real (normLeOne K)/ZLattice.covolume L volume*R^d:=mn (dn ENNReal.toReal_nonneg hcovol_pos.le) (pNn hR_pos.le d)
   positivity
  exact lTl this (lml _ _)
 refine ⟨C_err,hC_err_pos,?_⟩
 intro t ht1
 by_cases ht_big:R^d<=t
 .
  exact (hlarge t ht_big).trans
   (mlr (lmr _ _) (rn (by linarith) _))
 .
  push Not at ht_big
  have hsub:S t ∩ (L:Set (mixedSpace K)) ⊆ S (R^d) ∩ (L:Set (mixedSpace K)):=by
   rintro x ⟨⟨hx1,hx2⟩,hxL⟩
   exact ⟨⟨hx1,hx2.trans ht_big.le⟩,hxL⟩
  have hcard_le:(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V)<=(Nat.card (S (R^d) ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V):=by
   exact_mod_cast Nat.card_mono (hfin (R^d) (pow_pos hR_pos d)) hsub
  have hpow_ge1:1<=t^(1 - 1/(2*(d:V))):=Real.one_le_rpow ht1 hexp_nn
  have hvol_nn:0<=volume.real (normLeOne K)/ZLattice.covolume L volume:=dn ENNReal.toReal_nonneg hcovol_pos.le
  have habs:|(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*t| <= C_small:=by
   have h1:(volume.real (normLeOne K)/ZLattice.covolume L volume)*t<=(volume.real (normLeOne K)/ZLattice.covolume L volume)*R^d:=mll ht_big.le hvol_nn
   have hvt_nn:0<=(volume.real (normLeOne K)/ZLattice.covolume L volume)*t :=
    mn hvol_nn (by linarith)
   have hcard_le':((S t ∩ (L:Set (mixedSpace K))).ncard:V)<=((S (R^d) ∩ (L:Set (mixedSpace K))).ncard:V):=by
    simpa only [nCe] using hcard_le
   have hc_nn:0<=((S t ∩ (L:Set (mixedSpace K))).ncard:V):=cn _
   have hcR_nn:0<=((S (R^d) ∩ (L:Set (mixedSpace K))).ncard:V):=cn _
   rw [nCe]
   dsimp [C_small]
   rw [aLe]
   constructor <;> linarith
  calc
   |(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V) -
      (volume.real (normLeOne K)/ZLattice.covolume L volume)*t|
    <= C_small:=habs
   _<=C_err:=lml _ _
   _=C_err*1:=(mul_one _).symm
   _<=C_err*t^(1 - 1/(2*(d:V))):=mll hpow_ge1 hC_err_pos.le
lemma z3 (K:Type*) [Field K] [NumberField K]
  {C:ClassGroup (𝓞 K)} {J:(Ideal (𝓞 K))⁰} (hJ:ClassGroup.mk0 J=C⁻¹) (s:V) :
  Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=s/\ClassGroup.mk0 I=C}=Nat.card {I:(Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ I/\Submodule.IsPrincipal (I:Ideal (𝓞 K))/\(Ideal.absNorm (I:Ideal (𝓞 K)):V)<=s*(Ideal.absNorm (J:Ideal (𝓞 K)):V)}:=by
 have hdvd_coe:∀ I:(Ideal (𝓞 K))⁰,(J:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K)) ↔ J ∣ I:=by
  intro I
  constructor
  .
   rintro ⟨M,hM⟩
   have hM_ne:M ≠ ⊥:=fun h=>(nonZeroDivisors.ne_zero I.2) (by rw [hM,h,Ideal.mul_bot];rfl)
   exact ⟨⟨M,mNZ hM_ne⟩,Subtype.ext hM⟩
  . rintro ⟨M,hM⟩;exact ⟨M.1,congrArg Subtype.val hM⟩
 simp_rw [hdvd_coe]
 refine Nat.card_congr ?_
 refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun I:(Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
 rw [<-ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
 simp_rw [Equiv.dvd_apply,Submonoid.coe_mul,<-Submonoid.mul_def,_root_.map_mul,hJ,inv_mul_eq_one,ncm,mCm s,eq_comm,and_comm,and_congr_left_iff]
 exact fun _ ↦
  (mul_le_mul_iff_of_pos_left (ncp.mpr (aNP J))).symm
def z115 (K:Type*) [Field K] [NumberField K] (n:ℕ):ℕ:=Nat.card {I:Ideal (𝓞 K) // Ideal.absNorm I=n}
lemma z4 (K:Type*) [Field K] [NumberField K] {X:V} (hX0:0<=X):(∑ n∈Finset.Icc 1 ⌊X⌋₊,(z115 K n:V))=∑ C:ClassGroup (𝓞 K),(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V):=by
 have hfin_le:Finite {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X}:=by
  simp_rw [<-nlf hX0]
  exact Ideal.finite_setOfPred_absNorm_le₀ ⌊X⌋₊
 have hfin_set:Set.Finite {I:(Ideal (𝓞 K))⁰ | (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X}:=Set.finite_coe_iff.mp hfin_le
 let S:Finset (Ideal (𝓞 K))⁰:=hfin_set.toFinset
 have hS_mem:∀ I:(Ideal (𝓞 K))⁰,I∈S ↔ (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X :=
  fun I=>by simp [S]
 have hcard_S_class:(S.card:V)=∑ C:ClassGroup (𝓞 K),(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V):=by
  rw [Finset.card_eq_sum_card_fiberwise (f:=ClassGroup.mk0) (t:=Finset.univ) (fun _ _=>mU _),Nat.cast_sum]
  refine sc rfl fun C _=>?_
  congr 1
  have hset:({I:(Ideal (𝓞 K))⁰ | (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:Set _)=↑(S.filter (fun I=>ClassGroup.mk0 I=C)):=by
   ext I;simp [hS_mem]
  change (S.filter (fun I=>ClassGroup.mk0 I=C)).card=Nat.card ↑({I:(Ideal (𝓞 K))⁰ | (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:Set _)
  rw [nCe,hset,Set.ncard_coe_finset]
 rw [<-hcard_S_class]
 symm
 rw [Finset.card_eq_sum_card_fiberwise (f:=fun I:(Ideal (𝓞 K))⁰=>Ideal.absNorm I.1) (t:=Finset.Icc 1 ⌊X⌋₊) (fun I hI=>mI.mpr ⟨aNP I,(nlf hX0).mpr ((hS_mem I).mp hI)⟩),Nat.cast_sum]
 refine sc rfl fun n hn=>?_
 rw [mI] at hn
 dsimp [z115]
 congr 1
 have hfin_n:Set.Finite {I:Ideal (𝓞 K) | Ideal.absNorm I=n}:=Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_eq n)
 change _=Nat.card ↑({I:Ideal (𝓞 K) | Ideal.absNorm I=n}:Set _)
 rw [nCe,Set.ncard_eq_toFinset_card _ hfin_n]
 refine cBj (fun I _=>I.1) ?_ ?_ ?_
 .
  intro I hI
  rw [mf] at hI
  exact hfin_n.mem_toFinset.mpr hI.2
 . intro I₁ _ I₂ _ h;exact Subtype.ext h
 .
  intro I hI
  have hIn:Ideal.absNorm I=n:=hfin_n.mem_toFinset.mp hI
  have hI_ne:I ≠ ⊥:=fun hbot=>by rw [hbot,Ideal.absNorm_bot] at hIn;omega
  have hI_mem:I∈(Ideal (𝓞 K))⁰:=mNZ hI_ne
  have hI_le:(Ideal.absNorm I:V)<=X:=by
   rw [hIn];exact (nlf hX0).mp hn.2
  exact ⟨⟨I,hI_mem⟩,mf.mpr ⟨(hS_mem _).mpr hI_le,hIn⟩,rfl⟩
theorem z21 (K:Type*) [Field K] [NumberField K] (hthick:∃ C:V,0 < C/\∀ ε:V,0 < ε->ε<=1->volume (Metric.cthickening ε (frontier (normLeOne K)))<=ENNReal.ofReal (C*Real.sqrt ε)):∃ κ C_K:V,0 < κ/\0 < C_K/\∀ X:V,1<=X ->
   |(∑ n∈Finset.Icc 1 ⌊X⌋₊,(z115 K n:V)) - κ*X| <= C_K*X^(1 - 1/(2*(Module.finrank ℚ K:V))):=by
 let d:ℕ:=Module.finrank ℚ K
 have hd_pos:0 < d:=Module.finrank_pos
 have hexp_nn:0<=1 - 1/(2*(d:V)):=by
  have h1:(1:V)<=(d:V):=by exact_mod_cast hd_pos
  have h2:1/(2*(d:V))<=1/2:=by
   rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  linarith
 have hvol1_pos:0 < volume.real (normLeOne K):=by
  rw [measureReal_def]
  refine ENNReal.toReal_pos ?_ (isBounded_normLeOne K).measure_lt_top.ne
  rw [volume_normLeOne]
  have hpi:(NNReal.pi:ℝ≥0∞) ≠ 0:=by simp [NNReal.pi_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hpi))
   (ENNReal.ofReal_pos.mpr (regulator_pos K)).ne'
 have htors_pos:(0:V) < (torsionOrder K:V):=ncp.mpr (nPos (torsionOrder_ne_zero K))
 have hper_class:∀ C:ClassGroup (𝓞 K),∃ κ_C C_C:V,0 < κ_C/\0 < C_C/\∀ X:V,1<=X ->
   |(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V) - κ_C*X| <= C_C*X^(1 - 1/(2*(d:V))):=by
  intro C
  obtain ⟨J,hJ⟩:=ClassGroup.mk0_surjective C⁻¹
  have hNJ_pos:(0:V) < (Ideal.absNorm (J:Ideal (𝓞 K)):V):=ncp.mpr (aNP J)
  have hNJ_ge1:(1:V)<=(Ideal.absNorm (J:Ideal (𝓞 K)):V):=by
   exact_mod_cast aNP J
  let L:=mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)
  have hcovol_pos:0 < ZLattice.covolume L volume:=ZLattice.covolume_pos L volume
  obtain ⟨C_err,hC_err_pos,hC_err⟩:=z18 K (FractionalIdeal.mk0 K J) hthick
  let κ_C:V:=(volume.real (normLeOne K)/ZLattice.covolume L volume)*(Ideal.absNorm (J:Ideal (𝓞 K)):V)/(torsionOrder K:V)
  let C_C:V:=(C_err*(Ideal.absNorm (J:Ideal (𝓞 K)):V)^(1 - 1/(2*(d:V))))/(torsionOrder K:V)
  have hκC_pos:0 < κ_C:=by dsimp [κ_C];positivity
  have hCC_pos:0 < C_C:=by dsimp [C_C];positivity
  refine ⟨κ_C,C_C,hκC_pos,hCC_pos,?_⟩
  intro X hX1
  have ht1:1<=X*(Ideal.absNorm (J:Ideal (𝓞 K)):V):=by nlinarith
  have hcard_eq:(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V)*(torsionOrder K:V)=(Nat.card ({x:mixedSpace K | x∈fundamentalCone K/\mixedEmbedding.norm x<=X*(Ideal.absNorm (J:Ideal (𝓞 K)):V)} ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V):=by
   rw [z3 K hJ X,<-ncm,fundamentalCone.card_isPrincipal_dvd_norm_le K J (X*(Ideal.absNorm (J:Ideal (𝓞 K)):V))]
   congr 1
   refine Nat.card_congr ?_
   refine Equiv.ofBijective (fun a=>⟨a.1.1,⟨⟨a.1.2.1,a.2⟩,a.1.2.2⟩⟩) ⟨?_,?_⟩
   .
    intro a b hab
    dsimp only at hab
    have hval:a.1.1=b.1.1:=Subtype.mk.inj hab
    exact Subtype.ext (Subtype.ext hval)
   .
    rintro ⟨x,⟨⟨hx1,hx2⟩,hxL⟩⟩
    exact ⟨⟨⟨x,⟨hx1,hxL⟩⟩,hx2⟩,rfl⟩
  have hbound:=hC_err (X*(Ideal.absNorm (J:Ideal (𝓞 K)):V)) ht1
  rw [<-hcard_eq] at hbound
  have hdiv:|((Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V)*(torsionOrder K:V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*(X*(Ideal.absNorm (J:Ideal (𝓞 K)):V)))/(torsionOrder K:V)| <= C_err*(X*(Ideal.absNorm (J:Ideal (𝓞 K)):V))^(1 - 1/(2*(d:V)))/(torsionOrder K:V):=by
   rw [abs_div,abs_of_pos htors_pos]
   exact ddr hbound htors_pos.le
  have hlhs:((Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V)*(torsionOrder K:V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*(X*(Ideal.absNorm (J:Ideal (𝓞 K)):V)))/(torsionOrder K:V)=(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V) - κ_C*X:=by
   dsimp [κ_C];field_simp [htors_pos.ne']
  rw [hlhs] at hdiv
  refine hdiv.trans_eq ?_
  rw [Real.mul_rpow (by linarith) hNJ_pos.le]
  dsimp [C_C];ring
 choose κ_fn C_fn hκ_pos hC_pos hbound using hper_class
 let κ:V:=∑ C:ClassGroup (𝓞 K),κ_fn C
 let C_K:V:=∑ C:ClassGroup (𝓞 K),C_fn C
 have hκ_tot_pos:0 < κ:=Finset.sum_pos (fun C _=>hκ_pos C) ⟨1,mU _⟩
 have hCK_tot_pos:0 < C_K:=Finset.sum_pos (fun C _=>hC_pos C) ⟨1,mU _⟩
 refine ⟨κ,C_K,hκ_tot_pos,hCK_tot_pos,?_⟩
 intro X hX1
 rw [z4 K (by linarith)]
 dsimp [κ,C_K]
 rw [Finset.sum_mul,Finset.sum_mul,<-Finset.sum_sub_distrib]
 exact (aSa _ _).trans (sls fun C _=>hbound C X hX1)
end
section
open scoped BigOperators Classical
open Finset Real NumberField
open _root_.ArithmeticFunction hiding log
lemma z109 (f g:ℕ->V) (N:ℕ) (hN:1<=N):(∑ n∈Icc 1 N,f n*g n)=(∑ m∈Icc 1 N,f m)*g N+∑ n∈Icc 1 (N - 1),(∑ m∈Icc 1 n,f m)*(g n - g (n+1)):=by
 induction N with
 | zero=>omega
 | succ k ih =>
  by_cases hk:k=0
  . subst hk;simp
  have hk1:1<=k:=n1.mpr hk
  have ihk:=ih hk1
  conv_lhs=>rw [sIt (by omega:1<=k+1)]
  rw [ihk]
  have hsub1:k+1 - 1=k:=by omega
  rw [hsub1]
  conv_rhs=>rw [sIt (by omega:1<=k+1)]
  have hsplit_sum:(∑ n∈Icc 1 k,(∑ m∈Icc 1 n,f m)*(g n - g (n+1)))=(∑ m∈Icc 1 k,f m)*(g k - g (k+1))+∑ n∈Icc 1 (k - 1),(∑ m∈Icc 1 n,f m)*(g n - g (n+1)):=by
   have hsplit:Icc 1 k=insert k (Icc 1 (k - 1)):=by
    ext m;simp only [mI,mem_insert];omega
   have hk_not:k ∉ Icc 1 (k - 1):=by simp;omega
   conv_lhs=>rw [hsplit,sum_insert hk_not]
  rw [hsplit_sum]
  ring
lemma z106 (N:ℕ):(∑ n∈Icc 2 N,(1:V)/((n:V)^2))<=1:=by
 have hle:∀ n∈Icc 2 N,(1:V)/((n:V)^2)<=1/((n - 1:ℕ):V) - 1/(n:V):=by
  intro n hn
  rw [mI] at hn
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  have hn1_pos:(0:V) < ((n - 1:ℕ):V):=by exact_mod_cast (by omega:0 < n - 1)
  have hcast:((n - 1:ℕ):V)=(n:V) - 1:=by rw [Nat.cast_sub (by omega:1<=n),nc1]
  rw [div_sub_div _ _ hn1_pos.ne' hn_pos.ne',one_mul,mul_one,hcast]
  have hnum:(n:V) - ((n:V) - 1)=1:=by ring
  rw [hnum]
  have hden:((n:V) - 1)*(n:V)<=(n:V)^2:=by nlinarith
  exact oDl (mul_pos (by linarith) hn_pos) hden
 calc
  ∑ n∈Icc 2 N,(1:V)/((n:V)^2)
   <= ∑ n∈Icc 2 N,(1/((n - 1:ℕ):V) - 1/(n:V)):=sls hle
  _<=1:=by
    induction N with
    | zero=>simp
    | succ k ih =>
     by_cases hk:k < 2
     .
      have hsub:Icc 2 (k+1)=if k=1 then {2} else ∅:=by
       ext m;simp only [mI];split_ifs <;> simp <;> omega
      rw [hsub];split_ifs <;> norm_num
     .
      rw [sIt (by omega:2<=k+1)]
      have htel:∀ M:ℕ,2<=M->(∑ n∈Icc 2 M,(1/((n - 1:ℕ):V) - 1/(n:V)))=1 - 1/(M:V):=by
       intro M hM
       induction M with
       | zero=>omega
       | succ m ihm =>
        by_cases hm:m < 2
        .
         have hm1:m=1:=by omega
         subst hm1;norm_num
        .
         rw [sIt (by omega:2<=m+1),ihm (by omega)]
         have:m+1 - 1=m:=by omega
         rw [this];ring
      rw [htel k (by omega)]
      have:k+1 - 1=k:=by omega
      rw [this]
      have hpos:(0:V)<=1/((k+1:ℕ):V):=by positivity
      linarith
lemma z73 (N:ℕ):(∑ n∈Icc 2 N,(1:V)/(n:V)^((3:V)/2))<=2:=by
 have hle:∀ n∈Icc 2 N,(1:V)/(n:V)^((3:V)/2)<=2/sqrt ((n - 1:ℕ):V) - 2/sqrt (n:V):=by
  intro n hn
  rw [mI] at hn
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  have hn1_pos:(0:V) < ((n - 1:ℕ):V):=by exact_mod_cast (by omega:0 < n - 1)
  have hsn:0 < sqrt (n:V):=sqrt_pos.mpr hn_pos
  have hsn1:0 < sqrt ((n - 1:ℕ):V):=sqrt_pos.mpr hn1_pos
  have hcast:((n - 1:ℕ):V)=(n:V) - 1:=by rw [Nat.cast_sub (by omega:1<=n),nc1]
  have hsq_diff:sqrt (n:V)^2 - sqrt ((n - 1:ℕ):V)^2=1:=by
   rw [sq_sqrt hn_pos.le,sq_sqrt hn1_pos.le,hcast];ring
  have hsum_pos:0 < sqrt (n:V)+sqrt ((n - 1:ℕ):V):=by linarith
  have hdiff_eq:sqrt (n:V) - sqrt ((n - 1:ℕ):V)=1/(sqrt (n:V)+sqrt ((n - 1:ℕ):V)):=by
   rw [eq_div_iff hsum_pos.ne'];nlinarith
  have hrhs:2/sqrt ((n - 1:ℕ):V) - 2/sqrt (n:V)=2/(sqrt ((n - 1:ℕ):V)*sqrt (n:V)*(sqrt (n:V)+sqrt ((n - 1:ℕ):V))):=by
   rw [div_sub_div _ _ hsn1.ne' hsn.ne']
   have hnum:2*sqrt (n:V) - sqrt ((n - 1:ℕ):V)*2=2*(sqrt (n:V) - sqrt ((n - 1:ℕ):V)):=by ring
   rw [hnum,hdiff_eq];field_simp [hsn.ne',hsn1.ne',hsum_pos.ne']
  rw [hrhs]
  have hrpow:(n:V)^((3:V)/2)=(n:V)*sqrt (n:V):=by
   rw [show ((3:V)/2)=1+1/2 by norm_num,rpa hn_pos,rp1,sqrt_eq_rpow]
  rw [hrpow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hsn1_le:sqrt ((n - 1:ℕ):V)<=sqrt (n:V) :=
   sqrt_le_sqrt (by rw [hcast];linarith)
  have hsq:sqrt (n:V)*sqrt (n:V)=(n:V):=mul_self_sqrt hn_pos.le
  nlinarith [mlr hsn1_le hsn.le]
 calc
  ∑ n∈Icc 2 N,(1:V)/(n:V)^((3:V)/2)
   <= ∑ n∈Icc 2 N,(2/sqrt ((n - 1:ℕ):V) - 2/sqrt (n:V)):=sls hle
  _<=2:=by
    by_cases hN2:N < 2
    .
     have:Icc 2 N=∅:=Finset.Icc_eq_empty (by omega)
     rw [this,sum_empty];norm_num
    .
     have htel:∀ M:ℕ,2<=M ->
       (∑ n∈Icc 2 M,(2/sqrt ((n - 1:ℕ):V) - 2/sqrt (n:V))) =
       2 - 2/sqrt (M:V):=by
      intro M hM
      induction M with
      | zero=>omega
      | succ m ihm =>
       by_cases hm:m < 2
       .
        have hm1:m=1:=by omega
        subst hm1;simp
       .
        rw [sIt (by omega:2<=m+1),ihm (by omega)]
        have:m+1 - 1=m:=by omega
        rw [this];ring
     rw [htel N (by omega)]
     have:0<=2/sqrt (N:V):=by positivity
     linarith
lemma z82 (N:ℕ):(∑ n∈Icc 2 N,log (n:V)/((n:V)^2))<=4:=by
 have hle:∀ n∈Icc 2 N,log (n:V)/((n:V)^2)<=2*(1/(n:V)^((3:V)/2)):=by
  intro n hn
  rw [mI] at hn
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  have hlog:log (n:V)<=2*(n:V)^((1:V)/2):=by
   have h:=log_le_rpow_div hn_pos.le (show (0:V) < 1/2 by norm_num)
   linarith [show (n:V)^((1:V)/2)/(1/2)=2*(n:V)^((1:V)/2) by ring]
  have hmul:(n:V)^((1:V)/2)*(n:V)^((3:V)/2)=(n:V)^2:=by
   rw [<-rpa hn_pos];norm_num
  rw [mul_one_div,div_le_div_iff₀ (pow_pos hn_pos 2) (rp hn_pos _)]
  calc
   log (n:V)*(n:V)^((3:V)/2)
    <= (2*(n:V)^((1:V)/2))*(n:V)^((3:V)/2):=mlr hlog (rp hn_pos _).le
   _=2*((n:V)^((1:V)/2)*(n:V)^((3:V)/2)):=by ring
   _=2*(n:V)^2:=by rw [hmul]
 calc
  ∑ n∈Icc 2 N,log (n:V)/((n:V)^2)
   <= ∑ n∈Icc 2 N,2*(1/(n:V)^((3:V)/2)):=sls hle
  _=2*∑ n∈Icc 2 N,1/(n:V)^((3:V)/2):=(sm _ _ _).symm
  _<=2*2:=mll (z73 N) (by norm_num)
  _=4:=by norm_num
lemma z64 {δ:V} (hδ0:0 < δ) (hδ1:δ<=1) {N:ℕ} (hN:1<=N):(∑ n∈Icc 1 N,(n:V)^(δ - 1))<=(1+1/δ)*(N:V)^δ:=by
 have hstep:∀ n:ℕ,2<=n->(n:V)^(δ - 1)<=((n:V)^δ - ((n - 1:ℕ):V)^δ)/δ:=by
  intro n hn
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  have hn1_pos:(0:V) < ((n - 1:ℕ):V):=by exact_mod_cast (by omega:0 < n - 1)
  have hcast:((n - 1:ℕ):V)=(n:V) - 1:=by rw [Nat.cast_sub (by omega:1<=n),nc1]
  have hlt:((n - 1:ℕ):V) < (n:V):=by rw [hcast];linarith
  have hcont:ContinuousOn (fun t:V=>t^δ) (Set.Icc ((n - 1:ℕ):V) (n:V)):=fun t ht=>(Real.continuousAt_rpow_const t δ (Or.inl (lTl hn1_pos ht.1).ne')).continuousWithinAt
  have hderiv:∀ t∈Set.Ioo ((n - 1:ℕ):V) (n:V),HasDerivAt (fun s:V=>s^δ) (δ*t^(δ - 1)) t:=fun t ht=>Real.hasDerivAt_rpow_const (Or.inl (lt_trans hn1_pos ht.1).ne')
  obtain ⟨c,hc,hmv⟩:=exists_hasDerivAt_eq_slope (fun t:V=>t^δ) (fun t=>δ*t^(δ - 1)) hlt hcont hderiv
  have hdiff:(n:V) - ((n - 1:ℕ):V)=1:=by rw [hcast];ring
  rw [hdiff,div_one] at hmv
  have hc_pos:0 < c:=lt_trans hn1_pos hc.1
  have hmono:(n:V)^(δ - 1)<=c^(δ - 1):=by
   have hle:c<=(n:V):=hc.2.le
   have hneg:0<=1 - δ:=by linarith
   rw [show δ - 1=-(1 - δ) by ring,rpow_neg hn_pos.le,rpow_neg hc_pos.le]
   exact inv_anti₀ (rp hc_pos _) (rle hc_pos.le hle hneg)
  rw [lDi hδ0]
  nlinarith
 by_cases hN1:N=1
 .
  subst hN1
  simp only [Finset.Icc_self,Finset.sum_singleton,nc1,Real.one_rpow,mul_one]
  have:0<=1/δ:=by positivity
  linarith
 have hN2:2<=N:=by omega
 have hsplit:Icc 1 N=insert 1 (Icc 2 N):=by
  ext m;simp only [mI,mem_insert];omega
 rw [hsplit,sum_insert (by simp)]
 have htel:∀ M:ℕ,2<=M->(∑ n∈Icc 2 M,(((n:V)^δ - ((n - 1:ℕ):V)^δ)/δ))=((M:V)^δ - 1)/δ:=by
  intro M hM
  induction M with
  | zero=>omega
  | succ m ihm =>
   by_cases hm:m < 2
   .
    have hm1:m=1:=by omega
    subst hm1;simp
   .
    rw [sIt (by omega:2<=m+1),ihm (by omega)]
    have:m+1 - 1=m:=by omega
    rw [this];ring
 have hsum2:(∑ n∈Icc 2 N,(n:V)^(δ - 1))<=((N:V)^δ - 1)/δ:=by
  rw [<-htel N hN2]
  exact sls fun n hn=>hstep n (mI.mp hn).1
 have hNge1:(1:V)<=(N:V)^δ:=one_le_rpow (by exact_mod_cast hN) hδ0.le
 simp only [nc1,Real.one_rpow]
 have hdiv_le:((N:V)^δ - 1)/δ<=(1/δ)*(N:V)^δ:=by
  rw [one_div,inv_mul_eq_div]
  exact ddr (by linarith) hδ0.le
 linarith
lemma z22 {δ:V} (hδ0:0 < δ) (hδ1:δ<=1/2) {N:ℕ} (hN:1<=N):(∑ n∈Icc 1 N,Λ n/(n:V)^(1 - δ))<=((log 4+4)*(2+1/δ))*(N:V)^δ:=by
 have habel:=z109 (fun n=>Λ n) (fun n=>(n:V)^(-(1 - δ))) N hN
 have hrew:(∑ n∈Icc 1 N,Λ n/(n:V)^(1 - δ))=∑ n∈Icc 1 N,Λ n*(n:V)^(-(1 - δ)):=by
  refine sc rfl fun n hn=>?_
  rw [rpow_neg (cn _),div_eq_mul_inv]
 rw [hrew,habel]
 have hpsi_eq:∀ k:ℕ,(∑ m∈Icc 1 k,Λ m)=Chebyshev.psi (k:V):=by
  intro k
  unfold Chebyshev.psi
  rw [nFn]
  refine sc ?_ fun _ _=>rfl
  ext m;simp only [mI,mem_Ioc];omega
 have hpsi_le:∀ k:ℕ,(∑ m∈Icc 1 k,Λ m)<=(log 4+4)*(k:V):=fun k=>by
  rw [hpsi_eq k]
  exact Chebyshev.psi_le_const_mul_self (cn k)
 have hC_pos:0 < log 4+4:=by
  have:0 < log 4:=lpos (by norm_num)
  linarith
 have hdiff_le:∀ n:ℕ,1<=n->0<=(n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ))/\(n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ))<=(1 - δ)*(n:V)^(δ - 2):=by
  intro n hn
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  have hn1_pos:(0:V) < ((n+1:ℕ):V):=by exact_mod_cast (by omega:0 < n+1)
  have hlt:(n:V) < ((n+1:ℕ):V):=by exact_mod_cast (by omega:n < n+1)
  have hcont:ContinuousOn (fun t:V=>t^(-(1 - δ))) (Set.Icc (n:V) ((n+1:ℕ):V)):=fun t ht=>(Real.continuousAt_rpow_const t _ (Or.inl (lTl hn_pos ht.1).ne')).continuousWithinAt
  have hderiv:∀ t∈Set.Ioo (n:V) ((n+1:ℕ):V),HasDerivAt (fun s:V=>s^(-(1 - δ))) ((-(1 - δ))*t^(-(1 - δ) - 1)) t:=fun t ht=>Real.hasDerivAt_rpow_const (Or.inl (lt_trans hn_pos ht.1).ne')
  obtain ⟨c,hc,hmv⟩:=exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
  have hdiff1:((n+1:ℕ):V) - (n:V)=1:=by push_cast;ring
  rw [hdiff1,div_one] at hmv
  have hc_pos:0 < c:=lt_trans hn_pos hc.1
  have heq:(n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ))=(1 - δ)*c^(δ - 2):=by
   have:-(1 - δ) - 1=δ - 2:=by ring
   rw [this] at hmv;linarith
  rw [heq]
  constructor
  . exact mn (by linarith) (rn hc_pos.le _)
  .
   refine mll ?_ (by linarith)
   rw [show δ - 2=-(2 - δ) by ring,rpow_neg hc_pos.le,rpow_neg hn_pos.le]
   exact inv_anti₀ (rp hn_pos _) (rle hn_pos.le hc.1.le (by linarith))
 have hterm1:(∑ m∈Icc 1 N,Λ m)*(N:V)^(-(1 - δ))<=(log 4+4)*(N:V)^δ:=by
  have hN_pos:(0:V) < (N:V):=by exact_mod_cast (by omega:0 < N)
  calc
   (∑ m∈Icc 1 N,Λ m)*(N:V)^(-(1 - δ))
    <= ((log 4+4)*(N:V))*(N:V)^(-(1 - δ)):=mlr (hpsi_le N) (rn hN_pos.le _)
   _=(log 4+4)*((N:V)^(1:V)*(N:V)^(-(1 - δ))):=by rw [rp1];ring
   _=(log 4+4)*(N:V)^δ:=by rw [<-rpa hN_pos];congr 2;ring
 have hterm2:(∑ n∈Icc 1 (N - 1),(∑ m∈Icc 1 n,Λ m)*((n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ))))<=(log 4+4)*((1+1/δ)*(N:V)^δ):=by
  calc
   ∑ n∈Icc 1 (N - 1),(∑ m∈Icc 1 n,Λ m) *
      ((n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ)))
    <= ∑ n∈Icc 1 (N - 1),((log 4+4)*(n:V))*((1 - δ)*(n:V)^(δ - 2)):=by
     refine sls fun n hn=>?_
     have hn1:1<=n:=(mI.mp hn).1
     have hd:=hdiff_le n hn1
     exact mLm (hpsi_le n) hd.2 hd.1 (mn hC_pos.le (cn _))
   _<=∑ n∈Icc 1 (N - 1),(log 4+4)*(n:V)^(δ - 1):=by
     refine sls fun n hn=>?_
     have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by have:=(mI.mp hn).1;omega:0 < n)
     have hpow:(n:V)*(n:V)^(δ - 2)=(n:V)^(δ - 1):=by
      calc
       (n:V)*(n:V)^(δ - 2)
        = (n:V)^(1:V)*(n:V)^(δ - 2):=by rw [rp1]
       _=(n:V)^(1+(δ - 2)):=(rpa hn_pos _ _).symm
       _=(n:V)^(δ - 1):=by congr 1;ring
     have hrew2:((log 4+4)*(n:V))*((1 - δ)*(n:V)^(δ - 2))=(1 - δ)*((log 4+4)*(n:V)^(δ - 1)):=by rw [<-hpow];ring
     rw [hrew2]
     exact mul_le_of_le_one_left (mn hC_pos.le (rn hn_pos.le _)) (by linarith)
   _<=∑ n∈Icc 1 N,(log 4+4)*(n:V)^(δ - 1):=sln (Finset.Icc_subset_Icc_right (Nat.sub_le N 1))
      fun n _ _=>mn hC_pos.le (rn (cn _) _)
   _=(log 4+4)*∑ n∈Icc 1 N,(n:V)^(δ - 1):=(sm _ _ _).symm
   _<=(log 4+4)*((1+1/δ)*(N:V)^δ) :=
     mll (z64 hδ0 (by linarith) hN) hC_pos.le
 linarith
private lemma z70 (K:Type*) [Field K] [NumberField K] (p:ℕ):Ideal.absNorm (Ideal.span {(p:𝓞 K)})=p^Module.finrank ℚ K:=by
 rw [Ideal.absNorm_span_singleton,Algebra.norm_eq_matrix_det (Module.Free.chooseBasis ℤ (𝓞 K))]
 have hmat:Algebra.leftMulMatrix (Module.Free.chooseBasis ℤ (𝓞 K)) (p:𝓞 K)=(p:ℤ) • (1:Matrix _ _ ℤ):=by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,Matrix.smul_apply,Matrix.one_apply]
  have hmul:(p:𝓞 K)*(Module.Free.chooseBasis ℤ (𝓞 K)) j=(p:ℤ) • (Module.Free.chooseBasis ℤ (𝓞 K)) j:=by
   rw [zsmul_eq_mul,iCn]
  rw [hmul,map_zsmul,Finsupp.coe_smul,Pi.smul_apply,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h:i=j
  . subst h;simp
  . simp [h,Ne.symm h]
 rw [hmat,Matrix.det_smul,Matrix.det_one,mul_one,
  <- Module.finrank_eq_card_chooseBasisIndex,RingOfIntegers.rank K]
 simp
private lemma z69 {a k:ℕ} (ha:2<=a) (hk:2<=k):¬ (a^k).Prime:=by
 intro hpr
 have hdvd:a ∣ a^k:=dvd_pow_self a (by omega)
 rcases hpr.eq_one_or_self_of_dvd a hdvd with h1 | hself
 . omega
 .
  have hlt:a < a^k:=by
   have:a^1 < a^k:=Nat.pow_lt_pow_right (by omega:1 < a) (by omega:1 < k)
   simpa using this
  omega
private lemma z97 {α β:Type*} [DecidableEq β]
  {s:Finset α} {t:α->Finset β} {f:β->V} (hf:∀ x,0<=f x) :
  (∑ x∈s.biUnion t,f x)<=∑ i∈s,∑ x∈t i,f x:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih =>
  rw [Finset.biUnion_insert,sum_insert ha]
  have hun:=Finset.sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f)
  have hnn:0<=∑ x∈t a ∩ s.biUnion t,f x:=sN fun x _=>hf x
  linarith
def z51 (K:Type*) [Field K] [NumberField K] (N:ℕ):Finset (Ideal (𝓞 K)):=(Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_le₀ N)).toFinset.map
  ⟨Subtype.val,Subtype.val_injective⟩
lemma z31 (K:Type*) [Field K] [NumberField K] (N:ℕ) (I:Ideal (𝓞 K)):I∈z51 K N ↔ I ≠ ⊥/\Ideal.absNorm I<=N:=by
 simp only [z51,mMp,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Function.Embedding.coeFn_mk]
 constructor
 .
  rintro ⟨⟨J,hJ⟩,hle,rfl⟩
  exact ⟨nonZeroDivisors.ne_zero hJ,hle⟩
 .
  rintro ⟨hI,hle⟩
  exact ⟨⟨I,mNZ hI⟩,hle,rfl⟩
lemma z32 (K:Type*) [Field K] [NumberField K]
  {P:Ideal (𝓞 K)} (hP_prime:P.IsPrime) (hP_ne:P ≠ ⊥) :
  ∃ p:ℕ,p.Prime/\∃ f:ℕ,1<=f/\f<=Module.finrank ℚ K/\Ideal.absNorm P=p^f/\Ideal.span {(p:𝓞 K)}<=P:=by
 have hN_ne0:Ideal.absNorm P ≠ 0:=fun h=>hP_ne (aNZ.mp h)
 have hN_ne1:Ideal.absNorm P ≠ 1:=fun h=>hP_prime.ne_top (aN1.mp h)
 have hN_mem:((Ideal.absNorm P:ℕ):𝓞 K)∈P:=Ideal.absNorm_mem P
 have hex_p:∃ p:ℕ,p.Prime/\(p:𝓞 K)∈P:=by
  have hprod_eq:(Ideal.absNorm P).primeFactorsList.prod=Ideal.absNorm P:=Nat.prod_primeFactorsList hN_ne0
  have hmem_list:(((Ideal.absNorm P).primeFactorsList.map (Nat.cast:ℕ->𝓞 K)).prod)∈P:=by
   rwa [<-Nat.cast_list_prod,hprod_eq]
  have hex:∀ l:List ℕ,(l.map (Nat.cast:ℕ->𝓞 K)).prod∈P->∃ a∈l.map (Nat.cast:ℕ->𝓞 K),a∈P:=by
   intro l hl
   induction l with
   | nil =>
    simp only [List.map_nil,List.prod_nil] at hl
    exact (hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hl isUnit_one)).elim
   | cons hd tl ih =>
    simp only [List.map_cons,List.prod_cons] at hl
    rcases hP_prime.mem_or_mem hl with h1 | h2
    . exact ⟨(hd:𝓞 K),lMs,h1⟩
    .
     obtain ⟨a,ha,haP⟩:=ih h2
     exact ⟨a,lMo _ ha,haP⟩
  obtain ⟨_,ha_map,haP⟩:=hex (Ideal.absNorm P).primeFactorsList hmem_list
  obtain ⟨p,hp_mem,rfl⟩:=List.mem_map.mp ha_map
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hp_mem,haP⟩
 obtain ⟨p,hp,hpP⟩:=hex_p
 have hspan_le:Ideal.span {(p:𝓞 K)}<=P:=(sSL P).mpr hpP
 have hdvd_norm:Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(p:𝓞 K)}):=aND hspan_le
 rw [z70 K p] at hdvd_norm
 obtain ⟨f,hf_le,hf_eq⟩:=(Nat.dvd_prime_pow hp).mp hdvd_norm
 have hf_ge1:1<=f:=by
  by_contra h0
  have hf0:f=0:=by omega
  rw [hf0,pow_zero] at hf_eq
  exact hN_ne1 hf_eq
 exact ⟨p,hp,f,hf_ge1,hf_le,hf_eq,hspan_le⟩
lemma z39 (K:Type*) [Field K] [NumberField K]
  {p:ℕ} (hp:p.Prime) (S:Finset (Ideal (𝓞 K)))
  (hS:∀ P∈S,P.IsPrime/\P ≠ ⊥/\Ideal.span {(p:𝓞 K)}<=P) :
  S.card<=Module.finrank ℚ K:=by
 have hprod_le:Ideal.span {(p:𝓞 K)}<=∏ P∈S,P:=by
  have hcop:(S:Set (Ideal (𝓞 K))).Pairwise IsCoprime:=by
   intro P₁ hP₁ P₂ hP₂ hne
   have hm1:P₁.IsMaximal:=(hS P₁ hP₁).1.isMaximal (hS P₁ hP₁).2.1
   have hm2:P₂.IsMaximal:=(hS P₂ hP₂).1.isMaximal (hS P₂ hP₂).2.1
   exact Ideal.isCoprime_iff_sup_eq.mpr (by_contra fun htop =>
    hne ((hm1.eq_of_le htop le_sup_left).trans (hm2.eq_of_le htop le_sup_right).symm))
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]
  exact le_iInf₂ fun P hP=>(hS P hP).2.2
 have hdvd:Ideal.absNorm (∏ P∈S,P) ∣ Ideal.absNorm (Ideal.span {(p:𝓞 K)}):=aND hprod_le
 have hnorm_p:Ideal.absNorm (Ideal.span {(p:𝓞 K)})=p^Module.finrank ℚ K:=z70 K p
 rw [map_prod,hnorm_p] at hdvd
 have hpow_le:p^S.card<=∏ P∈S,Ideal.absNorm P:=by
  calc
   p^S.card=∏ _P∈S,p:=by simp
   _<=∏ P∈S,Ideal.absNorm P:=by
     refine Finset.prod_le_prod' fun P hP=>?_
     obtain ⟨q,hq,f,hf1,_,hf_eq,hqP⟩:=z32 K (hS P hP).1 (hS P hP).2.1
     have hqp:p=q:=by
      have hdvd_pq:Ideal.absNorm P ∣ p^Module.finrank ℚ K:=by
       rw [<-hnorm_p];exact aND (hS P hP).2.2
      rw [hf_eq] at hdvd_pq
      have hq_dvd:q ∣ p^Module.finrank ℚ K:=dTr (dvd_pow_self q (by omega)) hdvd_pq
      exact (npd hq hp).mp (hq.dvd_of_dvd_pow hq_dvd) |>.symm
     rw [hf_eq,<-hqp]
     exact Nat.le_self_pow (by omega) p
 have hle_pow:p^S.card<=p^Module.finrank ℚ K:=hpow_le.trans (nld (pow_pos hp.pos _) hdvd)
 exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow
lemma z50 (K:Type*) [Field K] [NumberField K] (N:ℕ) :
  let S_N:Finset (Ideal (𝓞 K)):=z51 K N
  let P_N:Finset (Ideal (𝓞 K)):=S_N.filter Ideal.IsPrime
  (∑ n∈Icc 1 N,(z115 K n:V)*log (n:V))=∑ P∈P_N,∑ k∈(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N),log (Ideal.absNorm P:V)*(∑ m∈Icc 1 (N/(Ideal.absNorm P)^k),(z115 K m:V)):=by
 intro S_N P_N
 have hSN_mem:∀ I:Ideal (𝓞 K),I∈S_N ↔ I ≠ ⊥/\Ideal.absNorm I<=N:=z31 K N
 have hPN_mem:∀ P:Ideal (𝓞 K),P∈P_N ↔ P ≠ ⊥/\Ideal.absNorm P<=N/\P.IsPrime:=by
  intro P;simp only [P_N,mf,hSN_mem];tauto
 have hLHS:(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V))=∑ I∈S_N,log (Ideal.absNorm I:V):=by
  have hfib:=sFw (s:=S_N) (t:=Icc 1 N)
   (g:=Ideal.absNorm) (f:=fun I=>log (Ideal.absNorm I:V))
   (fun I hI=>mI.mpr ⟨nPos (fun h0 =>
    ((hSN_mem I).mp hI).1 (aNZ.mp h0)),((hSN_mem I).mp hI).2⟩)
  rw [<-hfib]
  refine sc rfl fun n hn=>?_
  rw [mI] at hn
  have hcongr:∑ I∈S_N.filter (fun I=>Ideal.absNorm I=n),log (Ideal.absNorm I:V)=((S_N.filter (fun I=>Ideal.absNorm I=n)).card:V)*log (n:V):=by
   rw [sc rfl (fun I hI=>by rw [(mf.mp hI).2]),sCt,nSm]
  rw [hcongr]
  congr 1;congr 1
  dsimp [z115]
  have hfin_n:Set.Finite {I:Ideal (𝓞 K) | Ideal.absNorm I=n}:=Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_eq n)
  change Nat.card ↑({I:Ideal (𝓞 K) | Ideal.absNorm I=n}:Set _)=_
  rw [nCe,Set.ncard_eq_toFinset_card _ hfin_n]
  symm
  refine cBj (fun I _=>I) ?_ ?_ ?_
  . intro I hI;exact hfin_n.mem_toFinset.mpr (mf.mp hI).2
  . intro _ _ _ _ h;exact h
  .
   intro I hI
   have hIn:Ideal.absNorm I=n:=hfin_n.mem_toFinset.mp hI
   have hI_ne:I ≠ ⊥:=fun h=>by rw [h,Ideal.absNorm_bot] at hIn;omega
   exact ⟨I,mf.mpr ⟨(hSN_mem I).mpr ⟨hI_ne,hIn ▸ hn.2⟩,hIn⟩,rfl⟩
 rw [hLHS]
 have hlog_I:∀ I∈S_N,log (Ideal.absNorm I:V)=∑ P∈P_N,∑ k∈(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N),
    if P^k ∣ I then log (Ideal.absNorm P:V) else 0:=by
  intro I hI
  have hI_ne:I ≠ ⊥:=((hSN_mem I).mp hI).1
  have hI_le:Ideal.absNorm I<=N:=((hSN_mem I).mp hI).2
  let F:=UniqueFactorizationMonoid.normalizedFactors I
  have hF_prod:F.prod=I:=by
   obtain ⟨u,hu⟩:=uPn hI_ne
   have hu1:(u:Ideal (𝓞 K))=1:=by rw [Ideal.one_eq_top];exact Ideal.isUnit_iff.mp u.isUnit
   rw [<-hu,hu1,mul_one]
  have hN_eq:Ideal.absNorm I=(F.map Ideal.absNorm).prod:=by
   rw [<-hF_prod,map_multiset_prod]
  have hlog_ms_aux:∀ s:Multiset (Ideal (𝓞 K)),(∀ a∈s.map Ideal.absNorm,(a:V) ≠ 0)->log ((s.map Ideal.absNorm).prod:V)=(s.map (fun P=>log (Ideal.absNorm P:V))).sum:=by
   intro s
   induction s using Multiset.induction_on with
   | empty=>intro _;simp
   | cons P s ih =>
    intro hpos
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,ncm]
    have hP0:(Ideal.absNorm P:V) ≠ 0:=hpos _ (by simp)
    have hs0:((s.map Ideal.absNorm).prod:V) ≠ 0:=by
     rw [Nat.cast_multiset_prod]
     exact Multiset.prod_ne_zero fun h0=>by
      obtain ⟨y,hy,hy0⟩:=Multiset.mem_map.mp h0
      exact hpos y (by simp [hy]) hy0
    rw [log_mul hP0 hs0,ih (fun a ha=>hpos a (by simp [ha]))]
  have hlog_ms:log (Ideal.absNorm I:V)=(F.map (fun P=>log (Ideal.absNorm P:V))).sum:=by
   rw [hN_eq]
   refine hlog_ms_aux F fun a ha=>?_
   obtain ⟨P,hP,rfl⟩:=Multiset.mem_map.mp ha
   have hP_prime:Prime P:=uPr P hP
   exact Nat.cast_ne_zero.mpr (fun h0=>hP_prime.ne_zero (aNZ.mp h0))
  rw [hlog_ms]
  have hF_sub:F.toFinset ⊆ P_N:=by
   intro P hP
   rw [mTf] at hP
   have hP_prime:Prime P:=uPr P hP
   have hP_dvd:P ∣ I:=by
    rw [<-hF_prod];exact Multiset.dvd_prod hP
   have hP_norm_le:Ideal.absNorm P<=N:=(nld (nPos (fun h0=>hI_ne (aNZ.mp h0))) (map_dvd Ideal.absNorm hP_dvd)).trans hI_le
   exact (hPN_mem P).mpr ⟨hP_prime.ne_zero,hP_norm_le,Ideal.isPrime_of_prime hP_prime⟩
  have hms_count:∀ s:Multiset (Ideal (𝓞 K)),(s.map (fun P=>log (Ideal.absNorm P:V))).sum=∑ P∈s.toFinset,(s.count P:V)*log (Ideal.absNorm P:V):=by
   intro s
   induction s using Multiset.induction_on with
   | empty=>simp
   | cons Q s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.toFinset_cons]
    by_cases hQ:Q∈s.toFinset
    .
     rw [Finset.insert_eq_of_mem hQ]
     have hsplit:∑ P∈s.toFinset,((Q ::ₘ s).count P:V)*log (Ideal.absNorm P:V)=((Q ::ₘ s).count Q:V)*log (Ideal.absNorm Q:V)+∑ P∈s.toFinset.erase Q,((Q ::ₘ s).count P:V)*log (Ideal.absNorm P:V):=(Finset.add_sum_erase _ _ hQ).symm
     have hsplit2:∑ P∈s.toFinset,(s.count P:V)*log (Ideal.absNorm P:V)=(s.count Q:V)*log (Ideal.absNorm Q:V)+∑ P∈s.toFinset.erase Q,(s.count P:V)*log (Ideal.absNorm P:V):=(Finset.add_sum_erase _ _ hQ).symm
     rw [hsplit,hsplit2,Multiset.count_cons_self,Nat.cast_add,nc1]
     have hcongr:∑ P∈s.toFinset.erase Q,((Q ::ₘ s).count P:V)*log (Ideal.absNorm P:V)=∑ P∈s.toFinset.erase Q,(s.count P:V)*log (Ideal.absNorm P:V) :=
      sc rfl fun P hP=>by
       rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hP)]
     rw [hcongr];ring
    .
     rw [sum_insert hQ,Multiset.count_cons_self,
      Multiset.count_eq_zero.mpr (by simpa [mTf] using hQ),
      Nat.cast_add,nC0,zero_add,nc1,one_mul]
     congr 1
     refine sc rfl fun P hP=>?_
     have hne:P ≠ Q:=fun h=>hQ (h ▸ hP)
     rw [Multiset.count_cons_of_ne hne]
  have hms_sum:(F.map (fun P=>log (Ideal.absNorm P:V))).sum=∑ P∈P_N,(F.count P:V)*log (Ideal.absNorm P:V):=by
   rw [hms_count F]
   refine sum_subset hF_sub fun P _ hP_not=>?_
   rw [mTf] at hP_not
   rw [Multiset.count_eq_zero.mpr hP_not,nC0,zero_mul]
  rw [hms_sum]
  refine sc rfl fun P hP=>?_
  obtain ⟨hP_ne,_,hP_isPrime⟩:=(hPN_mem P).mp hP
  have hP_prime:Prime P:=Ideal.prime_of_isPrime hP_ne hP_isPrime
  have hP_norm_ge2:2<=Ideal.absNorm P:=by
   have h0:Ideal.absNorm P ≠ 0:=fun h=>hP_ne (aNZ.mp h)
   have h1:Ideal.absNorm P ≠ 1:=fun h=>hP_isPrime.ne_top (aN1.mp h)
   omega
  have hdvd_iff:∀ k:ℕ,P^k ∣ I ↔ k<=F.count P:=by
   intro k
   have hP_normed:normalize P=P:=by
    obtain ⟨u,hu⟩:=normalize_associated P
    have hu1:(u:Ideal (𝓞 K))=1:=by rw [Ideal.one_eq_top];exact Ideal.isUnit_iff.mp u.isUnit
    have hmul1:normalize P=normalize P*(u:Ideal (𝓞 K)):=by rw [hu1,mul_one]
    exact hmul1.trans hu
   constructor
   .
    intro hdvd
    obtain ⟨J,hJ⟩:=hdvd
    have hJ_ne:J ≠ ⊥:=fun h=>hI_ne (by rw [hJ,h,Ideal.mul_bot])
    have hF_eq:F=UniqueFactorizationMonoid.normalizedFactors (P^k)+UniqueFactorizationMonoid.normalizedFactors J:=by
     dsimp [F];rw [hJ]
     exact UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k hP_ne) hJ_ne
    have hF_pow:UniqueFactorizationMonoid.normalizedFactors (P^k)=Multiset.replicate k P:=by
     rw [UniqueFactorizationMonoid.normalizedFactors_pow,UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,hP_normed,Multiset.nsmul_singleton]
    rw [hF_eq,hF_pow,Multiset.count_add,Multiset.count_replicate_self]
    omega
   .
    intro hle
    have hsub_ms:Multiset.replicate k P<=F:=Multiset.le_iff_count.mpr fun Q=>by
     by_cases hQP:Q=P
     . subst hQP;rw [Multiset.count_replicate_self];exact hle
     . rw [Multiset.count_replicate,if_neg (Ne.symm hQP)];exact Nat.zero_le _
    have hdvd_ms:(Multiset.replicate k P).prod ∣ F.prod:=Multiset.prod_dvd_prod_of_le hsub_ms
    rwa [Multiset.prod_replicate,hF_prod] at hdvd_ms
  have hcnt_le:∀ k,1<=k->k<=F.count P->k<=N/\(Ideal.absNorm P)^k<=N:=by
   intro k hk1 hkle
   have hPk_dvd:P^k ∣ I:=(hdvd_iff k).mpr hkle
   have hnorm_le:(Ideal.absNorm P)^k<=N:=by
    rw [<-map_pow]
    exact (nld (nPos (fun h0=>hI_ne (aNZ.mp h0))) (map_dvd Ideal.absNorm hPk_dvd)).trans hI_le
   have hk_le:k<=(Ideal.absNorm P)^k:=(nL2 (n:=k)).le.trans (npl hP_norm_ge2 k)
   exact ⟨hk_le.trans hnorm_le,hnorm_le⟩
  rw [<-sFt,sCt,nSm]
  congr 1;congr 1
  have hfilt:((Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N)).filter (fun k=>P^k ∣ I)=Icc 1 (F.count P):=by
   ext k
   simp only [mf,mI,hdvd_iff]
   constructor
   . rintro ⟨⟨⟨hk1,_⟩,_⟩,hle⟩;exact ⟨hk1,hle⟩
   . rintro ⟨hk1,hle⟩;exact ⟨⟨⟨hk1,(hcnt_le k hk1 hle).1⟩,(hcnt_le k hk1 hle).2⟩,hle⟩
  rw [hfilt,Nat.card_Icc];omega
 calc
  ∑ I∈S_N,log (Ideal.absNorm I:V)
   = ∑ I∈S_N,∑ P∈P_N,∑ k∈(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N),
     if P^k ∣ I then log (Ideal.absNorm P:V) else 0:=sc rfl hlog_I
  _=∑ P∈P_N,∑ k∈(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N),∑ I∈S_N,if P^k ∣ I then log (Ideal.absNorm P:V) else 0:=by
    rw [sum_comm]
    refine sc rfl fun P _=>sum_comm
  _=∑ P∈P_N,∑ k∈(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N),log (Ideal.absNorm P:V)*(∑ m∈Icc 1 (N/(Ideal.absNorm P)^k),(z115 K m:V)):=by
    refine sc rfl fun P hP=>sc rfl fun k hk=>?_
    rw [<-sFt,sCt,nSm,mCm]
    congr 1
    have hP_ne:P ≠ ⊥:=((hPN_mem P).mp hP).1
    have hPk_ne:P^k ≠ ⊥:=pow_ne_zero k hP_ne
    have hPk_norm_pos:0 < Ideal.absNorm (P^k):=nPos (fun h0=>hPk_ne (aNZ.mp h0))
    let M:=N/(Ideal.absNorm P)^k
    let S_M:Finset (Ideal (𝓞 K)):=z51 K M
    have hSM_mem:∀ J:Ideal (𝓞 K),J∈S_M ↔ J ≠ ⊥/\Ideal.absNorm J<=M:=z31 K M
    have hcard_bij:(S_N.filter (fun I=>P^k ∣ I)).card=S_M.card:=by
     symm
     refine cBj (fun J _=>P^k*J) ?_ ?_ ?_
     .
      intro J hJ
      obtain ⟨hJ_ne,hJ_le⟩:=(hSM_mem J).mp hJ
      refine mf.mpr ⟨(hSN_mem _).mpr ⟨mul_ne_zero hPk_ne hJ_ne,?_⟩,dMR _ _⟩
      rw [map_mul,map_pow]
      exact (nML _ hJ_le).trans (Nat.mul_div_le N ((Ideal.absNorm P)^k))
     .
      intro J₁ _ J₂ _ h
      exact mul_left_cancel₀ hPk_ne h
     .
      intro I hI
      rw [mf,hSN_mem] at hI
      obtain ⟨⟨hI_ne,hI_le⟩,⟨J,hIJ⟩⟩:=hI
      have hJ_ne:J ≠ ⊥:=fun h=>hI_ne (by rw [hIJ,h,Ideal.mul_bot])
      have hJ_le:Ideal.absNorm J<=M:=by
       rw [Nat.le_div_iff_mul_le (by rw [<-map_pow];exact hPk_norm_pos),mCm,<-map_pow,<-map_mul,<-hIJ]
       exact hI_le
      exact ⟨J,(hSM_mem J).mpr ⟨hJ_ne,hJ_le⟩,hIJ.symm⟩
    rw [hcard_bij]
    have hfib:=card_eq_sum_card_fiberwise (s:=S_M) (t:=Icc 1 M)
     (f:=Ideal.absNorm)
     (fun J hJ=>mI.mpr ⟨nPos (fun h0 =>
      ((hSM_mem J).mp hJ).1 (aNZ.mp h0)),((hSM_mem J).mp hJ).2⟩)
    rw [hfib,Nat.cast_sum]
    refine sc rfl fun m hm=>?_
    rw [mI] at hm
    dsimp [z115]
    congr 1
    have hfin_m:Set.Finite {I:Ideal (𝓞 K) | Ideal.absNorm I=m}:=Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_eq m)
    change _=Nat.card ↑({I:Ideal (𝓞 K) | Ideal.absNorm I=m}:Set _)
    rw [nCe,Set.ncard_eq_toFinset_card _ hfin_m]
    refine cBj (fun J _=>J) ?_ ?_ ?_
    . intro J hJ;exact hfin_m.mem_toFinset.mpr (mf.mp hJ).2
    . intro _ _ _ _ h;exact h
    .
     intro J hJ
     have hJm:Ideal.absNorm J=m:=hfin_m.mem_toFinset.mp hJ
     have hJ_ne:J ≠ ⊥:=fun h=>by rw [h,Ideal.absNorm_bot] at hJm;omega
     exact ⟨J,mf.mpr ⟨(hSM_mem J).mpr ⟨hJ_ne,hJm ▸ hm.2⟩,hJm⟩,rfl⟩
theorem z63 (K:Type*) [Field K] [NumberField K] (hI:∃ κ C_K:V,0 < κ/\0 < C_K/\∀ X:V,1<=X ->
   |(∑ n∈Icc 1 ⌊X⌋₊,(z115 K n:V)) - κ*X| <= C_K*X^(1 - 1/(2*(Module.finrank ℚ K:V)))) :
  ∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log x| <= C1:=by
 obtain ⟨κ,C_K,hκ_pos,hCK_pos,hIK⟩:=hI
 let d:ℕ:=Module.finrank ℚ K
 have hd_pos:0 < d:=Module.finrank_pos
 let δ:V:=1/(2*(d:V))
 have hδ_pos:0 < δ:=by dsimp [δ];positivity
 have hδ_le:δ<=1/2:=by
  dsimp [δ]
  have hd1:(1:V)<=(d:V):=by exact_mod_cast hd_pos
  rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
 have hIK_nat:∀ M:ℕ,1<=M ->
   |(∑ n∈Icc 1 M,(z115 K n:V)) - κ*(M:V)| <= C_K*(M:V)^(1 - δ):=by
  intro M hM
  have h:=hIK (M:V) (by exact_mod_cast hM)
  rwa [nFn] at h
 let C_A:V:=κ+C_K*(2+1/δ)+C_K
 have hLHS_est:∀ N:ℕ,1<=N ->
   |(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V)) - κ*(N:V)*log (N:V)| <= C_A*(N:V):=by
  intro N hN
  have hN_pos:(0:V) < (N:V):=by exact_mod_cast (by omega:0 < N)
  rw [z109 (fun n=>(z115 K n:V)) (fun n=>log (n:V)) N hN]
  let I:ℕ->V:=fun k=>∑ m∈Icc 1 k,(z115 K m:V)
  have hlogN:log (N:V)<=(N:V)^δ/δ:=log_le_rpow_div hN_pos.le hδ_pos
  have h1:|I N*log (N:V) - κ*(N:V)*log (N:V)| <= (C_K/δ)*(N:V):=by
   rw [show I N*log (N:V) - κ*(N:V)*log (N:V)=(I N - κ*(N:V))*log (N:V) by ring,abs_mul,aOn (lnn (by exact_mod_cast hN))]
   calc
    |I N - κ*(N:V)| * log (N:V)
     <= (C_K*(N:V)^(1 - δ))*((N:V)^δ/δ) :=
      mLm (hIK_nat N hN) hlogN (lnn (by exact_mod_cast hN)) (by positivity)
    _=(C_K/δ)*((N:V)^(1 - δ)*(N:V)^δ):=by ring
    _=(C_K/δ)*(N:V):=by rw [<-rpa hN_pos,sub_add_cancel,rp1]
  have h2:|∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))| <= (κ+C_K)*(N:V):=by
   calc
    |∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))|
     <= ∑ n∈Icc 1 (N - 1),|I n*(log (n:V) - log ((n+1:ℕ):V))|:=aSa _ _
    _<=∑ _n∈Icc 1 (N - 1),(κ+C_K):=by
      refine sls fun n hn=>?_
      have hn1:1<=n:=(mI.mp hn).1
      have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
      have hIn_nn:0<=I n:=sN fun _ _=>cn _
      have hIn_le:I n<=(κ+C_K)*(n:V):=by
       have hb:=(aLe.mp (hIK_nat n hn1)).2
       have hpow:(n:V)^(1 - δ)<=(n:V):=by
        conv_rhs=>rw [<-rp1 (n:V)]
        exact rlex (by exact_mod_cast hn1) (by linarith)
       nlinarith
      have hlog_diff:|log (n:V) - log ((n+1:ℕ):V)| <= 1/(n:V):=by
       have hle:log (n:V)<=log ((n+1:ℕ):V) :=
        lll hn_pos (by exact_mod_cast (by omega:n<=n+1))
       rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub,
        <- log_div (by positivity) hn_pos.ne']
       have h1':=ll1 (div_pos (by positivity:(0:V) < ((n+1:ℕ):V)) hn_pos)
       have heq:((n+1:ℕ):V)/(n:V) - 1=1/(n:V):=by
        push_cast;field_simp [hn_pos.ne'];ring
       linarith
      rw [abs_mul,aOn hIn_nn]
      calc
       I n*|log (n:V) - log ((n+1:ℕ):V)|
        <= ((κ+C_K)*(n:V))*(1/(n:V)) :=
         mLm hIn_le hlog_diff (abs_nonneg _) (by positivity)
       _=κ+C_K:=by field_simp [hn_pos.ne']
    _=((N - 1:ℕ):V)*(κ+C_K):=by rw [sCt,Nat.card_Icc,nSm];simp
    _<=(κ+C_K)*(N:V):=by
      have:((N - 1:ℕ):V)<=(N:V):=by exact_mod_cast Nat.sub_le N 1
      nlinarith
  have htri:|I N*log (N:V)+(∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))) - κ*(N:V)*log (N:V)| <=
    |I N*log (N:V) - κ*(N:V)*log (N:V)| +
    |∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))|:=by
   have hrew:I N*log (N:V)+(∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))) - κ*(N:V)*log (N:V)=(I N*log (N:V) - κ*(N:V)*log (N:V))+(∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))):=by ring
   rw [hrew];exact abs_add_le _ _
  refine htri.trans ?_
  dsimp [C_A]
  have hrewCA:C_K/δ*(N:V)=C_K*(1/δ)*(N:V):=by ring
  have hnnCK:0<=C_K*(N:V):=by positivity
  nlinarith
 let C_E:V:=C_K*((d:V)^2*((log 4+4)*(2+1/δ)))
 let C_H:V:=κ*((d:V)^2*8)
 have hnat_bound:∀ N:ℕ,1<=N ->
   |(∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log (N:V)| <= (C_A+C_E+C_H)/κ:=by
  intro N hN
  have hN_pos:(0:V) < (N:V):=by exact_mod_cast (by omega:0 < N)
  let S_N:Finset (Ideal (𝓞 K)):=z51 K N
  let P_N:Finset (Ideal (𝓞 K)):=S_N.filter Ideal.IsPrime
  have hPN_mem:∀ P:Ideal (𝓞 K),P∈P_N ↔ P ≠ ⊥/\Ideal.absNorm P<=N/\P.IsPrime:=by
   intro P;simp only [P_N,S_N,mf,z31];tauto
  let Q_N:Finset (Ideal (𝓞 K) × ℕ):=P_N.sigma (fun P=>(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N))
    |>.map ⟨fun x=>(x.1,x.2),fun a b h=>by
     cases a;cases b;simp only [Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;rfl⟩
  have hQN_mem:∀ x:Ideal (𝓞 K) × ℕ,x∈Q_N ↔ x.1∈P_N/\1<=x.2/\x.2<=N/\(Ideal.absNorm x.1)^x.2<=N:=by
   intro ⟨P,k⟩
   simp only [Q_N,mMp,mem_sigma,mf,mI]
   constructor
   .
    rintro ⟨⟨P',k'⟩,⟨hP',⟨hk1,hk2⟩,hle⟩,h⟩
    rcases Prod.mk.inj h with ⟨rfl,rfl⟩;exact ⟨hP',hk1,hk2,hle⟩
   . rintro ⟨hP,hk1,hk2,hle⟩;exact ⟨⟨P,k⟩,⟨hP,⟨hk1,hk2⟩,hle⟩,rfl⟩
  have hEQ:=z50 K N
  have hEQ_QN:(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V))=∑ x∈Q_N,log (Ideal.absNorm x.1:V)*(∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)):=by
   rw [hEQ]
   dsimp only [Q_N]
   rw [sum_map,sum_sigma]
   rfl
  have hfiber_le:∀ n∈Icc 1 N,(∑ x∈Q_N.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V))<=(d:V)^2*Λ n:=by
   intro n _
   let F_n:=Q_N.filter (fun x=>(Ideal.absNorm x.1)^x.2=n)
   by_cases hFn_empty:F_n=∅
   .
    change ∑ x∈F_n,log (Ideal.absNorm x.1:V)<=_
    rw [hFn_empty,sum_empty]
    exact mn (sq_nonneg _) vonMangoldt_nonneg
   obtain ⟨x₀,hx₀⟩:=Finset.nonempty_iff_ne_empty.mpr hFn_empty
   rw [mf,hQN_mem] at hx₀
   obtain ⟨hx₀_ne,_,hx₀_prime⟩:=(hPN_mem x₀.1).mp hx₀.1.1
   obtain ⟨p,hp,f₀,hf₀1,hf₀d,hf₀_eq,_⟩:=z32 K hx₀_prime hx₀_ne
   have hn_eq:n=p^(f₀*x₀.2):=by
    rw [<-hx₀.2,hf₀_eq,<-pow_mul]
   have hΛ_eq:Λ n=log (p:V):=by
    rw [hn_eq,vonMangoldt_apply_pow (by have:=hx₀.1.2.1;nlinarith:f₀*x₀.2 ≠ 0),vonMangoldt_apply_prime hp]
   rw [hΛ_eq]
   have hinj:Set.InjOn Prod.fst (F_n:Set (Ideal (𝓞 K) × ℕ)):=by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_coe,mf,hQN_mem] at hx₁ hx₂
    have hP_ne:x₁.1 ≠ ⊥:=((hPN_mem x₁.1).mp hx₁.1.1).1
    have hP_prime:x₁.1.IsPrime:=((hPN_mem x₁.1).mp hx₁.1.1).2.2
    have hN_ge2:1 < Ideal.absNorm x₁.1:=by
     have h0:Ideal.absNorm x₁.1 ≠ 0:=fun h=>hP_ne (aNZ.mp h)
     have h1:Ideal.absNorm x₁.1 ≠ 1:=fun h=>hP_prime.ne_top (aN1.mp h)
     omega
    have hpow_eq:(Ideal.absNorm x₁.1)^x₁.2=(Ideal.absNorm x₁.1)^x₂.2:=by
     rw [hx₁.2,<-hx₂.2,heq]
    exact Prod.ext heq (Nat.pow_right_injective hN_ge2 hpow_eq)
   have hcard_Fn:F_n.card<=d:=by
    rw [<-Finset.card_image_of_injOn hinj]
    refine z39 K hp (F_n.image Prod.fst) ?_
    intro P hP
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hP
    rw [mf,hQN_mem] at hx
    obtain ⟨hP_ne,_,hP_prime⟩:=(hPN_mem x.1).mp hx.1.1
    obtain ⟨q,hq,f,hf1,_,hf_eq,hq_le⟩:=z32 K hP_prime hP_ne
    have hqp:q=p:=by
     have hpow:q^(f*x.2)=p^(f₀*x₀.2):=by
      rw [pow_mul,<-hf_eq,hx.2,hn_eq]
     have hqdvd:q ∣ p^(f₀*x₀.2):=by
      rw [<-hpow];exact dvd_pow_self q (by have:=hx.1.2.1;nlinarith)
     exact (npd hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
    exact ⟨hP_prime,hP_ne,hqp ▸ hq_le⟩
   have hterm_le:∀ x∈F_n,log (Ideal.absNorm x.1:V)<=(d:V)*log (p:V):=by
    intro x hx
    rw [mf,hQN_mem] at hx
    obtain ⟨hP_ne,_,hP_prime⟩:=(hPN_mem x.1).mp hx.1.1
    obtain ⟨q,hq,f,hf1,hfd,hf_eq,_⟩:=z32 K hP_prime hP_ne
    have hqp:q=p:=by
     have hpow:q^(f*x.2)=p^(f₀*x₀.2):=by
      rw [pow_mul,<-hf_eq,hx.2,hn_eq]
     have hqdvd:q ∣ p^(f₀*x₀.2):=by
      rw [<-hpow];exact dvd_pow_self q (by have:=hx.1.2.1;nlinarith)
     exact (npd hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
    rw [hf_eq,hqp,nCp,log_pow]
    exact mlr (by exact_mod_cast hfd) (lnn (by exact_mod_cast hp.one_le))
   calc
    ∑ x∈F_n,log (Ideal.absNorm x.1:V)
     <= ∑ _x∈F_n,(d:V)*log (p:V):=sls hterm_le
    _=(F_n.card:V)*((d:V)*log (p:V)):=by simp
    _<=(d:V)*((d:V)*log (p:V)) :=
      mlr (by exact_mod_cast hcard_Fn)
       (mn (cn _) (lnn (by exact_mod_cast hp.one_le)))
    _=(d:V)^2*log (p:V):=by ring
  have hErr_bound :
    |∑ x∈Q_N,log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2)))| <= C_E*(N:V):=by
   calc
    |∑ x∈Q_N,log (Ideal.absNorm x.1:V) *
       ((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2)))|
     <= ∑ x∈Q_N,|log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2)))|:=aSa _ _
    _<=∑ x∈Q_N,log (Ideal.absNorm x.1:V)*(C_K*((N:V)/((Ideal.absNorm x.1:V)^x.2))^(1 - δ)):=by
      refine sls fun x hx=>?_
      rw [hQN_mem] at hx
      have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1).1
      have hP_pos:1<=Ideal.absNorm x.1:=nPos (fun h0=>hP_ne (aNZ.mp h0))
      have hPk_pos:(0:V) < ((Ideal.absNorm x.1:V)^x.2) :=
       pow_pos (by exact_mod_cast hP_pos) x.2
      have hX_ge1:1<=(N:V)/((Ideal.absNorm x.1:V)^x.2):=by
       rw [one_le_div hPk_pos];exact_mod_cast hx.2.2.2
      have hfl:⌊(N:V)/((Ideal.absNorm x.1:V)^x.2)⌋₊=N/(Ideal.absNorm x.1)^x.2:=by
       rw [<-nCp];exact Nat.floor_div_eq_div N ((Ideal.absNorm x.1)^x.2)
      rw [abs_mul,aOn (lnn (by exact_mod_cast hP_pos))]
      refine mll ?_ (lnn (by exact_mod_cast hP_pos))
      have h:=hIK ((N:V)/((Ideal.absNorm x.1:V)^x.2)) hX_ge1
      rwa [hfl] at h
    _=C_K*(N:V)^(1 - δ)*∑ x∈Q_N,log (Ideal.absNorm x.1:V)/(((Ideal.absNorm x.1)^x.2:ℕ):V)^(1 - δ):=by
      rw [sm]
      refine sc rfl fun x hx=>?_
      rw [hQN_mem] at hx
      have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1).1
      have hPk_pos:(0:V) < (((Ideal.absNorm x.1)^x.2:ℕ):V):=ncp.mpr (pow_pos (nPos (fun h0=>hP_ne (aNZ.mp h0))) _)
      rw [<-nCp,div_rpow hN_pos.le hPk_pos.le]
      ring
    _<=C_K*(N:V)^(1 - δ)*∑ n∈Icc 1 N,(d:V)^2*Λ n/(n:V)^(1 - δ):=by
      refine mll ?_ (by positivity)
      rw [<-sFw (s:=Q_N) (t:=Icc 1 N) (g:=fun x=>(Ideal.absNorm x.1)^x.2) (fun x hx=>by
        rw [hQN_mem] at hx
        have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1).1
        exact mI.mpr ⟨pow_pos (nPos (fun h0 =>
         hP_ne (aNZ.mp h0))) _,hx.2.2.2⟩)]
      refine sls fun n hn=>?_
      have hcongr:∑ x∈Q_N.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V)/(((Ideal.absNorm x.1)^x.2:ℕ):V)^(1 - δ)=(∑ x∈Q_N.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V))/(n:V)^(1 - δ):=by
       rw [Finset.sum_div]
       exact sc rfl fun x hx=>by rw [(mf.mp hx).2]
      rw [hcongr]
      exact ddr (hfiber_le n hn) (rn (cn _) _)
    _=C_K*(N:V)^(1 - δ)*((d:V)^2*∑ n∈Icc 1 N,Λ n/(n:V)^(1 - δ)):=by
      congr 1;rw [sm];refine sc rfl fun n _=>by ring
    _<=C_K*(N:V)^(1 - δ)*((d:V)^2*(((log 4+4)*(2+1/δ))*(N:V)^δ)):=by
      exact mll
       (mll (z22 hδ_pos hδ_le hN) (sq_nonneg _))
       (by positivity)
    _=C_E*((N:V)^(1 - δ)*(N:V)^δ):=by dsimp [C_E];ring
    _=C_E*(N:V):=by rw [<-rpa hN_pos,sub_add_cancel,rp1]
  let Q_prime:=Q_N.filter (fun x=>((Ideal.absNorm x.1)^x.2).Prime)
  let Q_higher:=Q_N.filter (fun x=>¬ ((Ideal.absNorm x.1)^x.2).Prime)
  have hQ_split:(∑ x∈Q_N,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))=(∑ x∈Q_prime,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))+(∑ x∈Q_higher,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)):=(sFa Q_N _ _).symm
  have hQ_prime_eq:(∑ x∈Q_prime,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))=∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V):=by
   rw [<-sFw (s:=Q_prime) (t:=(Icc 1 N).filter Nat.Prime) (g:=fun x=>(Ideal.absNorm x.1)^x.2) (fun x hx=>by
     rw [mf,hQN_mem] at hx
     exact mf.mpr ⟨mI.mpr ⟨hx.2.one_le,hx.1.2.2.2⟩,hx.2⟩)]
   refine sc rfl fun p hp=>?_
   rw [mf,mI] at hp
   have hterm:∀ x∈Q_prime.filter (fun x=>(Ideal.absNorm x.1)^x.2=p),log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)=log (p:V)/(p:V):=by
    intro x hx
    rw [mf,mf,hQN_mem] at hx
    have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1.1.1).1
    have hP_prime:x.1.IsPrime:=((hPN_mem x.1).mp hx.1.1.1).2.2
    have hN_ge2:2<=Ideal.absNorm x.1:=by
     have h0:Ideal.absNorm x.1 ≠ 0:=fun h=>hP_ne (aNZ.mp h)
     have h1:Ideal.absNorm x.1 ≠ 1:=fun h=>hP_prime.ne_top (aN1.mp h)
     omega
    have hk1:x.2=1:=by
     by_contra hne
     have hk2:2<=x.2:=by have:=hx.1.1.2.1;omega
     have hnotp:¬ ((Ideal.absNorm x.1)^x.2).Prime:=z69 hN_ge2 hk2
     exact hnotp (hx.2 ▸ hp.2)
    rw [hk1,pow_one] at hx ⊢
    rw [hx.2]
   rw [sc rfl hterm,sCt,nSm,mul_div_assoc']
   congr 1;congr 1;congr 1
   dsimp [z115]
   have hfin_p:Set.Finite {I:Ideal (𝓞 K) | Ideal.absNorm I=p}:=Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_eq p)
   change _=Nat.card ↑({I:Ideal (𝓞 K) | Ideal.absNorm I=p}:Set _)
   rw [nCe,Set.ncard_eq_toFinset_card _ hfin_p]
   refine cBj (fun x _=>x.1) ?_ ?_ ?_
   .
    intro x hx
    rw [mf,mf,hQN_mem] at hx
    have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1.1.1).1
    have hP_prime:x.1.IsPrime:=((hPN_mem x.1).mp hx.1.1.1).2.2
    have hN_ge2:2<=Ideal.absNorm x.1:=by
     have h0:Ideal.absNorm x.1 ≠ 0:=fun h=>hP_ne (aNZ.mp h)
     have h1:Ideal.absNorm x.1 ≠ 1:=fun h=>hP_prime.ne_top (aN1.mp h)
     omega
    have hk1:x.2=1:=by
     by_contra hne
     exact z69 hN_ge2 (by have:=hx.1.1.2.1;omega) (hx.2 ▸ hp.2)
    rw [hk1,pow_one] at hx
    exact hfin_p.mem_toFinset.mpr hx.2
   .
    intro x₁ hx₁ x₂ hx₂ h1
    rw [mf,mf,hQN_mem] at hx₁ hx₂
    have hN1_ge2:2<=Ideal.absNorm x₁.1:=by
     have hP_ne:=((hPN_mem x₁.1).mp hx₁.1.1.1).1
     have hP_prime:=((hPN_mem x₁.1).mp hx₁.1.1.1).2.2
     have h0:Ideal.absNorm x₁.1 ≠ 0:=fun h=>hP_ne (aNZ.mp h)
     have h1':Ideal.absNorm x₁.1 ≠ 1:=fun h=>hP_prime.ne_top (aN1.mp h)
     omega
    have hN2_ge2:2<=Ideal.absNorm x₂.1:=by
     have hP_ne:=((hPN_mem x₂.1).mp hx₂.1.1.1).1
     have hP_prime:=((hPN_mem x₂.1).mp hx₂.1.1.1).2.2
     have h0:Ideal.absNorm x₂.1 ≠ 0:=fun h=>hP_ne (aNZ.mp h)
     have h1':Ideal.absNorm x₂.1 ≠ 1:=fun h=>hP_prime.ne_top (aN1.mp h)
     omega
    have hk1:x₁.2=1:=by
     by_contra hne;exact z69 hN1_ge2 (by have:=hx₁.1.1.2.1;omega) (hx₁.2 ▸ hp.2)
    have hk2:x₂.2=1:=by
     by_contra hne;exact z69 hN2_ge2 (by have:=hx₂.1.1.2.1;omega) (hx₂.2 ▸ hp.2)
    exact Prod.ext h1 (hk1.trans hk2.symm)
   .
    intro I hI_mem
    have hI:Ideal.absNorm I=p:=hfin_p.mem_toFinset.mp hI_mem
    have hI_ne:I ≠ ⊥:=fun h=>by rw [h,Ideal.absNorm_bot] at hI;exact hp.2.ne_zero hI.symm
    have hI_prime:I.IsPrime :=
     Ideal.isPrime_of_irreducible_absNorm (by rw [hI];exact (Nat.irreducible_iff_nat_prime p).mpr hp.2)
    refine ⟨(I,1),?_,rfl⟩
    rw [mf,mf,hQN_mem]
    refine ⟨⟨⟨(hPN_mem I).mpr ⟨hI_ne,hI ▸ hp.1.2,hI_prime⟩,le_rfl,hN,by rw [pow_one,hI];exact hp.1.2⟩,
     by rw [pow_one,hI];exact hp.2⟩,by rw [pow_one,hI]⟩
  have hQ_higher_le:(∑ x∈Q_higher,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))<=(d:V)^2*8:=by
   have hsub_fib:∀ x∈Q_higher,(Ideal.absNorm x.1)^x.2∈(Icc 1 N).filter (fun n=>¬ n.Prime):=by
    intro x hx
    rw [mf,hQN_mem] at hx
    have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1.1).1
    exact mf.mpr ⟨mI.mpr ⟨pow_pos (nPos (fun h0 =>
     hP_ne (aNZ.mp h0))) _,hx.1.2.2.2⟩,hx.2⟩
   rw [<-sFw hsub_fib]
   have hterm_n:∀ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),(∑ x∈Q_higher.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))<=(d:V)^2*(if ∃ p m:ℕ,p.Prime/\2<=m/\n=p^m then Λ n/(n:V) else 0):=by
    intro n hn
    rw [mf] at hn
    by_cases hpow:∃ p m:ℕ,p.Prime/\2<=m/\n=p^m
    .
     rw [if_pos hpow]
     have hsubQ:Q_higher.filter (fun x=>(Ideal.absNorm x.1)^x.2=n) ⊆
       Q_N.filter (fun x=>(Ideal.absNorm x.1)^x.2=n) :=
      Finset.filter_subset_filter _ (fsF _ _)
     have hcongr:∑ x∈Q_higher.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)=(∑ x∈Q_higher.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V))/(n:V):=by
      rw [Finset.sum_div]
      refine sc rfl fun x hx=>?_
      rw [<-nCp,(mf.mp hx).2]
     rw [hcongr,<-mul_div_assoc]
     refine ddr ?_ (cn _)
     exact (sln hsubQ fun x hx _ =>
      lnn (by
       rw [mf,hQN_mem] at hx
       have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1.1).1
       exact_mod_cast nPos (fun h0=>hP_ne (aNZ.mp h0)))).trans
      (hfiber_le n hn.1)
    .
     rw [if_neg hpow,mul_zero]
     refine le_of_eq (Finset.sum_eq_zero fun x hx=>?_)
     exfalso
     rw [mf,mf,hQN_mem] at hx
     obtain ⟨hP_ne,_,hP_prime⟩:=(hPN_mem x.1).mp hx.1.1.1
     obtain ⟨p,hp,f,hf1,_,hf_eq,_⟩:=z32 K hP_prime hP_ne
     have hneq:n=p^(f*x.2):=by rw [<-hx.2,hf_eq,<-pow_mul]
     have hm2:2<=f*x.2:=by
      by_contra hlt
      have hm1:f*x.2=1:=by have:=hx.1.1.2.1;nlinarith
      rw [hm1,pow_one] at hneq
      exact hn.2 (hneq ▸ hp)
     exact hpow ⟨p,f*x.2,hp,hm2,hneq⟩
   have hpp_sum:(∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),
      if ∃ p m:ℕ,p.Prime/\2<=m/\n=p^m then Λ n/(n:V) else 0)<=8:=by
    rw [<-sFt]
    let PP:=((Icc 1 N).filter (fun n=>¬ n.Prime)).filter
     (fun n=>∃ p m:ℕ,p.Prime/\2<=m/\n=p^m)
    have hsub_PP:PP ⊆ ((Icc 2 N).filter Nat.Prime).biUnion
      (fun p=>(Icc 2 N).image (fun m=>p^m)):=by
     intro n hn
     rw [mf,mf,mI] at hn
     obtain ⟨p,m,hp,hm2,rfl⟩:=hn.2
     rw [Finset.mem_biUnion]
     have hp_le:p<=N:=(Nat.le_self_pow (by omega) p).trans hn.1.1.2
     have hm_le:m<=N:=((nL2 (n:=m)).le.trans (npl hp.two_le m)).trans hn.1.1.2
     exact ⟨p,mf.mpr ⟨mI.mpr ⟨hp.two_le,hp_le⟩,hp⟩,mem_image.mpr ⟨m,mI.mpr ⟨hm2,hm_le⟩,rfl⟩⟩
    calc
     ∑ n∈PP,Λ n/(n:V)
      <= ∑ n∈((Icc 2 N).filter Nat.Prime).biUnion
        (fun p=>(Icc 2 N).image (fun m=>p^m)),Λ n/(n:V) :=
       sln hsub_PP fun _ _ _=>dn vonMangoldt_nonneg (cn _)
     _<=∑ p∈(Icc 2 N).filter Nat.Prime,∑ n∈(Icc 2 N).image (fun m=>p^m),Λ n/(n:V):=z97 fun _=>dn vonMangoldt_nonneg (cn _)
     _<=∑ p∈(Icc 2 N).filter Nat.Prime,2*log (p:V)/((p:V)^2):=by
       refine sls fun p hp=>?_
       have hprime:p.Prime:=(mf.mp hp).2
       have hp2:(2:V)<=(p:V):=by exact_mod_cast hprime.two_le
       have hp_pos:(0:V) < (p:V):=by linarith
       rw [sum_image (fun m₁ _ m₂ _ h=>Nat.pow_right_injective hprime.one_lt h)]
       have hterm:∀ m∈Icc 2 N,Λ (p^m)/((p^m:ℕ):V)=log (p:V)*((p:V)⁻¹^m):=by
        intro m hm
        rw [vonMangoldt_apply_pow (by have:=(mI.mp hm).1;omega),vonMangoldt_apply_prime hprime,nCp,div_eq_mul_inv,inv_pow]
       rw [sc rfl hterm,<-sm]
       have hgeom:(∑ m∈Icc 2 N,(p:V)⁻¹^m)<=2/((p:V)^2):=by
        have hshift:(∑ m∈Icc 2 N,(p:V)⁻¹^m)=(p:V)⁻¹^2*∑ j∈range (N - 1),(p:V)⁻¹^j:=by
         rw [sm]
         by_cases hN2:N < 2
         .
          have h1:Icc 2 N=∅:=Finset.Icc_eq_empty (by omega)
          have h2:N - 1=0\/N=1:=by omega
          rcases h2 with h0 | h1'
          . simp [h1,h0]
          . subst h1';simp
         .
          refine sum_bij (fun m _=>m - 2) ?_ ?_ ?_ ?_
          . intro m hm;rw [mI] at hm;rw [mR];omega
          . intro m₁ hm₁ m₂ hm₂ h;rw [mI] at hm₁ hm₂;omega
          .
           intro j hj;rw [mR] at hj
           exact ⟨j+2,mI.mpr ⟨by omega,by omega⟩,by omega⟩
          .
           intro m hm;rw [mI] at hm
           rw [<-pow_add,show 2+(m - 2)=m by omega]
        rw [hshift,inv_pow]
        have h1p:(p:V)⁻¹<=1/2:=by rw [one_div];exact inv_anti₀ (by norm_num) hp2
        have hgs:(∑ j∈range (N - 1),(p:V)⁻¹^j)<=2:=by
         have hle:(∑ j∈range (N - 1),(p:V)⁻¹^j)<=∑ j∈range (N - 1),((1/2:V)^j) :=
          sls fun j _=>pL (by positivity) h1p j
         refine hle.trans ?_
         rw [geom_sum_eq (by norm_num:(1/2:V) ≠ 1)]
         have hnn:(0:V)<=(1/2:V)^(N - 1):=by positivity
         rw [div_le_iff_of_neg (by norm_num)]
         linarith
        calc
         ((p:V)^2)⁻¹*∑ j∈range (N - 1),(p:V)⁻¹^j
          <= ((p:V)^2)⁻¹*2:=mll hgs (by positivity)
         _=2/(p:V)^2:=by ring
       calc
        log (p:V)*∑ m∈Icc 2 N,(p:V)⁻¹^m
         <= log (p:V)*(2/(p:V)^2) :=
          mll hgeom (lnn (by linarith))
        _=2*log (p:V)/(p:V)^2:=by ring
     _<=∑ n∈Icc 2 N,2*log (n:V)/((n:V)^2):=sln (fsF _ _) fun n hn _ =>
        dn (mn (by norm_num) (lnn (by exact_mod_cast (by have:=(mI.mp hn).1;omega:1<=n))))
         (sq_nonneg _)
     _=2*∑ n∈Icc 2 N,log (n:V)/((n:V)^2):=by
       rw [sm];refine sc rfl fun n _=>by ring
     _<=2*4:=mll (z82 N) (by norm_num)
     _=8:=by norm_num
   calc
    ∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),
       ∑ x∈Q_higher.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)
     <= ∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),(d:V)^2*(if ∃ p m:ℕ,p.Prime/\2<=m/\n=p^m then Λ n/(n:V) else 0):=sls hterm_n
    _=(d:V)^2*∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),(if ∃ p m:ℕ,p.Prime/\2<=m/\n=p^m then Λ n/(n:V) else 0):=(sm _ _ _).symm
    _<=(d:V)^2*8:=mll hpp_sum (sq_nonneg _)
  have hQ_higher_nn:0<=∑ x∈Q_higher,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2) :=
   sN fun x hx=>by
    rw [mf,hQN_mem] at hx
    have hP_ne:x.1 ≠ ⊥:=((hPN_mem x.1).mp hx.1.1).1
    exact dn (lnn (by exact_mod_cast nPos (fun h0=>hP_ne (aNZ.mp h0))))
     (pNn (cn _) _)
  have hcomb:(κ*(N:V))*((∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log (N:V))=((∑ n∈Icc 1 N,(z115 K n:V)*log (n:V)) - κ*(N:V)*log (N:V)) - (∑ x∈Q_N,log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2)))) - (κ*(N:V))*(∑ x∈Q_higher,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)):=by
   have hsum_diff:(∑ x∈Q_N,log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2))))=(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V)) - (κ*(N:V))*(∑ x∈Q_N,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)):=by
    rw [hEQ_QN,sm,<-sum_sub_distrib]
    refine sc rfl fun x _=>by ring
   rw [hsum_diff,hQ_split,hQ_prime_eq]
   ring
  have habs_mul:|(κ*(N:V))*((∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log (N:V))| <= (C_A+C_E+C_H)*(N:V):=by
   rw [hcomb]
   have h1:=hLHS_est N hN
   have h2:=hErr_bound
   have h3:|(κ*(N:V))*∑ x∈Q_higher,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)| <= C_H*(N:V):=by
    rw [abs_mul,aOn (by positivity),aOn hQ_higher_nn]
    dsimp [C_H]
    nlinarith [mll hQ_higher_le (mn hκ_pos.le hN_pos.le)]
   refine (abs_sub _ _).trans ((aLa (abs_sub _ _) le_rfl).trans ?_)
   linarith
  rw [abs_mul,abs_of_pos (mul_pos hκ_pos hN_pos)] at habs_mul
  rw [lDi hκ_pos,mCm]
  have hdiv:=ddr habs_mul hN_pos.le
  rw [mul_assoc,mCm (N:V),<-mul_assoc,mul_div_cancel_right₀ _ hN_pos.ne',mul_div_cancel_right₀ _ hN_pos.ne'] at hdiv
  exact hdiv
 let C1:V:=(C_A+C_E+C_H)/κ+1
 have hC₁_pos:0 < C1:=by
  dsimp [C1,C_A,C_E,C_H]
  have:0<=(κ+C_K*(2+1/δ)+C_K+C_K*((d:V)^2*((log 4+4)*(2+1/δ)))+κ*((d:V)^2*8))/κ:=by
   have:0 < log 4:=lpos (by norm_num)
   positivity
  linarith
 refine ⟨C1,hC₁_pos,?_⟩
 intro x hx1
 have hfl_ge1:1<=⌊x⌋₊:=(nlf (by linarith)).mpr (by simpa using hx1)
 have hfl_pos:(0:V) < (⌊x⌋₊:V):=by exact_mod_cast (by omega:0 < ⌊x⌋₊)
 have hlog_diff:|log (⌊x⌋₊:V) - log x| <= 1:=by
  have hle:log (⌊x⌋₊:V)<=log x:=lll hfl_pos (nfl (by linarith))
  rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub,<-log_div (by linarith) hfl_pos.ne']
  have h1:=ll1 (div_pos (by linarith:0 < x) hfl_pos)
  have hlt:x < (⌊x⌋₊:V)+1:=Nat.lt_floor_add_one x
  have hdiv:x/(⌊x⌋₊:V) - 1<=1/(⌊x⌋₊:V):=by
   rw [div_sub_one hfl_pos.ne'];exact ddr (by linarith) hfl_pos.le
  have hinv:1/(⌊x⌋₊:V)<=1:=by rw [div_le_one hfl_pos];exact_mod_cast hfl_ge1
  linarith
 have hnat:=hnat_bound ⌊x⌋₊ hfl_ge1
 have htri:|(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log x| <=
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log (⌊x⌋₊:V)| +
   |log (⌊x⌋₊:V) - log x|:=abs_sub_le _ _ _
 dsimp [C1];linarith
lemma z104 {a ρ:ℕ->ℕ} {D1:ℕ} (hD1:1<=D1) (heq:∀ p:ℕ,p.Prime->¬ p ∣ D1->a p=ρ p) (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(a p:V)*log (p:V)/(p:V)) - log x| <= C1) :
  ∃ C₁':V,0 < C₁'/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C₁':=by
 obtain ⟨C1,hC₁_pos,hC1⟩:=hM1
 let B:V:=∑ p∈D1.primeFactors,|(ρ p:V) - (a p:V)| * log (p:V)/(p:V)
 have hB_nn:0<=B:=sN fun p hp =>
  dn (mn (abs_nonneg _) (lnn (by exact_mod_cast (ppf hp).one_le)))
   (cn _)
 refine ⟨C1+B,by linarith,?_⟩
 intro x hx1
 have hdiff:|(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(a p:V)*log (p:V)/(p:V))| <= B:=by
  rw [<-sum_sub_distrib]
  calc
   |∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ((ρ p:V)*log (p:V)/(p:V) - (a p:V)*log (p:V)/(p:V))|
    <= ∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,
      |(ρ p:V) - (a p:V)| * log (p:V)/(p:V):=by
     refine (aSa _ _).trans (sls fun p hp=>?_)
     have hp_pr:p.Prime:=(mf.mp hp).2
     rw [show (ρ p:V)*log (p:V)/(p:V) - (a p:V)*log (p:V)/(p:V)=((ρ p:V) - (a p:V))*(log (p:V)/(p:V)) by ring,abs_mul,aOn (dn (lnn (by exact_mod_cast hp_pr.one_le)) (cn _)),mul_div_assoc]
   _=∑ p∈((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p=>p ∣ D1),
      |(ρ p:V) - (a p:V)| * log (p:V)/(p:V):=by
     symm
     refine sum_subset (fsF _ _) fun p hp hnot=>?_
     have hp_pr:p.Prime:=(mf.mp hp).2
     have hndvd:¬ p ∣ D1:=fun hd=>hnot (mf.mpr ⟨hp,hd⟩)
     rw [heq p hp_pr hndvd,sub_self,abs_zero,zero_mul,zero_div]
   _<=B:=by
     refine sln ?_ fun p hp _ =>
      dn (mn (abs_nonneg _) (lnn (by exact_mod_cast (ppf hp).one_le)))
       (cn _)
     intro p hp
     rw [mf,mf] at hp
     exact nmp.mpr ⟨hp.1.2,hp.2,by omega⟩
 have htri:=abs_sub_le
  (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V))
  (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(a p:V)*log (p:V)/(p:V))
  (log x)
 linarith [hC1 x hx1]
theorem z86 {ρ:ℕ->ℕ} (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1) :
  ∃ C₂:V,0 < C₂/\∀ x:V,2<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂:=by
 obtain ⟨C1,hC₁_pos,hC1⟩:=hM1
 have hlog2_pos:0 < log 2:=lpos (by norm_num)
 let C_nat:V:=1+|log (log 2)| + 2*C1/log 2+1/(2*log 2)
 have hnat:∀ N:ℕ,2<=N ->
   |(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log (N:V))| <= C_nat:=by
  intro N hN
  let f:ℕ->V:=fun n=>if n.Prime then (ρ n:V)*log (n:V)/(n:V) else 0
  let S:ℕ->V:=fun k=>∑ m∈Icc 1 k,f m
  have hS_eq:∀ k:ℕ,S k=∑ p∈(Icc 1 k).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V):=fun k=>(sFt _ _).symm
  have hS_err:∀ k:ℕ,1<=k->|S k - log (k:V)| <= C1:=fun k hk=>by
   rw [hS_eq k]
   have h:=hC1 (k:V) (by exact_mod_cast hk)
   rwa [nFn] at h
  have hS1:S 1=0:=by simp [S,f,Nat.not_prime_one]
  let g:ℕ->V:=fun n=>if n<=1 then 0 else 1/log (n:V)
  have hlhs:(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V))=∑ n∈Icc 1 N,f n*g n:=by
   rw [sFt]
   refine sc rfl fun n _=>?_
   dsimp [f,g]
   split_ifs with hp h1
   . exfalso;exact absurd h1 (by have:=hp.two_le;omega)
   .
    have hlog_ne:log (n:V) ≠ 0:=(lpos (by exact_mod_cast hp.one_lt)).ne'
    field_simp [hlog_ne]
   . simp
   . simp
  rw [hlhs,z109 f g N (by omega)]
  have hgN:g N=1/log (N:V):=if_neg (by omega)
  have hsum_drop1:(∑ n∈Icc 1 (N - 1),S n*(g n - g (n+1)))=∑ n∈Icc 2 (N - 1),S n*(1/log (n:V) - 1/log ((n+1:ℕ):V)):=by
   by_cases hN2:N=2
   . subst hN2;simp [hS1]
   have hsplit:Icc 1 (N - 1)=insert 1 (Icc 2 (N - 1)):=by
    ext m;simp only [mI,mem_insert];omega
   rw [hsplit,sum_insert (by simp),hS1,zero_mul,zero_add]
   refine sc rfl fun n hn=>?_
   have hn2:2<=n:=(mI.mp hn).1
   simp only [g,if_neg (by omega:¬ n<=1),if_neg (by omega:¬ n+1<=1)]
  rw [hgN,hsum_drop1]
  let E:ℕ->V:=fun n=>S n - log (n:V)
  have hrew_sum:S N*(1/log (N:V))+(∑ n∈Icc 2 (N - 1),S n*(1/log (n:V) - 1/log ((n+1:ℕ):V)))=1+E N/log (N:V)+(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))):=by
   have hNlog_ne:log (N:V) ≠ 0:=(lpos (by exact_mod_cast (by omega:1 < N))).ne'
   have h1:S N*(1/log (N:V))=1+E N/log (N:V):=by
    dsimp [E];field_simp [hNlog_ne];ring
   have h2:(∑ n∈Icc 2 (N - 1),S n*(1/log (n:V) - 1/log ((n+1:ℕ):V)))=(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))):=by
    rw [<-sA]
    refine sc rfl fun n _=>by dsimp [E];ring
   rw [h1,h2];ring
  rw [hrew_sum]
  have hE_sum:|∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))| <= C1/log 2:=by
   calc
    |∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))|
     <= ∑ n∈Icc 2 (N - 1),|E n| * (1/log (n:V) - 1/log ((n+1:ℕ):V)):=by
      refine (aSa _ _).trans (sls fun n hn=>?_)
      have hn2:2<=n:=(mI.mp hn).1
      have hlog_pos:0 < log (n:V):=lpos (by exact_mod_cast (by omega:1 < n))
      have hlog_le:log (n:V)<=log ((n+1:ℕ):V) :=
       lll (by positivity) (by exact_mod_cast (by omega:n<=n+1))
      have hnn:0<=1/log (n:V) - 1/log ((n+1:ℕ):V):=sNn.mpr (oDl hlog_pos hlog_le)
      rw [abs_mul,aOn hnn]
    _<=∑ n∈Icc 2 (N - 1),C1*(1/log (n:V) - 1/log ((n+1:ℕ):V)):=by
      refine sls fun n hn=>?_
      have hn2:2<=n:=(mI.mp hn).1
      have hlog_pos:0 < log (n:V):=lpos (by exact_mod_cast (by omega:1 < n))
      have hlog_le:log (n:V)<=log ((n+1:ℕ):V) :=
       lll (by positivity) (by exact_mod_cast (by omega:n<=n+1))
      exact mlr (hS_err n (by omega))
       (sNn.mpr (oDl hlog_pos hlog_le))
    _=C1*∑ n∈Icc 2 (N - 1),(1/log (n:V) - 1/log ((n+1:ℕ):V)):=(sm _ _ _).symm
    _<=C1*(1/log 2):=by
      refine mll ?_ hC₁_pos.le
      by_cases hN2:N - 1 < 2
      . rw [Finset.Icc_eq_empty (by omega),sum_empty];positivity
      .
       have htel:∀ M:ℕ,2<=M ->
         (∑ n∈Icc 2 M,(1/log (n:V) - 1/log ((n+1:ℕ):V))) =
         1/log 2 - 1/log ((M+1:ℕ):V):=by
        intro M hM
        induction M with
        | zero=>omega
        | succ m ihm =>
         by_cases hm:m < 2
         .
          have hm1:m=1:=by omega
          subst hm1;norm_num
         . rw [sIt (by omega:2<=m+1),ihm (by omega)];ring
       rw [htel (N - 1) (by omega)]
       have:0<=1/log (((N - 1+1:ℕ):V)) :=
        dn zero_le_one (lnn (by exact_mod_cast (by omega:1<=N - 1+1)))
       linarith
    _=C1/log 2:=by ring
  have htel_ll:log (log (N:V)) - log (log 2)=∑ n∈Icc 2 (N - 1),(log (log ((n+1:ℕ):V)) - log (log (n:V))):=by
   have htel:∀ M:ℕ,2<=M->(∑ n∈Icc 2 (M - 1),(log (log ((n+1:ℕ):V)) - log (log (n:V))))=log (log (M:V)) - log (log 2):=by
    intro M hM
    induction M with
    | zero=>omega
    | succ m ihm =>
     by_cases hm:m < 2
     .
      have hm1:m=1:=by omega
      subst hm1;norm_num
     .
      have hsub:m+1 - 1=m:=by omega
      rw [hsub]
      have hsplit:Icc 2 m=insert m (Icc 2 (m - 1)):=by
       ext j;simp only [mI,mem_insert];omega
      rw [hsplit,sum_insert (by simp;omega),ihm (by omega)]
      ring
   exact (htel N hN).symm
  have hmain_diff:|(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V))) - (log (log (N:V)) - log (log 2))| <= 1/(2*log 2):=by
   rw [htel_ll,<-sum_sub_distrib]
   have hterm:∀ n∈Icc 2 (N - 1),
     |log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)) - (log (log ((n+1:ℕ):V)) - log (log (n:V)))| <=
     1/((n:V)*log (n:V)) - 1/(((n+1:ℕ):V)*log ((n+1:ℕ):V)):=by
    intro n hn
    have hn2:2<=n:=(mI.mp hn).1
    have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
    have hn1_pos:(0:V) < ((n+1:ℕ):V):=by exact_mod_cast (by omega:0 < n+1)
    have hln_pos:0 < log (n:V):=lpos (by exact_mod_cast (by omega:1 < n))
    have hln1_pos:0 < log ((n+1:ℕ):V):=lpos (by exact_mod_cast (by omega:1 < n+1))
    have hln_le:log (n:V)<=log ((n+1:ℕ):V) :=
     lll hn_pos (by exact_mod_cast (by omega:n<=n+1))
    have hlog_hi:log ((n+1:ℕ):V) - log (n:V)<=1/(n:V):=by
     rw [<-log_div hn1_pos.ne' hn_pos.ne']
     have h1:=ll1 (div_pos hn1_pos hn_pos)
     have h2:((n+1:ℕ):V)/(n:V) - 1=1/(n:V):=by push_cast;field_simp [hn_pos.ne'];ring
     linarith
    have hlog_lo:1/((n+1:ℕ):V)<=log ((n+1:ℕ):V) - log (n:V):=by
     have h1:=ll1 (div_pos hn_pos hn1_pos)
     rw [log_div hn_pos.ne' hn1_pos.ne'] at h1
     have h2:(n:V)/((n+1:ℕ):V) - 1=-(1/((n+1:ℕ):V)):=by
      push_cast;field_simp [hn1_pos.ne'];ring
     linarith
    have hA_eq:log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V))=(log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V):=by
     field_simp [hln_pos.ne',hln1_pos.ne']
    have hA_lo:1/(((n+1:ℕ):V)*log ((n+1:ℕ):V))<=(log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V):=by
     rw [show 1/(((n+1:ℕ):V)*log ((n+1:ℕ):V))=(1/((n+1:ℕ):V))/log ((n+1:ℕ):V) by ring]
     exact ddr hlog_lo hln1_pos.le
    have hA_hi:(log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V)<=1/((n:V)*log (n:V)):=by
     calc
      (log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V)
       <= (1/(n:V))/log ((n+1:ℕ):V):=ddr hlog_hi hln1_pos.le
      _<=(1/(n:V))/log (n:V) :=
        dLl (by positivity) hln_pos hln_le
      _=1/((n:V)*log (n:V)):=by ring
    have hB_hi:log (log ((n+1:ℕ):V)) - log (log (n:V))<=1/((n:V)*log (n:V)):=by
     rw [<-log_div hln1_pos.ne' hln_pos.ne']
     have h1:=ll1 (div_pos hln1_pos hln_pos)
     have h2:log ((n+1:ℕ):V)/log (n:V) - 1=(log ((n+1:ℕ):V) - log (n:V))/log (n:V):=by
      field_simp [hln_pos.ne']
     have h3:(log ((n+1:ℕ):V) - log (n:V))/log (n:V)<=1/((n:V)*log (n:V)):=by
      rw [show 1/((n:V)*log (n:V))=(1/(n:V))/log (n:V) by ring]
      exact ddr hlog_hi hln_pos.le
     linarith
    have hB_lo:1/(((n+1:ℕ):V)*log ((n+1:ℕ):V))<=log (log ((n+1:ℕ):V)) - log (log (n:V)):=by
     have h1:=ll1 (div_pos hln_pos hln1_pos)
     rw [log_div hln_pos.ne' hln1_pos.ne'] at h1
     have h2:log (n:V)/log ((n+1:ℕ):V) - 1=-((log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V)):=by
      field_simp [hln1_pos.ne'];ring
     linarith
    rw [hA_eq,aLe];constructor <;> linarith
   calc
    |∑ n∈Icc 2 (N - 1),
       (log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)) - (log (log ((n+1:ℕ):V)) - log (log (n:V))))|
     <= ∑ n∈Icc 2 (N - 1),(1/((n:V)*log (n:V)) - 1/(((n+1:ℕ):V)*log ((n+1:ℕ):V))):=(aSa _ _).trans (sls hterm)
    _<=1/(2*log 2):=by
      by_cases hN2:N - 1 < 2
      . rw [Finset.Icc_eq_empty (by omega),sum_empty];positivity
      .
       have htel:∀ M:ℕ,2<=M ->
         (∑ n∈Icc 2 M,(1/((n:V)*log (n:V)) - 1/(((n+1:ℕ):V)*log ((n+1:ℕ):V)))) =
         1/(2*log 2) - 1/(((M+1:ℕ):V)*log ((M+1:ℕ):V)):=by
        intro M hM
        induction M with
        | zero=>omega
        | succ m ihm =>
         by_cases hm:m < 2
         .
          have hm1:m=1:=by omega
          subst hm1;norm_num
         . rw [sIt (by omega:2<=m+1),ihm (by omega)];ring
       rw [htel (N - 1) (by omega)]
       have:0<=1/((((N - 1+1:ℕ):V))*log (((N - 1+1:ℕ):V))):=dn zero_le_one (mn (cn _) (lnn (by exact_mod_cast (by omega:1<=N - 1+1))))
       linarith
  have hEN:|E N/log (N:V)| <= C1/log 2:=by
   have hlogN:log 2<=log (N:V) :=
    lll (by norm_num) (by exact_mod_cast hN)
   rw [abs_div,abs_of_pos (lTl hlog2_pos hlogN)]
   exact (ddr (hS_err N (by omega)) (lTl hlog2_pos hlogN).le).trans
    (dLl hC₁_pos.le hlog2_pos hlogN)
  have hrew:1+E N/log (N:V)+(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))) - log (log (N:V))=(1 - log (log 2))+E N/log (N:V)+((∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V))) - (log (log (N:V)) - log (log 2)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))):=by ring
  rw [hrew]
  have h1_ll2:|1 - log (log 2)| <= 1+|log (log 2)|:=by
   have:=abs_sub (1:V) (log (log 2));simpa using this
  refine (abs_add_le _ _).trans ?_
  refine (aLa ((abs_add_le _ _).trans (aLa (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
  have h2C:2*C1/log 2=C1/log 2+C1/log 2:=by ring
  dsimp [C_nat];linarith
 refine ⟨C_nat+1/log 2,by dsimp [C_nat];positivity,?_⟩
 intro x hx2
 have hfl2:2<=⌊x⌋₊:=(nlf (by linarith)).mpr hx2
 have hfl_pos:(0:V) < (⌊x⌋₊:V):=by exact_mod_cast (by omega:0 < ⌊x⌋₊)
 have hlogfl:log 2<=log (⌊x⌋₊:V):=lll (by norm_num) (by exact_mod_cast hfl2)
 have hll_diff:|log (log (⌊x⌋₊:V)) - log (log x)| <= 1/log 2:=by
  have hlog_le:log (⌊x⌋₊:V)<=log x:=lll hfl_pos (nfl (by linarith))
  have hlogfl_pos:0 < log (⌊x⌋₊:V):=lTl hlog2_pos hlogfl
  have hlogx_pos:0 < log x:=lTl hlogfl_pos hlog_le
  rw [abs_of_nonpos (sub_nonpos.mpr (lll hlogfl_pos hlog_le)),neg_sub,
   <- log_div hlogx_pos.ne' hlogfl_pos.ne']
  have h1:=ll1 (div_pos hlogx_pos hlogfl_pos)
  have h2:log x/log (⌊x⌋₊:V) - 1=(log x - log (⌊x⌋₊:V))/log (⌊x⌋₊:V):=by
   field_simp [hlogfl_pos.ne']
  have hlog_step:log x - log (⌊x⌋₊:V)<=1:=by
   rw [<-log_div (by linarith) hfl_pos.ne']
   have h3:=ll1 (div_pos (by linarith:0 < x) hfl_pos)
   have h4:x/(⌊x⌋₊:V) - 1<=1/(⌊x⌋₊:V):=by
    rw [div_sub_one hfl_pos.ne'];exact ddr (by linarith [Nat.lt_floor_add_one x]) hfl_pos.le
   have h5:1/(⌊x⌋₊:V)<=1:=by rw [div_le_one hfl_pos];exact_mod_cast (by omega:1<=⌊x⌋₊)
   linarith
  have h3:(log x - log (⌊x⌋₊:V))/log (⌊x⌋₊:V)<=1/log 2:=(ddr hlog_step hlogfl_pos.le).trans (oDl hlog2_pos hlogfl)
  linarith
 have htri:=abs_sub_le
  (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V))
  (log (log (⌊x⌋₊:V))) (log (log x))
 linarith [hnat ⌊x⌋₊ hfl2]
lemma z95 {ρ:ℕ->ℕ} {g:ℕ} (hρ_le:∀ p:ℕ,p.Prime->ρ p<=g) (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂) :
  ∃ c₁:V,0 < c₁/\∀ z:V,(max (g+2) 3:V)<=z->c₁*log z<=∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹:=by
 obtain ⟨C₂,hC₂_pos,hC₂⟩:=hM2
 let S_small:V:=∑ p∈(Icc 1 g).filter Nat.Prime,(ρ p:V)/(p:V)
 refine ⟨exp (-(C₂+S_small)),exp_pos _,?_⟩
 intro z hz
 have hz2:2<=z:=lTr (by norm_num:(2:V)<=(3:V)) (lTr (lmr _ _) hz)
 have hlogz_pos:0 < log z:=lpos (by linarith)
 have hpos_term:∀ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,0 < (1 - (ρ p:V)/(p:V))⁻¹:=by
  intro p hp
  rw [mf,mI] at hp
  rw [inv_pos,sPs,div_lt_one (by exact_mod_cast hp.2.pos)]
  exact_mod_cast lLt (hρ_le p hp.2) (by omega:g < p)
 rw [<-log_le_log_iff (mul_pos (exp_pos _) hlogz_pos) (Finset.prod_pos hpos_term),log_mul (exp_pos _).ne' hlogz_pos.ne',log_exp,log_prod fun p hp=>(hpos_term p hp).ne']
 have hlog_ge:∀ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)<=log ((1 - (ρ p:V)/(p:V))⁻¹):=by
  intro p hp
  rw [log_inv]
  have h1:0 < 1 - (ρ p:V)/(p:V):=inv_pos.mp (hpos_term p hp)
  linarith [ll1 h1]
 have hsplit_sum:(∑ p∈(Icc 1 ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V))=S_small+∑ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V):=by
  have hg_le:g<=⌊z⌋₊:=by
   have h1:(g+2:V)<=z:=lTr (lml _ _) hz
   exact (nlf (by linarith)).mpr (by linarith)
  have hunion:(Icc 1 ⌊z⌋₊).filter Nat.Prime=(Icc 1 g).filter Nat.Prime ∪ (Icc (g+1) ⌊z⌋₊).filter Nat.Prime:=by
   ext p;simp only [mem_union,mf,mI]
   constructor
   .
    rintro ⟨⟨h1,h2⟩,hpr⟩
    by_cases hp:p<=g
    . exact Or.inl ⟨⟨h1,hp⟩,hpr⟩
    . exact Or.inr ⟨⟨by omega,h2⟩,hpr⟩
   .
    rintro (⟨⟨h1,h2⟩,hpr⟩ | ⟨⟨h1,h2⟩,hpr⟩)
    . exact ⟨⟨h1,h2.trans hg_le⟩,hpr⟩
    . exact ⟨⟨by omega,h2⟩,hpr⟩
  have hdisj:Disjoint ((Icc 1 g).filter Nat.Prime) ((Icc (g+1) ⌊z⌋₊).filter Nat.Prime):=by
   rw [dLr];intro p h1 h2
   simp only [mf,mI] at h1 h2;omega
  rw [hunion,sum_union hdisj]
 have hM2z:=(aLe.mp (hC₂ z hz2)).1
 calc
  -(C₂+S_small)+log (log z)
   <= ∑ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V):=by linarith
  _<=∑ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,log ((1 - (ρ p:V)/(p:V))⁻¹):=sls hlog_ge
lemma z16 {ρ:ℕ->ℕ} {g:ℕ} (hρ_le:∀ p:ℕ,p.Prime->ρ p<=g) (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂) :
  ∃ C:V,0 < C/\∀ x:V,16<=x->∀ a:ℕ,1<=a->(a:V)<=x->(∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹)<=C*log (log x):=by
 obtain ⟨C₂,hC₂_pos,hC₂⟩:=hM2
 let B_small:V:=∑ p∈(Icc (g+1) (2*g)).filter Nat.Prime,log ((1 - (ρ p:V)/(p:V))⁻¹)
 let K_exp:V:=B_small+C₂+2*(g:V)^2+2*(g:V)+4*(g:V)^2
 refine ⟨exp K_exp,exp_pos _,?_⟩
 intro x hx16 a ha1 hax
 have hlogx_ge2:2<=log x:=by
  have he2:exp 2<=16:=by
   have h:=exp_one_lt_d9
   have hsq:exp 2=exp 1*exp 1:=by rw [<-exp_add];norm_num
   nlinarith [exp_pos 1]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (he2.trans hx16)
 have hllx_pos:0 < log (log x):=lpos (by linarith)
 have hpos_term:∀ p∈a.primeFactors.filter (fun p=>g < p),0 < (1 - (ρ p:V)/(p:V))⁻¹:=by
  intro p hp
  rw [mf] at hp
  have hpr:=ppf hp.1
  rw [inv_pos,sPs,div_lt_one (by exact_mod_cast hpr.pos)]
  exact_mod_cast lLt (hρ_le p hpr) hp.2
 rw [<-log_le_log_iff (Finset.prod_pos hpos_term) (mul_pos (exp_pos _) hllx_pos),log_mul (exp_pos _).ne' hllx_pos.ne',log_exp,log_prod fun p hp=>(hpos_term p hp).ne']
 let S:=a.primeFactors.filter (fun p=>g < p)
 let S₁:=S.filter (fun p=>p<=2*g)
 let S₂:=S.filter (fun p=>2*g < p/\(p:V)<=log x)
 let S₃:=S.filter (fun p=>2*g < p/\log x < (p:V))
 have hS_eq:(∑ p∈S,log ((1 - (ρ p:V)/(p:V))⁻¹))=(∑ p∈S₁,log ((1 - (ρ p:V)/(p:V))⁻¹))+(∑ p∈S₂,log ((1 - (ρ p:V)/(p:V))⁻¹))+(∑ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹)):=by
  rw [add_assoc,<-sFa S (fun p=>p<=2*g)]
  congr 1
  rw [<-sFa (S.filter (fun p=>¬ p<=2*g)) (fun p=>(p:V)<=log x)]
  congr 1 <;> refine sc (by ext p;simp only [S₂,S₃,mf];push Not;tauto) (fun _ _=>rfl)
 rw [hS_eq]
 have hlog_inv_nn:∀ p∈S,0<=log ((1 - (ρ p:V)/(p:V))⁻¹):=by
  intro p hp
  refine lnn (one_le_inv₀ (inv_pos.mp (hpos_term p hp)) |>.mpr ?_)
  have:0<=(ρ p:V)/(p:V):=by positivity
  linarith
 have hlog_inv_le:∀ p∈S,2*g < p->log ((1 - (ρ p:V)/(p:V))⁻¹)<=(ρ p:V)/(p:V)+2*((g:V)^2/((p:V)^2)):=by
  intro p hp h2g
  have hpr:=ppf (mf.mp hp).1
  let u:V:=(ρ p:V)/(p:V)
  have hu_nn:0<=u:=by dsimp [u];positivity
  have hu_le:u<=1/2:=by
   dsimp [u]
   rw [div_le_div_iff₀ (by exact_mod_cast hpr.pos) (by norm_num)]
   have h1:(ρ p:V)<=(g:V):=by exact_mod_cast hρ_le p hpr
   have h2:(2*g:V)<=(p:V):=by exact_mod_cast h2g.le
   linarith
  have h1u:1/2<=1 - u:=by linarith
  have hlog:=ll1 (inv_pos.mpr (by linarith:0 < 1 - u))
  have hrew:(1 - u)⁻¹ - 1=u+u^2/(1 - u):=by field_simp [(by linarith:1 - u ≠ 0)];ring
  have hsq:u^2/(1 - u)<=2*u^2:=by
   rw [div_le_iff₀ (by linarith:0 < 1 - u)];nlinarith [sq_nonneg u]
  have hu_g:u^2<=(g:V)^2/((p:V)^2):=by
   dsimp [u];rw [div_pow]
   exact ddr (pL (cn _) (by exact_mod_cast hρ_le p hpr) 2) (sq_nonneg _)
  linarith
 have hB1:(∑ p∈S₁,log ((1 - (ρ p:V)/(p:V))⁻¹))<=B_small:=by
  refine sln ?_ fun p hp _=>?_
  .
   intro p hp
   simp only [S₁,S,mf] at hp
   exact mf.mpr ⟨mI.mpr ⟨hp.1.2,hp.2⟩,ppf hp.1.1⟩
  .
   rw [mf,mI] at hp
   have hpos:0 < 1 - (ρ p:V)/(p:V):=by
    rw [sPs,div_lt_one (by exact_mod_cast hp.2.pos)]
    exact_mod_cast lLt (hρ_le p hp.2) (by omega)
   refine lnn ((one_le_inv₀ hpos).mpr ?_)
   have:0<=(ρ p:V)/(p:V):=by positivity
   linarith
 have hB2:(∑ p∈S₂,log ((1 - (ρ p:V)/(p:V))⁻¹))<=log (log (log x))+C₂+2*(g:V)^2:=by
  have h1:(∑ p∈S₂,log ((1 - (ρ p:V)/(p:V))⁻¹))<=(∑ p∈S₂,(ρ p:V)/(p:V))+2*(g:V)^2*(∑ p∈S₂,1/((p:V)^2)):=by
   rw [sm,<-sA]
   refine sls fun p hp=>?_
   have h:=hlog_inv_le p (mf.mp hp).1 (mf.mp hp).2.1
   linarith [show 2*(g:V)^2*(1/(p:V)^2)=2*((g:V)^2/(p:V)^2) by ring]
  have hS2_sub:S₂ ⊆ (Icc 1 ⌊log x⌋₊).filter Nat.Prime:=by
   intro p hp
   simp only [S₂,S,mf] at hp
   have hpr:=ppf hp.1.1
   exact mf.mpr ⟨mI.mpr ⟨hpr.one_le,(nlf (by linarith)).mpr hp.2.2⟩,hpr⟩
  have hS2_sub2:S₂ ⊆ Icc 2 ⌊log x⌋₊:=by
   intro p hp
   have h:=hS2_sub hp
   rw [mf,mI] at h
   exact mI.mpr ⟨h.2.two_le,h.1.2⟩
  have hsum_rho:(∑ p∈S₂,(ρ p:V)/(p:V))<=log (log (log x))+C₂:=by
   have hsub:=sln (f:=fun p=>(ρ p:V)/(p:V)) hS2_sub
    fun p _ _=>dn (cn (ρ p)) (cn p)
   linarith [(aLe.mp (hC₂ (log x) hlogx_ge2)).2]
  have hsum_sq:(∑ p∈S₂,(1:V)/((p:V)^2))<=1 :=
   (sln hS2_sub2 fun _ _ _=>by positivity).trans (z106 _)
  nlinarith [sq_nonneg (g:V)]
 have hB3:(∑ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹))<=2*(g:V)+4*(g:V)^2:=by
  have hcard_S3:(S₃.card:V)*log (log x)<=log x:=by
   have hprod_le:(log x)^S₃.card<=(a:V):=by
    calc
     (log x)^S₃.card
      = ∏ _p∈S₃,log x:=by simp
     _<=∏ p∈S₃,(p:V):=pLp (fun _ _=>by linarith) fun p hp =>
       (mf.mp hp).2.2.le
     _=((∏ p∈S₃,p:ℕ):V):=by rw [Nat.cast_prod]
     _<=(a:V):=by
       have hdvd:(∏ p∈S₃,p) ∣ a:=by
        have hsub:S₃ ⊆ a.primeFactors:=fun p hp =>
         (mf.mp (mf.mp hp).1).1
        exact (pDp S₃ a.primeFactors id hsub).trans
         (Nat.prod_primeFactors_dvd a)
       exact_mod_cast nld (by omega) hdvd
   have hlog:=lll (pow_pos (by linarith) _) (hprod_le.trans hax)
   rwa [log_pow] at hlog
  have hterm_S3:∀ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹)<=(g:V)/log x+2*((g:V)^2/(log x)^2):=by
   intro p hp
   have hpr:=ppf (mf.mp (mf.mp hp).1).1
   have hgt:log x < (p:V):=(mf.mp hp).2.2
   have h1:=hlog_inv_le p (mf.mp hp).1 (mf.mp hp).2.1
   have h2:(ρ p:V)/(p:V)<=(g:V)/log x :=
    (ddr (by exact_mod_cast hρ_le p hpr) (by positivity)).trans
     (dLl (cn _) (by linarith) hgt.le)
   have h3:(g:V)^2/((p:V)^2)<=(g:V)^2/(log x)^2 :=
    dLl (sq_nonneg _) (pow_pos (by linarith) 2)
     (pL (by linarith) hgt.le 2)
   linarith
  have hS3_le:(S₃.card:V)<=log x/log (log x):=(lDi hllx_pos).mpr hcard_S3
  have hllx_ge:(1:V)/2<=log (log x):=by
   have he:exp (1/2)<=2:=by
    have h:=exp_one_lt_d9
    have hsq:exp (1/2)*exp (1/2)=exp 1:=by rw [<-exp_add];norm_num
    nlinarith [exp_pos (1/2)]
   exact (Real.le_log_iff_exp_le (by linarith)).mpr (he.trans hlogx_ge2)
  have hS3_le2:(S₃.card:V)<=2*log x:=by
   calc
    (S₃.card:V)<=log x/log (log x):=hS3_le
    _<=log x/(1/2):=dLl (by linarith) (by norm_num) hllx_ge
    _=2*log x:=by ring
  calc
   ∑ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹)
    <= ∑ _p∈S₃,((g:V)/log x+2*((g:V)^2/(log x)^2)):=sls hterm_S3
   _=(S₃.card:V)*((g:V)/log x+2*((g:V)^2/(log x)^2)):=by
     rw [sCt,nSm]
   _<=(2*log x)*((g:V)/log x+2*((g:V)^2/(log x)^2)) :=
     mlr hS3_le2 (by positivity)
   _=2*(g:V)+4*(g:V)^2/log x:=by field_simp [(by linarith:log x ≠ 0)];ring
   _<=2*(g:V)+4*(g:V)^2:=by
     have:4*(g:V)^2/log x<=4*(g:V)^2 :=
      div_le_self (by positivity) (by linarith)
     linarith
 dsimp [K_exp];linarith
lemma z49 {ρ:ℕ->ℕ} (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1) :
  ∃ C3:V,0 < C3/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)<=1/(σ - 1)+C3:=by
 obtain ⟨C1,hC₁_pos,hC1⟩:=hM1
 refine ⟨C1+1,by linarith,?_⟩
 intro N σ hσ1 hσ2
 by_cases hN0:N=0
 . subst hN0;simp;positivity
 have hN1:1<=N:=n1.mpr hN0
 let f:ℕ->V:=fun n=>if n.Prime then (ρ n:V)*log (n:V)/(n:V) else 0
 let S:ℕ->V:=fun k=>∑ m∈Icc 1 k,f m
 have hS_le:∀ k:ℕ,1<=k->S k<=log (k:V)+C1:=fun k hk=>by
  have hS_eq:S k=∑ p∈(Icc 1 k).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V):=(sFt _ _).symm
  rw [hS_eq]
  have h:=hC1 (k:V) (by exact_mod_cast hk)
  rw [nFn] at h
  linarith [(aLe.mp h).2]
 have hlhs:(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)=∑ n∈Icc 1 N,f n*(n:V)^(-(σ - 1)):=by
  rw [sFt]
  refine sc rfl fun n _=>?_
  dsimp [f]
  split_ifs with hp
  .
   have hp_pos:(0:V) < (n:V):=by exact_mod_cast hp.pos
   have hpow:(n:V)^σ=(n:V)*(n:V)^(σ - 1):=by
    calc
     (n:V)^σ=(n:V)^(1+(σ - 1)):=by congr 1;ring
     _=(n:V)^(1:V)*(n:V)^(σ - 1):=rpa hp_pos _ _
     _=(n:V)*(n:V)^(σ - 1):=by rw [rp1]
   rw [hpow,rpow_neg hp_pos.le]
   field_simp [hp_pos.ne',(rp hp_pos (σ - 1)).ne']
  . simp
 rw [hlhs,z109 f (fun n=>(n:V)^(-(σ - 1))) N hN1]
 have hdiff_nn:∀ n:ℕ,1<=n->0<=(n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)):=by
  intro n hn
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  rw [sNn,rpow_neg hn_pos.le,rpow_neg (cn _)]
  exact inv_anti₀ (rp hn_pos _)
   (rle hn_pos.le (by exact_mod_cast (by omega:n<=n+1)) (by linarith))
 have hsub_le:S N*(N:V)^(-(σ - 1))+(∑ n∈Icc 1 (N - 1),S n*((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))))<=(log (N:V)+C1)*(N:V)^(-(σ - 1))+∑ n∈Icc 1 (N - 1),(log (n:V)+C1)*((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))):=aLa (mlr (hS_le N hN1) (rn (cn _) _))
   (sls fun n hn=>mlr (hS_le n (mI.mp hn).1) (hdiff_nn n (mI.mp hn).1))
 have hid_all:∀ M:ℕ,1<=M->(log (M:V)+C1)*(M:V)^(-(σ - 1))+(∑ n∈Icc 1 (M - 1),(log (n:V)+C1)*((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))))=C1+∑ n∈Icc 1 (M - 1),(log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1)):=by
  intro M hM
  induction M with
  | zero=>omega
  | succ k ih =>
   by_cases hk:k=0
   . subst hk;simp
   have hk1:1<=k:=n1.mpr hk
   have ihk:=ih hk1
   have hsub1:k+1 - 1=k:=by omega
   rw [hsub1]
   have hsplit:Icc 1 k=insert k (Icc 1 (k - 1)):=by
    ext m;simp only [mI,mem_insert];omega
   have hk_not:k ∉ Icc 1 (k - 1):=by simp;omega
   rw [hsplit,sum_insert hk_not,sum_insert hk_not]
   linarith
 have hid:=hid_all N hN1
 have hlog_sum:(∑ n∈Icc 1 (N - 1),(log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1)))<=1/(σ - 1)+1:=by
  have hstep:∀ n∈Icc 1 (N - 1),(log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1))<=((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)))/(σ - 1)+(1/(n:V) - 1/((n+1:ℕ):V)):=by
   intro n hn
   have hn1:1<=n:=(mI.mp hn).1
   have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
   have hn1_pos:(0:V) < ((n+1:ℕ):V):=by exact_mod_cast (by omega:0 < n+1)
   have hlog_hi:log ((n+1:ℕ):V) - log (n:V)<=1/(n:V):=by
    rw [<-log_div hn1_pos.ne' hn_pos.ne']
    have h1:=ll1 (div_pos hn1_pos hn_pos)
    have h2:((n+1:ℕ):V)/(n:V) - 1=1/(n:V):=by push_cast;field_simp [hn_pos.ne'];ring
    linarith
   have hsplit_inv:1/(n:V)=1/((n+1:ℕ):V)+(1/(n:V) - 1/((n+1:ℕ):V)):=by ring
   have hpow_le1:((n+1:ℕ):V)^(-(σ - 1))<=1:=by
    rw [rpow_neg hn1_pos.le]
    exact inv_le_one_of_one_le₀ (one_le_rpow (by exact_mod_cast (by omega:1<=n+1)) (by linarith))
   have hmv_bound:((n+1:ℕ):V)^(-σ)<=((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)))/(σ - 1):=by
    have hlt:(n:V) < ((n+1:ℕ):V):=by exact_mod_cast (by omega:n < n+1)
    have hcont:ContinuousOn (fun t:V=>t^(-(σ - 1))) (Set.Icc (n:V) ((n+1:ℕ):V)):=fun t ht=>(Real.continuousAt_rpow_const t _ (Or.inl (lTl hn_pos ht.1).ne')).continuousWithinAt
    have hderiv:∀ t∈Set.Ioo (n:V) ((n+1:ℕ):V),HasDerivAt (fun s:V=>s^(-(σ - 1))) ((-(σ - 1))*t^(-(σ - 1) - 1)) t:=fun t ht=>Real.hasDerivAt_rpow_const (Or.inl (lt_trans hn_pos ht.1).ne')
    obtain ⟨c,hc,hmv⟩:=exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
    have hdiff1:((n+1:ℕ):V) - (n:V)=1:=by push_cast;ring
    rw [hdiff1,div_one] at hmv
    have hc_pos:0 < c:=lt_trans hn_pos hc.1
    have hrew:(n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))=(σ - 1)*c^(-σ):=by
     have:-(σ - 1) - 1=-σ:=by ring
     rw [this] at hmv;linarith
    rw [hrew,mul_div_cancel_left₀ _ (by linarith:σ - 1 ≠ 0)]
    rw [rpow_neg hn1_pos.le,rpow_neg hc_pos.le]
    exact inv_anti₀ (rp hc_pos _) (rle hc_pos.le hc.2.le (by linarith))
   have hterm1:(1/((n+1:ℕ):V))*((n+1:ℕ):V)^(-(σ - 1))=((n+1:ℕ):V)^(-σ):=by
    rw [one_div,<-Real.rpow_neg_one,<-rpa hn1_pos];congr 1;ring
   have hdiff_inv_nn:0<=1/(n:V) - 1/((n+1:ℕ):V) :=
    sNn.mpr (oDl hn_pos (by exact_mod_cast (by omega:n<=n+1)))
   calc
    (log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1))
     <= (1/(n:V))*((n+1:ℕ):V)^(-(σ - 1)):=mlr hlog_hi (rn hn1_pos.le _)
    _=((n+1:ℕ):V)^(-σ)+(1/(n:V) - 1/((n+1:ℕ):V))*((n+1:ℕ):V)^(-(σ - 1)):=by
      conv_lhs=>rw [hsplit_inv]
      rw [add_mul,hterm1]
    _<=((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)))/(σ - 1)+(1/(n:V) - 1/((n+1:ℕ):V)):=aLa hmv_bound (mul_le_of_le_one_right hdiff_inv_nn hpow_le1)
  calc
   ∑ n∈Icc 1 (N - 1),
      (log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1))
    <= ∑ n∈Icc 1 (N - 1),(((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)))/(σ - 1)+(1/(n:V) - 1/((n+1:ℕ):V))):=sls hstep
   _=(∑ n∈Icc 1 (N - 1),((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))))/(σ - 1)+∑ n∈Icc 1 (N - 1),(1/(n:V) - 1/((n+1:ℕ):V)):=by
     rw [sA,<-Finset.sum_div]
   _<=1/(σ - 1)+1:=by
     have htel:∀ (u:ℕ->V) (M:ℕ),1<=M->(∑ n∈Icc 1 (M - 1),(u n - u (n+1)))=u 1 - u M:=by
      intro u M hM
      induction M with
      | zero=>omega
      | succ m ihm =>
       by_cases hm:m=0
       . subst hm;simp
       have hm1:1<=m:=n1.mpr hm
       have hsub:m+1 - 1=m:=by omega
       rw [hsub]
       have hsplit:Icc 1 m=insert m (Icc 1 (m - 1)):=by
        ext j;simp only [mI,mem_insert];omega
       rw [hsplit,sum_insert (by simp;omega),ihm hm1];ring
     rw [htel (fun n=>(n:V)^(-(σ - 1))) N hN1,htel (fun n=>1/(n:V)) N hN1]
     simp only [nc1,Real.one_rpow,div_one]
     have h1:(1 - (N:V)^(-(σ - 1)))/(σ - 1)<=1/(σ - 1) :=
      ddr (by linarith [rn (cn N) (-(σ - 1))]) (by linarith)
     have h2:1 - 1/(N:V)<=1:=by linarith [show (0:V)<=1/(N:V) by positivity]
     linarith
 linarith
lemma z47 {ρ:ℕ->ℕ} {g:ℕ} (hρ_le:∀ p:ℕ,p.Prime->ρ p<=g) (h211:∃ C3:V,0 < C3/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)<=1/(σ - 1)+C3)
  {c:V} (hc:0 < c) :
  ∃ C4:V,0 < C4/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∏ p∈(Icc 1 N).filter Nat.Prime,(1+c*(ρ p:V)/(p:V)^σ))<=C4*(σ - 1)^(-c):=by
 obtain ⟨C3,hC₃_pos,hC3⟩:=h211
 refine ⟨exp (c*((g:V)+C3)),exp_pos _,?_⟩
 intro N σ hσ1 hσ2
 have hσ_pos:0 < σ - 1:=sPs.mpr hσ1
 have hsum_le:(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)^σ)<=-log (σ - 1)+(g:V)+C3:=by
  let F:V->V:=fun s=>∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)^s
  let F':V->V:=fun s=>-(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^s)
  have hderiv:∀ s∈Set.uIcc σ 2,HasDerivAt F (F' s) s:=by
   intro s _
   dsimp [F,F']
   rw [<-Finset.sum_neg_distrib]
   refine HasDerivAt.fun_sum fun p hp=>?_
   have hp_pos:(0:V) < (p:V):=by exact_mod_cast (mf.mp hp).2.pos
   have hrew:(fun t:V=>(ρ p:V)/(p:V)^t)=(fun t:V=>(ρ p:V)*exp ((-t)*log (p:V))):=by
    ext t
    rw [rpd hp_pos,div_eq_mul_inv,<-exp_neg]
    congr 2;ring
   have hd:HasDerivAt (fun t:V=>exp ((-t)*log (p:V)))
     (exp ((-s)*log (p:V))*(-log (p:V))) s:=by
    have hlin:HasDerivAt (fun t:V=>(-t)*log (p:V)) (-log (p:V)) s:=by
     simpa using (hasDerivAt_neg s).mul_const (log (p:V))
    exact hlin.exp
   rw [hrew]
   refine (hd.const_mul (ρ p:V)).congr_deriv ?_
   have hexp_eq:exp ((-s)*log (p:V))=((p:V)^s)⁻¹:=by
    rw [rpd hp_pos,<-exp_neg];congr 1;ring
   rw [hexp_eq];ring
  have hcont:ContinuousOn F' (Set.uIcc σ 2):=by
   dsimp [F']
   refine ContinuousOn.neg (continuousOn_finsetSum _ fun p hp=>?_)
   have hp_pos:(0:V) < (p:V):=by exact_mod_cast (mf.mp hp).2.pos
   exact continuousOn_const.div (continuousOn_const.rpow continuousOn_id fun _ _=>Or.inl hp_pos.ne')
    fun _ _=>(rp hp_pos _).ne'
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hG_deriv:∀ s∈Set.uIcc σ 2,HasDerivAt (fun t:V=>log (t - 1)+C3*t) (1/(s - 1)+C3) s:=by
   intro s hs
   rw [Set.uIcc_of_le hσ2] at hs
   have hs1:0 < s - 1:=by linarith [hs.1]
   have h1:HasDerivAt (fun t:V=>log (t - 1)) (1/(s - 1)) s:=by
    simpa using ((hasDerivAt_id s).sub_const 1).log hs1.ne'
   have h2:HasDerivAt (fun t:V=>C3*t) C3 s:=by simpa using (hasDerivAt_id s).const_mul C3
   exact h1.add h2
  have hG_cont:ContinuousOn (fun s:V=>1/(s - 1)+C3) (Set.uIcc σ 2):=by
   refine (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun s hs=>?_).add continuousOn_const
   rw [Set.uIcc_of_le hσ2] at hs;dsimp only [Pi.sub_apply,id_eq];linarith [hs.1]
  have hG_ftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable
  have hint_le:(∫ s in σ..2,(-F' s))<=∫ s in σ..2,(1/(s - 1)+C3):=by
   refine intervalIntegral.integral_mono_on hσ2 hcont.neg.intervalIntegrable hG_cont.intervalIntegrable fun s hs=>?_
   dsimp [F'];rw [neg_neg]
   exact hC3 N s (lTl hσ1 hs.1) hs.2
  rw [intervalIntegral.integral_neg,hftc,hG_ftc] at hint_le
  have hF2:F 2<=(g:V):=by
   dsimp [F]
   calc
    ∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)^(2:V)
     <= ∑ p∈(Icc 1 N).filter Nat.Prime,(g:V)*(1/((p:V)^2)):=by
      refine sls fun p hp=>?_
      rw [Real.rpow_two,mul_one_div]
      exact ddr (by exact_mod_cast hρ_le p (mf.mp hp).2) (sq_nonneg _)
    _<=∑ n∈Icc 2 N,(g:V)*(1/((n:V)^2)) :=
      sln (fun p hp=>by
       rw [mf,mI] at hp
       exact mI.mpr ⟨hp.2.two_le,hp.1.2⟩) fun _ _ _=>by positivity
    _=(g:V)*∑ n∈Icc 2 N,1/((n:V)^2):=(sm _ _ _).symm
    _<=(g:V)*1:=mll (z106 N) (cn _)
    _=(g:V):=mul_one _
  have hlog1:log ((2:V) - 1)=0:=by norm_num
  rw [hlog1] at hint_le
  change F σ<=_
  nlinarith
 have hpos_prod:∀ p∈(Icc 1 N).filter Nat.Prime,0 < 1+c*(ρ p:V)/(p:V)^σ :=
  fun _ _=>by positivity
 rw [<-log_le_log_iff (Finset.prod_pos hpos_prod) (mul_pos (exp_pos _) (rp hσ_pos _)),log_mul (exp_pos _).ne' (rp hσ_pos _).ne',log_exp,log_rpow hσ_pos,log_prod fun p hp=>(hpos_prod p hp).ne']
 calc
  ∑ p∈(Icc 1 N).filter Nat.Prime,log (1+c*(ρ p:V)/(p:V)^σ)
   <= ∑ p∈(Icc 1 N).filter Nat.Prime,c*((ρ p:V)/(p:V)^σ):=by
    refine sls fun p hp=>?_
    have h:=ll1 (hpos_prod p hp)
    linarith [show c*(ρ p:V)/(p:V)^σ=c*((ρ p:V)/(p:V)^σ) by ring]
  _=c*∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)^σ:=(sm _ _ _).symm
  _<=c*(-log (σ - 1)+(g:V)+C3):=mll hsum_le hc.le
  _=c*((g:V)+C3)+-c*log (σ - 1):=by ring
lemma z46 {f:ℕ->V} (hf1:f 1=1) (hf_mult:∀ a b:ℕ,Nat.Coprime a b->f (a*b)=f a*f b) (hf_nn:∀ n:ℕ,0<=f n) (Pset:Finset ℕ) (hP:∀ p∈Pset,p.Prime) (K:ℕ->Finset ℕ) (S:Finset ℕ) (hS1:∀ n∈S,1<=n) (hSpf:∀ n∈S,∀ p∈n.primeFactors,p∈Pset) (hSexp:∀ n∈S,∀ p∈Pset,n.factorization p∈K p):(∑ n∈S,f n)<=∏ p∈Pset,∑ k∈K p,f (p^k):=by
 induction Pset using Finset.induction_on generalizing S with
 | empty =>
  rw [prod_empty]
  have hsub:S ⊆ {1}:=by
   intro n hn
   rw [mem_singleton]
   have hpf:n.primeFactors=∅:=eq_empty_iff_forall_notMem.mpr fun p hp=>notMem_empty p (hSpf n hn p hp)
   have hprod:=npff (by have:=hS1 n hn;omega:n ≠ 0)
   rw [hpf,prod_empty] at hprod
   exact hprod
  exact (sln hsub fun _ _ _=>hf_nn _).trans_eq (by simp [hf1])
 | insert q T hq ih =>
  have hq_pr:q.Prime:=hP q (miS _ _)
  have hT_pr:∀ p∈T,p.Prime:=fun p hp=>hP p (miO hp)
  rw [pIn hq,sum_mul]
  rw [<-sFw (g:=fun n=>n.factorization q) (t:=K q) (fun n hn=>hSexp n hn q (miS _ _))]
  refine sls fun k _=>?_
  let Fk:=S.filter (fun n=>n.factorization q=k)
  let Sk:=Fk.image (fun n=>n/q^k)
  have hsplit:∀ n∈Fk,q^k*(n/q^k)=n/\Nat.Coprime (q^k) (n/q^k)/\¬ q ∣ n/q^k:=by
   intro n hn
   rw [mf] at hn
   have hn0:n ≠ 0:=by have:=hS1 n hn.1;omega
   have hdvd:q^k ∣ n:=hn.2 ▸ Nat.ordProj_dvd n q
   have hmul:q^k*(n/q^k)=n:=nmdC hdvd
   have hndvd:¬ q ∣ n/q^k:=by
    intro hqd
    have hqk1:q^(k+1) ∣ n:=by
     rw [pow_succ,<-hmul];exact nMd (q^k) hqd
    have hle:=(hq_pr.pow_dvd_iff_le_factorization hn0).mp hqk1
    omega
   exact ⟨hmul,(hq_pr.coprime_iff_not_dvd.mpr hndvd).pow_left k,hndvd⟩
  have hinj:Set.InjOn (fun n=>n/q^k) (Fk:Set ℕ):=by
   intro a ha b hb h
   dsimp only at h
   rw [<-(hsplit a ha).1,<-(hsplit b hb).1,h]
  have hFk_eq:(∑ n∈Fk,f n)=f (q^k)*∑ m∈Sk,f m:=by
   rw [sm]
   calc
    ∑ n∈Fk,f n
     = ∑ n∈Fk,f (q^k)*f (n/q^k):=by
      refine sc rfl fun n hn=>?_
      obtain ⟨hmul,hcop,_⟩:=hsplit n hn
      conv_lhs=>rw [<-hmul]
      exact hf_mult _ _ hcop
    _=∑ m∈Sk,f (q^k)*f m:=(sum_image (f:=fun m=>f (q^k)*f m) hinj).symm
  rw [hFk_eq]
  refine mll ?_ (hf_nn _)
  refine ih hT_pr Sk ?_ ?_ ?_
  .
   intro m hm
   obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
   have hn0:n ≠ 0:=by have:=hS1 n (mf.mp hn).1;omega
   have hmul:=(hsplit n hn).1
   exact n1.mpr (fun h0=>by rw [h0,mul_zero] at hmul;exact hn0 hmul.symm)
  .
   intro m hm p hp
   obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
   have hpr:=ppf hp
   have hpm:p ∣ n/q^k:=dpf hp
   have hpn:p ∣ n:=by rw [<-(hsplit n hn).1];exact dMr hpm (q^k)
   have hn0:n ≠ 0:=by have:=hS1 n (mf.mp hn).1;omega
   have hp_ins:=hSpf n (mf.mp hn).1 p (nmp.mpr ⟨hpr,hpn,hn0⟩)
   rcases mem_insert.mp hp_ins with rfl | hpT
   . exact ((hsplit n hn).2.2 hpm).elim
   . exact hpT
  .
   intro m hm p hpT
   obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
   have hne:q ≠ p:=fun h=>hq (h ▸ hpT)
   have hn0:n ≠ 0:=by have:=hS1 n (mf.mp hn).1;omega
   have hqk0:q^k ≠ 0:=pow_ne_zero k hq_pr.ne_zero
   have hm0:n/q^k ≠ 0:=fun h0=>by
    have hmul:=(hsplit n hn).1;rw [h0,mul_zero] at hmul;exact hn0 hmul.symm
   have hfac:(n/q^k).factorization p=n.factorization p:=by
    have h1:=congrArg (fun x=>x.factorization p) (hsplit n hn).1
    rw [Nat.factorization_mul hqk0 hm0,Finsupp.add_apply,Nat.Prime.factorization_pow hq_pr,Finsupp.single_eq_of_ne hne.symm,zero_add] at h1
    exact h1
   rw [hfac]
   exact hSexp n (mf.mp hn).1 p (miO hpT)
lemma z6 (K:Type*) [Field K] [NumberField K]
  {D1:ℕ} (hD1:1<=D1)
  (ha_one:z115 K 1=1)
  (ha_mult:∀ a b:ℕ,Nat.Coprime a b->z115 K (a*b)=z115 K a*z115 K b)
  (ha_pp:∀ p k:ℕ,p.Prime->z115 K (p^k)<=(k+1)^Module.finrank ℚ K) :
  ∃ C_B:V,0 < C_B/\∀ N:ℕ,(∑ s∈(Icc 1 N).filter (fun s=>1<=s/\∀ p:ℕ,p.Prime->p ∣ s->p ∣ D1\/p^2 ∣ s),(z115 K s:V)/(s:V)^((3:V)/4))<=C_B:=by
 let d:ℕ:=Module.finrank ℚ K
 have hd_pos:0 < d:=Module.finrank_pos
 let IsBad:ℕ->Prop:=fun s=>1<=s/\∀ p:ℕ,p.Prime->p ∣ s->p ∣ D1\/p^2 ∣ s
 have hex_Md:∃ M_d:V,0 < M_d/\∀ k:ℕ,((k+1:ℕ):V)^d<=M_d*(2:V)^((k:V)/4):=by
  let α:V:=log 2/4
  have hα_pos:0 < α:=by dsimp [α];positivity
  let M_d:V:=(2:V)^((1:V)/4)*((d:V)/α)^d
  have hMd_pos:0 < M_d:=by dsimp [M_d];positivity
  refine ⟨M_d,hMd_pos,fun k=>?_⟩
  have h1:α*((k+1:ℕ):V)/(d:V)<=exp (α*((k+1:ℕ):V)/(d:V)):=by
   linarith [a1e (α*((k+1:ℕ):V)/(d:V))]
  have hpow:=pL (by positivity) h1 d
  rw [<-exp_nat_mul] at hpow
  have hexp_eq:(d:V)*(α*((k+1:ℕ):V)/(d:V))=α*((k+1:ℕ):V):=by
   field_simp [(ncp.mpr hd_pos).ne']
  rw [hexp_eq] at hpow
  have hexp_2:exp (α*((k+1:ℕ):V))=(2:V)^((1:V)/4)*(2:V)^((k:V)/4):=by
   dsimp [α]
   rw [show log 2/4*((k+1:ℕ):V)=log 2*(1/4)+log 2*((k:V)/4) by push_cast;ring,exp_add,<-rpd (by norm_num:(0:V) < 2),
    <- rpd (by norm_num:(0:V) < 2)]
  rw [hexp_2,div_pow,mul_pow] at hpow
  have hdα_pos:0 < ((d:V)/α)^d:=by positivity
  have hmul:=mll hpow hdα_pos.le
  have hlhs:((d:V)/α)^d*(α^d*((k+1:ℕ):V)^d/(d:V)^d)=((k+1:ℕ):V)^d:=by
   rw [div_pow];field_simp [hα_pos.ne',(ncp.mpr hd_pos).ne']
  rw [hlhs] at hmul
  dsimp [M_d];linarith
 obtain ⟨M_d,hMd_pos,hMd⟩:=hex_Md
 have hr2_le:(2:V)^(-(1:V)/2)<=3/4:=by
  rw [show -(1:V)/2=-(1/2) by ring,rpow_neg (by norm_num),<-sqrt_eq_rpow]
  rw [inv_le_iff_one_le_mul₀' (sqrt_pos.mpr (by norm_num))]
  have hlt:(4/3:V)<=sqrt 2:=(le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith
 have hgeom2:∀ K:ℕ,(∑ k∈range K,(2:V)^(-(k:V)/2))<=4:=by
  intro K
  calc
   ∑ k∈range K,(2:V)^(-(k:V)/2)
    <= ∑ k∈range K,(3/4:V)^k:=by
     refine sls fun k _=>?_
     rw [show -(k:V)/2=(-(1:V)/2)*(k:V) by ring,rmul (by norm_num),rnc]
     exact pL (by positivity) hr2_le k
   _<=4:=by
     rw [geom_sum_eq (by norm_num:(3/4:V) ≠ 1)]
     have:(0:V)<=(3/4:V)^K:=by positivity
     rw [div_le_iff_of_neg (by norm_num)]
     linarith
 let C_bad_p:V:=4*M_d+1
 let C_B:V:=C_bad_p^D1*exp (8*M_d*2)
 have hCB_pos:0 < C_B:=by dsimp [C_B,C_bad_p];positivity
 refine ⟨C_B,hCB_pos,?_⟩
 intro N
 let Pset:=(Icc 1 N).filter Nat.Prime
 let K_set:ℕ->Finset ℕ:=fun p =>
  if p ∣ D1 then range (N+1) else insert 0 ((range (N+1)).filter (fun k=>2<=k))
 have hprod_ge:(∑ s∈(Icc 1 N).filter IsBad,(z115 K s:V)/(s:V)^((3:V)/4))<=∏ p∈Pset,∑ k∈K_set p,(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4):=by
  refine z46
   (f:=fun s=>(z115 K s:V)/(s:V)^((3:V)/4))
   (by simp [ha_one])
   (fun a b hcop=>by
    rw [ha_mult a b hcop,ncm,ncm,mul_rpow (cn _) (cn _),mul_div_mul_comm])
   (fun s=>dn (cn _) (rn (cn _) _))
   Pset (fun p hp=>(mf.mp hp).2) K_set ((Icc 1 N).filter IsBad)
   (fun s hs=>(mI.mp (mf.mp hs).1).1)
   (fun s hs p hp=>by
    rw [mf,mI] at hs
    have hpr:=ppf hp
    exact mf.mpr ⟨mI.mpr ⟨hpr.one_le,(nld (by omega) (dpf hp)).trans hs.1.2⟩,hpr⟩)
   (fun s hs p hp=>by
    rw [mf,mI] at hs
    have hpr:p.Prime:=(mf.mp hp).2
    have hlt:s.factorization p < N+1:=by
     by_cases hdvd:p ∣ s
     .
      have hpow:p^s.factorization p<=s:=nld (by omega) (Nat.ordProj_dvd s p)
      have hk_le:s.factorization p<=p^s.factorization p:=(nL2).le.trans (npl hpr.two_le _)
      omega
     . rw [fEz hdvd];omega
    dsimp [K_set]
    split_ifs with hD
    . exact mR.mpr hlt
    .
     by_cases hdvd:p ∣ s
     .
      apply miO
      refine mf.mpr ⟨mR.mpr hlt,?_⟩
      rcases hs.2.2 p hpr hdvd with hD' | hp2
      . exact (hD hD').elim
      . exact (hpr.pow_dvd_iff_le_factorization (by omega)).mp hp2
     . rw [fEz hdvd];exact miS _ _)
 have hfactor_D1:∀ p∈Pset,p ∣ D1->(∑ k∈K_set p,(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4))<=C_bad_p:=by
  intro p hp hD
  have hpr:p.Prime:=(mf.mp hp).2
  dsimp [K_set];rw [if_pos hD]
  calc
   ∑ k∈range (N+1),(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4)
    <= ∑ k∈range (N+1),M_d*(2:V)^(-(k:V)/2):=by
     refine sls fun k _=>?_
     have h1:(z115 K (p^k):V)<=M_d*(2:V)^((k:V)/4) :=
      (by exact_mod_cast ha_pp p k hpr:(z115 K (p^k):V)<=((k+1:ℕ):V)^d).trans (hMd k)
     have h2:(2:V)^((3:V)*(k:V)/4)<=((p^k:ℕ):V)^((3:V)/4):=by
      rw [nCp,<-rnc,<-rmul (cn _),
       show (3:V)*(k:V)/4=(k:V)*(3/4) by ring]
      exact rle (by norm_num) (by exact_mod_cast hpr.two_le) (by positivity)
     calc
      (z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4)
       <= (M_d*(2:V)^((k:V)/4))/(2:V)^((3:V)*(k:V)/4) :=
        div_le_div₀ (by positivity) h1 (by positivity) h2
      _=M_d*((2:V)^((k:V)/4)/(2:V)^((3:V)*(k:V)/4)):=by ring
      _=M_d*(2:V)^(-(k:V)/2):=by
        rw [<-rpow_sub (by norm_num:(0:V) < 2)];congr 2;ring
   _=M_d*∑ k∈range (N+1),(2:V)^(-(k:V)/2):=(sm _ _ _).symm
   _<=M_d*4:=mll (hgeom2 (N+1)) hMd_pos.le
   _<=C_bad_p:=by dsimp [C_bad_p];linarith
 have hfactor_nD1:∀ p∈Pset,¬ p ∣ D1->(∑ k∈K_set p,(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4))<=1+(8*M_d)/(p:V)^((3:V)/2):=by
  intro p hp hnD
  have hpr:p.Prime:=(mf.mp hp).2
  have hp_pos:(0:V) < (p:V):=by exact_mod_cast hpr.pos
  dsimp [K_set];rw [if_neg hnD,sum_insert (by simp)]
  have h0:(z115 K (p^0):V)/((p^0:ℕ):V)^((3:V)/4)=1:=by
   simp [ha_one]
  rw [h0]
  refine aLa le_rfl ?_
  have hterm:∀ k∈(range (N+1)).filter (fun k=>2<=k),(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4)<=(2*M_d/(p:V)^((3:V)/2))*(2:V)^(-((k - 2:ℕ):V)/2):=by
   intro k hk
   have hk2:2<=k:=(mf.mp hk).2
   have h1:(z115 K (p^k):V)<=M_d*(2:V)^((k:V)/4) :=
    (by exact_mod_cast ha_pp p k hpr:(z115 K (p^k):V)<=((k+1:ℕ):V)^d).trans (hMd k)
   have hcast:((k - 2:ℕ):V)=(k:V) - 2:=by rw [Nat.cast_sub hk2];norm_num
   have hden:(p:V)^((3:V)/2)*(2:V)^((3:V)*((k - 2:ℕ):V)/4)<=((p^k:ℕ):V)^((3:V)/4):=by
    rw [nCp,<-rnc,<-rmul hp_pos.le]
    have hsplit:(p:V)^((k:V)*(3/4))=(p:V)^((3:V)/2)*(p:V)^((3:V)*((k - 2:ℕ):V)/4):=by
     rw [<-rpa hp_pos,hcast];congr 1;ring
    rw [hsplit]
    exact mll
     (rle (by norm_num) (by exact_mod_cast hpr.two_le) (by positivity))
     (rp hp_pos _).le
   have h2pow:(2:V)^((k:V)/4)/(2:V)^((3:V)*((k - 2:ℕ):V)/4)<=2*(2:V)^(-((k - 2:ℕ):V)/2):=by
    rw [<-rpow_sub (by norm_num:(0:V) < 2),hcast]
    have hexp:(k:V)/4 - 3*((k:V) - 2)/4=1/2+(-((k:V) - 2)/2):=by ring
    rw [hexp,rpa (by norm_num:(0:V) < 2)]
    have hsqrt2:(2:V)^((1:V)/2)<=2:=by
     conv_rhs=>rw [<-rp1 (2:V)]
     exact rlex (by norm_num) (by norm_num)
    exact mlr hsqrt2 (rn (by norm_num) _)
   calc
    (z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4)
     <= (M_d*(2:V)^((k:V)/4))/((p:V)^((3:V)/2)*(2:V)^((3:V)*((k - 2:ℕ):V)/4)) :=
      div_le_div₀ (by positivity) h1 (by positivity) hden
    _=(M_d/(p:V)^((3:V)/2))*((2:V)^((k:V)/4)/(2:V)^((3:V)*((k - 2:ℕ):V)/4)):=by ring
    _<=(M_d/(p:V)^((3:V)/2))*(2*(2:V)^(-((k - 2:ℕ):V)/2)) :=
      mll h2pow (by positivity)
    _=(2*M_d/(p:V)^((3:V)/2))*(2:V)^(-((k - 2:ℕ):V)/2):=by ring
  calc
   ∑ k∈(range (N+1)).filter (fun k=>2<=k),
      (z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4)
    <= ∑ k∈(range (N+1)).filter (fun k=>2<=k),(2*M_d/(p:V)^((3:V)/2))*(2:V)^(-((k - 2:ℕ):V)/2):=sls hterm
   _=(2*M_d/(p:V)^((3:V)/2))*∑ k∈(range (N+1)).filter (fun k=>2<=k),(2:V)^(-((k - 2:ℕ):V)/2):=(sm _ _ _).symm
   _<=(2*M_d/(p:V)^((3:V)/2))*∑ j∈range (N+1),(2:V)^(-(j:V)/2):=by
     refine mll ?_ (by positivity)
     have hinj:Set.InjOn (fun k:ℕ=>k - 2) (((range (N+1)).filter (fun k=>2<=k)):Set ℕ):=by
      intro a ha b hb h
      dsimp only at h
      simp only [mem_coe,mf] at ha hb;omega
     rw [<-sum_image (f:=fun j:ℕ=>(2:V)^(-(j:V)/2)) hinj]
     refine sln ?_ fun _ _ _=>by positivity
     intro j hj
     obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
     rw [mf,mR] at hk
     exact mR.mpr (by omega)
   _<=(2*M_d/(p:V)^((3:V)/2))*4 :=
     mll (hgeom2 (N+1)) (by positivity)
   _=(8*M_d)/(p:V)^((3:V)/2):=by ring
 refine hprod_ge.trans ?_
 rw [<-pFm Pset (fun p=>p ∣ D1)]
 have hP1:(∏ p∈Pset.filter (fun p=>p ∣ D1),∑ k∈K_set p,(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4))<=C_bad_p^D1:=by
  have hcard_D1:(Pset.filter (fun p=>p ∣ D1)).card<=D1:=by
   have hsub:Pset.filter (fun p=>p ∣ D1) ⊆ Icc 1 D1:=by
    intro p hp
    rw [mf,mf] at hp
    exact mI.mpr ⟨hp.1.2.one_le,nld (by omega) hp.2⟩
   exact (cLc hsub).trans (by simp)
  calc
   ∏ p∈Pset.filter (fun p=>p ∣ D1),
      ∑ k∈K_set p,(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4)
    <= ∏ _p∈Pset.filter (fun p=>p ∣ D1),C_bad_p :=
     pLp (fun _ _=>sN fun _ _=>by positivity)
      fun p hp=>hfactor_D1 p (mf.mp hp).1 (mf.mp hp).2
   _=C_bad_p^(Pset.filter (fun p=>p ∣ D1)).card:=pCt _
   _<=C_bad_p^D1:=pLr (by dsimp [C_bad_p];linarith) hcard_D1
 have hP2:(∏ p∈Pset.filter (fun p=>¬ p ∣ D1),∑ k∈K_set p,(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4))<=exp (8*M_d*2):=by
  calc
   ∏ p∈Pset.filter (fun p=>¬ p ∣ D1),
      ∑ k∈K_set p,(z115 K (p^k):V)/((p^k:ℕ):V)^((3:V)/4)
    <= ∏ p∈Pset.filter (fun p=>¬ p ∣ D1),exp ((8*M_d)/(p:V)^((3:V)/2)) :=
     pLp (fun _ _=>sN fun _ _=>by positivity) fun p hp =>
      (hfactor_nD1 p (mf.mp hp).1 (mf.mp hp).2).trans
       (by linarith [a1e ((8*M_d)/(p:V)^((3:V)/2))])
   _=exp (∑ p∈Pset.filter (fun p=>¬ p ∣ D1),(8*M_d)/(p:V)^((3:V)/2)):=(Real.exp_sum _ _).symm
   _<=exp (8*M_d*2):=by
     refine eLe.mpr ?_
     have hsub2:Pset.filter (fun p=>¬ p ∣ D1) ⊆ Icc 2 N:=by
      intro p hp
      rw [mf,mf,mI] at hp
      exact mI.mpr ⟨hp.1.2.two_le,hp.1.1.2⟩
     calc
      ∑ p∈Pset.filter (fun p=>¬ p ∣ D1),(8*M_d)/(p:V)^((3:V)/2)
       <= ∑ n∈Icc 2 N,(8*M_d)*(1/(n:V)^((3:V)/2)):=by
        refine (sln hsub2 fun _ _ _=>by positivity).trans_eq ?_
        refine sc rfl fun _ _=>by ring
      _=(8*M_d)*∑ n∈Icc 2 N,1/(n:V)^((3:V)/2):=(sm _ _ _).symm
      _<=(8*M_d)*2:=mll (z73 N) (by positivity)
 exact mLm hP1 hP2 (prod_nonneg fun _ _=>sN fun _ _=>by positivity)
  (by dsimp [C_bad_p];positivity)
theorem z30 (K:Type*) [Field K] [NumberField K]
  {ρ:ℕ->ℕ} {D1:ℕ} (hD1:1<=D1)
  (hρ_one:ρ 1=1)
  (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b)
  (ha_one:z115 K 1=1)
  (ha_mult:∀ a b:ℕ,Nat.Coprime a b->z115 K (a*b)=z115 K a*z115 K b)
  (ha_pp:∀ p k:ℕ,p.Prime->z115 K (p^k)<=(k+1)^Module.finrank ℚ K)
  (heq:∀ p:ℕ,p.Prime->¬ p ∣ D1->z115 K p=ρ p)
  (hI:∃ κ C_K:V,0 < κ/\0 < C_K/\∀ X:V,1<=X ->
   |(∑ n∈Icc 1 ⌊X⌋₊,(z115 K n:V)) - κ*X| <= C_K*X^(1 - 1/(2*(Module.finrank ℚ K:V)))) :
  ∃ (S0:ℕ) (c₀ X0:V),1<=S0/\0 < c₀/\1<=X0/\∀ x:V,X0<=x->∃ s∈Icc 1 S0,c₀*x<=∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V):=by
 obtain ⟨κ,C_K,hκ_pos,hCK_pos,hIK⟩:=hI
 let d:ℕ:=Module.finrank ℚ K
 have hd_pos:0 < d:=Module.finrank_pos
 let δ:V:=1/(2*(d:V))
 have hδ_pos:0 < δ:=by dsimp [δ];positivity
 let IsBad:ℕ->Prop:=fun s=>1<=s/\∀ p:ℕ,p.Prime->p ∣ s->p ∣ D1\/p^2 ∣ s
 obtain ⟨C_B,hCB_pos,hbad_sum_le⟩:=z6 K hD1 ha_one ha_mult ha_pp
 let S0:ℕ:=⌈((8*(κ+C_K)*C_B)/κ)^4⌉₊+1
 have hS₀_ge1:1<=S0:=by dsimp [S0];omega
 have hS₀_tail:(κ+C_K)*C_B/(S0:V)^((1:V)/4)<=κ/8:=by
  have hS0_ge:((8*(κ+C_K)*C_B)/κ)^4<=(S0:V):=by
   have h1:=Nat.le_ceil (((8*(κ+C_K)*C_B)/κ)^4)
   have h2:(⌈((8*(κ+C_K)*C_B)/κ)^4⌉₊:V)<=(S0:V):=by dsimp [S0];push_cast;linarith
   exact h1.trans h2
  have hpow:=rle (by positivity) hS0_ge (show (0:V)<=1/4 by norm_num)
  rw [<-rnc,<-rmul (by positivity)] at hpow
  norm_num at hpow
  rw [div_le_iff₀ (rp (by exact_mod_cast (by omega:0 < S0)) _)]
  have hmul:=mll hpow (show (0:V)<=κ/8 by positivity)
  have hlhs:κ/8*(8*(κ+C_K)*C_B/κ)=(κ+C_K)*C_B:=by field_simp [hκ_pos.ne']
  linarith
 let M₀:V:=∑ s∈Icc 1 S0,(z115 K s:V)
 have hM₀_ge1:1<=M₀:=by
  have h1:(z115 K 1:V)<=M₀:=Finset.single_le_sum (fun _ _=>cn _) (mI.mpr ⟨le_rfl,hS₀_ge1⟩)
  rw [ha_one,nc1] at h1;exact h1
 let c₀:V:=κ/(8*M₀)
 have hc₀_pos:0 < c₀:=by dsimp [c₀];positivity
 let X0:V:=max 2 (((8*C_K/κ)^(1/δ))+1)
 have hX₀_ge2:2<=X0:=lml _ _
 refine ⟨S0,c₀,X0,hS₀_ge1,hc₀_pos,by linarith,?_⟩
 intro x hx
 have hx2:2<=x:=hX₀_ge2.trans hx
 have hx_pos:0 < x:=by linarith
 have hdyadic_lo:(κ/4)*x<=∑ n∈Ioc ⌊x/2⌋₊ ⌊x⌋₊,(z115 K n:V):=by
  have hfl_le:⌊x/2⌋₊<=⌊x⌋₊:=Nat.floor_mono (by linarith)
  have hsplit:(∑ n∈Icc 1 ⌊x⌋₊,(z115 K n:V))=(∑ n∈Icc 1 ⌊x/2⌋₊,(z115 K n:V))+∑ n∈Ioc ⌊x/2⌋₊ ⌊x⌋₊,(z115 K n:V):=by
   have hu:Icc 1 ⌊x⌋₊=Icc 1 ⌊x/2⌋₊ ∪ Ioc ⌊x/2⌋₊ ⌊x⌋₊:=by
    ext n;simp only [mI,mem_Ioc,mem_union];omega
   have hd:Disjoint (Icc 1 ⌊x/2⌋₊) (Ioc ⌊x/2⌋₊ ⌊x⌋₊):=by
    rw [dLr];intro n h1 h2
    simp only [mI,mem_Ioc] at h1 h2;omega
   rw [hu,sum_union hd]
  have hhi:=(aLe.mp (hIK x (by linarith))).1
  have hlo:=(aLe.mp (hIK (x/2) (by linarith))).2
  have hpow_half:(x/2)^(1 - δ)<=x^(1 - δ) :=
   rle (by linarith) (by linarith) (by
    have hd1:(1:V)<=(d:V):=by exact_mod_cast hd_pos
    have:δ<=1/2:=by dsimp [δ];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
    linarith)
  have herr_small:2*C_K*x^(1 - δ)<=(κ/4)*x:=by
   have hx_ge:(8*C_K/κ)^(1/δ)<=x:=by
    have:=lTr (lmr 2 (((8*C_K/κ)^(1/δ))+1)) hx;linarith
   have hpow:=rle (by positivity) hx_ge hδ_pos.le
   rw [<-rmul (by positivity),oDm hδ_pos.ne',rp1] at hpow
   have hmul:8*C_K<=κ*x^δ:=by linarith [(div_le_iff₀ hκ_pos).mp hpow]
   have hdiv_eq:x^(1 - δ)*x^δ=x:=by rw [<-rpa hx_pos,sub_add_cancel,rp1]
   have hstep:=mlr hmul (rn hx_pos.le (1 - δ))
   nlinarith
  have hlo2:C_K*(x/2)^(1 - δ)<=C_K*x^(1 - δ):=mll hpow_half hCK_pos.le
  dsimp [δ,d] at hlo2 herr_small
  linarith
 have ha_eq_ρ:∀ m:ℕ,1<=m->Squarefree m->Nat.Coprime m D1->z115 K m=ρ m:=by
  intro m hm hsq hcop
  rw [<-npf hsq]
  have hprod_eq:∀ (T:Finset ℕ),(∀ p∈T,p.Prime/\¬ p ∣ D1)->z115 K (∏ p∈T,p)=∏ p∈T,z115 K p/\ρ (∏ p∈T,p)=∏ p∈T,ρ p:=by
   intro T hT
   induction T using Finset.induction_on with
   | empty=>simp [ha_one,hρ_one]
   | insert a T ha ih =>
    have haT:=ih (fun p hp=>hT p (miO hp))
    have hcop_a:Nat.Coprime a (∏ p∈T,p):=by
     refine nCr fun p hp=>?_
     have hne:a ≠ p:=fun h=>ha (h ▸ hp)
     exact (ncpr (hT a (miS _ _)).1 (hT p (miO hp)).1).mpr hne
    rw [pIn ha,pIn ha,pIn ha,ha_mult _ _ hcop_a,hρ_mult _ _ hcop_a,haT.1,haT.2]
    exact ⟨rfl,rfl⟩
  have hT:∀ p∈m.primeFactors,p.Prime/\¬ p ∣ D1:=by
   intro p hp
   have hpr:=ppf hp
   refine ⟨hpr,fun hdvd=>?_⟩
   have h1:p ∣ Nat.gcd m D1:=Nat.dvd_gcd (dpf hp) hdvd
   rw [hcop.gcd_eq_one] at h1
   exact hpr.not_dvd_one h1
  rw [(hprod_eq m.primeFactors hT).1,(hprod_eq m.primeFactors hT).2]
  exact prod_congr rfl fun p hp=>heq p (hT p hp).1 (hT p hp).2
 let badPart:ℕ->ℕ:=fun n =>
  ∏ p∈n.primeFactors.filter (fun p=>p ∣ D1\/2<=n.factorization p),p^(n.factorization p)
 let goodPart:ℕ->ℕ:=fun n =>
  ∏ p∈n.primeFactors.filter (fun p=>¬ (p ∣ D1\/2<=n.factorization p)),p^(n.factorization p)
 have hfact_n:∀ n:ℕ,1<=n->n=goodPart n*badPart n/\Nat.Coprime (goodPart n) (badPart n)/\IsBad (badPart n)/\1<=goodPart n/\Squarefree (goodPart n)/\Nat.Coprime (goodPart n) D1:=by
  intro n hn
  have hmul:goodPart n*badPart n=n:=by
   dsimp [goodPart,badPart]
   rw [mCm,pFm]
   exact (npff (by omega)).symm
  have hcop:Nat.Coprime (goodPart n) (badPart n):=by
   dsimp [goodPart,badPart]
   refine Nat.Coprime.prod_left fun p hp=>nCr fun q hq=>?_
   rw [mf] at hp hq
   have hne:p ≠ q:=fun h=>hp.2 (h ▸ hq.2)
   exact ((ncpr (ppf hp.1) (ppf hq.1)).mpr hne).pow _ _
  have hs_pos:1<=badPart n:=n1.mpr (fun h0=>by rw [h0,mul_zero] at hmul;omega)
  have hm_pos:1<=goodPart n:=n1.mpr (fun h0=>by rw [h0,zero_mul] at hmul;omega)
  have hs_bad:IsBad (badPart n):=by
   refine ⟨hs_pos,fun p hp hdvd=>?_⟩
   obtain ⟨q,hq,hpdvd⟩:=hp.prime.exists_mem_finset_dvd hdvd
   rw [mf] at hq
   have hqp:p=q:=(npd hp (ppf hq.1)).mp
    (hp.dvd_of_dvd_pow hpdvd)
   subst hqp
   rcases hq.2 with hD | h2
   . exact Or.inl hD
   .
    right
    exact dTr (pow_dvd_pow p h2)
     (dPm (fun q=>q^n.factorization q) (mf.mpr hq))
  have hm_eq_prod:goodPart n=∏ p∈n.primeFactors.filter (fun p=>¬ (p ∣ D1\/2<=n.factorization p)),p:=by
   refine prod_congr rfl fun p hp=>?_
   rw [mf] at hp
   have hge1:1<=n.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization (ppf hp.1) (by omega)).mp
     (dpf hp.1)
   have h1:n.factorization p=1:=by have:¬ 2<=n.factorization p:=fun h=>hp.2 (Or.inr h);omega
   rw [h1,pow_one]
  have hm_sq:Squarefree (goodPart n):=by
   rw [hm_eq_prod]
   have hsq_pf:Squarefree (∏ p∈n.primeFactors,p) :=
    Nat.squarefree_iff_prime_squarefree.mpr fun p hp=>by
     intro h2
     have h1:p^2 ∣ ∏ q∈n.primeFactors,q:=by simpa [sq] using h2
     have:∀ (T:Finset ℕ),(∀ q∈T,q.Prime)->Squarefree (∏ q∈T,q):=by
      intro T hT
      induction T using Finset.induction_on with
      | empty=>simp
      | insert a T ha ih =>
       rw [pIn ha,Nat.squarefree_mul_iff]
       refine ⟨nCr fun b hb =>
        (ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr
         (fun h=>ha (h ▸ hb)),(hT a (miS _ _)).squarefree,
        ih (fun b hb=>hT b (miO hb))⟩
     exact (this n.primeFactors (fun q hq=>ppf hq)) p h2 |> fun h =>
      hp.ne_one (Nat.isUnit_iff.mp h)
   exact hsq_pf.squarefree_of_dvd (pDp _ _ id (fsF _ _))
  have hm_copD:Nat.Coprime (goodPart n) D1:=by
   rw [hm_eq_prod]
   refine Nat.Coprime.prod_left fun p hp=>?_
   rw [mf] at hp
   exact (ppf hp.1).coprime_iff_not_dvd.mpr (fun h=>hp.2 (Or.inl h))
  exact ⟨hmul.symm,hcop,hs_bad,hm_pos,hm_sq,hm_copD⟩
 have hmaps_s:∀ n∈Ioc ⌊x/2⌋₊ ⌊x⌋₊,badPart n∈(Icc 1 ⌊x⌋₊).filter IsBad:=by
  intro n hn
  rw [mem_Ioc] at hn
  have hn1:1<=n:=by omega
  obtain ⟨hmul,_,hbad,hm1,_,_⟩:=hfact_n n hn1
  have hs_le:badPart n<=n:=by
   have:=Nat.le_mul_of_pos_left (badPart n) (by omega:0 < goodPart n);omega
  exact mf.mpr ⟨mI.mpr ⟨hbad.1,hs_le.trans hn.2⟩,hbad⟩
 have hupper:(∑ n∈Ioc ⌊x/2⌋₊ ⌊x⌋₊,(z115 K n:V))<=(∑ s∈Icc 1 S0,(z115 K s:V)*∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V))+(κ/8)*x:=by
  rw [<-sFw hmaps_s]
  rw [<-sFa ((Icc 1 ⌊x⌋₊).filter IsBad) (fun s=>s<=S0)]
  refine aLa ?_ ?_
  ·
   have hsub_small:((Icc 1 ⌊x⌋₊).filter IsBad).filter (fun s=>s<=S0) ⊆ Icc 1 S0:=by
    intro s hs
    rw [mf,mf,mI] at hs
    exact mI.mpr ⟨hs.1.1.1,hs.2⟩
   calc
    ∑ s∈((Icc 1 ⌊x⌋₊).filter IsBad).filter (fun s=>s<=S0),
       ∑ n∈(Ioc ⌊x/2⌋₊ ⌊x⌋₊).filter (fun n=>badPart n=s),(z115 K n:V)
     <= ∑ s∈((Icc 1 ⌊x⌋₊).filter IsBad).filter (fun s=>s<=S0),(z115 K s:V)*∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V):=by
      refine sls fun s hs=>?_
      have hs1:1<=s:=(mI.mp (hsub_small hs)).1
      have hs_pos:(0:V) < (s:V):=by exact_mod_cast (by omega:0 < s)
      have hterm:∀ n∈(Ioc ⌊x/2⌋₊ ⌊x⌋₊).filter (fun n=>badPart n=s),(z115 K n:V)=(z115 K s:V)*(ρ (goodPart n):V):=by
       intro n hn
       rw [mf,mem_Ioc] at hn
       obtain ⟨hmul,hcop,_,hm1,hsq,hcopD⟩:=hfact_n n (by omega)
       conv_lhs=>rw [hmul]
       rw [ha_mult _ _ hcop,ha_eq_ρ _ hm1 hsq hcopD,hn.2,ncm,mCm]
      rw [sc rfl hterm,<-sm]
      refine mll ?_ (cn _)
      have hinj:Set.InjOn goodPart (((Ioc ⌊x/2⌋₊ ⌊x⌋₊).filter (fun n=>badPart n=s)):Set ℕ):=by
       intro n₁ hn₁ n₂ hn₂ h
       rw [mem_coe,mf,mem_Ioc] at hn₁ hn₂
       have h1:=(hfact_n n₁ (by omega)).1
       have h2:=(hfact_n n₂ (by omega)).1
       rw [h1,h2,h,hn₁.2,hn₂.2]
      rw [<-sum_image (f:=fun m=>(ρ m:V)) hinj]
      refine sln ?_ fun _ _ _=>cn _
      intro m hm
      obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
      rw [mf,mem_Ioc] at hn
      have hmul:n=goodPart n*s:=by rw [<-hn.2];exact (hfact_n n (by omega)).1
      rw [mem_Ioc]
      constructor
      .
       by_contra hle
       push Not at hle
       have h1:(goodPart n:V)<=x/(2*(s:V)) :=
        (by exact_mod_cast hle:(goodPart n:V)<=(⌊x/(2*(s:V))⌋₊:V)).trans
         (nfl (by positivity))
       have h2:(n:V)<=x/2:=by
        have hcast:(n:V)=(goodPart n:V)*(s:V):=by exact_mod_cast hmul
        rw [hcast]
        have:=mlr h1 hs_pos.le
        have hrhs:x/(2*(s:V))*(s:V)=x/2:=by field_simp [hs_pos.ne']
        linarith
       have h3:n<=⌊x/2⌋₊:=(nlf (by linarith)).mpr h2
       omega
      .
       refine (nlf (by positivity)).mpr ?_
       rw [lDi hs_pos]
       have hcast:(goodPart n:V)*(s:V)=(n:V):=by exact_mod_cast hmul.symm
       rw [hcast]
       exact (by exact_mod_cast hn.1.2:(n:V)<=(⌊x⌋₊:V)).trans (nfl (by linarith))
    _<=∑ s∈Icc 1 S0,(z115 K s:V)*∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V):=sln hsub_small fun _ _ _ =>
       mn (cn _) (sN fun _ _=>cn _)
  ·
   calc
    ∑ s∈((Icc 1 ⌊x⌋₊).filter IsBad).filter (fun s=>¬ s<=S0),
       ∑ n∈(Ioc ⌊x/2⌋₊ ⌊x⌋₊).filter (fun n=>badPart n=s),(z115 K n:V)
     <= ∑ s∈((Icc 1 ⌊x⌋₊).filter IsBad).filter (fun s=>¬ s<=S0),(z115 K s:V)*((κ+C_K)*(x/(s:V))):=by
      refine sls fun s hs=>?_
      rw [mf,mf,mI] at hs
      have hs_pos:(0:V) < (s:V):=by exact_mod_cast (by omega:0 < s)
      have hxs_ge1:1<=x/(s:V):=by
       rw [one_le_div hs_pos]
       exact (by exact_mod_cast hs.1.1.2:(s:V)<=(⌊x⌋₊:V)).trans (nfl (by linarith))
      have hterm:∀ n∈(Ioc ⌊x/2⌋₊ ⌊x⌋₊).filter (fun n=>badPart n=s),(z115 K n:V)=(z115 K s:V)*(z115 K (goodPart n):V):=by
       intro n hn
       rw [mf,mem_Ioc] at hn
       obtain ⟨hmul,hcop,_,_,_,_⟩:=hfact_n n (by omega)
       conv_lhs=>rw [hmul]
       rw [ha_mult _ _ hcop,hn.2,ncm,mCm]
      rw [sc rfl hterm,<-sm]
      refine mll ?_ (cn _)
      have hinj:Set.InjOn goodPart (((Ioc ⌊x/2⌋₊ ⌊x⌋₊).filter (fun n=>badPart n=s)):Set ℕ):=by
       intro n₁ hn₁ n₂ hn₂ h
       rw [mem_coe,mf,mem_Ioc] at hn₁ hn₂
       rw [(hfact_n n₁ (by omega)).1,(hfact_n n₂ (by omega)).1,h,hn₁.2,hn₂.2]
      rw [<-sum_image (f:=fun m=>(z115 K m:V)) hinj]
      have hsub_m:((Ioc ⌊x/2⌋₊ ⌊x⌋₊).filter (fun n=>badPart n=s)).image goodPart ⊆
        Icc 1 ⌊x/(s:V)⌋₊:=by
       intro m hm
       obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
       rw [mf,mem_Ioc] at hn
       obtain ⟨hmul,_,_,hm1,_,_⟩:=hfact_n n (by omega)
       refine mI.mpr ⟨hm1,(nlf (by positivity)).mpr ?_⟩
       rw [lDi hs_pos]
       have hcast:(goodPart n:V)*(s:V)=(n:V):=by rw [<-hn.2];exact_mod_cast hmul.symm
       rw [hcast]
       exact (by exact_mod_cast hn.1.2:(n:V)<=(⌊x⌋₊:V)).trans (nfl (by linarith))
      have hI_le:(∑ m∈Icc 1 ⌊x/(s:V)⌋₊,(z115 K m:V))<=(κ+C_K)*(x/(s:V)):=by
       have hb:=(aLe.mp (hIK (x/(s:V)) hxs_ge1)).2
       have hpow:(x/(s:V))^(1 - δ)<=x/(s:V):=by
        conv_rhs=>rw [<-rp1 (x/(s:V))]
        exact rlex hxs_ge1 (by linarith)
       nlinarith
      exact (sln hsub_m fun _ _ _=>cn _).trans hI_le
    _<=(((κ+C_K)*x)/(S0:V)^((1:V)/4))*∑ s∈(Icc 1 ⌊x⌋₊).filter IsBad,(z115 K s:V)/(s:V)^((3:V)/4):=by
      rw [sm]
      refine (sls fun s hs=>?_).trans
       (sln (fsF _ _) fun _ _ _=>by positivity)
      rw [mf,mf,mI] at hs
      have hs_pos:(0:V) < (s:V):=by exact_mod_cast (by omega:0 < s)
      have hs_ge:(S0:V)<=(s:V):=by exact_mod_cast (by omega:S0<=s)
      have hpow_le:(S0:V)^((1:V)/4)<=(s:V)^((1:V)/4) :=
       rle (cn _) hs_ge (by norm_num)
      have hsplit_s:(s:V)=(s:V)^((1:V)/4)*(s:V)^((3:V)/4):=by
       rw [<-rpa hs_pos];norm_num
      have hinv_le:(1:V)/(s:V)<=1/((S0:V)^((1:V)/4)*(s:V)^((3:V)/4)):=by
       conv_lhs=>rw [hsplit_s]
       exact oDl (by positivity)
        (mlr hpow_le (rp hs_pos _).le)
      have hrew1:(z115 K s:V)*((κ+C_K)*(x/(s:V)))=((κ+C_K)*x*(z115 K s:V))*(1/(s:V)):=by ring
      have hrew2:(κ+C_K)*x/(S0:V)^((1:V)/4)*((z115 K s:V)/(s:V)^((3:V)/4))=((κ+C_K)*x*(z115 K s:V))*(1/((S0:V)^((1:V)/4)*(s:V)^((3:V)/4))):=by ring
      rw [hrew1,hrew2]
      exact mll hinv_le (by positivity)
    _<=(((κ+C_K)*x)/(S0:V)^((1:V)/4))*C_B :=
      mll (hbad_sum_le ⌊x⌋₊) (by positivity)
    _=((κ+C_K)*C_B/(S0:V)^((1:V)/4))*x:=by ring
    _<=(κ/8)*x:=mlr hS₀_tail hx_pos.le
 have hweighted:(κ/8)*x<=∑ s∈Icc 1 S0,(z115 K s:V)*∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V):=by linarith
 by_contra hnone
 push Not at hnone
 have hlt:(∑ s∈Icc 1 S0,(z115 K s:V)*∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V)) < M₀*(c₀*x):=by
  have hle_each:∀ s∈Icc 1 S0,(z115 K s:V)*(∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V))<=(z115 K s:V)*(c₀*x):=fun s hs=>mll (hnone s hs).le (cn _)
  have hlt1:(z115 K 1:V)*(∑ m∈Ioc ⌊x/(2*((1:ℕ):V))⌋₊ ⌊x/((1:ℕ):V)⌋₊,(ρ m:V)) < (z115 K 1:V)*(c₀*x):=by
   rw [ha_one,nc1,one_mul,one_mul]
   simpa using hnone 1 (mI.mpr ⟨le_rfl,hS₀_ge1⟩)
  calc
   ∑ s∈Icc 1 S0,(z115 K s:V) *
      ∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V)
    < ∑ s∈Icc 1 S0,(z115 K s:V)*(c₀*x):=Finset.sum_lt_sum hle_each ⟨1,mI.mpr ⟨le_rfl,hS₀_ge1⟩,hlt1⟩
   _=M₀*(c₀*x):=(sum_mul _ _ _).symm
 have heq_M:M₀*(c₀*x)=(κ/8)*x:=by
  dsimp [c₀];field_simp [(by linarith:M₀ ≠ 0)]
 linarith
end
section
open scoped BigOperators
open Finset Filter Real
lemma z79 {x r:V} (hx0:0<=x) (hx1:x<=1) (hr0:0 < r) (hr1:r<=1):x<=x^r:=by
 rcases eq_or_lt_of_le hx0 with rfl | hxpos
 . rw [zero_rpow hr0.ne']
 . simpa only [rp1] using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hr1
lemma z88 {a b r:V} (ha:0<=a) (hb:0<=b) (hr0:0 < r) (hr1:r<=1):(a+b)^r<=a^r+b^r:=by
 rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
 .
  have ha0:a=0:=by linarith
  have hb0:b=0:=by linarith
  simp [ha0,hb0,zero_rpow hr0.ne']
 .
  have h1:a/(a+b)<=(a/(a+b))^r :=
   z79 (dn ha hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hr0 hr1
  have h2:b/(a+b)<=(b/(a+b))^r :=
   z79 (dn hb hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hr0 hr1
  have hsum:1<=(a/(a+b))^r+(b/(a+b))^r:=by
   have hadd:a/(a+b)+b/(a+b)=1:=by rw [<-add_div,div_self hpos.ne']
   linarith
  have hmul:=mlr hsum (rp hpos r).le
  rw [one_mul,add_mul,div_rpow ha hpos.le,div_rpow hb hpos.le,div_mul_cancel₀ _ (rp hpos r).ne',div_mul_cancel₀ _ (rp hpos r).ne'] at hmul
  exact hmul
lemma z75 {ι:Type*} (S:Finset ι) {a w:ι->V} (ha:∀ i∈S,0<=a i) (hw:∀ i∈S,0<=w i) {α:V} (hα0:0 < α) (hα1:α < 1):(∑ i∈S,(a i)^α*w i)<=(∑ i∈S,a i*w i)^α*(∑ i∈S,w i)^(1 - α):=by
 let p:V:=1/α
 let q:V:=1/(1 - α)
 have hpq:p.HolderConjugate q:=by
  rw [holderConjugate_iff]
  refine ⟨(one_lt_div hα0).mpr hα1,?_⟩
  dsimp [p,q];rw [inv_div,inv_div,div_one,div_one];ring
 have hrew:∀ i∈S,(a i)^α*w i=((a i*w i)^α)*((w i)^(1 - α)):=by
  intro i hi
  rw [mul_rpow (ha i hi) (hw i hi),mul_assoc]
  congr 1
  rcases eq_or_lt_of_le (hw i hi) with hw0 | hwpos
  . rw [<-hw0,zero_rpow hα0.ne',zero_mul]
  . rw [<-rpa hwpos,add_sub_cancel,rp1]
 calc
  ∑ i∈S,(a i)^α*w i
   = ∑ i∈S,((a i*w i)^α)*((w i)^(1 - α)):=sc rfl hrew
  _<=(∑ i∈S,|((a i*w i)^α)| ^ p)^(1/p)*(∑ i∈S,|((w i)^(1 - α))| ^ q)^(1/q):=Real.inner_le_Lp_mul_Lq S _ _ hpq
  _=(∑ i∈S,a i*w i)^α*(∑ i∈S,w i)^(1 - α):=by
    have h1p:1/p=α:=by dsimp [p];rw [one_div_one_div]
    have h1q:1/q=1 - α:=by dsimp [q];rw [one_div_one_div]
    rw [h1p,h1q]
    congr 1
    .
     congr 1;refine sc rfl fun i hi=>?_
     rw [aOn (rn (mn (ha i hi) (hw i hi)) _),
      <- rmul (mn (ha i hi) (hw i hi)),mul_one_div_cancel hα0.ne',rp1]
    .
     congr 1;refine sc rfl fun i hi=>?_
     rw [aOn (rn (hw i hi) _),
      <- rmul (hw i hi),mul_one_div_cancel (sPs.mpr hα1).ne',rp1]
lemma z7 (N:ℕ) {g:ℕ->V} (hg:∀ p,0<=g p):(∑ m∈(Icc 1 N).filter Squarefree,∏ p∈m.primeFactors,g p)<=∏ p∈(Icc 1 N).filter Nat.Prime,(1+g p):=by
 classical
 let Pset:=(Icc 1 N).filter Nat.Prime
 rw [Finset.prod_one_add]
 have hsub:((Icc 1 N).filter Squarefree).image Nat.primeFactors ⊆ Pset.powerset:=by
  intro S hS
  rw [mem_image] at hS
  obtain ⟨m,hm,rfl⟩:=hS
  simp only [mf,mI] at hm
  rw [Finset.mem_powerset]
  intro p hp
  simp only [Pset,mf,mI]
  have hp_prime:p.Prime:=ppf hp
  have hp_dvd:p ∣ m:=dpf hp
  exact ⟨⟨hp_prime.one_le,(nld (by omega) hp_dvd).trans hm.1.2⟩,hp_prime⟩
 have hinj:Set.InjOn Nat.primeFactors ((Icc 1 N).filter Squarefree:Set ℕ):=by
  intro m₁ hm₁ m₂ hm₂ heq
  simp only [mem_coe,mf,mI] at hm₁ hm₂
  have h1:=npf hm₁.2
  have h2:=npf hm₂.2
  rw [<-h1,<-h2,heq]
 calc
  ∑ m∈(Icc 1 N).filter Squarefree,∏ p∈m.primeFactors,g p
   = ∑ S∈((Icc 1 N).filter Squarefree).image Nat.primeFactors,∏ p∈S,g p:=(sum_image (f:=fun S=>∏ p∈S,g p) hinj).symm
  _<=∑ S∈Pset.powerset,∏ p∈S,g p:=sln hsub fun S _ _=>prod_nonneg fun p _=>hg p
lemma z41 {m:ℕ} (hm:Squarefree m):m.divisors.card=2^m.primeFactors.card:=by
 classical
 have hm0:m ≠ 0:=hm.ne_zero
 have hbij:m.divisors=m.primeFactors.powerset.image (fun S=>∏ p∈S,p):=by
  ext d
  simp only [nmd,mem_image,Finset.mem_powerset]
  constructor
  .
   rintro ⟨hdvd,_⟩
   have hd_sq:Squarefree d:=hm.squarefree_of_dvd hdvd
   refine ⟨d.primeFactors,?_,npf hd_sq⟩
   intro p hp
   exact nmp.mpr ⟨ppf hp,dTr (dpf hp) hdvd,hm0⟩
  .
   rintro ⟨S,hS,rfl⟩
   refine ⟨?_,hm0⟩
   rw [<-npf hm]
   exact pDp S m.primeFactors id hS
 rw [hbij,Finset.card_image_of_injOn,Finset.card_powerset]
 intro S₁ hS₁ S₂ hS₂ heq
 simp only [mem_coe,Finset.mem_powerset] at hS₁ hS₂
 have hpf:∀ S ⊆ m.primeFactors,(∏ p∈S,p).primeFactors=S:=by
  intro S hS
  ext p
  rw [nmp]
  have hprod_ne:(∏ q∈S,q) ≠ 0:=Finset.prod_ne_zero_iff.mpr fun q hq=>(ppf (hS hq)).ne_zero
  constructor
  .
   rintro ⟨hp,hdvd,_⟩
   obtain ⟨q,hq,hpq⟩:=hp.prime.exists_mem_finset_dvd hdvd
   have hq_prime:q.Prime:=ppf (hS hq)
   have heq_pq:p=q:=(npd hp hq_prime).mp hpq
   rwa [heq_pq]
  .
   intro hp
   exact ⟨ppf (hS hp),dPm _ hp,hprod_ne⟩
 dsimp only at heq
 rw [<-hpf S₁ hS₁,<-hpf S₂ hS₂,heq]
lemma z53 {L L':V->V} {a α C_init C4:V} {q:ℕ} (hq:3<=q) (_ha_pos:0 < a) (hCinit:1<=C_init) (hC4:0<=C4) (hγ_gt:a < ((q - 1:ℕ):V)*(α - 1)) (hL_ge1:∀ σ∈Set.Ioc (1:V) 2,1<=L σ) (hL2:L 2<=C_init) (hderiv:∀ σ∈Set.Ioc (1:V) 2,HasDerivAt L (L' σ) σ) (hineq:∀ σ∈Set.Ioc (1:V) 2,-L' σ<=(a/(σ - 1))*L σ+C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/((q - 1:ℕ):V))):∀ σ∈Set.Ioc (1:V) 2,L σ<=(C_init^((1:V)/((q - 1:ℕ):V))+C4/(((q - 1:ℕ):V)*(α - 1) - a))^(q - 1)*(σ - 1)^(-(((q - 1:ℕ):V)*(α - 1))):=by
 let q1:V:=((q - 1:ℕ):V)
 have hq1_pos:0 < q1:=by dsimp [q1];exact_mod_cast (by omega:0 < q - 1)
 have hq1_ne:q1 ≠ 0:=hq1_pos.ne'
 let γ:V:=q1*(α - 1)
 have hγ_sub_pos:0 < γ - a:=sPs.mpr hγ_gt
 let δ:V:=(γ - a)/q1
 have hδ_pos:0 < δ:=div_pos hγ_sub_pos hq1_pos
 let A:V:=C4/(γ - a)
 have hA_nn:0<=A:=dn hC4 hγ_sub_pos.le
 let Y:V->V:=fun σ=>((σ - 1)^a*L σ)^(1/q1)
 let Z:V->V:=fun σ=>Y σ - A*(σ - 1)^(-δ)
 have hZ_deriv:∀ σ∈Set.Ioc (1:V) 2,∃ z',HasDerivAt Z z' σ/\0<=z':=by
  intro σ hσ
  have hσ1:0 < σ - 1:=sPs.mpr hσ.1
  have hL_pos:0 < L σ:=lTl zero_lt_one (hL_ge1 σ hσ)
  have hpow_pos:0 < (σ - 1)^a:=rp hσ1 a
  have hprod_pos:0 < (σ - 1)^a*L σ:=mul_pos hpow_pos hL_pos
  have hd_sub:HasDerivAt (fun s=>s - 1) 1 σ:=(hasDerivAt_id σ).sub_const 1
  have hd_powa:HasDerivAt (fun s=>(s - 1)^a) (a*(σ - 1)^(a - 1)) σ:=by
   simpa using hd_sub.rpow_const (Or.inl hσ1.ne')
  have hd_prod:HasDerivAt (fun s=>(s - 1)^a*L s)
    (a*(σ - 1)^(a - 1)*L σ+(σ - 1)^a*L' σ) σ :=
   hd_powa.mul (hderiv σ hσ)
  have hd_Y:HasDerivAt Y
    ((1/q1)*((σ - 1)^a*L σ)^(1/q1 - 1)*(a*(σ - 1)^(a - 1)*L σ+(σ - 1)^a*L' σ)) σ:=by
   have h:=hd_prod.rpow_const (p:=1/q1) (Or.inl hprod_pos.ne')
   simpa [Y,mCm,mul_left_comm,mul_assoc] using h
  have hd_term:HasDerivAt (fun s=>A*(s - 1)^(-δ))
    (A*((-δ)*(σ - 1)^(-δ - 1))) σ:=by
   have h:=hd_sub.rpow_const (p:=-δ) (Or.inl hσ1.ne')
   simpa using h.const_mul A
  refine ⟨(1/q1)*((σ - 1)^a*L σ)^(1/q1 - 1)*(a*(σ - 1)^(a - 1)*L σ+(σ - 1)^a*L' σ) - A*((-δ)*(σ - 1)^(-δ - 1)),hd_Y.sub hd_term,?_⟩
  have hfactor:a*(σ - 1)^(a - 1)*L σ+(σ - 1)^a*L' σ=(σ - 1)^a*((a/(σ - 1))*L σ+L' σ):=by
   have hpow_sub:(σ - 1)^(a - 1)=(σ - 1)^a/(σ - 1):=by
    rw [rpow_sub hσ1,rp1]
   rw [hpow_sub];ring
  rw [hfactor]
  have hineq_σ:-C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/q1)<=(a/(σ - 1))*L σ+L' σ:=by
   linarith [hineq σ hσ]
  have hcoeff_nn:0<=(1/q1)*((σ - 1)^a*L σ)^(1/q1 - 1)*(σ - 1)^a:=by
   positivity
  have hlow:=mll hineq_σ hcoeff_nn
  have hcancel:(1/q1)*((σ - 1)^a*L σ)^(1/q1 - 1)*(σ - 1)^a*(-C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/q1))=A*((-δ)*(σ - 1)^(-δ - 1)):=by
   rw [mul_rpow hpow_pos.le hL_pos.le,<-rmul hσ1.le]
   have hL_cancel:(L σ)^(1/q1 - 1)*(L σ)^(((q - 2:ℕ):V)/q1)=1:=by
    rw [<-rpa hL_pos]
    have hexp:1/q1 - 1+((q - 2:ℕ):V)/q1=0:=by
     have hq2:((q - 2:ℕ):V)=q1 - 1:=by
      dsimp [q1]
      have hR:((q - 2:ℕ):V)+1=((q - 1:ℕ):V):=by
       exact_mod_cast (by omega:q - 2+1=q - 1)
      linarith
     rw [hq2];field_simp [hq1_ne];ring
    rw [hexp,rpow_zero]
   have hσ_comb:(σ - 1)^(a*(1/q1 - 1))*(σ - 1)^a*(σ - 1)^(-α)=(σ - 1)^(-δ - 1):=by
    rw [<-rpa hσ1,<-rpa hσ1]
    congr 1
    dsimp [δ,γ]
    field_simp [hq1_ne]
    ring
   have hconst:(1/q1)*(-C4)=A*(-δ):=by
    dsimp [A,δ]
    field_simp [hq1_ne,hγ_sub_pos.ne']
   calc
    (1/q1)*((σ - 1)^(a*(1/q1 - 1))*(L σ)^(1/q1 - 1))*(σ - 1)^a *
      (-C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/q1))
     = ((1/q1)*(-C4))*((σ - 1)^(a*(1/q1 - 1))*(σ - 1)^a*(σ - 1)^(-α))*((L σ)^(1/q1 - 1)*(L σ)^(((q - 2:ℕ):V)/q1)):=by ring
    _=(A*(-δ))*(σ - 1)^(-δ - 1)*1:=by rw [hconst,hσ_comb,hL_cancel]
    _=A*((-δ)*(σ - 1)^(-δ - 1)):=by ring
  linarith
 have hZ_mono:MonotoneOn Z (Set.Ioc (1:V) 2):=by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 1 2) ?_ ?_ ?_
  . exact fun σ hσ=>(hZ_deriv σ hσ).choose_spec.1.continuousAt.continuousWithinAt
  . exact fun σ hσ=>(hZ_deriv σ (interior_subset hσ)).choose_spec.1.differentiableAt.differentiableWithinAt
  .
   intro σ hσ
   obtain ⟨z',hz',hz'nn⟩:=hZ_deriv σ (interior_subset hσ)
   rwa [hz'.deriv]
 intro σ hσ
 have h2_mem:(2:V)∈Set.Ioc (1:V) 2:=⟨by norm_num,le_rfl⟩
 have hZ_le:Z σ<=Z 2:=hZ_mono hσ h2_mem hσ.2
 have hσ1:0 < σ - 1:=sPs.mpr hσ.1
 have hσ1_le1:σ - 1<=1:=by linarith [hσ.2]
 have hZ2_le:Z 2<=C_init^(1/q1):=by
  have hY2:Y 2=(L 2)^(1/q1):=by
   dsimp [Y];norm_num
  have hA2:A*(2 - 1:V)^(-δ)=A:=by
   have:(2 - 1:V)=1:=by norm_num
   rw [this,Real.one_rpow,mul_one]
  have hL2_nn:0<=L 2:=lTr zero_le_one (hL_ge1 2 h2_mem)
  have hpow:(L 2)^(1/q1)<=C_init^(1/q1) :=
   rle hL2_nn hL2 (by positivity)
  dsimp [Z];rw [hY2,hA2];linarith
 have hY_le:Y σ<=(C_init^(1/q1)+A)*(σ - 1)^(-δ):=by
  have h1:Y σ<=C_init^(1/q1)+A*(σ - 1)^(-δ):=by dsimp [Z] at hZ_le;linarith
  have hge1:1<=(σ - 1)^(-δ):=by
   rw [rpow_neg hσ1.le,one_le_inv₀ (rp hσ1 δ)]
   exact Real.rpow_le_one hσ1.le hσ1_le1 hδ_pos.le
  have hCpow_nn:0<=C_init^(1/q1):=rn (by linarith) _
  nlinarith
 have hY_nn:0<=Y σ:=rn (mn (rn hσ1.le _) (lTr zero_le_one (hL_ge1 σ hσ))) _
 have hpow_le:=pL hY_nn hY_le (q - 1)
 have hY_pow:(Y σ)^(q - 1)=(σ - 1)^a*L σ:=by
  dsimp [Y]
  rw [<-rnc,<-rmul (mn (rn hσ1.le _) (lTr zero_le_one (hL_ge1 σ hσ)))]
  change ((σ - 1)^a*L σ)^(1/q1*q1)=_
  rw [oDm hq1_ne,rp1]
 rw [hY_pow,mul_pow] at hpow_le
 have hRHS_pow:((σ - 1)^(-δ))^(q - 1)=(σ - 1)^(a - γ):=by
  rw [<-rnc,<-rmul hσ1.le]
  congr 1
  change -δ*q1=a - γ
  dsimp [δ];field_simp [hq1_ne];ring
 rw [hRHS_pow] at hpow_le
 have hdiv:=mlr hpow_le (rp hσ1 (-a)).le
 have hlhs:(σ - 1)^a*L σ*(σ - 1)^(-a)=L σ:=by
  rw [mul_right_comm,<-rpa hσ1,add_neg_cancel,rpow_zero,one_mul]
 have hrhs:(σ - 1)^(a - γ)*(σ - 1)^(-a)=(σ - 1)^(-γ):=by
  rw [<-rpa hσ1];congr 1;ring
 rw [hlhs,mul_assoc,hrhs] at hdiv
 exact hdiv
end
section
open scoped BigOperators
open Finset Filter Real MeasureTheory
def z122 (n:ℕ) (u:V):ℕ:=(n.divisors.filter fun d:ℕ=>exp u < (d:V)/\(d:V)<=exp (u+1)).card
def z126 (n:ℕ):ℕ:=n.divisors.sup fun d:ℕ=>z122 n (log (d:V) - 1)
def z124 (q n:ℕ):V:=∫ u:V,((z122 n u:V)^q)
def z127 (q m p:ℕ):V:=∑ j∈Ico 1 q,(Nat.choose q j:V)*∫ u:V,((z122 m u:V)^j)*((z122 m (u - log (p:V)):V)^(q - j))
lemma z26 (n:ℕ) (u:V):(z122 n u:V)=∑ d∈n.divisors,(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) u:=by
 classical
 unfold z122
 rw [Finset.card_filter,Nat.cast_sum]
 refine sc rfl fun d hd=>?_
 have hd_pos:(0:V) < (d:V):=ncp.mpr (nPD hd)
 simp only [Set.indicator_apply,Set.mem_Ico]
 have hiff:(exp u < (d:V)/\(d:V)<=exp (u+1)) ↔ (log (d:V) - 1<=u/\u < log (d:V)):=by
  rw [<-Real.lt_log_iff_exp_lt hd_pos,<-Real.log_le_iff_le_exp hd_pos]
  constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
 by_cases h:exp u < (d:V)/\(d:V)<=exp (u+1)
 . rw [if_pos h,if_pos (hiff.mp h)];simp
 . rw [if_neg h,if_neg (mt hiff.mpr h)];simp
lemma z54 {n:ℕ} (hn:1<=n) {u:V} (hu:u < -1\/log (n:V)<=u):z122 n u=0:=by
 unfold z122
 rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
 intro d hd ⟨h1,h2⟩
 have hd_pos:1<=d:=nPD hd
 have hd_le:d<=n:=nld (by omega) (dmd hd)
 have hd_posR:(0:V) < (d:V):=by exact_mod_cast (by omega:0 < d)
 have hlog_ge:0<=log (d:V):=lnn (by exact_mod_cast hd_pos)
 have hlog_le:log (d:V)<=log (n:V) :=
  lll hd_posR (by exact_mod_cast hd_le)
 have h1':u < log (d:V):=(Real.lt_log_iff_exp_lt hd_posR).mpr h1
 have h2':log (d:V)<=u+1:=(Real.log_le_iff_le_exp hd_posR).mpr h2
 rcases hu with hlt | hge <;> linarith
lemma z27 (n:ℕ) (u:V):z122 n u<=n.divisors.card:=Finset.card_filter_le _ _
lemma z35 (n:ℕ) (u:V):z122 n u<=z126 n:=by
 classical
 let S:=n.divisors.filter fun d:ℕ=>exp u < (d:V)/\(d:V)<=exp (u+1)
 change S.card<=z126 n
 by_cases hne:S.Nonempty
 .
  let dmax:=S.max' hne
  have hdmax_mem:dmax∈S:=Finset.max'_mem S hne
  have hdmax_div:dmax∈n.divisors:=(mf.mp hdmax_mem).1
  have hdmax_pos:(0:V) < (dmax:V):=ncp.mpr (nPD hdmax_div)
  have hdmax_le:(dmax:V)<=exp (u+1):=(mf.mp hdmax_mem).2.2
  have hsub:S ⊆ n.divisors.filter fun d:ℕ =>
    exp (log (dmax:V) - 1) < (d:V)/\(d:V)<=exp ((log (dmax:V) - 1)+1):=by
   intro d hd
   have hd_div:d∈n.divisors:=(mf.mp hd).1
   have hd_gt:exp u < (d:V):=(mf.mp hd).2.1
   have hd_le_max:(d:V)<=(dmax:V):=by exact_mod_cast Finset.le_max' S d hd
   refine mf.mpr ⟨hd_div,?_,?_⟩
   .
    have hlog_le:log (dmax:V) - 1<=u:=by
     have:=(Real.log_le_iff_le_exp hdmax_pos).mpr hdmax_le
     linarith
    exact lLt (eLe.mpr hlog_le) hd_gt
   .
    rw [sub_add_cancel,exp_log hdmax_pos]
    exact hd_le_max
  have hle1:S.card<=z122 n (log (dmax:V) - 1):=cLc hsub
  have hle2:z122 n (log (dmax:V) - 1)<=z126 n:=Finset.le_sup (f:=fun d:ℕ=>z122 n (log (d:V) - 1)) hdmax_div
  exact hle1.trans hle2
 .
  rw [fNe.mp hne]
  simp
lemma z10 {n:ℕ} (hn:1<=n):∃ u₀:V,z122 n u₀=z126 n:=by
 have hne:n.divisors.Nonempty:=⟨1,nom.mpr (by omega)⟩
 obtain ⟨d₀,_,hd₀⟩:=Finset.exists_mem_eq_sup n.divisors hne
  (fun d:ℕ=>z122 n (log (d:V) - 1))
 exact ⟨log (d₀:V) - 1,hd₀.symm⟩
lemma z112 {n:ℕ} (hn:1<=n):1<=z126 n:=by
 have h1:1∈n.divisors:=nom.mpr (by omega)
 have hle:z122 n (log ((1:ℕ):V) - 1)<=z126 n:=Finset.le_sup (f:=fun d:ℕ=>z122 n (log (d:V) - 1)) h1
 have hge:1<=z122 n (log ((1:ℕ):V) - 1):=by
  unfold z122
  refine Finset.one_le_card.mpr ⟨1,mf.mpr ⟨h1,?_,?_⟩⟩
  .
   simp only [nc1,log_one,zero_sub]
   exact Real.exp_lt_one_iff.mpr (by norm_num)
  . simp only [nc1,log_one,zero_sub,neg_add_cancel,exp_zero,le_refl]
 exact hge.trans hle
lemma z33 (n:ℕ):z126 n<=n.divisors.card:=by
 unfold z126
 refine Finset.sup_le fun d _=>z27 n _
lemma z103 {a b:ℕ} (ha:1<=a) (hb:1<=b):z126 (a*b)<=z126 a*b.divisors.card:=by
 classical
 have hab:1<=a*b:=n1.mpr (mul_ne_zero (by omega) (by omega))
 obtain ⟨u₀,hu₀⟩:=z10 hab
 rw [<-hu₀]
 unfold z122
 let S:=(a*b).divisors.filter fun d:ℕ=>exp u₀ < (d:V)/\(d:V)<=exp (u₀+1)
 have hsub:S ⊆ b.divisors.biUnion fun d₂ =>
   (a.divisors.filter fun (d₁:ℕ)=>exp (u₀ - log (d₂:V)) < (d₁:V)/\(d₁:V)<=exp ((u₀ - log (d₂:V))+1)).image (fun d₁=>d₁*d₂):=by
  intro d hd
  simp only [S,mf,nmd] at hd
  let d₁:=Nat.gcd d a
  let d₂:=d/d₁
  have hd₁_dvd_d:d₁ ∣ d:=Nat.gcd_dvd_left d a
  have hd₁_dvd_a:d₁ ∣ a:=Nat.gcd_dvd_right d a
  have hd_eq:d₁*d₂=d:=nmdC hd₁_dvd_d
  have hd₂_dvd_b:d₂ ∣ b:=by
   have hd₁_pos:0 < d₁:=Nat.gcd_pos_of_pos_right d (by omega)
   have hcop:(d/d₁).Coprime (a/d₁):=Nat.coprime_div_gcd_div_gcd hd₁_pos
   have hdvd_ab:d₁*d₂ ∣ (a/d₁*d₁)*b:=by
    rw [hd_eq,Nat.div_mul_cancel hd₁_dvd_a];exact hd.1.1
   have hdvd':d₂ ∣ (a/d₁)*b:=by
    have h1:d₁*d₂ ∣ d₁*((a/d₁)*b):=by convert hdvd_ab using 1;ring
    exact (Nat.mul_dvd_mul_iff_left hd₁_pos).mp h1
   exact hcop.dvd_of_dvd_mul_left hdvd'
  have hd₂_pos:0 < d₂:=Nat.pos_of_dvd_of_pos hd₂_dvd_b (by omega)
  have hd₂_posR:(0:V) < (d₂:V):=ncp.mpr hd₂_pos
  rw [Finset.mem_biUnion]
  refine ⟨d₂,nmd.mpr ⟨hd₂_dvd_b,by omega⟩,mem_image.mpr ⟨d₁,?_,hd_eq⟩⟩
  rw [mf]
  refine ⟨nmd.mpr ⟨hd₁_dvd_a,by omega⟩,?_,?_⟩
  .
   rw [Real.exp_sub,exp_log hd₂_posR,div_lt_iff₀ hd₂_posR]
   have:(d₁:V)*(d₂:V)=(d:V):=by exact_mod_cast hd_eq
   linarith [hd.2.1]
  .
   rw [show u₀ - log (d₂:V)+1=(u₀+1) - log (d₂:V) by ring,
    Real.exp_sub,exp_log hd₂_posR,lDi hd₂_posR]
   have:(d₁:V)*(d₂:V)=(d:V):=by exact_mod_cast hd_eq
   linarith [hd.2.2]
 calc
  S.card
   <= (b.divisors.biUnion fun d₂ =>
     (a.divisors.filter fun (d₁:ℕ)=>exp (u₀ - log (d₂:V)) < (d₁:V)/\(d₁:V)<=exp ((u₀ - log (d₂:V))+1)).image (fun d₁=>d₁*d₂)).card :=
    cLc hsub
  _<=∑ d₂∈b.divisors,((a.divisors.filter fun (d₁:ℕ)=>exp (u₀ - log (d₂:V)) < (d₁:V)/\(d₁:V)<=exp ((u₀ - log (d₂:V))+1)).image (fun d₁=>d₁*d₂)).card:=Finset.card_biUnion_le
  _<=∑ d₂∈b.divisors,z122 a (u₀ - log (d₂:V)):=sls fun d₂ _=>Finset.card_image_le
  _<=∑ _d₂∈b.divisors,z126 a:=sls fun d₂ _=>z35 a _
  _=z126 a*b.divisors.card:=by simp [mCm]
lemma z66 {p m:ℕ} (hp:p.Prime) (hpm:¬ p ∣ m) (u:V):z122 (p*m) u=z122 m u+z122 m (u - log (p:V)):=by
 classical
 rcases eq_or_ne m 0 with rfl | hm
 . simp [z122]
 unfold z122
 have hdiv_eq:(p*m).divisors=m.divisors ∪ m.divisors.image (p*·):=by
  ext d
  simp only [nmd,mem_union,mem_image,mul_ne_zero_iff]
  constructor
  .
   rintro ⟨hdvd,_,hm0⟩
   by_cases hpd:p ∣ d
   .
    right
    obtain ⟨k,rfl⟩:=hpd
    refine ⟨k,⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd,hm0⟩,rfl⟩
   .
    left
    exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdvd,hm0⟩
  .
   rintro (⟨hdvd,hm0⟩ | ⟨k,⟨hdvd,hm0⟩,rfl⟩)
   . exact ⟨dMr hdvd p,hp.ne_zero,hm0⟩
   . exact ⟨nMd p hdvd,hp.ne_zero,hm0⟩
 have hdisj:Disjoint m.divisors (m.divisors.image (p*·)):=by
  rw [dLr]
  intro d hd1 hd2
  rw [mem_image] at hd2
  obtain ⟨k,_,rfl⟩:=hd2
  exact hpm (dTr (dMR p k) (dmd hd1))
 rw [hdiv_eq,Finset.filter_union,Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
 congr 1
 have hp_pos:(0:V) < (p:V):=ncp.mpr hp.pos
 refine cBj (fun d _=>d/p) ?_ ?_ ?_
 .
  intro d hd
  simp only [mf,mem_image] at hd ⊢
  obtain ⟨⟨k,hk,rfl⟩,hgt,hle⟩:=hd
  rw [nMc k hp.pos]
  refine ⟨hk,?_,?_⟩
  . rw [Real.exp_sub,exp_log hp_pos,div_lt_iff₀ hp_pos];push_cast at hgt;linarith
  .
   rw [show u - log (p:V)+1=(u+1) - log (p:V) by ring,
    Real.exp_sub,exp_log hp_pos,lDi hp_pos];push_cast at hle;linarith
 .
  intro d₁ hd₁ d₂ hd₂ heq
  simp only [mf,mem_image] at hd₁ hd₂
  obtain ⟨k₁,_,rfl⟩:=hd₁.1;obtain ⟨k₂,_,rfl⟩:=hd₂.1
  rw [nMc k₁ hp.pos,nMc k₂ hp.pos] at heq
  rw [heq]
 .
  intro k hk
  simp only [mf] at hk
  refine ⟨p*k,mf.mpr ⟨mem_image.mpr ⟨k,hk.1,rfl⟩,?_,?_⟩,nMc k hp.pos⟩
  .
   have h1:=hk.2.1;rw [Real.exp_sub,exp_log hp_pos,div_lt_iff₀ hp_pos] at h1
   push_cast;linarith
  .
   have h2:=hk.2.2
   rw [show u - log (p:V)+1=(u+1) - log (p:V) by ring,Real.exp_sub,exp_log hp_pos,lDi hp_pos] at h2
   push_cast;linarith
lemma z59 (n:ℕ):Measurable (fun u:V=>(z122 n u:V)):=by
 have heq:(fun u:V=>(z122 n u:V))=fun u=>∑ d∈n.divisors,(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) u:=by
  ext u;exact z26 n u
 rw [heq]
 exact Finset.measurable_sum _ fun _ _=>measurable_const.indicator measurableSet_Ico
lemma z38 {n:ℕ} (hn:1<=n) {k:ℕ} (hk:1<=k):Integrable (fun u:V=>(z122 n u:V)^k):=by
 have hmeas:AEStronglyMeasurable (fun u:V=>(z122 n u:V)^k) volume:=((z59 n).pow_const k).aestronglyMeasurable
 have hdom:Integrable ((Set.Icc (-1:V) (log (n:V))).indicator (fun _=>((n.divisors.card:V)^k))) :=
  (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator mIc
 refine hdom.mono' hmeas (eOf fun u=>?_)
 rw [Real.norm_of_nonneg (pNn (cn _) _)]
 by_cases hu:u∈Set.Icc (-1:V) (log (n:V))
 .
  rw [Set.indicator_of_mem hu]
  exact pL (cn _) (by exact_mod_cast z27 n u) k
 .
  rw [Set.indicator_of_notMem hu]
  have hout:u < -1\/log (n:V)<=u:=by
   simp only [Set.mem_Icc,not_and_or,not_le] at hu
   rcases hu with h1 | h2
   . exact Or.inl h1
   . exact Or.inr h2.le
  rw [z54 hn hout,nC0,zero_pow (by omega)]
lemma z13 {m:ℕ} (hm:1<=m) (c:V) {j k:ℕ} (hj:1<=j) (_hk:1<=k):Integrable (fun u:V=>(z122 m u:V)^j*(z122 m (u - c):V)^k):=by
 have hmeas:AEStronglyMeasurable
   (fun u:V=>(z122 m u:V)^j*(z122 m (u - c):V)^k) volume :=
  (((z59 m).pow_const j).mul (((z59 m).comp (measurable_id.sub_const c)).pow_const k)).aestronglyMeasurable
 have hdom:Integrable (fun u:V=>(m.divisors.card:V)^k*(z122 m u:V)^j):=(z38 hm hj).const_mul _
 refine hdom.mono' hmeas (eOf fun u=>?_)
 rw [Real.norm_of_nonneg (mn (pNn (cn _) _) (pNn (cn _) _)),mCm]
 exact mlr
  (pL (cn _) (by exact_mod_cast z27 m _) k)
  (pNn (cn _) _)
lemma z74 {n:ℕ} (_hn:1<=n):(∫ u:V,(z122 n u:V))=(n.divisors.card:V):=by
 have heq:(fun u:V=>(z122 n u:V))=fun u=>∑ d∈n.divisors,(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) u:=by
  ext u;exact z26 n u
 rw [heq,MeasureTheory.integral_finsetSum]
 .
  calc
   ∑ d∈n.divisors,∫ u:V,(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) u
    = ∑ _d∈n.divisors,(1:V):=by
     refine sc rfl fun d _=>?_
     rw [MeasureTheory.integral_indicator measurableSet_Ico,setIntegral_const,Measure.real_def,Real.volume_Ico,sub_sub_cancel,ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,mul_one]
   _=(n.divisors.card:V):=by simp
 .
  intro d _
  exact (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico
lemma z110 {q:ℕ} (hq:1<=q):z124 q 1=1:=by
 unfold z124
 have heq:(fun u:V=>(z122 1 u:V)^q)=(Set.Ico (-1:V) 0).indicator (fun _=>(1:V)):=by
  ext u
  rw [z26]
  simp only [Nat.divisors_one,Finset.sum_singleton,nc1,log_one,zero_sub]
  by_cases hu:u∈Set.Ico (-1:V) 0
  . simp [Set.indicator_of_mem hu]
  . simp [Set.indicator_of_notMem hu,zero_pow (by omega:q ≠ 0)]
 rw [heq,MeasureTheory.integral_indicator measurableSet_Ico,setIntegral_const,Measure.real_def,Real.volume_Ico,sub_neg_eq_add,zero_add,ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,mul_one]
lemma z93 (q n:ℕ):0<=z124 q n:=MeasureTheory.integral_nonneg fun _=>pNn (cn _) _
lemma z68 {n q:ℕ} (hn:1<=n) (hq:1<=q):z124 q n<=(n.divisors.card:V)^q:=by
 unfold z124
 have hint_q:=z38 hn hq
 have hint_1:Integrable (fun u:V=>(z122 n u:V)):=by
  simpa only [pow_one] using z38 hn le_rfl
 calc
  ∫ u:V,(z122 n u:V)^q
   <= ∫ u:V,(n.divisors.card:V)^(q - 1)*(z122 n u:V):=by
    refine MeasureTheory.integral_mono hint_q (hint_1.const_mul _) fun u=>?_
    have hpow:(z122 n u:V)^q=(z122 n u:V)^(q - 1)*(z122 n u:V):=by
     rw [<-pow_succ,Nat.sub_add_cancel hq]
    rw [hpow]
    exact mlr
     (pL (cn _) (Nat.cast_le.mpr (z27 n u)) _)
     (cn _)
  _=(n.divisors.card:V)^(q - 1)*∫ u:V,(z122 n u:V):=MeasureTheory.integral_const_mul _ _
  _=(n.divisors.card:V)^(q - 1)*(n.divisors.card:V):=by rw [z74 hn]
  _=(n.divisors.card:V)^q:=by rw [<-pow_succ,Nat.sub_add_cancel hq]
lemma z23 {n q:ℕ} (hn:1<=n) (hq:1<=q):((z126 n:V)^q)<=(2:V)^(q+1)*z124 q n:=by
 classical
 obtain ⟨u₀,hu₀⟩:=z10 hn
 let S:=n.divisors.filter fun d:ℕ=>exp u₀ < (d:V)/\(d:V)<=exp (u₀+1)
 let S₁:=S.filter fun d:ℕ=>(d:V)<=exp (u₀+1/2)
 let S₂:=S.filter fun d:ℕ=>exp (u₀+1/2) < (d:V)
 have hS_card:S.card=z126 n:=hu₀
 have hpart:S₁.card+S₂.card=S.card:=by
  rw [<-Finset.card_union_of_disjoint]
  .
   congr 1;ext d;simp only [S₁,S₂,mem_union,mf]
   constructor
   . rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   .
    intro h
    rcases le_or_gt (d:V) (exp (u₀+1/2)) with h1 | h2
    . exact Or.inl ⟨h,h1⟩
    . exact Or.inr ⟨h,h2⟩
  .
   rw [dLr];intro d hd1 hd2
   simp only [S₁,S₂,mf] at hd1 hd2;linarith
 have hhalf_case:∃ a:V,∀ u∈Set.Icc a (a+1/2),((z126 n:V)/2)<=(z122 n u:V):=by
  by_cases h1:(z126 n:V)/2<=(S₁.card:V)
  .
   refine ⟨u₀ - 1/2,fun u hu=>h1.trans ?_⟩
   exact_mod_cast cLc (show S₁ ⊆ n.divisors.filter _ from fun d hd=>by
    simp only [S₁,S,mf] at hd ⊢
    refine ⟨hd.1.1,lLt (eLe.mpr (by linarith [hu.2])) hd.1.2.1,hd.2.trans (eLe.mpr (by linarith [hu.1]))⟩)
  .
   have h2:(z126 n:V)/2<=(S₂.card:V):=by
    have hsum:(S₁.card:V)+(S₂.card:V)=(z126 n:V):=by
     rw [<-hS_card];exact_mod_cast hpart
    linarith
   refine ⟨u₀,fun u hu=>h2.trans ?_⟩
   exact_mod_cast cLc (show S₂ ⊆ n.divisors.filter _ from fun d hd=>by
    simp only [S₂,S,mf] at hd ⊢
    refine ⟨hd.1.1,lLt (eLe.mpr (by linarith [hu.2])) hd.2,hd.1.2.2.trans (eLe.mpr (by linarith [hu.1]))⟩)
 obtain ⟨a,ha⟩:=hhalf_case
 have hint_q:=z38 hn hq
 have hlow:(1/2:V)*((z126 n:V)/2)^q<=z124 q n:=by
  unfold z124
  have hind:Integrable ((Set.Icc a (a+1/2)).indicator (fun _=>((z126 n:V)/2)^q)) :=
   (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator mIc
  calc
   (1/2:V)*((z126 n:V)/2)^q
    = ∫ u:V,(Set.Icc a (a+1/2)).indicator (fun _=>((z126 n:V)/2)^q) u:=by
     rw [MeasureTheory.integral_indicator mIc,setIntegral_const,Measure.real_def,Real.volume_Icc,add_sub_cancel_left,ENNReal.toReal_ofReal (by norm_num:(0:V)<=1/2),smul_eq_mul]
   _<=∫ u:V,(z122 n u:V)^q:=by
     refine MeasureTheory.integral_mono hind hint_q fun u=>?_
     by_cases hu:u∈Set.Icc a (a+1/2)
     . rw [Set.indicator_of_mem hu];exact pL (by positivity) (ha u hu) q
     . rw [Set.indicator_of_notMem hu];exact pNn (cn _) _
 have hpow:(2:V)^(q+1)*((1/2:V)*((z126 n:V)/2)^q)=(z126 n:V)^q:=by
  rw [div_pow,pow_succ];field_simp
 nlinarith [mll hlow (by positivity:(0:V)<=(2:V)^(q+1))]
lemma z77 {q m p:ℕ} (hq:2<=q) (hm:1<=m) (hp:p.Prime) (hpm:¬ p ∣ m):z124 q (p*m)=2*z124 q m+z127 q m p:=by
 unfold z124 z127
 have hsplit:∀ u:V,((z122 (p*m) u:V)^q)=(z122 m u:V)^q+(z122 m (u - log (p:V)):V)^q+∑ j∈Ico 1 q,(Nat.choose q j:V)*((z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)):=by
  intro u
  rw [z66 hp hpm u,Nat.cast_add,add_pow]
  rw [sum_range_succ,Nat.choose_self,Nat.sub_self,pow_zero,mul_one,nc1,mul_one]
  rw [show range q=insert 0 (Ico 1 q) by
   ext k;simp only [mR,mem_insert,mem_Ico];omega]
  rw [sum_insert (by simp),Nat.choose_zero_right,Nat.sub_zero,pow_zero,one_mul,nc1,mul_one]
  have hcongr:∑ j∈Ico 1 q,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)*(Nat.choose q j:V)=∑ j∈Ico 1 q,(Nat.choose q j:V)*((z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)) :=
   sc rfl fun j _=>by ring
  rw [hcongr];ring
 simp_rw [hsplit]
 have hint1:Integrable (fun u:V=>(z122 m u:V)^q) :=
  z38 hm (by omega)
 have hint2:Integrable (fun u:V=>(z122 m (u - log (p:V)):V)^q):=hint1.comp_sub_right (log (p:V))
 have hint3:Integrable (fun u:V=>∑ j∈Ico 1 q,(Nat.choose q j:V)*((z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))):=by
  refine MeasureTheory.integrable_finsetSum _ fun j hj=>?_
  simp only [mem_Ico] at hj
  exact (z13 hm (log (p:V)) hj.1 (by omega)).const_mul _
 have hint12:Integrable (fun u:V=>(z122 m u:V)^q+(z122 m (u - log (p:V)):V)^q):=hint1.add hint2
 rw [MeasureTheory.integral_add hint12 hint3,MeasureTheory.integral_add hint1 hint2,MeasureTheory.integral_sub_right_eq_self (fun u:V=>(z122 m u:V)^q) (log (p:V)),MeasureTheory.integral_finsetSum]
 . simp_rw [MeasureTheory.integral_const_mul];ring
 .
  intro j hj
  simp only [mem_Ico] at hj
  exact (z13 hm (log (p:V)) hj.1 (by omega)).const_mul _
lemma z100 (q m p:ℕ):0<=z127 q m p:=by
 unfold z127
 refine sN fun j _=>mn (cn _) ?_
 exact MeasureTheory.integral_nonneg fun _ =>
  mn (pNn (cn _) _) (pNn (cn _) _)
lemma z5 {f:V->V} (hf:Integrable f) (B:ℕ) (hsupp:∀ u:V,u < -(B:V)\/((B:V)+1)<=u->f u=0):(∫ u:V,f u)=∫ θ in (0:V)..1,∑ s∈Icc (-(B:ℤ)) (B:ℤ),f ((s:V)+θ):=by
 have h1:(∫ u:V,f u)=∫ u in Set.Ico (-(B:V)) ((B:V)+1),f u:=by
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu=>?_
  simp only [Set.mem_Ico,not_and_or,not_le,not_lt] at hu
  exact hsupp u hu
 rw [h1,MeasureTheory.integral_Ico_eq_integral_Ioc,
  <- intervalIntegral.integral_of_le (by linarith:-(B:V)<=(B:V)+1)]
 let a:ℕ->V:=fun k=>-(B:V)+(k:V)
 have ha0:a 0=-(B:V):=by simp [a]
 have haN:a (2*B+1)=(B:V)+1:=by simp [a];ring
 rw [<-ha0,<-haN]
 have hint:∀ k < 2*B+1,IntervalIntegrable f volume (a k) (a (k+1)):=fun k _=>hf.intervalIntegrable
 rw [<-intervalIntegral.sum_integral_adjacent_intervals hint]
 have hshift:∀ k:ℕ,(∫ u in a k..a (k+1),f u)=∫ θ in (0:V)..1,f (a k+θ):=by
  intro k
  have hcomp:=intervalIntegral.integral_comp_add_left f (a k) (a:=(0:V)) (b:=1)
  have heq:a k+1=a (k+1):=by simp [a];ring
  rw [add_zero,heq] at hcomp
  exact hcomp.symm
 simp_rw [hshift]
 rw [<-intervalIntegral.integral_finsetSum]
 .
  refine intervalIntegral.integral_congr fun θ _=>?_
  refine sum_bij (fun k _=>(k:ℤ) - (B:ℤ)) ?_ ?_ ?_ ?_
  . intro k hk;simp only [mR,mI] at hk ⊢;omega
  . intro k₁ _ k₂ _ h;omega
  .
   intro s hs
   simp only [mI] at hs
   refine ⟨(s+(B:ℤ)).toNat,mR.mpr (by omega),by omega⟩
  .
   intro k _
   congr 1;simp only [a];push_cast;ring
 .
  intro k _
  exact (hf.comp_add_left (a k)).intervalIntegrable (a:=(0:V)) (b:=1)
lemma z56 {m:ℕ} {u x:V} {r:ℤ} (hr1:(r:V)<=x) (hr2:x < (r:V)+1):z122 m (u - x)<=z122 m (u - (r:V) - 1)+z122 m (u - (r:V)):=by
 classical
 unfold z122
 let S:=m.divisors.filter fun d:ℕ=>exp (u - x) < (d:V)/\(d:V)<=exp (u - x+1)
 let S₁:=m.divisors.filter fun d:ℕ=>exp (u - (r:V) - 1) < (d:V)/\(d:V)<=exp (u - (r:V) - 1+1)
 let S₂:=m.divisors.filter fun d:ℕ=>exp (u - (r:V)) < (d:V)/\(d:V)<=exp (u - (r:V)+1)
 have hsub:S ⊆ S₁ ∪ S₂:=by
  intro d hd
  simp only [S,S₁,S₂,mem_union,mf] at hd ⊢
  rcases le_or_gt (d:V) (exp (u - (r:V))) with hle | hgt
  .
   left
   refine ⟨hd.1,lLt (eLe.mpr (by linarith)) hd.2.1,?_⟩
   simpa using hle
  .
   right
   exact ⟨hd.1,hgt,hd.2.2.trans (eLe.mpr (by linarith))⟩
 exact (cLc hsub).trans (card_union_le S₁ S₂)
lemma z34 {m B:ℕ} (hm:1<=m) (hB:log (m:V)+2<=(B:V)) (θ:V) (hθ0:0<=θ) (hθ1:θ<=1):(∑ s∈Icc (-(B:ℤ)) (B:ℤ),(z122 m ((s:V)+θ):V))=(m.divisors.card:V):=by
 simp_rw [z26]
 rw [sum_comm]
 calc
  ∑ d∈m.divisors,∑ s∈Icc (-(B:ℤ)) (B:ℤ),
     (Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) ((s:V)+θ)
   = ∑ _d∈m.divisors,(1:V):=by
    refine sc rfl fun d hd=>?_
    have hd_pos:1<=d:=nPD hd
    have hd_le:d<=m:=nld (by omega) (dmd hd)
    have hlog0:0<=log (d:V):=lnn (by exact_mod_cast hd_pos)
    have hlogm:log (d:V)<=log (m:V) :=
     lll (by exact_mod_cast (by omega:0 < d)) (by exact_mod_cast hd_le)
    let s₀:ℤ:=⌈log (d:V) - θ⌉ - 1
    have hs₀_lo:log (d:V) - 1<=(s₀:V)+θ:=by
     have hlt:=Int.ceil_lt_add_one (log (d:V) - θ)
     have hge:=Int.le_ceil (log (d:V) - θ)
     simp only [s₀,Int.cast_sub,Int.cast_one];linarith
    have hs₀_hi:(s₀:V)+θ < log (d:V):=by
     have hlt:=Int.ceil_lt_add_one (log (d:V) - θ)
     simp only [s₀,Int.cast_sub,Int.cast_one];linarith
    have hs₀_mem:s₀∈Icc (-(B:ℤ)) (B:ℤ):=by
     rw [mI]
     have h1:-(B:V)<=(s₀:V):=by linarith
     have h2:(s₀:V)<=(B:V):=by linarith
     exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    rw [Finset.sum_eq_single s₀]
    . rw [Set.indicator_of_mem (show (s₀:V)+θ∈Set.Ico (log (d:V) - 1) (log (d:V)) from ⟨hs₀_lo,hs₀_hi⟩)]
    .
     intro s _ hne
     rw [Set.indicator_of_notMem]
     intro ⟨hlo,hhi⟩
     have hdiff:|(s:V) - (s₀:V)| < 1:=by rw [abs_lt];constructor <;> linarith
     have hdiffZ:|s - s₀| < 1:=by exact_mod_cast hdiff
     rw [abs_lt] at hdiffZ
     exact hne (by omega)
    . intro hnot;exact (hnot hs₀_mem).elim
  _=(m.divisors.card:V):=by simp
lemma z61 {ι:Type*} (S:Finset ι) {a:ι->V} (ha:∀ i∈S,0<=a i)
  {q j:ℕ} (hq:3<=q) (hj1:1<=j) (hjq:j<=q - 1) :
  (∑ i∈S,a i^j)<=(∑ i∈S,a i)^(((q - j:ℕ):V)/((q - 1:ℕ):V))*(∑ i∈S,a i^q)^(((j - 1:ℕ):V)/((q - 1:ℕ):V)):=by
 by_cases hj_eq1:j=1
 .
  subst hj_eq1
  have hq1_ne:((q - 1:ℕ):V) ≠ 0:=by exact_mod_cast (by omega:q - 1 ≠ 0)
  simp [div_self hq1_ne]
 have hj_gt1:1 < j:=by omega
 let p:V:=((q - 1:ℕ):V)/((q - j:ℕ):V)
 let r:V:=((q - 1:ℕ):V)/((j - 1:ℕ):V)
 have hp_pos:0 < p:=div_pos (by exact_mod_cast (by omega:0 < q - 1))
  (by exact_mod_cast (by omega:0 < q - j))
 have hr_pos:0 < r:=div_pos (by exact_mod_cast (by omega:0 < q - 1))
  (by exact_mod_cast (by omega:0 < j - 1))
 have hpq:p.HolderConjugate r:=by
  rw [holderConjugate_iff]
  refine ⟨?_,?_⟩
  .
   dsimp [p]
   rw [one_lt_div (by exact_mod_cast (by omega:0 < q - j))]
   exact_mod_cast (by omega:q - j < q - 1)
  .
   dsimp [p,r]
   have hne:((q - 1:ℕ):V) ≠ 0:=by exact_mod_cast (by omega:q - 1 ≠ 0)
   rw [inv_div,inv_div,<-add_div]
   have hadd:((q - j:ℕ):V)+((j - 1:ℕ):V)=((q - 1:ℕ):V):=by
    exact_mod_cast (by omega:(q - j)+(j - 1)=q - 1)
   rw [hadd,div_self hne]
 have h1:∀ i∈S,a i^j=(a i^(1/p))*((a i^q)^(1/r)):=by
  intro i hi
  have hai:=ha i hi
  rcases eq_or_lt_of_le hai with h0 | hpos
  . rw [<-h0,zero_pow (by omega:j ≠ 0),zero_rpow (one_div_pos.mpr hp_pos).ne',zero_mul]
  .
   rw [<-rnc (a i) j,<-rnc (a i) q,<-rmul hpos.le,
    <- rpa hpos]
   congr 1
   dsimp [p,r]
   rw [one_div_div,one_div_div]
   have hne:((q - 1:ℕ):V) ≠ 0:=by exact_mod_cast (by omega:q - 1 ≠ 0)
   field_simp [hne]
   have hcast1:((q - j:ℕ):V)=(q:V) - (j:V):=Nat.cast_sub (by omega:j<=q)
   have hcast2:((j - 1:ℕ):V)=(j:V) - 1:=by rw [Nat.cast_sub hj1,nc1]
   have hcast3:((q - 1:ℕ):V)=(q:V) - 1:=by rw [Nat.cast_sub (by omega:1<=q),nc1]
   rw [hcast1,hcast2,hcast3];ring
 calc
  ∑ i∈S,a i^j
   = ∑ i∈S,(a i^(1/p))*((a i^q)^(1/r)):=sc rfl h1
  _<=(∑ i∈S,|(a i^(1/p))| ^ p)^(1/p)*(∑ i∈S,|((a i^q)^(1/r))| ^ r)^(1/r):=Real.inner_le_Lp_mul_Lq S _ _ hpq
  _=(∑ i∈S,a i)^(1/p)*(∑ i∈S,a i^q)^(1/r):=by
    congr 1
    .
     congr 1;refine sc rfl fun i hi=>?_
     rw [aOn (rn (ha i hi) _),<-rmul (ha i hi),oDm hp_pos.ne',rp1]
    .
     congr 1;refine sc rfl fun i hi=>?_
     rw [aOn (rn (pNn (ha i hi) q) _),
      <- rmul (pNn (ha i hi) q),oDm hr_pos.ne',rp1]
  _=(∑ i∈S,a i)^(((q - j:ℕ):V)/((q - 1:ℕ):V))*(∑ i∈S,a i^q)^(((j - 1:ℕ):V)/((q - 1:ℕ):V)):=by
    dsimp [p,r];rw [one_div_div,one_div_div]
lemma z36 (r N:ℕ):(∑ p∈((Icc 1 N).filter fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)),log (p:V)/(p:V))<=exp 1*log 4:=by
 let S:Finset ℕ:=(Icc 1 N).filter fun (p:ℕ) =>
  p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)
 have hexp_pos:0 < exp (r:V):=exp_pos _
 calc
  ∑ p∈S,log (p:V)/(p:V)
   <= ∑ p∈S,log (p:V)/exp (r:V):=by
    refine sls fun p hp=>?_
    have hp_mem:=(mf.mp hp).2
    have hlog_nn:0<=log (p:V):=lnn (by exact_mod_cast hp_mem.1.one_le)
    exact dLl hlog_nn hexp_pos hp_mem.2.1
  _=(∑ p∈S,log (p:V))/exp (r:V):=(Finset.sum_div _ _ _).symm
  _<=Chebyshev.theta (exp ((r:V)+1))/exp (r:V):=by
    refine ddr ?_ hexp_pos.le
    unfold Chebyshev.theta
    refine sln ?_ (fun p _ _=>Real.log_natCast_nonneg p)
    intro p hp
    simp only [S,mf,mI,mem_Ioc] at hp ⊢
    refine ⟨⟨hp.2.1.pos,Nat.le_floor hp.2.2.2.le⟩,hp.2.1⟩
  _<=(log 4*exp ((r:V)+1))/exp (r:V):=ddr (Chebyshev.theta_le_log4_mul_x (Real.exp_nonneg _)) hexp_pos.le
  _=exp 1*log 4:=by
    rw [exp_add];field_simp [hexp_pos.ne']
lemma z67 {q m j:ℕ} (hq:3<=q) (hm:1<=m) (hj1:1<=j) (hjq:j < q) (N:ℕ):(∑ p∈(Icc 1 N).filter Nat.Prime,(log (p:V)/(p:V))*∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))<=(2*exp 1*log 4)*(2:V)^(q - j)*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=by
 classical
 let Pset:Finset ℕ:=(Icc 1 N).filter Nat.Prime
 let B:ℕ:=Nat.ceil (log (m:V))+2
 have hB_ge:log (m:V)+2<=(B:V):=by
  have:=Nat.le_ceil (log (m:V))
  dsimp [B];push_cast;linarith
 have hB_ge2:(2:V)<=(B:V):=by
  have:(0:V)<=log (m:V):=lnn (by exact_mod_cast hm)
  linarith
 let I_s:Finset ℤ:=Icc (-(B:ℤ)) (B:ℤ)
 have hqj_ge1:1<=q - j:=by omega
 let R:ℕ:=max (Nat.ceil (log ((N+2:ℕ):V))+2) (2*B+2)
 have hstep1:∀ p∈Pset,(∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))<=(2:V)^(q - j)*((∫ u:V,(z122 m u:V)^j*(z122 m (u - ((Nat.floor (log (p:V)):ℕ):V) - 1):V)^(q - j))+(∫ u:V,(z122 m u:V)^j*(z122 m (u - ((Nat.floor (log (p:V)):ℕ):V)):V)^(q - j))):=by
  intro p hp
  have hp_prime:p.Prime:=(mf.mp hp).2
  have hlog_nn:0<=log (p:V):=lnn (by exact_mod_cast hp_prime.one_le)
  let r:ℕ:=Nat.floor (log (p:V))
  have hr1:((r:ℤ):V)<=log (p:V):=by exact_mod_cast nfl hlog_nn
  have hr2:log (p:V) < ((r:ℤ):V)+1:=by exact_mod_cast Nat.lt_floor_add_one (log (p:V))
  have hintL:=z13 hm (log (p:V)) hj1 hqj_ge1
  have hintR1:=z13 hm ((r:V)+1) hj1 hqj_ge1
  have hintR2:=z13 hm (r:V) hj1 hqj_ge1
  have hconv:(fun u:V=>(z122 m u:V)^j*(z122 m (u - (r:V) - 1):V)^(q - j))=fun u:V=>(z122 m u:V)^j*(z122 m (u - ((r:V)+1)):V)^(q - j):=by
   ext u;congr 2;ring
  rw [hconv,<-MeasureTheory.integral_add hintR1 hintR2,<-MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono hintL ((hintR1.add hintR2).const_mul _) fun u=>?_
  have hdel:=z56 (m:=m) (u:=u) hr1 hr2
  have hdelR:(z122 m (u - log (p:V)):V)<=(z122 m (u - ((r:V)+1)):V)+(z122 m (u - (r:V)):V):=by
   have h':u - (r:V) - 1=u - ((r:V)+1):=by ring
   rw [<-h'];exact_mod_cast hdel
  have hpow_ab:∀ x y:V,0<=x->0<=y->(x+y)^(q - j)<=(2:V)^(q - j)*(x^(q - j)+y^(q - j)):=by
   intro x y hx hy
   have hmax:x+y<=2*max x y:=by linarith [lml x y,lmr x y]
   calc
    (x+y)^(q - j)<=(2*max x y)^(q - j):=pL (by positivity) hmax _
    _=2^(q - j)*(max x y)^(q - j):=mul_pow _ _ _
    _<=2^(q - j)*(x^(q - j)+y^(q - j)):=by
     refine mll ?_ (by positivity)
     rcases le_total x y with hxy | hyx
     . rw [max_eq_right hxy];linarith [pNn hx (q - j)]
     . rw [max_eq_left hyx];linarith [pNn hy (q - j)]
  have hpow:=(pL (cn _) hdelR (q - j)).trans
   (hpow_ab _ _ (cn _) (cn _))
  have hmul:=mll hpow (pNn (cn (z122 m u)) j)
  linarith
 let F_int (r:ℤ):V:=∫ u:V,(z122 m u:V)^j*(z122 m (u - (r:V)):V)^(q - j)
 have hF_nn:∀ r:ℤ,0<=F_int r:=fun r =>
  MeasureTheory.integral_nonneg fun _ =>
   mn (pNn (cn _) _) (pNn (cn _) _)
 have hsum_step:(∑ p∈Pset,(log (p:V)/(p:V))*∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))<=(2:V)^(q - j)*(exp 1*log 4)*∑ r∈range R,(F_int ((r:ℤ)+1)+F_int (r:ℤ)):=by
  have hpart_P:Pset=(range R).biUnion fun r =>
    (Icc 1 N).filter fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1):=by
   ext p
   simp only [Pset,mf,mI,Finset.mem_biUnion,mR]
   constructor
   .
    intro ⟨⟨hp1,hpN⟩,hprime⟩
    have hlog_nn:0<=log (p:V):=lnn (by exact_mod_cast hprime.one_le)
    let r:=Nat.floor (log (p:V))
    have hr_lt:r < R:=by
     have h1:(r:V)<=log (p:V):=nfl hlog_nn
     have h2:log (p:V)<=log ((N+2:ℕ):V) :=
      lll (by exact_mod_cast hprime.pos) (by exact_mod_cast (by omega:p<=N+2))
     have h3:log ((N+2:ℕ):V)<=(Nat.ceil (log ((N+2:ℕ):V)):V):=Nat.le_ceil _
     have h4:(Nat.ceil (log ((N+2:ℕ):V)):V)+2<=(R:V):=by
      exact_mod_cast lml _ _
     have h5:(r:V) < (R:V):=by linarith
     exact_mod_cast h5
    refine ⟨r,hr_lt,⟨hp1,hpN⟩,hprime,?_,?_⟩
    . exact (Real.le_log_iff_exp_le (by exact_mod_cast hprime.pos)).mp (nfl hlog_nn)
    . exact (log_lt_iff_lt_exp (by exact_mod_cast hprime.pos)).mp (Nat.lt_floor_add_one _)
   .
    rintro ⟨_,_,⟨hp1,hpN⟩,hprime,_,_⟩
    exact ⟨⟨hp1,hpN⟩,hprime⟩
  have hdisj_P:Set.PairwiseDisjoint (range R:Set ℕ) fun r =>
    (Icc 1 N).filter fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1):=by
   intro r₁ _ r₂ _ hne
   dsimp only [Function.onFun]
   rw [dLr]
   intro p hp1 hp2
   simp only [mf] at hp1 hp2
   rcases lt_or_gt_of_ne hne with hlt | hgt
   .
    have:(r₁:V)+1<=(r₂:V):=by exact_mod_cast hlt
    have:=eLe.mpr this
    linarith [hp1.2.2.2,hp2.2.2.1]
   .
    have:(r₂:V)+1<=(r₁:V):=by exact_mod_cast hgt
    have:=eLe.mpr this
    linarith [hp2.2.2.2,hp1.2.2.1]
  rw [hpart_P,Finset.sum_biUnion hdisj_P,sm]
  refine sls fun r _=>?_
  have hblock:∀ p∈(Icc 1 N).filter (fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)),(log (p:V)/(p:V))*∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)<=(log (p:V)/(p:V))*((2:V)^(q - j)*(F_int ((r:ℤ)+1)+F_int (r:ℤ))):=by
   intro p hp
   have hpmem:=mf.mp hp
   have hp_P:p∈Pset:=mf.mpr ⟨hpmem.1,hpmem.2.1⟩
   have hlog_nn:0<=log (p:V):=lnn (by exact_mod_cast hpmem.2.1.one_le)
   have hfl:Nat.floor (log (p:V))=r:=by
    rw [Nat.floor_eq_iff hlog_nn]
    exact ⟨(Real.le_log_iff_exp_le (by exact_mod_cast hpmem.2.1.pos)).mpr hpmem.2.2.1,(log_lt_iff_lt_exp (by exact_mod_cast hpmem.2.1.pos)).mpr hpmem.2.2.2⟩
   have hs1:=hstep1 p hp_P
   rw [hfl] at hs1
   have hsub_eq:(∫ u:V,(z122 m u:V)^j*(z122 m (u - (r:V) - 1):V)^(q - j))=F_int ((r:ℤ)+1):=by
    dsimp [F_int];congr 1;ext u;push_cast;ring_nf
   rw [hsub_eq] at hs1
   exact mll hs1 (dn hlog_nn (cn _))
  calc
   ∑ p∈(Icc 1 N).filter (fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)),
     (log (p:V)/(p:V))*∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)
    <= ∑ p∈(Icc 1 N).filter (fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)),(log (p:V)/(p:V))*((2:V)^(q - j)*(F_int ((r:ℤ)+1)+F_int (r:ℤ))):=sls hblock
   _=(∑ p∈(Icc 1 N).filter (fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)),log (p:V)/(p:V))*((2:V)^(q - j)*(F_int ((r:ℤ)+1)+F_int (r:ℤ))):=(sum_mul _ _ _).symm
   _<=(exp 1*log 4)*((2:V)^(q - j)*(F_int ((r:ℤ)+1)+F_int (r:ℤ))):=mlr (z36 r N)
      (mn (by positivity) (add_nonneg (hF_nn _) (hF_nn _)))
   _=(2:V)^(q - j)*(exp 1*log 4)*(F_int ((r:ℤ)+1)+F_int (r:ℤ)):=by ring
 have hF_zero_out:∀ r:ℤ,r ∉ Icc (-(2*B:ℤ)) (2*B:ℤ)->F_int r=0:=by
  intro r hr
  dsimp [F_int]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards with u
  change (z122 m u:V)^j*(z122 m (u - (r:V)):V)^(q - j)=0
  by_cases hu:u < -1\/log (m:V)<=u
  . rw [z54 hm hu,nC0,zero_pow (by omega),zero_mul]
  .
   push Not at hu
   have hout_r:u - (r:V) < -1\/log (m:V)<=u - (r:V):=by
    simp only [mI,not_and_or,not_le] at hr
    rcases hr with hlt | hgt
    .
     right
     have:(r:V)<=-(2*(B:V)) - 1:=by exact_mod_cast (by omega:r<=-(2*(B:ℤ)) - 1)
     linarith
    .
     left
     have:2*(B:V)+1<=(r:V):=by exact_mod_cast (by omega:2*(B:ℤ)+1<=r)
     linarith
   rw [z54 hm hout_r,nC0,zero_pow (by omega),mul_zero]
 let I_r:Finset ℤ:=Icc (-(2*B:ℤ)) (2*B:ℤ)
 have hsum_F_le:(∑ r∈range R,(F_int ((r:ℤ)+1)+F_int (r:ℤ)))<=2*∑ r∈I_r,F_int r:=by
  rw [sA]
  have h1:∑ r∈range R,F_int ((r:ℤ)+1)<=∑ r∈I_r,F_int r:=by
   calc
    ∑ r∈range R,F_int ((r:ℤ)+1)
     = ∑ r∈(range R).image (fun k:ℕ=>(k:ℤ)+1),F_int r:=by
      rw [sum_image];intro a _ b _ h;dsimp only at h;omega
    _<=∑ r∈((range R).image (fun k:ℕ=>(k:ℤ)+1)) ∪ I_r,F_int r:=sln Finset.subset_union_left (fun r _ _=>hF_nn r)
    _=∑ r∈I_r,F_int r:=by
      symm;refine sum_subset Finset.subset_union_right fun r _ hr=>hF_zero_out r hr
  have h2:∑ r∈range R,F_int (r:ℤ)<=∑ r∈I_r,F_int r:=by
   calc
    ∑ r∈range R,F_int (r:ℤ)
     = ∑ r∈(range R).image (fun k:ℕ=>(k:ℤ)),F_int r:=by
      rw [sum_image];intro a _ b _ h;dsimp only at h;omega
    _<=∑ r∈((range R).image (fun k:ℕ=>(k:ℤ))) ∪ I_r,F_int r:=sln Finset.subset_union_left (fun r _ _=>hF_nn r)
    _=∑ r∈I_r,F_int r:=by
      symm;refine sum_subset Finset.subset_union_right fun r _ hr=>hF_zero_out r hr
  linarith
 have hF_split:∀ r∈I_r,F_int r=∫ θ in (0:V)..1,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j):=by
  intro r _
  have hint:=z13 hm (r:V) hj1 hqj_ge1
  have h:=z5 hint B fun u hu=>by
   have hout:u < -1\/log (m:V)<=u:=by
    rcases hu with h1 | h2
    . exact Or.inl (by linarith)
    . exact Or.inr (by linarith)
   rw [z54 hm hout,nC0,zero_pow (by omega),zero_mul]
  dsimp [F_int]
  rw [h]
  refine intervalIntegral.integral_congr fun θ _=>sc rfl fun s _=>?_
  congr 2;push_cast;ring
 have hterm_int:∀ r:ℤ,∀ s:ℤ,IntervalIntegrable (fun θ:V=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j)) volume 0 1:=by
  intro r s
  have hint:=z13 hm (r:V) hj1 hqj_ge1
  have hcomp:=(hint.comp_add_left (s:V)).intervalIntegrable (a:=(0:V)) (b:=1)
  have heq:(fun θ:V=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))=(fun θ:V=>(z122 m ((s:V)+θ):V)^j*(z122 m ((s:V)+θ - (r:V)):V)^(q - j)):=by
   ext θ;congr 2;push_cast;ring
  rw [heq];exact hcomp
 have hsum_Ir_eq:(∑ r∈I_r,F_int r)=∫ θ in (0:V)..1,∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j):=by
  rw [sc rfl hF_split,<-intervalIntegral.integral_finsetSum]
  intro r _
  have h:=IntervalIntegrable.sum I_s
   (f:=fun s θ=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))
   (fun s _=>hterm_int r s)
  have heq:(fun θ=>∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))=∑ s∈I_s,fun θ=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j):=by
   ext θ;simp [Finset.sum_apply]
  rw [heq];exact h
 let G:V->V:=fun θ=>∑ s∈I_s,(z122 m ((s:V)+θ):V)^q
 have hG_int:IntervalIntegrable G volume 0 1:=by
  have h:=IntervalIntegrable.sum I_s (f:=fun s θ=>(z122 m ((s:V)+θ):V)^q)
   fun s _=>((z38 hm (by omega:1<=q)).comp_add_left (s:V)).intervalIntegrable (a:=(0:V)) (b:=1)
  have heq:G=∑ s∈I_s,fun θ=>(z122 m ((s:V)+θ):V)^q:=by
   ext θ;simp [G,Finset.sum_apply]
  rw [heq];exact h
 have hG_integral:(∫ θ in (0:V)..1,G θ)=z124 q m:=by
  symm
  exact z5 (z38 hm (by omega)) B fun u hu=>by
   have hout:u < -1\/log (m:V)<=u:=by
    rcases hu with h1 | h2
    . exact Or.inl (by linarith)
    . exact Or.inr (by linarith)
   rw [z54 hm hout,nC0,zero_pow (by omega)]
 let α:V:=((q - 2:ℕ):V)/((q - 1:ℕ):V)
 have hα_pos:0 < α:=div_pos (by exact_mod_cast (by omega:0 < q - 2))
  (by exact_mod_cast (by omega:0 < q - 1))
 have hα_lt1:α < 1:=by
  dsimp [α];rw [div_lt_one (by exact_mod_cast (by omega:0 < q - 1))]
  exact_mod_cast (by omega:q - 2 < q - 1)
 have hpt:∀ θ∈Set.uIcc (0:V) 1,(∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))<=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(G θ)^α:=by
  intro θ hθ
  rw [Set.uIcc_of_le zero_le_one] at hθ
  have hfactor:(∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))<=(∑ s∈I_s,(z122 m ((s:V)+θ):V)^j)*(∑ k∈I_s,(z122 m ((k:V)+θ):V)^(q - j)):=by
   rw [sum_comm,sum_mul]
   refine sls fun s _=>?_
   rw [<-sm]
   refine mll ?_ (pNn (cn _) _)
   calc
    ∑ r∈I_r,(z122 m (((s - r:ℤ):V)+θ):V)^(q - j)
     = ∑ k∈I_r.image (fun r=>s - r),(z122 m ((k:V)+θ):V)^(q - j):=by
      rw [sum_image];intro r₁ _ r₂ _ h;dsimp only at h;omega
    _<=∑ k∈(I_r.image (fun r=>s - r)) ∪ I_s,(z122 m ((k:V)+θ):V)^(q - j):=sln Finset.subset_union_left (fun _ _ _=>pNn (cn _) _)
    _=∑ k∈I_s,(z122 m ((k:V)+θ):V)^(q - j):=by
      symm
      refine sum_subset Finset.subset_union_right fun k _ hk=>?_
      have hout:(k:V)+θ < -1\/log (m:V)<=(k:V)+θ:=by
       simp only [I_s,mI,not_and_or,not_le] at hk
       rcases hk with hlt | hgt
       .
        left
        have:(k:V)<=-(B:V) - 1:=by exact_mod_cast (by omega:k<=-(B:ℤ) - 1)
        linarith [hθ.2]
       .
        right
        have:(B:V)+1<=(k:V):=by exact_mod_cast (by omega:(B:ℤ)+1<=k)
        linarith [hθ.1]
      rw [z54 hm hout,nC0,zero_pow (by omega)]
  have hsum1:∑ s∈I_s,(z122 m ((s:V)+θ):V)=(m.divisors.card:V):=z34 hm hB_ge θ hθ.1 hθ.2
  have hH1:=z61 I_s (a:=fun s=>(z122 m ((s:V)+θ):V))
   (fun _ _=>cn _) hq hj1 (by omega)
  have hH2:=z61 I_s (a:=fun s=>(z122 m ((s:V)+θ):V))
   (fun _ _=>cn _) hq hqj_ge1 (by omega)
  rw [hsum1] at hH1 hH2
  have htau_pos:(0:V) < (m.divisors.card:V) :=
   ncp.mpr (Finset.card_pos.mpr ⟨1,nom.mpr (by omega)⟩)
  have hG_nn:0<=G θ:=sN fun _ _=>pNn (cn _) _
  have hexp1:(((q - j:ℕ):V)/((q - 1:ℕ):V))+(((q - (q - j):ℕ):V)/((q - 1:ℕ):V))=(q:V)/((q - 1:ℕ):V):=by
   rw [<-add_div];congr 1;exact_mod_cast (by omega:(q - j)+(q - (q - j))=q)
  have hexp2:(((j - 1:ℕ):V)/((q - 1:ℕ):V))+(((q - j - 1:ℕ):V)/((q - 1:ℕ):V))=α:=by
   dsimp [α];rw [<-add_div];congr 1;exact_mod_cast (by omega:(j - 1)+(q - j - 1)=q - 2)
  have hmul_H:((m.divisors.card:V)^(((q - j:ℕ):V)/((q - 1:ℕ):V))*(G θ)^(((j - 1:ℕ):V)/((q - 1:ℕ):V)))*((m.divisors.card:V)^(((q - (q - j):ℕ):V)/((q - 1:ℕ):V))*(G θ)^(((q - j - 1:ℕ):V)/((q - 1:ℕ):V)))=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(G θ)^α:=by
   rw [mul_mul_mul_comm,<-rpa htau_pos,hexp1]
   congr 1
   rcases eq_or_lt_of_le hG_nn with hG0 | hGpos
   .
    rw [<-hG0,zero_rpow hα_pos.ne']
    by_cases hj1':j=1
    .
     subst hj1'
     have hne2:((q - 1 - 1:ℕ):V)/((q - 1:ℕ):V) ≠ 0 :=
      div_ne_zero (by exact_mod_cast (by omega:q - 1 - 1 ≠ 0))
       (by exact_mod_cast (by omega:q - 1 ≠ 0))
     rw [zero_rpow hne2,mul_zero]
    .
     have hne1:((j - 1:ℕ):V)/((q - 1:ℕ):V) ≠ 0 :=
      div_ne_zero (by exact_mod_cast (by omega:j - 1 ≠ 0))
       (by exact_mod_cast (by omega:q - 1 ≠ 0))
     rw [zero_rpow hne1,zero_mul]
   . rw [<-rpa hGpos,hexp2]
  calc
   (∑ r∈I_r,∑ s∈I_s,
      (z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))
    <= (∑ s∈I_s,(z122 m ((s:V)+θ):V)^j)*(∑ k∈I_s,(z122 m ((k:V)+θ):V)^(q - j)):=hfactor
   _<=_:=mLm hH1 hH2 (sN fun _ _=>pNn (cn _) _)
     (mn (rn (cn _) _) (rn hG_nn _))
   _=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(G θ)^α:=hmul_H
 have hG_rpow_int:IntervalIntegrable (fun θ=>(G θ)^α) volume 0 1:=by
  have hG_meas:Measurable G:=Finset.measurable_sum I_s fun s _ =>
    ((z59 m).comp (measurable_const.add measurable_id)).pow_const q
  have hG_bdd:∀ θ:V,‖(G θ)^α‖<=((I_s.card:V)*(m.divisors.card:V)^q)^α:=by
   intro θ
   have hG_nn:0<=G θ:=sN fun _ _=>pNn (cn _) _
   rw [Real.norm_of_nonneg (rn hG_nn _)]
   refine rle hG_nn ?_ hα_pos.le
   calc
    G θ<=∑ _s∈I_s,(m.divisors.card:V)^q :=
      sls fun _ _=>pL (cn _)
       (by exact_mod_cast z27 m _) q
    _=(I_s.card:V)*(m.divisors.card:V)^q:=by simp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (MeasureTheory.integrableOn_const (C:=((I_s.card:V)*(m.divisors.card:V)^q)^α) (hs:=by simp [Real.volume_Ioc])).mono'
   (hG_meas.pow_const α).aestronglyMeasurable (eOf hG_bdd)
 have hjensen:(∫ θ in (0:V)..1,(G θ)^α)<=(z124 q m)^α:=by
  have hM_nn:0<=z124 q m:=z93 q m
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  .
   have hM_eq:z124 q m=0:=hM0.symm
   have hint_on:IntegrableOn G (Set.Ioc 0 1) volume:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hG_int
   have h0:∫ θ in Set.Ioc (0:V) 1,G θ=0:=by
    rw [<-intervalIntegral.integral_of_le zero_le_one,hG_integral,hM_eq]
   have hG_ae:∀ᵐ θ ∂volume.restrict (Set.Ioc (0:V) 1),G θ=0:=(MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (eOf fun _=>sN fun _ _=>pNn (cn _) _) hint_on).mp h0
   rw [hM_eq,zero_rpow hα_pos.ne',intervalIntegral.integral_of_le zero_le_one]
   have hzero:∫ θ in Set.Ioc (0:V) 1,(G θ)^α=∫ θ in Set.Ioc (0:V) 1,(0:V):=by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hG_ae] with θ hθ
    rw [hθ,zero_rpow hα_pos.ne']
   rw [hzero,MeasureTheory.integral_zero]
  .
   let M:=z124 q m
   have hpt_young:∀ θ:V,(G θ)^α<=M^α*(α*(G θ/M)+(1 - α)):=by
    intro θ
    have hG_nn:0<=G θ:=sN fun _ _=>pNn (cn _) _
    have hy:(G θ/M)^α<=α*(G θ/M)+(1 - α):=by
     have hpq:(1/α).HolderConjugate (1/(1 - α)):=by
      rw [holderConjugate_iff]
      refine ⟨(one_lt_div hα_pos).mpr hα_lt1,?_⟩
      rw [inv_div,inv_div,div_one,div_one];ring
     have h2:=Real.young_inequality_of_nonneg (rn (dn hG_nn hMpos.le) α) zero_le_one hpq
     rw [mul_one,<-rmul (dn hG_nn hMpos.le),mul_one_div_cancel hα_pos.ne',rp1,Real.one_rpow,div_div_eq_mul_div,div_one,div_div_eq_mul_div,div_one] at h2
     linarith
    have hmul:=mll hy (rn hMpos.le α)
    have hlhs:M^α*(G θ/M)^α=(G θ)^α:=by
     rw [div_rpow hG_nn hMpos.le,mul_div_cancel₀ _ (rp hMpos α).ne']
    linarith
   have hRHS_int:IntervalIntegrable (fun θ=>M^α*(α*(G θ/M)+(1 - α))) volume 0 1:=(((hG_int.div_const M).const_mul α).add intervalIntegrable_const).const_mul _
   calc
    ∫ θ in (0:V)..1,(G θ)^α
     <= ∫ θ in (0:V)..1,M^α*(α*(G θ/M)+(1 - α)):=intervalIntegral.integral_mono_on zero_le_one hG_rpow_int hRHS_int fun θ _=>hpt_young θ
    _=M^α*(α*((∫ θ in (0:V)..1,G θ)/M)+(1 - α)*(1 - 0)):=by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((hG_int.div_const M).const_mul α) intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_div,intervalIntegral.integral_const,smul_eq_mul]
      ring
    _=M^α:=by rw [hG_integral,div_self hMpos.ne'];ring
 have hIr_le:∑ r∈I_r,F_int r<=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^α:=by
  rw [hsum_Ir_eq]
  have hLHS_int:IntervalIntegrable (fun θ=>∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j)) volume 0 1:=by
   have h:=IntervalIntegrable.sum I_r (f:=fun r θ=>∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))
    fun r _=>by
     have hr:=IntervalIntegrable.sum I_s
      (f:=fun s θ=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))
      (fun s _=>hterm_int r s)
     have heqr:(fun θ=>∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))=∑ s∈I_s,fun θ=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j):=by
      ext θ;simp [Finset.sum_apply]
     rw [heqr];exact hr
   have heq:(fun θ=>∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))=∑ r∈I_r,fun θ=>∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j):=by
    ext θ;simp [Finset.sum_apply]
   rw [heq];exact h
  calc
   ∫ θ in (0:V)..1,∑ r∈I_r,∑ s∈I_s,
      (z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j)
    <= ∫ θ in (0:V)..1,(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(G θ)^α:=intervalIntegral.integral_mono_on zero_le_one hLHS_int (hG_rpow_int.const_mul _) fun θ hθ =>
      hpt θ (by rwa [Set.uIcc_of_le zero_le_one])
   _=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*∫ θ in (0:V)..1,(G θ)^α:=intervalIntegral.integral_const_mul _ _
   _<=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^α:=mll hjensen (rn (cn _) _)
 have hlog4_pos:0 < log 4:=lpos (by norm_num)
 calc
  (∑ p∈Pset,(log (p:V)/(p:V)) *
     ∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))
   <= (2:V)^(q - j)*(exp 1*log 4)*∑ r∈range R,(F_int ((r:ℤ)+1)+F_int (r:ℤ)):=hsum_step
  _<=(2:V)^(q - j)*(exp 1*log 4)*(2*∑ r∈I_r,F_int r) :=
    mll hsum_F_le (by positivity)
  _<=(2:V)^(q - j)*(exp 1*log 4)*(2*((m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^α)) :=
    mll (mll hIr_le zero_le_two) (by positivity)
  _=(2*exp 1*log 4)*(2:V)^(q - j)*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=by ring
lemma z99 {q m:ℕ} (hq:3<=q) (hm:1<=m) (N:ℕ):(∑ p∈(Icc 1 N).filter Nat.Prime,z127 q m p*(log (p:V)/(p:V)))<=(2*exp 1*log 4)*(3:V)^q*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=by
 classical
 let Pset:Finset ℕ:=(Icc 1 N).filter Nat.Prime
 unfold z127
 simp_rw [sum_mul]
 rw [sum_comm]
 have hbinom:(∑ j∈Ico 1 q,(Nat.choose q j:V)*(2:V)^(q - j))<=(3:V)^q:=by
  have hfull:(3:V)^q=∑ j∈range (q+1),(1:V)^j*(2:V)^(q - j)*(Nat.choose q j:V):=by
   rw [<-add_pow];norm_num
  rw [hfull]
  have hsub:Ico 1 q ⊆ range (q+1):=fun j hj=>by
   simp only [mem_Ico,mR] at hj ⊢;omega
  calc
   ∑ j∈Ico 1 q,(Nat.choose q j:V)*(2:V)^(q - j)
    = ∑ j∈Ico 1 q,(1:V)^j*(2:V)^(q - j)*(Nat.choose q j:V) :=
     sc rfl fun _ _=>by ring
   _<=∑ j∈range (q+1),(1:V)^j*(2:V)^(q - j)*(Nat.choose q j:V) :=
     sln hsub fun _ _ _=>by positivity
 calc
  ∑ j∈Ico 1 q,∑ p∈Pset,
     (Nat.choose q j:V)*(∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))*(log (p:V)/(p:V))
   = ∑ j∈Ico 1 q,(Nat.choose q j:V)*∑ p∈Pset,(log (p:V)/(p:V))*(∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)):=by
    refine sc rfl fun j _=>?_
    rw [sm];refine sc rfl fun p _=>by ring
  _<=∑ j∈Ico 1 q,(Nat.choose q j:V)*((2*exp 1*log 4)*(2:V)^(q - j)*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V))):=sls fun j hj=>mll
     (z67 hq hm (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 N)
     (cn _)
  _=(2*exp 1*log 4)*(∑ j∈Ico 1 q,(Nat.choose q j:V)*(2:V)^(q - j))*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=by
    rw [sm,sum_mul,sum_mul]
    refine sc rfl fun _ _=>by ring
  _<=(2*exp 1*log 4)*(3:V)^q*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=by
    have hlog4_pos:0 < log 4:=lpos (by norm_num)
    have htau_nn:0<=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V)):=rn (cn _) _
    have hM_nn:0<=(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=rn (z93 q m) _
    have h1:=mll hbinom (by positivity:(0:V)<=2*exp 1*log 4)
    exact mlr (mlr h1 htau_nn) hM_nn
end
section
open scoped BigOperators Classical
open Finset Real
lemma z1 (k:ℕ):((k+1:ℕ):V)^2<=9*(3/2:V)^k:=by
 induction k with
 | zero=>norm_num
 | succ m ih =>
  by_cases hm:m < 4
  . interval_cases m <;> norm_num
  .
   have hm4:(4:V)<=(m:V):=by exact_mod_cast (by omega:4<=m)
   have hstep:(((m+1+1:ℕ):V)^2)<=(3/2:V)*(((m+1:ℕ):V)^2):=by
    push_cast;nlinarith
   calc
    (((m+1+1:ℕ):V)^2)
     <= (3/2:V)*(((m+1:ℕ):V)^2):=hstep
    _<=(3/2:V)*(9*(3/2:V)^m):=mll ih (by norm_num)
    _=9*(3/2:V)^(m+1):=by rw [pow_succ];ring
lemma z25:(2:V)^((1:V)/20) < (2:V)^((3:V)/2) - 29/20:=by
 have h1:(2:V)^((1:V)/20) < (104:V)/100:=by
  have hpow:(2:V) < ((104:V)/100)^20:=by norm_num
  have hr:=Real.rpow_lt_rpow (by norm_num) hpow (show (0:V) < 1/20 by norm_num)
  rw [<-rnc,<-rmul (by norm_num)] at hr
  norm_num at hr
  linarith
 have h2:(282:V)/100 < (2:V)^((3:V)/2):=by
  have hsq:((282:V)/100)^2 < 8:=by norm_num
  have h8:(8:V)=((2:V)^((3:V)/2))^2:=by
   rw [<-rnc,<-rmul (by norm_num)]
   norm_num
  rw [h8] at hsq
  nlinarith [rp (by norm_num:(0:V) < 2) ((3:V)/2)]
 linarith
lemma z11 {ρ:ℕ->ℕ} {C_pow:ℕ} (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (hinv_sq:∀ N:ℕ,(∑ n∈Icc 2 N,(1:V)/((n:V)^2))<=1) (N:ℕ):(∑ s∈(Icc 1 N).filter (fun s=>∀ p:ℕ,p.Prime->p ∣ s->p^2 ∣ s),((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))<=exp (144*(C_pow:V)):=by
 let IsSqf:ℕ->Prop:=fun s=>∀ p:ℕ,p.Prime->p ∣ s->p^2 ∣ s
 let Pset:=(Icc 1 N).filter Nat.Prime
 let Kset:ℕ->Finset ℕ:=fun _=>insert 0 ((range (N+1)).filter (fun k=>2<=k))
 have htau_mult:∀ a b:ℕ,Nat.Coprime a b->(a*b).divisors.card=a.divisors.card*b.divisors.card :=
  fun a b hcop=>by rw [Nat.Coprime.divisors_mul hcop,card_map,card_attach,card_product]
 have htau_pp:∀ p k:ℕ,p.Prime->(p^k).divisors.card=k+1:=fun p k hp=>by
  rw [Nat.divisors_prime_pow hp,card_map,card_range]
 have hprod_ge:(∑ s∈(Icc 1 N).filter IsSqf,((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))<=∏ p∈Pset,∑ k∈Kset p,(((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V):=by
  refine z46
   (f:=fun s=>((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))
   (by simp [hρ1])
   (fun a b hcop=>by
    rw [htau_mult a b hcop,hρ_mult a b hcop,ncm,ncm,ncm,mul_rpow (cn _) (cn _),<-mul_div_mul_comm]
    congr 1;ring)
   (fun s=>dn (mn (rn (cn _) _) (cn _)) (cn _))
   Pset (fun p hp=>(mf.mp hp).2) Kset ((Icc 1 N).filter IsSqf)
   (fun s hs=>(mI.mp (mf.mp hs).1).1)
   (fun s hs p hp=>by
    rw [mf,mI] at hs
    have hpr:=ppf hp
    exact mf.mpr ⟨mI.mpr ⟨hpr.one_le,(nld (by omega) (dpf hp)).trans hs.1.2⟩,hpr⟩)
   (fun s hs p hp=>by
    rw [mf,mI] at hs
    have hpr:p.Prime:=(mf.mp hp).2
    dsimp [Kset]
    by_cases hdvd:p ∣ s
    .
     apply miO
     have hpow:p^s.factorization p<=s:=nld (by omega) (Nat.ordProj_dvd s p)
     have hk_le:s.factorization p<=p^s.factorization p:=(nL2).le.trans (npl hpr.two_le _)
     exact mf.mpr ⟨mR.mpr (by omega),(hpr.pow_dvd_iff_le_factorization (by omega)).mp (hs.2 p hpr hdvd)⟩
    . rw [fEz hdvd];exact miS _ _)
 have hfactor:∀ p∈Pset,(∑ k∈Kset p,(((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V))<=1+144*(C_pow:V)/((p:V)^2):=by
  intro p hp
  have hpr:p.Prime:=(mf.mp hp).2
  have hp_pos:(0:V) < (p:V):=by exact_mod_cast hpr.pos
  dsimp [Kset]
  rw [sum_insert (by simp)]
  have h0:(((p^0).divisors.card:V)^((3:V)/2))*(ρ (p^0):V)/((p^0:ℕ):V)=1:=by
   simp [hρ1]
  rw [h0]
  refine aLa le_rfl ?_
  have hterm:∀ k∈(range (N+1)).filter (fun k=>2<=k),(((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V)<=(36*(C_pow:V)/((p:V)^2))*((3/4:V)^k):=by
   intro k hk
   have hk2:2<=k:=(mf.mp hk).2
   rw [htau_pp p k hpr]
   have htau_le:((k+1:ℕ):V)^((3:V)/2)<=((k+1:ℕ):V)^2:=by
    rw [<-rnc]
    exact rlex (by exact_mod_cast (by omega:1<=k+1)) (by norm_num)
   have hsq_le:=z1 k
   have hρ_le:(ρ (p^k):V)<=(C_pow:V):=by exact_mod_cast hρ_pp p k hpr
   have hden_ge:(p:V)^2*(2:V)^(k - 2)<=((p^k:ℕ):V):=by
    conv_rhs=>rw [nCp,show k=2+(k - 2) by omega,pow_add]
    exact mll (pL (by norm_num) (by exact_mod_cast hpr.two_le) _) (sq_nonneg _)
   have hpow2:(2:V)^k=4*(2:V)^(k - 2):=by
    conv_lhs=>rw [show k=2+(k - 2) by omega,pow_add]
    norm_num
   have hfrac:(3/2:V)^k/(2:V)^(k - 2)=4*(3/4:V)^k:=by
    rw [show (3/4:V)^k=(3/2:V)^k/(2:V)^k by
     rw [<-div_pow];norm_num,hpow2]
    field_simp [pow_ne_zero (k - 2) (by norm_num:(2:V) ≠ 0)]
   calc
    (((k+1:ℕ):V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V)
     <= (9*(3/2:V)^k)*(C_pow:V)/((p:V)^2*(2:V)^(k - 2)) :=
      div_le_div₀ (by positivity) (mLm (htau_le.trans hsq_le) hρ_le (cn _) (by positivity))
       (by positivity) hden_ge
    _=(9*(C_pow:V)/((p:V)^2))*((3/2:V)^k/(2:V)^(k - 2)):=by ring
    _=(36*(C_pow:V)/((p:V)^2))*((3/4:V)^k):=by rw [hfrac];ring
  calc
   ∑ k∈(range (N+1)).filter (fun k=>2<=k),
      (((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V)
    <= ∑ k∈(range (N+1)).filter (fun k=>2<=k),(36*(C_pow:V)/((p:V)^2))*((3/4:V)^k):=sls hterm
   _<=∑ k∈range (N+1),(36*(C_pow:V)/((p:V)^2))*((3/4:V)^k) :=
     sln (fsF _ _) fun _ _ _=>by positivity
   _=(36*(C_pow:V)/((p:V)^2))*∑ k∈range (N+1),((3/4:V)^k):=(sm _ _ _).symm
   _<=(36*(C_pow:V)/((p:V)^2))*4:=by
     refine mll ?_ (by positivity)
     rw [geom_sum_eq (by norm_num:(3/4:V) ≠ 1)]
     rw [div_le_iff_of_neg (by norm_num)]
     have:(0:V)<=(3/4:V)^(N+1):=by positivity
     linarith
   _=144*(C_pow:V)/((p:V)^2):=by ring
 calc
  ∑ s∈(Icc 1 N).filter IsSqf,((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V)
   <= ∏ p∈Pset,∑ k∈Kset p,(((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V):=hprod_ge
  _<=∏ p∈Pset,exp (144*(C_pow:V)/((p:V)^2)) :=
    pLp (fun _ _=>sN fun _ _=>by positivity) fun p hp =>
     (hfactor p hp).trans (by linarith [a1e (144*(C_pow:V)/((p:V)^2))])
  _=exp (∑ p∈Pset,144*(C_pow:V)/((p:V)^2)):=(Real.exp_sum _ _).symm
  _<=exp (144*(C_pow:V)):=by
    refine eLe.mpr ?_
    have hsub:Pset ⊆ Icc 2 N:=fun p hp=>by
     rw [mf,mI] at hp
     exact mI.mpr ⟨hp.2.two_le,hp.1.2⟩
    calc
     ∑ p∈Pset,144*(C_pow:V)/((p:V)^2)
      <= ∑ n∈Icc 2 N,144*(C_pow:V)*(1/((n:V)^2)):=by
       refine (sln hsub fun _ _ _=>by positivity).trans_eq ?_
       refine sc rfl fun _ _=>by ring
     _=144*(C_pow:V)*∑ n∈Icc 2 N,1/((n:V)^2):=(sm _ _ _).symm
     _<=144*(C_pow:V)*1:=mll (hinv_sq N) (by positivity)
     _=144*(C_pow:V):=mul_one _
set_option maxHeartbeats 400000 in
theorem z90 (Δ:ℕ->ℕ) (M30:ℕ->V) (E30:ℕ->ℕ->V) (ρ:ℕ->ℕ) (g C_pow:ℕ) (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (hΔ_mul:∀ a b:ℕ,1<=a->1<=b->Δ (a*b)<=Δ a*b.divisors.card) (hM_nn:∀ n:ℕ,0<=M30 n) (hM1:M30 1=1) (hM_le_tau:∀ n:ℕ,1<=n->M30 n<=(n.divisors.card:V)^30) (hΔ_le_M:∀ n:ℕ,1<=n->(Δ n:V)^30<=(2:V)^31*M30 n) (hM_pmul:∀ p m:ℕ,p.Prime->¬ p ∣ m->1<=m->M30 (p*m)=2*M30 m+E30 m p) (hE_nn:∀ m p:ℕ,0<=E30 m p) (hE_sum:∃ C_HT:V,0 < C_HT/\∀ (m N:ℕ),1<=m->(∑ p∈((Icc 1 N).filter Nat.Prime).filter (fun p=>¬ p ∣ m),(log (p:V)/(p:V))*E30 m p)<=C_HT*(m.divisors.card:V)^((30:V)/29)*(M30 m)^((28:V)/29)) (h211:∃ C3:V,0 < C3/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)<=1/(σ - 1)+C3) (h212:∃ C4:V,0 < C4/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∏ p∈(Icc 1 N).filter Nat.Prime,(1+(2:V)^((3:V)/2)*(ρ p:V)/(p:V)^σ))<=C4*(σ - 1)^(-((2:V)^((3:V)/2)))) (hinv_sq:∀ N:ℕ,(∑ n∈Icc 2 N,(1:V)/((n:V)^2))<=1) (hrpow_add:∀ {a b r:V},0<=a->0<=b->0 < r->r<=1->(a+b)^r<=a^r+b^r) (hholder:∀ {ι:Type} (S:Finset ι) {a w:ι->V},(∀ i∈S,0<=a i)->(∀ i∈S,0<=w i)->∀ {α:V},0 < α->α < 1->(∑ i∈S,(a i)^α*w i)<=(∑ i∈S,a i*w i)^α*(∑ i∈S,w i)^(1 - α)) (hsqf_euler:∀ (N:ℕ) {f:ℕ->V},(∀ p,0<=f p)->(∑ m∈(Icc 1 N).filter Squarefree,∏ p∈m.primeFactors,f p)<=∏ p∈(Icc 1 N).filter Nat.Prime,(1+f p)) (hcard_sqf:∀ {m:ℕ},Squarefree m->m.divisors.card=2^m.primeFactors.card) (hODE:∀ {L L':V->V} {a α C_init C4:V} {q:ℕ},3<=q->0 < a->1<=C_init->0<=C4->a < ((q - 1:ℕ):V)*(α - 1)->(∀ σ∈Set.Ioc (1:V) 2,1<=L σ)->L 2<=C_init->(∀ σ∈Set.Ioc (1:V) 2,HasDerivAt L (L' σ) σ)->(∀ σ∈Set.Ioc (1:V) 2,-L' σ<=(a/(σ - 1))*L σ+C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)))->∀ σ∈Set.Ioc (1:V) 2,L σ<=(C_init^((1:V)/((q - 1:ℕ):V))+C4/(((q - 1:ℕ):V)*(α - 1) - a))^(q - 1)*(σ - 1)^(-(((q - 1:ℕ):V)*(α - 1)))):∃ C:V,0 < C/\∀ x:V,exp 1<=x->(∑ n∈Icc 1 ⌊x⌋₊,((Δ n:V)^((3:V)/2))*(ρ n:V)/(n:V))<=C*(log x)^((2:V)^((3:V)/2) - 29/20):=by
 obtain ⟨C_HT,hCHT_pos,hCHT⟩:=hE_sum
 obtain ⟨C3,hC₃_pos,hC3⟩:=h211
 obtain ⟨C4,hC₄_pos,hC₄⟩:=h212
 let a:V:=(2:V)^((1:V)/20)
 have ha_pos:0 < a:=by dsimp [a];positivity
 let α:V:=19/20+(2:V)^((3:V)/2)/29
 let γ:V:=(2:V)^((3:V)/2) - 29/20
 have hγ_eq:((30 - 1:ℕ):V)*(α - 1)=γ:=by
  dsimp [α,γ];norm_num;ring
 have hγ_gt:a < ((30 - 1:ℕ):V)*(α - 1):=by
  rw [hγ_eq];exact z25
 let B:V:=a*C3
 have hB_pos:0 < B:=mul_pos ha_pos hC₃_pos
 let C_init:V:=max 1 (exp B*C4)
 have hCinit_ge1:1<=C_init:=lml _ _
 let C_ode:V:=exp B*(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29))
 have hCode_nn:0<=C_ode:=by dsimp [C_ode];positivity
 let K_dir:V:=(C_init^((1:V)/((30 - 1:ℕ):V))+C_ode/(((30 - 1:ℕ):V)*(α - 1) - a))^(30 - 1)
 have hKdir_pos:0 < K_dir:=by
  dsimp [K_dir]
  have h1:0 < C_init^((1:V)/((30 - 1:ℕ):V)):=rp (by linarith) _
  have h2:0<=C_ode/(((30 - 1:ℕ):V)*(α - 1) - a):=dn hCode_nn (sPs.mpr hγ_gt).le
  exact pow_pos (by linarith) _
 have hρ_sqf:∀ m:ℕ,Squarefree m->(ρ m:V)=∏ p∈m.primeFactors,(ρ p:V):=by
  intro m hsq
  conv_lhs=>rw [<-npf hsq]
  rw [<-Nat.cast_prod]
  congr 1
  have hprod:∀ (T:Finset ℕ),(∀ p∈T,p.Prime)->ρ (∏ p∈T,p)=∏ p∈T,ρ p:=by
   intro T hT
   induction T using Finset.induction_on with
   | empty=>simp [hρ1]
   | insert q T hq ih =>
    have hcop:Nat.Coprime q (∏ p∈T,p):=by
     refine nCr fun p hp =>
      (ncpr (hT q (miS _ _)) (hT p (miO hp))).mpr (fun h=>hq (h ▸ hp))
    rw [pIn hq,pIn hq,hρ_mult _ _ hcop,ih (fun p hp=>hT p (miO hp))]
  exact hprod m.primeFactors fun p hp=>ppf hp
 have htau_sum_le:∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∑ m∈(Icc 1 N).filter Squarefree,((m.divisors.card:V)^((3:V)/2))*(ρ m:V)/(m:V)^σ)<=C4*(σ - 1)^(-((2:V)^((3:V)/2))):=by
  intro N σ hσ1 hσ2
  have hterm_eq:∀ m∈(Icc 1 N).filter Squarefree,((m.divisors.card:V)^((3:V)/2))*(ρ m:V)/(m:V)^σ=∏ p∈m.primeFactors,((2:V)^((3:V)/2)*(ρ p:V)/(p:V)^σ):=by
   intro m hm
   have hsq:Squarefree m:=(mf.mp hm).2
   rw [hcard_sqf hsq,hρ_sqf m hsq,nCp,Nat.cast_ofNat,
    <- rnc (2:V) m.primeFactors.card,<-rmul (by norm_num),
    mCm (m.primeFactors.card:V),rmul (by norm_num),rnc,
    <- pCt,prod_div_distrib,prod_mul_distrib]
   congr 1
   conv_lhs=>rw [<-npf hsq]
   rw [Nat.cast_prod,finsetProd_rpow _ _ (fun _ _=>cn _)]
  rw [sc rfl hterm_eq]
  exact (hsqf_euler N (fun p=>by positivity)).trans (hC₄ N σ hσ1 hσ2)
 have hDir_bound:∀ (N:ℕ),1<=N->∀ σ∈Set.Ioc (1:V) 2,(∑ m∈(Icc 1 N).filter Squarefree,(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ)<=K_dir*(σ - 1)^(-γ):=by
  intro N hN
  let S:=(Icc 1 N).filter Squarefree
  let L:V->V:=fun σ=>∑ m∈S,(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ
  let L':V->V:=fun σ=>-(∑ m∈S,(M30 m)^((1:V)/20)*(ρ m:V)*log (m:V)/(m:V)^σ)
  let Lt:V->V:=fun σ=>exp (B*(σ - 1))*L σ
  let Lt':V->V:=fun σ=>B*exp (B*(σ - 1))*L σ+exp (B*(σ - 1))*L' σ
  have hL_ge1:∀ σ∈Set.Ioc (1:V) 2,1<=L σ:=by
   intro σ _
   have h1_mem:1∈S:=mf.mpr ⟨mI.mpr ⟨le_rfl,hN⟩,squarefree_one⟩
   have h1_val:(M30 1)^((1:V)/20)*(ρ 1:V)/((1:ℕ):V)^σ=1:=by
    simp [hM1,hρ1]
   rw [<-h1_val]
   exact Finset.single_le_sum
    (f:=fun m=>(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ)
    (fun m _=>dn (mn (rn (hM_nn m) _) (cn _)) (rn (cn _) _)) h1_mem
  have hLt_ge1:∀ σ∈Set.Ioc (1:V) 2,1<=Lt σ:=by
   intro σ hσ
   have hexp:1<=exp (B*(σ - 1)):=one_le_exp (mn hB_pos.le (sPs.mpr hσ.1).le)
   dsimp [Lt];nlinarith [hL_ge1 σ hσ]
  have hLt2:Lt 2<=C_init:=by
   have hL2:L 2<=C4:=by
    have h1:L 2<=∑ m∈S,((m.divisors.card:V)^((3:V)/2))*(ρ m:V)/(m:V)^(2:V):=by
     refine sls fun m hm=>?_
     have hm1:1<=m:=(mI.mp (mf.mp hm).1).1
     have hM_pow:(M30 m)^((1:V)/20)<=(m.divisors.card:V)^((3:V)/2):=by
      calc
       (M30 m)^((1:V)/20)
        <= ((m.divisors.card:V)^30)^((1:V)/20) :=
         rle (hM_nn m) (hM_le_tau m hm1) (by positivity)
       _=(m.divisors.card:V)^((3:V)/2):=by
         rw [<-rnc,<-rmul (cn _)];norm_num
     exact ddr (mlr hM_pow (cn _))
      (rn (cn _) _)
    have h2:=htau_sum_le N 2 (by norm_num) le_rfl
    have h2':(2 - 1:V)^(-((2:V)^((3:V)/2)))=1:=by norm_num
    rw [h2',mul_one] at h2
    exact h1.trans h2
   dsimp [Lt]
   have hsub:(2:V) - 1=1:=by norm_num
   rw [hsub,mul_one]
   exact (mll hL2 (exp_pos B).le).trans (lmr _ _)
  have hL_deriv:∀ σ∈Set.Ioc (1:V) 2,HasDerivAt L (L' σ) σ:=by
   intro σ _
   dsimp [L,L']
   rw [<-Finset.sum_neg_distrib]
   refine HasDerivAt.fun_sum fun m hm=>?_
   have hm_pos:(0:V) < (m:V):=by
    exact_mod_cast (by have:=(mI.mp (mf.mp hm).1).1;omega:0 < m)
   have hrew:(fun t:V=>(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^t)=(fun t:V=>((M30 m)^((1:V)/20)*(ρ m:V))*exp ((-t)*log (m:V))):=by
    ext t
    rw [div_eq_mul_inv,<-rpow_neg hm_pos.le,rpd hm_pos,mCm (log (m:V))]
   rw [hrew]
   have hd_in:HasDerivAt (fun t:V=>(-t)*log (m:V)) (-log (m:V)) σ:=by
    simpa using (hasDerivAt_neg σ).mul_const (log (m:V))
   have hd:=(hd_in.exp).const_mul ((M30 m)^((1:V)/20)*(ρ m:V))
   refine hd.congr_deriv ?_
   rw [mCm (-σ),<-rpd hm_pos,rpow_neg hm_pos.le]
   ring
  have hLt_deriv:∀ σ∈Set.Ioc (1:V) 2,HasDerivAt Lt (Lt' σ) σ:=by
   intro σ hσ
   have hd_exp:HasDerivAt (fun t:V=>exp (B*(t - 1))) (B*exp (B*(σ - 1))) σ:=by
    have h1:HasDerivAt (fun t:V=>B*(t - 1)) B σ:=by
     simpa using ((hasDerivAt_id σ).sub_const 1).const_mul B
    simpa [mCm] using h1.exp
   exact hd_exp.mul (hL_deriv σ hσ)
  have hLt_ineq:∀ σ∈Set.Ioc (1:V) 2,-Lt' σ<=(a/(σ - 1))*Lt σ+C_ode*(σ - 1)^(-α)*(Lt σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=by
   intro σ hσ
   have hσ1:0 < σ - 1:=sPs.mpr hσ.1
   have hσ2:σ - 1<=1:=by linarith [hσ.2]
   let Pset:=(Icc 1 N).filter Nat.Prime
   have hnegL':-L' σ<=∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20):=by
    dsimp [L'];rw [neg_neg]
    have hexpand:∀ m∈S,(M30 m)^((1:V)/20)*(ρ m:V)*log (m:V)/(m:V)^σ=∑ p∈Pset,if p ∣ m then
       (M30 m)^((1:V)/20)*(ρ m:V)*log (p:V)/(m:V)^σ else 0:=by
     intro m hm
     have hm1:1<=m:=(mI.mp (mf.mp hm).1).1
     have hmN:m<=N:=(mI.mp (mf.mp hm).1).2
     have hsq:Squarefree m:=(mf.mp hm).2
     have hlog_m:log (m:V)=∑ p∈m.primeFactors,log (p:V):=by
      conv_lhs=>rw [<-npf hsq]
      rw [Nat.cast_prod,log_prod fun p hp =>
       Nat.cast_ne_zero.mpr (ppf hp).ne_zero]
     rw [hlog_m,sm,Finset.sum_div,<-sFt]
     refine sc ?_ fun _ _=>rfl
     ext p
     simp only [Pset,mf,mI,nmp]
     constructor
     .
      rintro ⟨hp,hdvd,_⟩
      exact ⟨⟨⟨hp.one_le,(nld (by omega) hdvd).trans hmN⟩,hp⟩,hdvd⟩
     . rintro ⟨⟨_,hp⟩,hdvd⟩;exact ⟨hp,hdvd,by omega⟩
    rw [sc rfl hexpand,sum_comm]
    have hswap:(∑ p∈Pset,∑ m∈S,if p ∣ m then
       (M30 m)^((1:V)/20)*(ρ m:V)*log (p:V)/(m:V)^σ else 0) <=
      ∑ p∈Pset,∑ k∈S,if ¬ p ∣ k then
       ((ρ k:V)/(k:V)^σ)*(((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20)) else 0:=by
     refine sls fun p hp=>?_
     have hpr:p.Prime:=(mf.mp hp).2
     rw [<-sFt,<-sFt]
     have hinj:Set.InjOn (fun m=>m/p) ((S.filter (fun m=>p ∣ m)):Set ℕ):=by
      intro m₁ hm₁ m₂ hm₂ h
      simp only [mem_coe,mf] at hm₁ hm₂
      change m₁/p=m₂/p at h
      rw [<-nmdC hm₁.2,<-nmdC hm₂.2,h]
     have hsub_img:(S.filter (fun m=>p ∣ m)).image (fun m=>m/p) ⊆ S.filter (fun k=>¬ p ∣ k):=by
      intro k hk
      obtain ⟨m,hm,rfl⟩:=mem_image.mp hk
      simp only [S,mf,mI] at hm ⊢
      have hm_eq:p*(m/p)=m:=nmdC hm.2
      have hk_ge1:1<=m/p:=Nat.div_pos (nld (by omega) hm.2) hpr.pos
      have hk_sq:Squarefree (m/p):=hm.1.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hm.2)
      have hnot_dvd:¬ p ∣ m/p:=fun hdiv=>by
       have hp2:p*p ∣ m:=by rw [<-hm_eq];exact nMd p hdiv
       exact hpr.ne_one (Nat.isUnit_iff.mp (hm.1.2 p hp2))
      exact ⟨⟨⟨hk_ge1,(Nat.div_le_self m p).trans hm.1.1.2⟩,hk_sq⟩,hnot_dvd⟩
     have hterm_eq:∀ m∈S.filter (fun m=>p ∣ m),(M30 m)^((1:V)/20)*(ρ m:V)*log (p:V)/(m:V)^σ=((ρ (m/p):V)/((m/p:ℕ):V)^σ)*(((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*(m/p)))^((1:V)/20)):=by
      intro m hm
      simp only [S,mf,mI] at hm
      have hm_eq:p*(m/p)=m:=nmdC hm.2
      have hnot_dvd:¬ p ∣ m/p:=fun hdiv =>
       hpr.ne_one (Nat.isUnit_iff.mp (hm.1.2 p (by rw [<-hm_eq];exact nMd p hdiv)))
      have hcop:Nat.Coprime p (m/p):=hpr.coprime_iff_not_dvd.mpr hnot_dvd
      have hρ_eq:ρ m=ρ p*ρ (m/p):=by
       conv_lhs=>rw [<-hm_eq]
       exact hρ_mult p (m/p) hcop
      have hpow_eq:(m:V)^σ=(p:V)^σ*((m/p:ℕ):V)^σ:=by
       conv_lhs=>rw [<-hm_eq]
       rw [ncm,mul_rpow (cn _) (cn _)]
      have hM_eq:M30 m=M30 (p*(m/p)):=congrArg M30 hm_eq.symm
      rw [hM_eq,hρ_eq,hpow_eq];push_cast;ring
     calc
      ∑ m∈S.filter (fun m=>p ∣ m),
         (M30 m)^((1:V)/20)*(ρ m:V)*log (p:V)/(m:V)^σ
       = ∑ m∈S.filter (fun m=>p ∣ m),((ρ (m/p):V)/((m/p:ℕ):V)^σ)*(((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*(m/p)))^((1:V)/20)):=sc rfl hterm_eq
      _=∑ k∈(S.filter (fun m=>p ∣ m)).image (fun m=>m/p),((ρ k:V)/(k:V)^σ)*(((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20)):=(sum_image (f:=fun k=>((ρ k:V)/(k:V)^σ)*(((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20))) hinj).symm
      _<=∑ k∈S.filter (fun k=>¬ p ∣ k),((ρ k:V)/(k:V)^σ)*(((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20)) :=
        sln hsub_img fun k _ _=>by
         exact mn (by positivity) (mn (dn (mn (cn _) (lnn (by exact_mod_cast hpr.one_le))) (rn (cn _) _)) (rn (hM_nn _) _))
    refine hswap.trans_eq ?_
    rw [sum_comm]
    refine sc rfl fun k _=>by rw [<-sFt,<-sm]
   have hsplit:(∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20))<=(a/(σ - 1)+B)*L σ+∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ):=by
    have hinner:∀ k∈S,(∑ p∈Pset.filter (fun p=>¬ p ∣ k),((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20))<=(a/(σ - 1)+B)*(M30 k)^((1:V)/20)+∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ):=by
     intro k hk
     have hk1:1<=k:=(mI.mp (mf.mp hk).1).1
     have h1:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20))<=∑ p∈Pset.filter (fun p=>¬ p ∣ k),(((ρ p:V)*log (p:V)/(p:V)^σ)*(a*(M30 k)^((1:V)/20))+(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ)):=by
      refine sls fun p hp=>?_
      have hpr:p.Prime:=(mf.mp (mf.mp hp).1).2
      have hndvd:¬ p ∣ k:=(mf.mp hp).2
      have hw_nn:0<=(ρ p:V)*log (p:V)/(p:V)^σ :=
       dn (mn (cn _) (lnn (by exact_mod_cast hpr.one_le)))
        (rn (cn _) _)
      have hMpow:(M30 (p*k))^((1:V)/20)<=a*(M30 k)^((1:V)/20)+(E30 k p)^((1:V)/20):=by
       rw [hM_pmul p k hpr hndvd hk1]
       have hr:=hrpow_add (r:=(1:V)/20) (mn zero_le_two (hM_nn k)) (hE_nn k p)
        (by norm_num) (by norm_num)
       rw [mul_rpow zero_le_two (hM_nn k)] at hr
       exact hr
      nlinarith [mll hMpow hw_nn]
     rw [sA,<-sum_mul] at h1
     have hPsum:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(ρ p:V)*log (p:V)/(p:V)^σ)<=1/(σ - 1)+C3:=(sln (fsF _ _) fun p hp _ =>
       dn (mn (cn _) (lnn (by exact_mod_cast (mf.mp hp).2.one_le)))
        (rn (cn _) _)).trans (hC3 N σ hσ.1 hσ.2)
     have hmul_le:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(ρ p:V)*log (p:V)/(p:V)^σ)*(a*(M30 k)^((1:V)/20))<=(a/(σ - 1)+B)*(M30 k)^((1:V)/20):=by
      have h2:=mlr hPsum
       (mn ha_pos.le (rn (hM_nn k) ((1:V)/20)))
      exact h2.trans_eq (by dsimp [B];ring)
     linarith
    calc
     ∑ k∈S,((ρ k:V)/(k:V)^σ) *
       ∑ p∈Pset.filter (fun p=>¬ p ∣ k),((ρ p:V)*log (p:V)/(p:V)^σ)*(M30 (p*k))^((1:V)/20)
      <= ∑ k∈S,((ρ k:V)/(k:V)^σ)*((a/(σ - 1)+B)*(M30 k)^((1:V)/20)+∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ)) :=
       sls fun k hk=>mll (hinner k hk) (by positivity)
     _=(a/(σ - 1)+B)*L σ+∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ):=by
       simp_rw [mul_add,sA]
       congr 1;dsimp [L];rw [sm];refine sc rfl fun k _=>by ring
   have hT2_le:(∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ))<=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29))*(σ - 1)^(-α)*(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=by
    have hinner_H:∀ k∈S,(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ))<=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20))*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29)):=by
     intro k hk
     have hk1:1<=k:=(mI.mp (mf.mp hk).1).1
     have hH:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ))<=(∑ p∈Pset.filter (fun p=>¬ p ∣ k),E30 k p*((ρ p:V)*log (p:V)/(p:V)^σ))^((1:V)/20)*(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(ρ p:V)*log (p:V)/(p:V)^σ)^(1 - (1:V)/20):=hholder (Pset.filter (fun p=>¬ p ∣ k))
       (fun p _=>hE_nn k p)
       (fun p hp=>by
        have hpr:p.Prime:=(mf.mp (mf.mp hp).1).2
        exact dn (mn (cn _) (lnn (by exact_mod_cast hpr.one_le)))
         (rn (cn _) _))
       (show (0:V) < 1/20 by norm_num) (show (1:V)/20 < 1 by norm_num)
     have hsum_w:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(ρ p:V)*log (p:V)/(p:V)^σ)<=(1+C3)/(σ - 1):=by
      have h1:=(sln (fsF (fun p=>¬ p ∣ k) Pset) fun p hp _ =>
       dn (mn (cn _) (lnn (by exact_mod_cast (mf.mp hp).2.one_le)))
        (rn (cn _) _)).trans (hC3 N σ hσ.1 hσ.2)
      have h2:C3<=C3/(σ - 1):=le_div_self hC₃_pos.le hσ1 hσ2
      rw [add_div];linarith
     have hsum_E:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),E30 k p*((ρ p:V)*log (p:V)/(p:V)^σ))<=((g:V)*C_HT)*(k.divisors.card:V)^((30:V)/29)*(M30 k)^((28:V)/29):=by
      calc
       ∑ p∈Pset.filter (fun p=>¬ p ∣ k),E30 k p*((ρ p:V)*log (p:V)/(p:V)^σ)
        <= ∑ p∈Pset.filter (fun p=>¬ p ∣ k),(g:V)*((log (p:V)/(p:V))*E30 k p):=by
         refine sls fun p hp=>?_
         have hpr:p.Prime:=(mf.mp (mf.mp hp).1).2
         have hp_ge1:(1:V)<=(p:V):=by exact_mod_cast hpr.one_le
         have hp_pow:(p:V)<=(p:V)^σ:=by
          conv_lhs=>rw [<-rp1 (p:V)]
          exact rlex hp_ge1 hσ.1.le
         have hρ_le:(ρ p:V)<=(g:V):=by exact_mod_cast hρ_prime p hpr
         have hdiv_le:(ρ p:V)*log (p:V)/(p:V)^σ<=(g:V)*(log (p:V)/(p:V)):=by
          rw [<-mul_div_assoc]
          exact div_le_div₀ (by positivity)
           (mlr hρ_le (lnn hp_ge1)) (by exact_mod_cast hpr.pos) hp_pow
         have hmul:=mll hdiv_le (hE_nn k p)
         linarith
       _=(g:V)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(log (p:V)/(p:V))*E30 k p:=(sm _ _ _).symm
       _<=(g:V)*(C_HT*(k.divisors.card:V)^((30:V)/29)*(M30 k)^((28:V)/29)):=mll (hCHT k N hk1) (cn _)
       _=((g:V)*C_HT)*(k.divisors.card:V)^((30:V)/29)*(M30 k)^((28:V)/29):=by ring
     have hpow1:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),E30 k p*((ρ p:V)*log (p:V)/(p:V)^σ))^((1:V)/20)<=((g:V)*C_HT)^((1:V)/20)*(k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29):=by
      have hle:=rle (sN fun p hp =>
       mn (hE_nn k p) (dn (mn (cn _) (lnn (by exact_mod_cast (mf.mp (mf.mp hp).1).2.one_le))) (rn (cn _) _))) hsum_E (show (0:V)<=1/20 by norm_num)
      refine hle.trans_eq ?_
      rw [mul_rpow (by positivity) (rn (hM_nn k) _),mul_rpow (by positivity) (rn (cn _) _),
       <- rmul (cn _),<-rmul (hM_nn k),<-rmul (hM_nn k)]
      congr 1
      . congr 1;congr 1;norm_num
      . congr 1;ring
     have hpow2:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(ρ p:V)*log (p:V)/(p:V)^σ)^(1 - (1:V)/20)<=(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20):=by
      have hle:=rle (sN fun p hp =>
       dn (mn (cn _) (lnn (by exact_mod_cast (mf.mp (mf.mp hp).1).2.one_le)))
        (rn (cn _) _)) hsum_w (show (0:V)<=1 - (1:V)/20 by norm_num)
      refine hle.trans_eq ?_
      rw [show (1:V) - 1/20=19/20 by norm_num,div_rpow (by positivity) hσ1.le,div_eq_mul_inv,<-rpow_neg hσ1.le]
      congr 1;congr 1;ring
     calc
      ∑ p∈Pset.filter (fun p=>¬ p ∣ k),
        (E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ)
       <= _:=hH
      _<=(((g:V)*C_HT)^((1:V)/20)*(k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29))*((1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20)):=mLm hpow1 hpow2 (rn (sN fun p hp =>
         dn (mn (cn _) (lnn (by exact_mod_cast (mf.mp (mf.mp hp).1).2.one_le)))
          (rn (cn _) _)) _)
         (mn (mn (rn (mn (cn _) hCHT_pos.le) _) (rn (cn _) _)) (rn (rn (hM_nn k) _) _))
      _=_:=by ring
    have hpq:((29:V)/28).HolderConjugate (29:V):=by
     rw [holderConjugate_iff];constructor <;> norm_num
    have houter:(∑ k∈S,((ρ k:V)/(k:V)^σ)*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29)))<=(L σ)^((28:V)/29)*(∑ k∈S,((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ)^((1:V)/29):=by
     let A:ℕ->V:=fun k=>((M30 k)^((1:V)/20)*(ρ k:V)/(k:V)^σ)^((28:V)/29)
     let Bk:ℕ->V:=fun k=>(((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ)^((1:V)/29)
     have hrew_k:∀ k∈S,((ρ k:V)/(k:V)^σ)*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29))=A k*Bk k:=by
      intro k _
      dsimp [A,Bk]
      have hw_nn:0<=(ρ k:V)/(k:V)^σ:=by positivity
      rw [show (M30 k)^((1:V)/20)*(ρ k:V)/(k:V)^σ=(M30 k)^((1:V)/20)*((ρ k:V)/(k:V)^σ) by ring,
       show ((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ=((k.divisors.card:V)^((3:V)/2))*((ρ k:V)/(k:V)^σ) by ring,
       mul_rpow (rn (hM_nn k) _) hw_nn,
       mul_rpow (rn (cn _) _) hw_nn,
       <- rmul (cn _),show (3:V)/2*(1/29)=3/(2*29) by ring]
      rcases eq_or_lt_of_le hw_nn with hw0 | hwpos
      . rw [<-hw0,zero_rpow (by norm_num),zero_rpow (by norm_num)];ring
      .
       calc
        (ρ k:V)/(k:V)^σ*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29))
         = (((M30 k)^((1:V)/20))^((28:V)/29)*(k.divisors.card:V)^((3:V)/(2*29)))*((ρ k:V)/(k:V)^σ):=by ring
        _=(((M30 k)^((1:V)/20))^((28:V)/29)*(k.divisors.card:V)^((3:V)/(2*29)))*(((ρ k:V)/(k:V)^σ)^((28:V)/29)*((ρ k:V)/(k:V)^σ)^((1:V)/29)):=by
          rw [<-rpa hwpos];norm_num
        _=_:=by ring
     calc
      ∑ k∈S,((ρ k:V)/(k:V)^σ) *
        ((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29))
       = ∑ k∈S,A k*Bk k:=sc rfl hrew_k
      _<=(∑ k∈S,|A k| ^ ((29:V)/28))^(1/((29:V)/28))*(∑ k∈S,|Bk k| ^ (29:V))^(1/(29:V)):=Real.inner_le_Lp_mul_Lq S A Bk hpq
      _=(L σ)^((28:V)/29)*(∑ k∈S,((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ)^((1:V)/29):=by
        rw [show (1:V)/((29:V)/28)=28/29 by norm_num]
        congr 1
        .
         congr 1;refine sc rfl fun k _=>?_
         dsimp [A]
         have hnn:0<=(M30 k)^((1:V)/20)*(ρ k:V)/(k:V)^σ:=dn (mn (rn (hM_nn k) _) (cn _))
           (rn (cn _) _)
         rw [aOn (rn hnn _),<-rmul hnn];norm_num
        .
         congr 1;refine sc rfl fun k _=>?_
         dsimp [Bk]
         have hnn:0<=((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ:=by positivity
         rw [aOn (rn hnn _),<-rmul hnn];norm_num
    have htau_pow:(∑ k∈S,((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ)^((1:V)/29)<=C4^((1:V)/29)*(σ - 1)^(-((2:V)^((3:V)/2))/29):=by
     have hle:=rle (sN fun _ _=>by positivity)
      (htau_sum_le N σ hσ.1 hσ.2) (show (0:V)<=1/29 by norm_num)
     refine hle.trans_eq ?_
     rw [mul_rpow hC₄_pos.le (rn hσ1.le _),<-rmul hσ1.le]
     congr 2;ring
    calc
     ∑ k∈S,((ρ k:V)/(k:V)^σ) *
       ∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*((ρ p:V)*log (p:V)/(p:V)^σ)
      <= ∑ k∈S,((ρ k:V)/(k:V)^σ)*((((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20))*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29))) :=
       sls fun k hk=>mll (hinner_H k hk) (by positivity)
     _=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20))*∑ k∈S,((ρ k:V)/(k:V)^σ)*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29)):=by
       rw [sm];refine sc rfl fun k _=>by ring
     _<=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20))*((L σ)^((28:V)/29)*(C4^((1:V)/29)*(σ - 1)^(-((2:V)^((3:V)/2))/29))):=mll
        (houter.trans (mll htau_pow (rn (by linarith [hL_ge1 σ hσ]) _)))
        (by positivity)
     _=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29))*((σ - 1)^(-(19:V)/20)*(σ - 1)^(-((2:V)^((3:V)/2))/29))*(L σ)^((28:V)/29):=by ring
     _=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29))*(σ - 1)^(-α)*(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=by
       rw [<-rpa hσ1]
       have h1:-(19:V)/20+-((2:V)^((3:V)/2))/29=-α:=by dsimp [α];ring
       have h2:((30 - 2:ℕ):V)/((30 - 1:ℕ):V)=(28:V)/29:=by norm_num
       rw [h1,h2]
   have hL_diff:-L' σ - B*L σ<=(a/(σ - 1))*L σ+(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29))*(σ - 1)^(-α)*(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=by
    linarith [hnegL'.trans hsplit]
   have hexp_le:exp (B*(σ - 1))<=exp B :=
    eLe.mpr (by nlinarith)
   have hexp_ge1:1<=exp (B*(σ - 1)):=one_le_exp (mn hB_pos.le hσ1.le)
   have hL_le_Lt:(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V))<=(Lt σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)) :=
    rle (by linarith [hL_ge1 σ hσ]) (by dsimp [Lt];nlinarith [hL_ge1 σ hσ]) (by norm_num)
   have hmul_exp:=mll hL_diff (exp_pos (B*(σ - 1))).le
   have hlhs_eq:exp (B*(σ - 1))*(-L' σ - B*L σ)=-Lt' σ:=by dsimp [Lt'];ring
   rw [hlhs_eq] at hmul_exp
   refine hmul_exp.trans ?_
   rw [mul_add]
   have hpart1:exp (B*(σ - 1))*(a/(σ - 1)*L σ)=a/(σ - 1)*Lt σ:=by
    dsimp [Lt];ring
   rw [hpart1]
   refine aLa le_rfl ?_
   dsimp [C_ode]
   have hL_nn:0<=L σ:=by linarith [hL_ge1 σ hσ]
   have hconst_nn:0<=((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29):=mn (mn (rn (mn (cn _) hCHT_pos.le) _) (rn (by linarith) _)) (rn hC₄_pos.le _)
   have hcoeff_nn:0<=((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29)*(σ - 1)^(-α):=mn hconst_nn (rn hσ1.le _)
   have hLpow_nn:0<=(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=rn hL_nn _
   calc
    exp (B*(σ - 1)) *
      ((((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29))*(σ - 1)^(-α)*(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)))
     <= exp B*((((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29))*(σ - 1)^(-α)*(Lt σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V))):=mLm hexp_le (mll hL_le_Lt hcoeff_nn)
       (mn hcoeff_nn hLpow_nn) (exp_pos B).le
    _=_:=by ring
  intro σ hσ
  have hode:=hODE (L:=Lt) (L':=Lt') (a:=a) (α:=α) (C_init:=C_init) (C4:=C_ode) (q:=30)
   (by norm_num) ha_pos hCinit_ge1 hCode_nn hγ_gt hLt_ge1 hLt2 hLt_deriv hLt_ineq σ hσ
  have hL_le_Lt:L σ<=Lt σ:=by
   dsimp [Lt]
   have h1:1<=exp (B*(σ - 1)):=one_le_exp (mn hB_pos.le (sPs.mpr hσ.1).le)
   nlinarith [hL_ge1 σ hσ]
  dsimp [K_dir]
  rw [<-hγ_eq]
  exact hL_le_Lt.trans hode
 let C_sqf_bound:V:=exp 1*(2:V)^((31:V)/20)*K_dir
 let C_total:V:=exp (144*(C_pow:V))*C_sqf_bound
 have hCtot_pos:0 < C_total:=by dsimp [C_total,C_sqf_bound];positivity
 refine ⟨C_total,hCtot_pos,?_⟩
 intro x hx
 have hx_pos:0 < x:=lTl (exp_pos 1) hx
 have hlogx_ge1:1<=log x:=by
  rw [<-log_exp 1];exact lll (exp_pos 1) hx
 have hlogx_pos:0 < log x:=lTl zero_lt_one hlogx_ge1
 have hfl_ge1:1<=⌊x⌋₊ :=
  (nlf hx_pos.le).mpr (by simpa using lTr (by linarith [a1e (1:V)]) hx)
 have hsqf_sum:(∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((Δ m:V)^((3:V)/2))*(ρ m:V)/(m:V))<=C_sqf_bound*(log x)^γ:=by
  let σ:V:=1+1/log x
  have hσ_mem:σ∈Set.Ioc (1:V) 2:=by
   refine ⟨by dsimp [σ];linarith [one_div_pos.mpr hlogx_pos],?_⟩
   dsimp [σ]
   have:1/log x<=1:=(div_le_one hlogx_pos).mpr hlogx_ge1
   linarith
  have hterm:∀ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((Δ m:V)^((3:V)/2))*(ρ m:V)/(m:V)<=(exp 1*(2:V)^((31:V)/20))*((M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ):=by
   intro m hm
   rw [mf,mI] at hm
   have hm_pos:(0:V) < (m:V):=by exact_mod_cast (by omega:0 < m)
   have hm_le_x:(m:V)<=x:=(by exact_mod_cast hm.1.2:(m:V)<=(⌊x⌋₊:V)).trans (nfl hx_pos.le)
   have hΔ_pow:(Δ m:V)^((3:V)/2)<=(2:V)^((31:V)/20)*(M30 m)^((1:V)/20):=by
    have h1:=rle (pNn (cn _) 30) (hΔ_le_M m hm.1.1) (show (0:V)<=1/20 by norm_num)
    rw [<-rnc (Δ m:V) 30,<-rmul (cn _),mul_rpow (pNn zero_le_two 31) (hM_nn m),
     <- rnc (2:V) 31,<-rmul zero_le_two] at h1
    norm_num at h1
    exact h1
   have hmpow:(m:V)^σ<=exp 1*(m:V):=by
    dsimp [σ]
    rw [rpa hm_pos,rp1,mCm]
    refine mlr ?_ hm_pos.le
    rw [rpd hm_pos]
    refine eLe.mpr ?_
    have hlogm:log (m:V)<=log x:=lll hm_pos hm_le_x
    rw [mul_one_div,div_le_one hlogx_pos];exact hlogm
   have hdiv_le:(1:V)/(m:V)<=exp 1/(m:V)^σ:=by
    rw [div_le_div_iff₀ hm_pos (rp hm_pos _),one_mul];linarith
   calc
    ((Δ m:V)^((3:V)/2))*(ρ m:V)/(m:V)
     = ((Δ m:V)^((3:V)/2))*(ρ m:V)*(1/(m:V)):=by ring
    _<=((2:V)^((31:V)/20)*(M30 m)^((1:V)/20))*(ρ m:V)*(exp 1/(m:V)^σ) :=
      mLm (mlr hΔ_pow (cn _)) hdiv_le (by positivity)
       (mn (mn (by positivity) (rn (hM_nn m) _)) (cn _))
    _=(exp 1*(2:V)^((31:V)/20))*((M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ):=by ring
  calc
   ∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((Δ m:V)^((3:V)/2))*(ρ m:V)/(m:V)
    <= ∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,(exp 1*(2:V)^((31:V)/20))*((M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ):=sls hterm
   _=(exp 1*(2:V)^((31:V)/20))*∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ:=(sm _ _ _).symm
   _<=(exp 1*(2:V)^((31:V)/20))*(K_dir*(σ - 1)^(-γ)) :=
     mll (hDir_bound ⌊x⌋₊ hfl_ge1 σ hσ_mem) (by positivity)
   _=C_sqf_bound*(log x)^γ:=by
     have hsub:σ - 1=(log x)⁻¹:=by dsimp [σ];ring
     rw [hsub,rpow_neg (inv_nonneg.mpr hlogx_pos.le),Real.inv_rpow hlogx_pos.le,inv_inv]
     dsimp [C_sqf_bound];ring
 let IsSqf:ℕ->Prop:=fun s=>∀ p:ℕ,p.Prime->p ∣ s->p^2 ∣ s
 let sqfPart:ℕ->ℕ:=fun n =>
  ∏ p∈n.primeFactors.filter (fun p=>2<=n.factorization p),p^(n.factorization p)
 let sfPart:ℕ->ℕ:=fun n =>
  ∏ p∈n.primeFactors.filter (fun p=>¬ 2<=n.factorization p),p^(n.factorization p)
 have hfact:∀ n∈Icc 1 ⌊x⌋₊,n=sfPart n*sqfPart n/\Nat.Coprime (sfPart n) (sqfPart n)/\sfPart n∈(Icc 1 ⌊x⌋₊).filter Squarefree/\sqfPart n∈(Icc 1 ⌊x⌋₊).filter IsSqf:=by
  intro n hn
  rw [mI] at hn
  have hmul:sfPart n*sqfPart n=n:=by
   dsimp [sfPart,sqfPart]
   rw [mCm,pFm]
   exact (npff (by omega)).symm
  have hcop:Nat.Coprime (sfPart n) (sqfPart n):=by
   dsimp [sfPart,sqfPart]
   refine Nat.Coprime.prod_left fun p hp=>nCr fun q hq=>?_
   rw [mf] at hp hq
   have hne:p ≠ q:=fun h=>hp.2 (h ▸ hq.2)
   exact ((ncpr (ppf hp.1) (ppf hq.1)).mpr hne).pow _ _
  have hm1:1<=sfPart n:=n1.mpr (fun h0=>by rw [h0,zero_mul] at hmul;omega)
  have hs1:1<=sqfPart n:=n1.mpr (fun h0=>by rw [h0,mul_zero] at hmul;omega)
  have hm_le:sfPart n<=⌊x⌋₊ :=
   ((Nat.le_mul_of_pos_right (sfPart n) (by omega:0 < sqfPart n)).trans_eq hmul).trans hn.2
  have hs_le:sqfPart n<=⌊x⌋₊ :=
   ((Nat.le_mul_of_pos_left (sqfPart n) (by omega:0 < sfPart n)).trans_eq hmul).trans hn.2
  have hm_eq:sfPart n=∏ p∈n.primeFactors.filter (fun p=>¬ 2<=n.factorization p),p:=by
   refine prod_congr rfl fun p hp=>?_
   rw [mf] at hp
   have hge1:1<=n.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization (ppf hp.1) (by omega)).mp
     (dpf hp.1)
   have h1:n.factorization p=1:=by omega
   rw [h1,pow_one]
  have hm_sq:Squarefree (sfPart n):=by
   rw [hm_eq]
   have hprod_sq:∀ (T:Finset ℕ),(∀ q∈T,q.Prime)->Squarefree (∏ q∈T,q):=by
    intro T hT
    induction T using Finset.induction_on with
    | empty=>simp
    | insert a T ha ih =>
     rw [pIn ha,Nat.squarefree_mul_iff]
     exact ⟨nCr fun b hb =>
      (ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr
       (fun h=>ha (h ▸ hb)),(hT a (miS _ _)).squarefree,
      ih (fun b hb=>hT b (miO hb))⟩
   exact hprod_sq _ fun p hp=>ppf (mf.mp hp).1
  have hs_sqf:IsSqf (sqfPart n):=by
   intro p hp hdvd
   obtain ⟨q,hq,hpdvd⟩:=hp.prime.exists_mem_finset_dvd hdvd
   rw [mf] at hq
   have hqp:p=q:=(npd hp (ppf hq.1)).mp
    (hp.dvd_of_dvd_pow hpdvd)
   subst hqp
   exact dTr (pow_dvd_pow p hq.2)
    (dPm (fun q=>q^n.factorization q) (mf.mpr hq))
  exact ⟨hmul.symm,hcop,mf.mpr ⟨mI.mpr ⟨hm1,hm_le⟩,hm_sq⟩,mf.mpr ⟨mI.mpr ⟨hs1,hs_le⟩,hs_sqf⟩⟩
 have hprod_bound:(∑ n∈Icc 1 ⌊x⌋₊,((Δ n:V)^((3:V)/2))*(ρ n:V)/(n:V))<=(∑ s∈(Icc 1 ⌊x⌋₊).filter IsSqf,((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))*(∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((Δ m:V)^((3:V)/2))*(ρ m:V)/(m:V)):=by
  rw [sum_mul_sum]
  let ψ:ℕ->ℕ × ℕ:=fun n=>(sqfPart n,sfPart n)
  have hψ_inj:Set.InjOn ψ (Icc 1 ⌊x⌋₊:Set ℕ):=by
   intro n₁ hn₁ n₂ hn₂ h
   have h1:=(hfact n₁ hn₁).1
   have h2:=(hfact n₂ hn₂).1
   have hs:sqfPart n₁=sqfPart n₂:=congrArg Prod.fst h
   have hm:sfPart n₁=sfPart n₂:=congrArg Prod.snd h
   rw [h1,h2,hs,hm]
  have hψ_mem:∀ n∈Icc 1 ⌊x⌋₊,ψ n∈((Icc 1 ⌊x⌋₊).filter IsSqf) ×ˢ ((Icc 1 ⌊x⌋₊).filter Squarefree):=fun n hn=>mem_product.mpr ⟨(hfact n hn).2.2.2,(hfact n hn).2.2.1⟩
  calc
   ∑ n∈Icc 1 ⌊x⌋₊,((Δ n:V)^((3:V)/2))*(ρ n:V)/(n:V)
    <= ∑ n∈Icc 1 ⌊x⌋₊,((((sqfPart n).divisors.card:V)^((3:V)/2))*(ρ (sqfPart n):V)/(sqfPart n:V))*(((Δ (sfPart n):V)^((3:V)/2))*(ρ (sfPart n):V)/(sfPart n:V)):=by
     refine sls fun n hn=>?_
     obtain ⟨hmul,hcop,hm_mem,hs_mem⟩:=hfact n hn
     have hm1:1<=sfPart n:=(mI.mp (mf.mp hm_mem).1).1
     have hs1:1<=sqfPart n:=(mI.mp (mf.mp hs_mem).1).1
     have hΔ_le:(Δ n:V)^((3:V)/2)<=(Δ (sfPart n):V)^((3:V)/2)*((sqfPart n).divisors.card:V)^((3:V)/2):=by
      have hΔ_nat:Δ n<=Δ (sfPart n)*(sqfPart n).divisors.card:=by
       conv_lhs=>rw [hmul]
       exact hΔ_mul (sfPart n) (sqfPart n) hm1 hs1
      rw [<-mul_rpow (cn _) (cn _),<-ncm]
      exact rle (cn _) (by exact_mod_cast hΔ_nat) (by norm_num)
     have hρ_eq:(ρ n:V)=(ρ (sfPart n):V)*(ρ (sqfPart n):V):=by
      conv_lhs=>rw [hmul]
      rw [hρ_mult _ _ hcop,ncm]
     have hn_eq:(n:V)=(sfPart n:V)*(sqfPart n:V):=by exact_mod_cast hmul
     rw [hρ_eq,hn_eq]
     have hstep:=ddr
      (mlr hΔ_le (mn (cn (ρ (sfPart n))) (cn (ρ (sqfPart n)))))
      (mn (cn (sfPart n)) (cn (sqfPart n)))
     exact hstep.trans_eq (by rw [<-mul_div_mul_comm,mCm (sqfPart n:V)];congr 1;ring)
   _=∑ z∈(Icc 1 ⌊x⌋₊).image ψ,(((z.1.divisors.card:V)^((3:V)/2))*(ρ z.1:V)/(z.1:V))*(((Δ z.2:V)^((3:V)/2))*(ρ z.2:V)/(z.2:V)):=(sum_image (f:=fun z:ℕ × ℕ =>
      (((z.1.divisors.card:V)^((3:V)/2))*(ρ z.1:V)/(z.1:V)) *
      (((Δ z.2:V)^((3:V)/2))*(ρ z.2:V)/(z.2:V))) hψ_inj).symm
   _<=∑ z∈((Icc 1 ⌊x⌋₊).filter IsSqf) ×ˢ ((Icc 1 ⌊x⌋₊).filter Squarefree),(((z.1.divisors.card:V)^((3:V)/2))*(ρ z.1:V)/(z.1:V))*(((Δ z.2:V)^((3:V)/2))*(ρ z.2:V)/(z.2:V)):=sln (image_subset_iff.mpr hψ_mem) fun _ _ _ =>
      mn
       (dn (mn (rn (cn _) _) (cn _)) (cn _))
       (dn (mn (rn (cn _) _) (cn _)) (cn _))
   _=∑ i∈(Icc 1 ⌊x⌋₊).filter IsSqf,∑ j∈(Icc 1 ⌊x⌋₊).filter Squarefree,(((i.divisors.card:V)^((3:V)/2))*(ρ i:V)/(i:V))*(((Δ j:V)^((3:V)/2))*(ρ j:V)/(j:V)):=sum_product ..
 calc
  ∑ n∈Icc 1 ⌊x⌋₊,((Δ n:V)^((3:V)/2))*(ρ n:V)/(n:V)
   <= (∑ s∈(Icc 1 ⌊x⌋₊).filter IsSqf,((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))*(∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((Δ m:V)^((3:V)/2))*(ρ m:V)/(m:V)):=hprod_bound
  _<=exp (144*(C_pow:V))*(C_sqf_bound*(log x)^γ):=mLm (z11 hρ1 hρ_mult hρ_pp hinv_sq ⌊x⌋₊) hsqf_sum
     (sN fun _ _=>by positivity) (exp_pos _).le
  _=C_total*(log x)^γ:=by dsimp [C_total];ring
end
section
open scoped BigOperators Classical ArithmeticFunction.Moebius
open Finset Real
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
open _root_.ArithmeticFunction hiding log
lemma z119 (k:ℕ):k<=2^k:=(nL2 (n:=k)).le
lemma z9 {m:ℕ} (hm:m ≠ 0):m.divisors.card=∏ p∈m.primeFactors,(m.factorization p+1):=by
 have h1:=(npff hm).symm
 conv_lhs=>rw [<-h1]
 have hprod:∀ (T:Finset ℕ),(∀ p∈T,p.Prime)->(∏ p∈T,p^(m.factorization p)).divisors.card=∏ p∈T,(m.factorization p+1):=by
  intro T hT
  induction T using Finset.induction_on with
  | empty=>simp
  | insert a T ha ih =>
   have hcop:Nat.Coprime (a^m.factorization a) (∏ b∈T,b^m.factorization b):=by
    refine nCr fun b hb =>
     ((ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr (fun h=>ha (h ▸ hb))).pow _ _
   rw [pIn ha,pIn ha,Nat.Coprime.divisors_mul hcop,card_map,card_attach,card_product,Nat.divisors_prime_pow (hT a (miS _ _)),card_map,card_range,ih (fun b hb=>hT b (miO hb))]
 exact hprod m.primeFactors fun p hp=>ppf hp
private lemma z84 {ι:Type*} {s:Finset ι} {f:ι->ℕ} {m:ℕ} (hs:s.Nonempty) (h:∀ i∈s,m < f i):m^s.card < ∏ i∈s,f i:=by
 induction s using Finset.induction_on with
 | empty=>exact (Finset.not_nonempty_empty hs).elim
 | insert a T ha ih =>
  rw [Finset.card_insert_of_notMem ha,pIn ha,_root_.pow_succ']
  by_cases hT:T.Nonempty
  .
   have h1:m < f a:=h a (miS _ _)
   have h2:m^T.card < ∏ i∈T,f i:=ih hT fun i hi=>h i (miO hi)
   exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
  .
   rw [fNe.mp hT]
   simpa using h a (miS _ _)
lemma z37 {m k:ℕ} (hm:1<=m) (hk:1<=k) (S:Finset ℕ) (_hS_prime:∀ p∈S,p.Prime) (hS_dvd:(∏ p∈S,p) ∣ m) (hS_le:∀ p∈S,p^k<=m):∃ L:List (Finset ℕ),L.length<=2*k - 1/\(∀ B∈L,B ⊆ S/\(∏ p∈B,p)^k<=m)/\(∀ p∈S,∃ B∈L,p∈B)/\L.Pairwise Disjoint:=by
 let Valid:List (Finset ℕ)->Prop:=fun L =>
  (∀ B∈L,B ⊆ S/\(∏ p∈B,p)^k<=m)/\(∀ p∈S,∃ B∈L,p∈B)/\L.Pairwise Disjoint
 have hex:∃ t:ℕ,∃ L:List (Finset ℕ),L.length=t/\Valid L:=by
  refine ⟨S.toList.length,S.toList.map (fun p=>({p}:Finset ℕ)),List.length_map _,?_,?_,?_⟩
  .
   intro B hB
   obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hB
   have hpS:p∈S:=Finset.mem_toList.mp hp
   refine ⟨Finset.singleton_subset_iff.mpr hpS,?_⟩
   simpa using hS_le p hpS
  .
   intro p hp
   exact ⟨{p},List.mem_map.mpr ⟨p,Finset.mem_toList.mpr hp,rfl⟩,Finset.mem_singleton_self p⟩
  .
   rw [List.pairwise_map]
   exact (Finset.nodup_toList S).imp fun h=>Finset.disjoint_singleton.mpr h
 let t₀:=Nat.find hex
 obtain ⟨L,hL_len,hL_valid⟩:=Nat.find_spec hex
 have hmerge_gt:∀ (i j:ℕ) (hi:i < L.length) (hj:j < L.length),i < j->m < ((∏ p∈L[i],p)*(∏ p∈L[j],p))^k:=by
  intro i j hi hj hij
  by_contra hle
  push Not at hle
  let B_ij:Finset ℕ:=L[i] ∪ L[j]
  have hdisj_ij:Disjoint L[i] L[j]:=List.pairwise_iff_getElem.mp hL_valid.2.2 i j hi hj hij
  have hprod_ij:∏ p∈B_ij,p=(∏ p∈L[i],p)*(∏ p∈L[j],p):=Finset.prod_union hdisj_ij
  let idxs:List ℕ:=(List.range L.length).filter (fun idx=>idx ≠ i/\idx ≠ j)
  let L':List (Finset ℕ):=B_ij :: idxs.pmap (fun idx h=>L[idx]'h)
   (fun idx h=>List.mem_range.mp (List.mem_filter.mp h).1)
  have hL'_mem:∀ B∈L',B=B_ij\/∃ r:ℕ,∃ hr:r < L.length,r ≠ i/\r ≠ j/\B=L[r]'hr:=by
   intro B hB
   rcases List.mem_cons.mp hB with rfl | htail
   . exact Or.inl rfl
   .
    right
    obtain ⟨r,hr_mem,rfl⟩:=List.mem_pmap.mp htail
    have hr_f:=List.mem_filter.mp hr_mem
    have hr_lt:=List.mem_range.mp hr_f.1
    have hne_i:r ≠ i:=(decide_eq_true_iff.mp hr_f.2).1
    have hne_j:r ≠ j:=(decide_eq_true_iff.mp hr_f.2).2
    exact ⟨r,hr_lt,hne_i,hne_j,rfl⟩
  have hL'_valid:Valid L':=by
   refine ⟨?_,?_,?_⟩
   .
    intro B hB
    rcases hL'_mem B hB with rfl | ⟨r,hr,_,_,rfl⟩
    .
     refine ⟨Finset.union_subset (hL_valid.1 L[i] (List.getElem_mem hi)).1
      (hL_valid.1 L[j] (List.getElem_mem hj)).1,?_⟩
     rwa [hprod_ij]
    . exact hL_valid.1 _ (List.getElem_mem hr)
   .
    intro p hp
    obtain ⟨B,hBL,hpB⟩:=hL_valid.2.1 p hp
    obtain ⟨r,hr,rfl⟩:=List.getElem_of_mem hBL
    by_cases hri:r=i
    . subst hri;exact ⟨B_ij,lMs,Finset.mem_union_left _ hpB⟩
    .
     by_cases hrj:r=j
     . subst hrj;exact ⟨B_ij,lMs,Finset.mem_union_right _ hpB⟩
     .
      refine ⟨L[r]'hr,lMo _ ?_,hpB⟩
      refine List.mem_pmap.mpr ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr hr,?_⟩,rfl⟩
      simp [hri,hrj]
   .
    refine List.pairwise_cons.mpr ⟨?_,?_⟩
    .
     intro B hB
     obtain ⟨r,hr_mem,rfl⟩:=List.mem_pmap.mp hB
     have hr_f:=List.mem_filter.mp hr_mem
     have hr_lt:=List.mem_range.mp hr_f.1
     have hne_i:r ≠ i:=(decide_eq_true_iff.mp hr_f.2).1
     have hne_j:r ≠ j:=(decide_eq_true_iff.mp hr_f.2).2
     have hdi:Disjoint L[i] L[r]:=by
      rcases lt_or_gt_of_ne hne_i with h | h
      . exact (List.pairwise_iff_getElem.mp hL_valid.2.2 r i hr_lt hi h).symm
      . exact List.pairwise_iff_getElem.mp hL_valid.2.2 i r hi hr_lt h
     have hdj:Disjoint L[j] L[r]:=by
      rcases lt_or_gt_of_ne hne_j with h | h
      . exact (List.pairwise_iff_getElem.mp hL_valid.2.2 r j hr_lt hj h).symm
      . exact List.pairwise_iff_getElem.mp hL_valid.2.2 j r hj hr_lt h
     exact Finset.disjoint_union_left.mpr ⟨hdi,hdj⟩
    .
     rw [List.pairwise_iff_getElem]
     intro a b ha hb hab
     simp only [List.length_pmap] at ha hb
     rw [List.getElem_pmap,List.getElem_pmap]
     have hidxs_sorted:idxs.Pairwise (· < ·):=List.Pairwise.filter _ List.pairwise_lt_range
     have hlt:=List.pairwise_iff_getElem.mp hidxs_sorted a b ha hb hab
     exact List.pairwise_iff_getElem.mp hL_valid.2.2 _ _ _ _ hlt
  have hL'_len:L'.length < t₀:=by
   dsimp [t₀]
   rw [<-hL_len]
   have hcard_idxs:idxs.length<=L.length - 2:=by
    dsimp [idxs]
    have hnodup:(List.range L.length).Nodup:=List.nodup_range
    have hnodup_f:((List.range L.length).filter (fun idx=>decide (idx ≠ i/\idx ≠ j))).Nodup:=hnodup.filter _
    rw [<-List.toFinset_card_of_nodup hnodup_f]
    have hsub:((List.range L.length).filter (fun idx=>decide (idx ≠ i/\idx ≠ j))).toFinset ⊆
      ((range L.length).erase i).erase j:=by
     intro r hr
     simp only [List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,mem_erase,mR] at hr ⊢
     exact ⟨hr.2.2,hr.2.1,hr.1⟩
    refine (cLc hsub).trans ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.ne',mR.mpr hj⟩),card_erase_of_mem (mR.mpr hi),card_range]
    omega
   dsimp [L']
   rw [List.length_pmap]
   omega
  exact Nat.find_min hex hL'_len ⟨L',rfl,hL'_valid⟩
 have hlen_le:L.length<=2*k - 1:=by
  by_contra hgt
  have h2k:2*k<=L.length:=by omega
  let g:ℕ->Finset ℕ:=fun r=>if h:r < L.length then L[r]'h else ∅
  have hg_eq:∀ r:ℕ,(hr:r < L.length)->g r=L[r]'hr:=fun r hr=>dif_pos hr
  have hpair:∀ j∈range k,m < ((∏ p∈g (2*j),p)*(∏ p∈g (2*j+1),p))^k:=by
   intro j hj
   rw [mR] at hj
   have h1:2*j < L.length:=by omega
   have h2:2*j+1 < L.length:=by omega
   rw [hg_eq (2*j) h1,hg_eq (2*j+1) h2]
   exact hmerge_gt (2*j) (2*j+1) h1 h2 (by omega)
  have hprod_pairs:m^k < ∏ j∈range k,((∏ p∈g (2*j),p)*(∏ p∈g (2*j+1),p))^k:=by
   have hlt:=z84 (s:=range k)
    (f:=fun j=>((∏ p∈g (2*j),p)*(∏ p∈g (2*j+1),p))^k)
    ⟨0,mR.mpr hk⟩ hpair
   rwa [card_range] at hlt
  have hpair_prod:∀ n:ℕ,(∏ j∈range n,((∏ p∈g (2*j),p)*(∏ p∈g (2*j+1),p)))=∏ r∈range (2*n),∏ p∈g r,p:=by
   intro n
   induction n with
   | zero=>simp
   | succ n ih =>
    rw [Finset.prod_range_succ,ih,show 2*(n+1)=(2*n+1)+1 by ring,Finset.prod_range_succ,Finset.prod_range_succ]
    ring
  have hprod_gt:m^k < (∏ r∈range (2*k),∏ p∈g r,p)^k:=by
   rw [<-hpair_prod k,<-prod_pow]
   exact hprod_pairs
  let U:Finset ℕ:=(range (2*k)).biUnion g
  have hU_sub:U ⊆ S:=by
   intro p hp
   rw [Finset.mem_biUnion] at hp
   obtain ⟨r,hr,hpr⟩:=hp
   have hr_lt:r < L.length:=by rw [mR] at hr;omega
   rw [hg_eq r hr_lt] at hpr
   exact (hL_valid.1 _ (List.getElem_mem hr_lt)).1 hpr
  have hU_disj:Set.PairwiseDisjoint (range (2*k):Set ℕ) g:=by
   intro a ha b hb hne
   have ha_lt:a < L.length:=by rw [mem_coe,mR] at ha;omega
   have hb_lt:b < L.length:=by rw [mem_coe,mR] at hb;omega
   dsimp only [Function.onFun]
   rw [hg_eq a ha_lt,hg_eq b hb_lt]
   rcases lt_or_gt_of_ne hne with hlt | hgt'
   . exact List.pairwise_iff_getElem.mp hL_valid.2.2 a b ha_lt hb_lt hlt
   . exact (List.pairwise_iff_getElem.mp hL_valid.2.2 b a hb_lt ha_lt hgt').symm
  have hU_prod:∏ p∈U,p=∏ r∈range (2*k),∏ p∈g r,p:=Finset.prod_biUnion hU_disj
  have hprod_le_m:(∏ p∈U,p)<=m :=
   nld (by omega) ((pDp U S id hU_sub).trans hS_dvd)
  have hpow_le:(∏ p∈U,p)^k<=m^k:=npl hprod_le_m k
  rw [hU_prod] at hpow_le
  omega
 exact ⟨L,hlen_le,hL_valid⟩
theorem z94 {m k s:ℕ} (hm:1<=m) (hk:1<=k) (_hs:1<=s):(m.divisors.card)^s<=k^((k - 1)*s)*∑ d∈m.divisors.filter (fun d=>d^k<=m),(d.divisors.card)^((2*k^2+1)*s):=by
 have hm0:m ≠ 0:=by omega
 let P_hi:=m.primeFactors.filter (fun p=>k<=m.factorization p)
 let P_lo:=m.primeFactors.filter (fun p=>¬ k<=m.factorization p)
 let P_small:=P_lo.filter (fun p=>p^k<=m)
 let P_large:=P_lo.filter (fun p=>¬ p^k<=m)
 have htau_split:m.divisors.card=(∏ p∈P_hi,(m.factorization p+1))*(∏ p∈P_small,(m.factorization p+1))*(∏ p∈P_large,(m.factorization p+1)):=by
  rw [z9 hm0,<-pFm m.primeFactors (fun p=>k<=m.factorization p),
   <- pFm P_lo (fun p=>p^k<=m),mul_assoc]
 let d₀:ℕ:=∏ p∈P_hi,p^(m.factorization p/k)
 have hd₀_pow_dvd:d₀^k ∣ m:=by
  rw [npff hm0,<-prod_pow]
  refine dTr (Finset.prod_dvd_prod_of_dvd (f:=fun p=>(p^(m.factorization p/k))^k) (g:=fun p=>p^m.factorization p) fun p _=>?_)
   (pDp P_hi m.primeFactors (fun p=>p^m.factorization p) (fsF _ _))
  rw [<-pow_mul]
  exact pow_dvd_pow p (Nat.div_mul_le_self (m.factorization p) k)
 have hd₀_dvd:d₀ ∣ m:=dTr (dvd_pow_self d₀ (by omega)) hd₀_pow_dvd
 have hd₀_k_le:d₀^k<=m:=nld (by omega) hd₀_pow_dvd
 have hPhi_le:(∏ p∈P_hi,(m.factorization p+1))<=(d₀.divisors.card)^(k+1):=by
  have hd₀_tau:d₀.divisors.card=∏ p∈P_hi,(m.factorization p/k+1):=by
   have hprod:∀ (T:Finset ℕ),(∀ p∈T,p.Prime)->(∏ p∈T,p^(m.factorization p/k)).divisors.card=∏ p∈T,(m.factorization p/k+1):=by
    intro T hT
    induction T using Finset.induction_on with
    | empty=>simp
    | insert a T ha ih =>
     have hcop:Nat.Coprime (a^(m.factorization a/k)) (∏ b∈T,b^(m.factorization b/k)):=by
      refine nCr fun b hb =>
       ((ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr (fun h=>ha (h ▸ hb))).pow _ _
     rw [pIn ha,pIn ha,Nat.Coprime.divisors_mul hcop,card_map,card_attach,card_product,Nat.divisors_prime_pow (hT a (miS _ _)),card_map,card_range,ih (fun b hb=>hT b (miO hb))]
   exact hprod P_hi fun p hp=>ppf (mf.mp hp).1
  rw [hd₀_tau,<-prod_pow]
  refine Finset.prod_le_prod' fun p hp=>?_
  have hv:k<=m.factorization p:=(mf.mp hp).2
  let b:=m.factorization p/k
  have hb1:1<=b:=Nat.div_pos hv hk
  have h1:m.factorization p+1<=k*(b+1):=by
   have hdm:=Nat.div_add_mod (m.factorization p) k
   have hmod:=Nat.mod_lt (m.factorization p) hk
   dsimp [b];nlinarith
  have h2:k<=(b+1)^k:=(z119 k).trans (npl (by omega) k)
  calc
   m.factorization p+1<=k*(b+1):=h1
   _<=(b+1)^k*(b+1):=Nat.mul_le_mul_right _ h2
   _=(b+1)^(k+1):=by rw [pow_succ]
 have hPlarge_le:(∏ p∈P_large,(m.factorization p+1))<=k^(k - 1):=by
  have hcard_le:P_large.card<=k - 1:=by
   by_contra hgt
   have hk_le:k<=P_large.card:=by omega
   have hprod_gt:m^k < (∏ p∈P_large,p)^k:=by
    rw [<-prod_pow]
    calc
     m^k<=m^P_large.card:=npr hm hk_le
     _ < ∏ p∈P_large,p^k :=
       z84 (Finset.card_pos.mp (by omega)) fun p hp=>by
        have:=(mf.mp hp).2;omega
   have hprod_dvd:(∏ p∈P_large,p) ∣ m:=(pDp P_large m.primeFactors id (fun p hp=>(mf.mp (mf.mp hp).1).1)).trans (Nat.prod_primeFactors_dvd m)
   have hle:(∏ p∈P_large,p)^k<=m^k:=npl (nld (by omega) hprod_dvd) k
   omega
  calc
   ∏ p∈P_large,(m.factorization p+1)
    <= ∏ _p∈P_large,k:=Finset.prod_le_prod' fun p hp=>by
     have:=(mf.mp (mf.mp hp).1).2;omega
   _=k^P_large.card:=pCt _
   _<=k^(k - 1):=npr hk hcard_le
 have hPsmall_dvd:(∏ p∈P_small,p) ∣ m:=(pDp P_small m.primeFactors id (fun p hp=>(mf.mp (mf.mp hp).1).1)).trans (Nat.prod_primeFactors_dvd m)
 obtain ⟨L,hL_len,hL_sub,hL_cov,hL_disj⟩:=z37 hm hk P_small
  (fun p hp=>ppf (mf.mp (mf.mp hp).1).1)
  hPsmall_dvd (fun p hp=>(mf.mp hp).2)
 let blockProd:Finset ℕ->ℕ:=fun B=>∏ p∈B,p
 have hB_tau:∀ B∈L,(∏ p∈B,(m.factorization p+1))<=(blockProd B).divisors.card^k:=by
  intro B hB
  have hB_sub:B ⊆ P_small:=(hL_sub B hB).1
  have hB_sqf:Squarefree (blockProd B):=by
   dsimp [blockProd]
   have hpr:∀ p∈B,p.Prime:=fun p hp =>
    ppf (mf.mp (mf.mp (hB_sub hp)).1).1
   clear hB_sub hB hL_sub hL_cov hL_disj
   induction B using Finset.induction_on with
   | empty=>simp
   | insert a T ha ih =>
    rw [pIn ha,Nat.squarefree_mul_iff]
    exact ⟨nCr fun b hb =>
     (ncpr (hpr a (miS _ _)) (hpr b (miO hb))).mpr
      (fun h=>ha (h ▸ hb)),(hpr a (miS _ _)).squarefree,
     ih (fun b hb=>hpr b (miO hb))⟩
  have hB_card:(blockProd B).divisors.card=2^B.card:=by
   dsimp [blockProd]
   have hpr:∀ p∈B,p.Prime:=fun p hp =>
    ppf (mf.mp (mf.mp (hB_sub hp)).1).1
   clear hB_sqf hB_sub hB hL_sub hL_cov hL_disj
   induction B using Finset.induction_on with
   | empty=>simp
   | insert a T ha ih =>
    have hcop:Nat.Coprime a (∏ b∈T,b):=nCr fun b hb =>
      (ncpr (hpr a (miS _ _)) (hpr b (miO hb))).mpr
       (fun h=>ha (h ▸ hb))
    rw [pIn ha,Nat.Coprime.divisors_mul hcop,card_map,card_attach,card_product,(hpr a (miS _ _)).divisors,Finset.card_pair (hpr a (miS _ _)).one_lt.ne,ih (fun b hb=>hpr b (miO hb)),Finset.card_insert_of_notMem ha,_root_.pow_succ']
  rw [hB_card,<-pow_mul,mCm B.card k,pow_mul]
  calc
   ∏ p∈B,(m.factorization p+1)
    <= ∏ _p∈B,k:=Finset.prod_le_prod' fun p hp=>by
     have:=(mf.mp (mf.mp (hB_sub hp)).1).2;omega
   _=k^B.card:=pCt _
   _<=(2^k)^B.card:=npl (z119 k) _
 have hPsmall_le:(∏ p∈P_small,(m.factorization p+1))<=(L.map (fun B=>(blockProd B).divisors.card^k)).prod:=by
  have hU_eq:P_small=L.foldr (· ∪ ·) ∅:=by
   have hmem_fold_of:∀ (M:List (Finset ℕ)) (p B:ℕ->Prop),True:=fun _ _ _=>trivial
   have h1:∀ (M:List (Finset ℕ)) {p:ℕ} {B:Finset ℕ},B∈M->p∈B->p∈M.foldr (· ∪ ·) ∅:=by
    intro M p B hBM hpB
    induction M with
    | nil=>cases hBM
    | cons hd tl ih =>
     rcases List.mem_cons.mp hBM with rfl | htl
     . exact Finset.mem_union_left _ hpB
     . exact Finset.mem_union_right _ (ih htl)
   have h2:∀ (M:List (Finset ℕ)) {p:ℕ},(∀ B∈M,B ⊆ P_small)->p∈M.foldr (· ∪ ·) ∅->p∈P_small:=by
    intro M p hM hp
    induction M with
    | nil=>simp at hp
    | cons hd tl ih =>
     rcases mem_union.mp hp with h1' | h2'
     . exact hM hd lMs h1'
     . exact ih (fun B hB=>hM B (lMo _ hB)) h2'
   ext p;constructor
   .
    intro hp
    obtain ⟨B,hBL,hpB⟩:=hL_cov p hp
    exact h1 L hBL hpB
   .
    intro hp
    exact h2 L (fun B hB=>(hL_sub B hB).1) hp
  have hprod_fold:∀ (M:List (Finset ℕ)),M.Pairwise Disjoint->(∏ p∈M.foldr (· ∪ ·) ∅,(m.factorization p+1))=(M.map (fun B=>∏ p∈B,(m.factorization p+1))).prod:=by
   intro M hM
   induction M with
   | nil=>simp
   | cons hd tl ih =>
    obtain ⟨hdisj_hd,hdisj_tl⟩:=List.pairwise_cons.mp hM
    have hdisj_fold:∀ (N:List (Finset ℕ)),(∀ b∈N,Disjoint hd b)->Disjoint hd (N.foldr (· ∪ ·) ∅):=by
     intro N hN
     induction N with
     | nil=>simp
     | cons a bs ihb =>
      exact Finset.disjoint_union_right.mpr
       ⟨hN a lMs,ihb fun b hb=>hN b (lMo _ hb)⟩
    have hdisj_u:Disjoint hd (tl.foldr (· ∪ ·) ∅):=hdisj_fold tl hdisj_hd
    simp only [List.foldr_cons,List.map_cons,List.prod_cons,Finset.prod_union hdisj_u,ih hdisj_tl]
  rw [hU_eq,hprod_fold L hL_disj]
  have hlist_le:∀ (M:List (Finset ℕ)),(∀ B∈M,(∏ p∈B,(m.factorization p+1))<=(blockProd B).divisors.card^k)->(M.map (fun B=>∏ p∈B,(m.factorization p+1))).prod<=(M.map (fun B=>(blockProd B).divisors.card^k)).prod:=by
   intro M hM
   induction M with
   | nil=>simp
   | cons hd tl ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (hM hd lMs) (ih fun B hB=>hM B (lMo _ hB))
  exact hlist_le L hB_tau
 let D:Finset ℕ:=insert d₀ (L.toFinset.image blockProd)
 have hD_sub:D ⊆ m.divisors.filter (fun d=>d^k<=m):=by
  intro d hd
  rcases mem_insert.mp hd with rfl | hmem
  . exact mf.mpr ⟨nmd.mpr ⟨hd₀_dvd,hm0⟩,hd₀_k_le⟩
  .
   obtain ⟨B,hB,rfl⟩:=mem_image.mp hmem
   have hBL:B∈L:=List.mem_toFinset.mp hB
   have hsub:=(hL_sub B hBL).1
   have hdvd:blockProd B ∣ m:=(pDp B P_small id hsub).trans hPsmall_dvd
   exact mf.mpr ⟨nmd.mpr ⟨hdvd,hm0⟩,(hL_sub B hBL).2⟩
 obtain ⟨d_star,hd_star_mem,hd_star_max⟩:=exists_max_image D (fun d=>d.divisors.card) ⟨d₀,miS _ _⟩
 have hτ_star_ge1:1<=d_star.divisors.card:=by
  have hd_pos:0 < d_star:=nPD (mf.mp (hD_sub hd_star_mem)).1
  exact Finset.card_pos.mpr ⟨1,nom.mpr hd_pos.ne'⟩
 have hlist_pow:(L.map (fun B=>(blockProd B).divisors.card^k)).prod<=(d_star.divisors.card^k)^L.length:=by
  have haux:∀ (M:List (Finset ℕ)),(∀ B∈M,(blockProd B).divisors.card<=d_star.divisors.card)->(M.map (fun B=>(blockProd B).divisors.card^k)).prod<=(d_star.divisors.card^k)^M.length:=by
   intro M hM
   induction M with
   | nil=>simp
   | cons hd tl ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,_root_.pow_succ']
    exact Nat.mul_le_mul (npl (hM hd lMs) k)
     (ih fun B hB=>hM B (lMo _ hB))
  exact haux L fun B hB=>hd_star_max (blockProd B)
   (miO (mem_image.mpr ⟨B,List.mem_toFinset.mpr hB,rfl⟩))
 have htau_bound:m.divisors.card<=k^(k - 1)*d_star.divisors.card^(2*k^2+1):=by
  have hd₀_le:d₀.divisors.card<=d_star.divisors.card:=hd_star_max d₀ (miS _ _)
  calc
   m.divisors.card
    = (∏ p∈P_hi,(m.factorization p+1))*(∏ p∈P_small,(m.factorization p+1))*(∏ p∈P_large,(m.factorization p+1)):=htau_split
   _<=(d_star.divisors.card^(k+1))*((d_star.divisors.card^k)^L.length)*k^(k - 1):=Nat.mul_le_mul (Nat.mul_le_mul (hPhi_le.trans (npl hd₀_le _)) (hPsmall_le.trans hlist_pow)) hPlarge_le
   _=k^(k - 1)*d_star.divisors.card^((k+1)+k*L.length):=by
     rw [<-pow_mul,<-pow_add];ring
   _<=k^(k - 1)*d_star.divisors.card^(2*k^2+1):=by
     refine nML _ (npr hτ_star_ge1 ?_)
     have h1:k*L.length<=k*(2*k - 1):=nML k hL_len
     have h2:k*(2*k - 1)+k=2*k^2:=by
      have:1<=2*k:=by omega
      zify [this];ring
     omega
 calc
  (m.divisors.card)^s
   <= (k^(k - 1)*d_star.divisors.card^(2*k^2+1))^s:=npl htau_bound s
  _=k^((k - 1)*s)*d_star.divisors.card^((2*k^2+1)*s):=by
    rw [mul_pow,<-pow_mul,<-pow_mul]
  _<=k^((k - 1)*s)*∑ d∈m.divisors.filter (fun d=>d^k<=m),(d.divisors.card)^((2*k^2+1)*s):=nML _ (Finset.single_le_sum (f:=fun d=>(d.divisors.card)^((2*k^2+1)*s)) (fun _ _=>Nat.zero_le _) (hD_sub hd_star_mem))
lemma z8 (M:ℕ):∃ C_M:V,0 < C_M/\∀ k:ℕ,((k+1:ℕ):V)^M<=C_M*(3/2:V)^k:=by
 let α:V:=log (3/2)
 have hα_pos:0 < α:=lpos (by norm_num)
 by_cases hM0:M=0
 .
  subst hM0;refine ⟨1,zero_lt_one,fun k=>?_⟩
  simp;exact one_le_pow₀ (by norm_num)
 have hM_pos:(0:V) < (M:V):=by exact_mod_cast (by omega:0 < M)
 let C_M:V:=(3/2:V)*((M:V)/α)^M
 refine ⟨C_M,by dsimp [C_M];positivity,fun k=>?_⟩
 have h1:α*((k+1:ℕ):V)/(M:V)<=exp (α*((k+1:ℕ):V)/(M:V)):=by
  linarith [a1e (α*((k+1:ℕ):V)/(M:V))]
 have hpow:=pL (by positivity) h1 M
 rw [<-exp_nat_mul] at hpow
 have hexp_eq:(M:V)*(α*((k+1:ℕ):V)/(M:V))=α*((k+1:ℕ):V):=by
  field_simp [hM_pos.ne']
 rw [hexp_eq] at hpow
 have hexp_32:exp (α*((k+1:ℕ):V))=(3/2:V)*(3/2:V)^k:=by
  dsimp [α]
  rw [show log (3/2)*((k+1:ℕ):V)=log (3/2)+log (3/2)*(k:V) by push_cast;ring,exp_add,exp_log (by norm_num),<-rpd (by norm_num:(0:V) < 3/2),rnc]
 rw [hexp_32,div_pow,mul_pow] at hpow
 have hmul:=mll hpow (show 0<=((M:V)/α)^M by positivity)
 have hlhs:((M:V)/α)^M*(α^M*((k+1:ℕ):V)^M/(M:V)^M)=((k+1:ℕ):V)^M:=by
  rw [div_pow];field_simp [hα_pos.ne',hM_pos.ne']
 rw [hlhs] at hmul
 dsimp [C_M];linarith
lemma z29 {ρ:ℕ->ℕ} {C_pow M:ℕ} (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (hinv_rpow32:∀ N:ℕ,(∑ n∈Icc 2 N,(1:V)/(n:V)^((3:V)/2))<=2):∃ C_tail:V,0 < C_tail/\∀ (Pset:Finset ℕ),(∀ p∈Pset,p.Prime)->∀ {N:ℕ},(∀ p∈Pset,p<=N)->∀ {α:V},0<=α->α<=1/4->∀ (S:Finset ℕ),S ⊆ Icc 1 N->(∀ d∈S,∀ p∈d.primeFactors,p∈Pset)->(∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))<=C_tail*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)):=by
 obtain ⟨C_M,hCM_pos,hCM⟩:=z8 M
 have hratio:(3/2:V)/(2:V)^((3:V)/4)<=9/10:=by
  rw [div_le_iff₀ (rp (by norm_num) _)]
  have h4:((5:V)/3)^4<=8:=by norm_num
  have hpow:(5:V)/3<=(2:V)^((3:V)/4):=by
   have h:=rle (by positivity) h4 (show (0:V)<=1/4 by norm_num)
   rw [<-rnc,<-rmul (by positivity)] at h
   norm_num at h
   have h8:(8:V)^((1:V)/4)=(2:V)^((3:V)/4):=by
    rw [show (8:V)=(2:V)^(3:ℕ) by norm_num,<-rnc,<-rmul (by norm_num)]
    norm_num
   rwa [h8] at h
  linarith
 let C_2:V:=25*C_M*(C_pow:V)
 refine ⟨exp (2*C_2),exp_pos _,?_⟩
 intro Pset hP_prime N hP_le α hα0 hα14 S hS_Icc hS_pf
 let Kset:ℕ->Finset ℕ:=fun _=>range (N+1)
 have htau_mult:∀ a b:ℕ,Nat.Coprime a b->(a*b).divisors.card=a.divisors.card*b.divisors.card :=
  fun a b hcop=>by rw [Nat.Coprime.divisors_mul hcop,card_map,card_attach,card_product]
 have htau_pp:∀ p k:ℕ,p.Prime->(p^k).divisors.card=k+1:=fun p k hp=>by
  rw [Nat.divisors_prime_pow hp,card_map,card_range]
 have hprod_ge:(∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))<=∏ p∈Pset,∑ k∈Kset p,(((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α):=by
  refine z46
   (f:=fun d=>((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))
   (by simp [hρ1])
   (fun a b hcop=>by
    rw [htau_mult a b hcop,hρ_mult a b hcop,ncm,ncm,ncm,mul_pow,mul_rpow (cn _) (cn _),<-mul_div_mul_comm]
    congr 1;ring)
   (fun d=>dn (mn (pNn (cn _) _) (cn _)) (rn (cn _) _))
   Pset hP_prime Kset S
   (fun d hd=>(mI.mp (hS_Icc hd)).1)
   hS_pf
   (fun d hd p hp=>by
    have hd1:=(mI.mp (hS_Icc hd)).1
    have hdN:=(mI.mp (hS_Icc hd)).2
    have hpr:=hP_prime p hp
    dsimp [Kset];rw [mR]
    by_cases hdvd:p ∣ d
    .
     have hpow:p^d.factorization p<=d:=nld (by omega) (Nat.ordProj_dvd d p)
     have hk_le:d.factorization p<=p^d.factorization p:=(nL2).le.trans (npl hpr.two_le _)
     omega
    . rw [fEz hdvd];omega)
 have hfactor:∀ p∈Pset,(∑ k∈Kset p,(((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α))<=exp ((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2)):=by
  intro p hp
  have hpr:=hP_prime p hp
  have hp_pos:(0:V) < (p:V):=by exact_mod_cast hpr.pos
  suffices h:(∑ k∈Kset p,(((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α))<=1+((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2)) by
   exact h.trans (by linarith [a1e ((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2))])
  dsimp [Kset]
  by_cases hN0:N=0
  . subst hN0;simp [hρ1];positivity
  have hsplit:range (N+1)=insert 0 (insert 1 ((range (N+1)).filter (fun k=>2<=k))):=by
   ext k;simp only [mR,mem_insert,mf];omega
  rw [hsplit,sum_insert (by simp),sum_insert (by simp)]
  have h0:(((p^0).divisors.card:V)^M)*(ρ (p^0):V)/((p^0:ℕ):V)^(1 - α)=1:=by
   simp [hρ1]
  have h1:(((p^1).divisors.card:V)^M)*(ρ (p^1):V)/((p^1:ℕ):V)^(1 - α)=(2:V)^M*(ρ p:V)/(p:V)^(1 - α):=by
   rw [htau_pp p 1 hpr,pow_one];norm_num
  rw [h0,h1]
  refine aLa le_rfl (aLa le_rfl ?_)
  have hterm:∀ k∈(range (N+1)).filter (fun k=>2<=k),(((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α)<=((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*((9/10:V)^(k - 2)):=by
   intro k hk
   have hk2:2<=k:=(mf.mp hk).2
   rw [htau_pp p k hpr]
   have hnum:(((k+1:ℕ):V)^M)*(ρ (p^k):V)<=(C_M*(3/2:V)^k)*(C_pow:V) :=
    mLm (hCM k) (by exact_mod_cast hρ_pp p k hpr) (cn _) (by positivity)
   have hden:(p:V)^((3:V)/2)*((2:V)^((3:V)/4))^(k - 2)<=((p^k:ℕ):V)^(1 - α):=by
    rw [nCp]
    conv_rhs=>rw [<-rnc,<-rmul hp_pos.le]
    have h1':(p:V)^((k:V)*(3/4))<=(p:V)^((k:V)*(1 - α)) :=
     rlex (by exact_mod_cast hpr.one_le)
      (mll (by linarith) (cn _))
    refine lTr ?_ h1'
    have hcast:((k - 2:ℕ):V)=(k:V) - 2:=by rw [Nat.cast_sub hk2];norm_num
    have hsplit_p:(p:V)^((k:V)*(3/4))=(p:V)^((3:V)/2)*((p:V)^((3:V)/4))^(k - 2):=by
     rw [<-rnc,<-rmul hp_pos.le,<-rpa hp_pos,hcast]
     congr 1;ring
    rw [hsplit_p]
    exact mll
     (pL (by positivity) (rle (by norm_num) (by exact_mod_cast hpr.two_le) (by norm_num)) _)
     (rp hp_pos _).le
   have hpow_32:(3/2:V)^k=(9/4:V)*(3/2:V)^(k - 2):=by
    conv_lhs=>rw [show k=2+(k - 2) by omega,pow_add];norm_num
   have hfrac:(3/2:V)^(k - 2)/((2:V)^((3:V)/4))^(k - 2)<=(9/10:V)^(k - 2):=by
    rw [<-div_pow];exact pL (by positivity) hratio _
   calc
    (((k+1:ℕ):V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α)
     <= ((C_M*(3/2:V)^k)*(C_pow:V))/((p:V)^((3:V)/2)*((2:V)^((3:V)/4))^(k - 2)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _=((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*((3/2:V)^(k - 2)/((2:V)^((3:V)/4))^(k - 2)):=by rw [hpow_32];ring
    _<=((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*((9/10:V)^(k - 2)) :=
      mll hfrac (by positivity)
  calc
   ∑ k∈(range (N+1)).filter (fun k=>2<=k),
      (((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α)
    <= ∑ k∈(range (N+1)).filter (fun k=>2<=k),((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*((9/10:V)^(k - 2)):=sls hterm
   _=((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*∑ k∈(range (N+1)).filter (fun k=>2<=k),((9/10:V)^(k - 2)):=(sm _ _ _).symm
   _<=((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*10:=by
     refine mll ?_ (by positivity)
     have hinj:Set.InjOn (fun k:ℕ=>k - 2) (((range (N+1)).filter (fun k=>2<=k)):Set ℕ):=by
      intro a ha b hb h;simp only [mem_coe,mf] at ha hb
      change a - 2=b - 2 at h;omega
     rw [<-sum_image (f:=fun j=>(9/10:V)^j) hinj]
     have hsub:((range (N+1)).filter (fun k=>2<=k)).image (fun k=>k - 2) ⊆ range (N+1):=by
      intro j hj;obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
      rw [mf,mR] at hk;exact mR.mpr (by omega)
     refine (sln hsub fun _ _ _=>by positivity).trans ?_
     rw [geom_sum_eq (by norm_num:(9/10:V) ≠ 1)]
     rw [div_le_iff_of_neg (by norm_num)]
     have:(0:V)<=(9/10:V)^(N+1):=by positivity
     linarith
   _<=C_2/(p:V)^((3:V)/2):=by
     dsimp [C_2]
     rw [show (9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2)*10=(90/4*C_M*(C_pow:V))/(p:V)^((3:V)/2) by ring]
     exact ddr (by nlinarith [cn (α:=V) C_pow]) (by positivity)
 calc
  ∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α)
   <= ∏ p∈Pset,exp ((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2)) :=
    hprod_ge.trans (pLp (fun _ _=>sN fun _ _=>by positivity) hfactor)
  _=exp (∑ p∈Pset,((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2))):=(Real.exp_sum _ _).symm
  _=exp (∑ p∈Pset,C_2/(p:V)^((3:V)/2))*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)):=by
    rw [sA,exp_add,mCm,sm]
    congr 2;refine sc rfl fun _ _=>by ring
  _<=exp (2*C_2)*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)):=by
    refine mlr (eLe.mpr ?_) (exp_pos _).le
    have hsub2:Pset ⊆ Icc 2 N:=fun p hp=>mI.mpr ⟨(hP_prime p hp).two_le,hP_le p hp⟩
    calc
     ∑ p∈Pset,C_2/(p:V)^((3:V)/2)
      <= ∑ n∈Icc 2 N,C_2*(1/(n:V)^((3:V)/2)):=by
       refine (sln hsub2 fun _ _ _=>by positivity).trans_eq ?_
       refine sc rfl fun _ _=>by ring
     _=C_2*∑ n∈Icc 2 N,1/(n:V)^((3:V)/2):=(sm _ _ _).symm
     _<=C_2*2:=mll (hinv_rpow32 N) (by dsimp [C_2];positivity)
     _=2*C_2:=by ring
theorem z52 (s:BoundingSieve) {y:V} (hy:1<=y) :
  let D_y:Finset ℕ:=s.prodPrimes.divisors.filter (fun (d:ℕ)=>(d:V)<=y)
  let S:=∑ l∈D_y,s.selbergTerms l
  0 < S ∧
  s.siftedSum<=s.totalMass/S+∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|:=by
 intro D_y S
 have h1_mem:1∈D_y:=mf.mpr
  ⟨nom.mpr s.prodPrimes_ne_zero,by simpa using hy⟩
 have hst_nn:∀ l∈s.prodPrimes.divisors,0 < s.selbergTerms l:=fun l hl=>s.selbergTerms_pos (dmd hl)
 have hS_ge1:1<=S:=by
  have h1:=Finset.single_le_sum (fun l hl=>(hst_nn l (mf.mp hl).1).le) h1_mem
  have hs1:s.selbergTerms 1=1:=s.selbergTerms_isMultiplicative.map_one
  rwa [hs1] at h1
 have hS_pos:0 < S:=lTl zero_lt_one hS_ge1
 let w:ℕ->V:=fun d =>
  if d∈D_y then
   ((μ d:V)/(S*s.nu d))*∑ l∈D_y.filter (fun l=>d ∣ l),s.selbergTerms l
  else 0
 have hw1:w 1=1:=by
  dsimp [w];rw [if_pos h1_mem]
  have hfilt:D_y.filter (fun l=>1 ∣ l)=D_y:=by
   ext l;simp
  rw [hfilt,moebius_apply_one,Int.cast_one,s.nu_mult.map_one,mul_one,oDm hS_pos.ne']
 have hmain:s.mainSum (BoundingSieve.lambdaSquared w)=1/S:=by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
  have hinner:∀ l∈s.prodPrimes.divisors,(∑ d∈s.prodPrimes.divisors,if l ∣ d then s.nu d*w d else 0) =
    if l∈D_y then ((μ l:V)*s.selbergTerms l)/S else 0:=by
   intro l hl
   have hl_dvd:l ∣ s.prodPrimes:=dmd hl
   have hl_sqf:Squarefree l:=s.squarefree_of_dvd_prodPrimes hl_dvd
   have hstep1:(∑ d∈s.prodPrimes.divisors,if l ∣ d then s.nu d*w d else 0)=(1/S)*∑ d∈D_y.filter (fun d=>l ∣ d),(μ d:V)*∑ m∈D_y.filter (fun m=>d ∣ m),s.selbergTerms m:=by
    rw [sm,<-sFt]
    have hsub:D_y.filter (fun d=>l ∣ d) ⊆ s.prodPrimes.divisors.filter (fun d=>l ∣ d):=Finset.filter_subset_filter _ (fsF _ _)
    rw [<-sum_subset hsub]
    .
     refine sc rfl fun d hd=>?_
     have hdD:d∈D_y:=(mf.mp hd).1
     have hd_dvd:d ∣ s.prodPrimes:=dmd (mf.mp hdD).1
     have hnu_ne:s.nu d ≠ 0:=s.nu_ne_zero hd_dvd
     dsimp [w];rw [if_pos hdD]
     field_simp [hS_pos.ne',hnu_ne]
    .
     intro d hd hnot
     have hd_notD:d ∉ D_y:=fun hD=>hnot (mf.mpr ⟨hD,(mf.mp hd).2⟩)
     dsimp [w];rw [if_neg hd_notD,mul_zero]
   rw [hstep1]
   have hswap:(∑ d∈D_y.filter (fun d=>l ∣ d),(μ d:V)*∑ m∈D_y.filter (fun m=>d ∣ m),s.selbergTerms m)=∑ m∈D_y.filter (fun m=>l ∣ m),s.selbergTerms m*∑ d∈m.divisors.filter (fun d=>l ∣ d),(μ d:V):=by
    calc
     ∑ d∈D_y.filter (fun d=>l ∣ d),(μ d:V)*∑ m∈D_y.filter (fun m=>d ∣ m),s.selbergTerms m
      = ∑ d∈D_y.filter (fun d=>l ∣ d),∑ m∈D_y,
        if d ∣ m then (μ d:V)*s.selbergTerms m else 0:=by
       refine sc rfl fun d _=>?_
       rw [sm,<-sFt]
     _=∑ m∈D_y,∑ d∈D_y.filter (fun d=>l ∣ d),
        if d ∣ m then (μ d:V)*s.selbergTerms m else 0:=sum_comm
     _=∑ m∈D_y.filter (fun m=>l ∣ m),s.selbergTerms m*∑ d∈m.divisors.filter (fun d=>l ∣ d),(μ d:V):=by
       rw [<-sum_subset (fsF (fun m=>l ∣ m) D_y)]
       .
        refine sc rfl fun m hm=>?_
        have hmD:m∈D_y:=(mf.mp hm).1
        have hm_dvd:m ∣ s.prodPrimes:=dmd (mf.mp hmD).1
        have hm_pos:0 < m:=nPos (nZd s.prodPrimes_ne_zero hm_dvd)
        have hm_le:(m:V)<=y:=(mf.mp hmD).2
        rw [<-sFt,sm]
        refine sc ?_ fun d _=>mCm _ _
        ext d
        simp only [D_y,mf,nmd]
        constructor
        . rintro ⟨⟨⟨_,_⟩,hld⟩,hdm⟩;exact ⟨⟨hdm,hm_pos.ne'⟩,hld⟩
        .
         rintro ⟨⟨hdm,_⟩,hld⟩
         have hd_le:(d:V)<=y:=lTr (by exact_mod_cast nld hm_pos hdm) hm_le
         exact ⟨⟨⟨⟨dTr hdm hm_dvd,s.prodPrimes_ne_zero⟩,hd_le⟩,hld⟩,hdm⟩
       .
        intro m hm_mem hnot
        refine Finset.sum_eq_zero fun d hd=>?_
        split_ifs with hdm
        .
         exfalso
         have hlm:l ∣ m:=dTr (mf.mp hd).2 hdm
         exact hnot (mf.mpr ⟨hm_mem,hlm⟩)
        . rfl
   rw [hswap]
   have hmob_eval:∀ m∈D_y.filter (fun m=>l ∣ m),(∑ d∈m.divisors.filter (fun d=>l ∣ d),(μ d:V))=if m=l then (μ l:V) else 0:=by
    intro m hm
    have hm_dvd:m ∣ s.prodPrimes:=dmd (mf.mp (mf.mp hm).1).1
    have hm_sqf:Squarefree m:=s.squarefree_of_dvd_prodPrimes hm_dvd
    have hlm:l ∣ m:=(mf.mp hm).2
    have hcop_lq:Nat.Coprime l (m/l):=Nat.coprime_of_squarefree_mul ((nmdC hlm).symm ▸ hm_sqf)
    have hbij:(∑ d∈m.divisors.filter (fun d=>l ∣ d),(μ d:V))=(μ l:V)*∑ r∈(m/l).divisors,(μ r:V):=by
     rw [sm]
     refine sum_bij (fun d _=>d/l) ?_ ?_ ?_ ?_
     .
      intro d hd
      rw [mf,nmd] at hd
      exact nmd.mpr ⟨Nat.div_dvd_div hd.2 hd.1.1,Nat.div_ne_zero_iff.mpr ⟨hl_sqf.ne_zero,nld (nPos hd.1.2) hlm⟩⟩
     .
      intro d₁ hd₁ d₂ hd₂ h
      rw [mf] at hd₁ hd₂
      rw [<-nmdC hd₁.2,<-nmdC hd₂.2,h]
     .
      intro r hr
      rw [nmd] at hr
      have hmul_dvd:l*r ∣ m:=by
       rw [<-nmdC hlm];exact nMd l hr.1
      refine ⟨l*r,mf.mpr ⟨nmd.mpr ⟨hmul_dvd,hm_sqf.ne_zero⟩,dMR _ _⟩,nMc r (nPos hl_sqf.ne_zero)⟩
     .
      intro d hd
      rw [mf,nmd] at hd
      have hd_eq:l*(d/l)=d:=nmdC hd.2
      have hcop_dr:Nat.Coprime l (d/l):=hcop_lq.coprime_dvd_right (Nat.div_dvd_div hd.2 hd.1.1)
      rw [<-hd_eq,isMultiplicative_moebius.map_mul_of_coprime hcop_dr,Int.cast_mul,hd_eq]
    rw [hbij]
    have hsum_mu:(∑ r∈(m/l).divisors,(μ r:V))=if m/l=1 then 1 else 0:=by
     have hZ:(∑ r∈(m/l).divisors,μ r)=if m/l=1 then 1 else 0:=by
      have h1:=congrArg (fun f:ArithmeticFunction ℤ=>f (m/l)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.one_apply] at h1
      have hml_ne:m/l ≠ 0:=Nat.div_ne_zero_iff.mpr ⟨hl_sqf.ne_zero,nld (nPos hm_sqf.ne_zero) hlm⟩
      have hsum_eq:(∑ x∈(m/l).divisorsAntidiagonal,μ x.1*(↑ArithmeticFunction.zeta:ArithmeticFunction ℤ) x.2)=∑ r∈(m/l).divisors,μ r:=by
       rw [Nat.sum_divisorsAntidiagonal (f:=fun r s=>μ r*(↑ArithmeticFunction.zeta:ArithmeticFunction ℤ) s)]
       refine sc rfl fun r hr=>?_
       have hq_ne:(m/l)/r ≠ 0:=Nat.div_ne_zero_iff.mpr
        ⟨(nPD hr).ne',nld (nPos hml_ne) (dmd hr)⟩
       simp [ArithmeticFunction.zeta_apply,hq_ne]
      rwa [hsum_eq] at h1
     have hR:(∑ r∈(m/l).divisors,(μ r:V))=((∑ r∈(m/l).divisors,μ r:ℤ):V):=by
      rw [Int.cast_sum]
     rw [hR,hZ];split_ifs <;> simp
    rw [hsum_mu]
    have hiff:m/l=1 ↔ m=l:=by
     constructor
     . intro h;rw [<-nmdC hlm,h,mul_one]
     . intro h;subst h;exact Nat.div_self (nPos hl_sqf.ne_zero)
    by_cases hml:m=l
    . rw [if_pos hml,if_pos (hiff.mpr hml),mul_one]
    . rw [if_neg hml,if_neg (fun h=>hml (hiff.mp h)),mul_zero]
   rw [sc rfl fun m hm=>by rw [hmob_eval m hm]]
   by_cases hlD:l∈D_y
   .
    rw [if_pos hlD,Finset.sum_eq_single l]
    . rw [if_pos rfl];ring
    . intro m _ hne;rw [if_neg hne,mul_zero]
    . intro hnot;exact (hnot (mf.mpr ⟨hlD,dvd_refl l⟩)).elim
   .
    rw [if_neg hlD]
    have hzero:(∑ m∈D_y.filter (fun m=>l ∣ m),s.selbergTerms m*if m=l then (μ l:V) else 0)=0 :=
     Finset.sum_eq_zero fun m hm=>by
      have hne:m ≠ l:=fun h=>hlD (h ▸ (mf.mp hm).1)
      rw [if_neg hne,mul_zero]
    rw [hzero,mul_zero]
  rw [sc rfl fun l hl=>by rw [hinner l hl]]
  have hsub_Dy:D_y ⊆ s.prodPrimes.divisors:=fsF _ _
  rw [<-sum_subset hsub_Dy]
  .
   have hterm:∀ l∈D_y,
     (s.selbergTerms l)⁻¹*(if l∈D_y then (μ l:V)*s.selbergTerms l/S else 0)^2 =
     s.selbergTerms l/S^2:=by
    intro l hl
    rw [if_pos hl]
    have hl_dvd:l ∣ s.prodPrimes:=dmd (mf.mp hl).1
    have hl_sqf:Squarefree l:=s.squarefree_of_dvd_prodPrimes hl_dvd
    have hmu_sq:(μ l:V)^2=1:=by
     rw [moebius_apply_of_squarefree hl_sqf];push_cast
     rw [<-pow_mul,mCm,pow_mul];norm_num
    have hst_ne:s.selbergTerms l ≠ 0:=(s.selbergTerms_pos hl_dvd).ne'
    rw [div_pow,mul_pow,hmu_sq,one_mul,sq (s.selbergTerms l)]
    field_simp [hst_ne,hS_pos.ne']
   rw [sc rfl hterm,<-Finset.sum_div,sq S]
   dsimp [S]
   field_simp [hS_pos.ne']
  . intro l _ hl_not;rw [if_neg hl_not];simp
 have hw_le1:∀ d:ℕ,|w d| <= 1:=by
  intro d
  dsimp [w]
  split_ifs with hdD
  .
   have hd_dvd:d ∣ s.prodPrimes:=dmd (mf.mp hdD).1
   have hd_sqf:Squarefree d:=s.squarefree_of_dvd_prodPrimes hd_dvd
   have hnu_pos:0 < s.nu d:=s.nu_pos_of_dvd_prodPrimes hd_dvd
   have hmu_abs:|(μ d:V)| = 1:=by
    rw [moebius_apply_of_squarefree hd_sqf];simp
   have hsum_nn:0<=∑ l∈D_y.filter (fun l=>d ∣ l),s.selbergTerms l:=sN fun l hl=>(hst_nn l (mf.mp (mf.mp hl).1).1).le
   rw [abs_mul,abs_div,hmu_abs,abs_of_pos (mul_pos hS_pos hnu_pos),aOn hsum_nn,one_div_mul_eq_div,div_le_one (mul_pos hS_pos hnu_pos)]
   rw [<-mul_le_mul_iff_right₀ (inv_pos.mpr hnu_pos),mCm (s.nu d)⁻¹ (S*s.nu d),mul_assoc,mul_inv_cancel₀ hnu_pos.ne',mul_one,mCm]
   let R_set:=s.prodPrimes.divisors.filter (fun r=>Nat.Coprime d r/\((d*r:ℕ):V)<=y)
   have hsum_R:(∑ l∈D_y.filter (fun l=>d ∣ l),s.selbergTerms l)=s.selbergTerms d*∑ r∈R_set,s.selbergTerms r:=by
    rw [sm]
    refine sum_bij (fun l _=>l/d) ?_ ?_ ?_ ?_
    .
     intro l hl
     rw [mf] at hl
     have hl_dvd:l ∣ s.prodPrimes:=dmd (mf.mp hl.1).1
     have hl_le:(l:V)<=y:=(mf.mp hl.1).2
     have hl_sqf:Squarefree l:=s.squarefree_of_dvd_prodPrimes hl_dvd
     have hcop:Nat.Coprime d (l/d):=Nat.coprime_of_squarefree_mul ((nmdC hl.2).symm ▸ hl_sqf)
     refine mf.mpr ⟨nmd.mpr ⟨dTr (Nat.div_dvd_of_dvd hl.2) hl_dvd,s.prodPrimes_ne_zero⟩,hcop,by rw [nmdC hl.2];exact hl_le⟩
    .
     intro l₁ hl₁ l₂ hl₂ h
     rw [<-nmdC (mf.mp hl₁).2,<-nmdC (mf.mp hl₂).2,h]
    .
     intro r hr
     rw [mf,nmd] at hr
     have hdr_dvd:d*r ∣ s.prodPrimes:=hr.2.1.mul_dvd_of_dvd_of_dvd hd_dvd hr.1.1
     refine ⟨d*r,mf.mpr ⟨mf.mpr ⟨nmd.mpr ⟨hdr_dvd,s.prodPrimes_ne_zero⟩,hr.2.2⟩,dMR _ _⟩,nMc r (nPos hd_sqf.ne_zero)⟩
    .
     intro l hl
     rw [mf] at hl
     have hl_sqf:Squarefree l:=s.squarefree_of_dvd_prodPrimes (dmd (mf.mp hl.1).1)
     have hcop:Nat.Coprime d (l/d):=Nat.coprime_of_squarefree_mul ((nmdC hl.2).symm ▸ hl_sqf)
     conv_lhs=>rw [<-nmdC hl.2]
     exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
   rw [hsum_R,mul_right_comm,<-s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd_dvd,
    <- sFt,sum_mul_sum,<-sum_product']
   let K_d:=s.prodPrimes.divisors.filter (fun k=>k ∣ d)
   have hinj:Set.InjOn (fun x:ℕ × ℕ=>x.1*x.2) ((K_d ×ˢ R_set:Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
    intro x₁ hx₁ x₂ hx₂ h
    dsimp only at h
    rw [mem_coe,mem_product] at hx₁ hx₂
    have hx1d:x₁.1 ∣ d:=(mf.mp hx₁.1).2
    have hx2d:x₂.1 ∣ d:=(mf.mp hx₂.1).2
    have hx1r:Nat.Coprime d x₁.2:=(mf.mp hx₁.2).2.1
    have hx2r:Nat.Coprime d x₂.2:=(mf.mp hx₂.2).2.1
    have hcop12:Nat.Coprime x₁.1 x₂.2:=hx2r.coprime_dvd_left hx1d
    have hcop21:Nat.Coprime x₂.1 x₁.2:=hx1r.coprime_dvd_left hx2d
    have h1:x₁.1 ∣ x₂.1:=hcop12.dvd_of_dvd_mul_right (h ▸ dMR x₁.1 x₁.2)
    have h2:x₂.1 ∣ x₁.1:=hcop21.dvd_of_dvd_mul_right (h.symm ▸ dMR x₂.1 x₂.2)
    have heq1:x₁.1=x₂.1:=Nat.dvd_antisymm h1 h2
    have hx1_pos:0 < x₁.1:=nPos (nZd hd_sqf.ne_zero hx1d)
    exact Prod.ext heq1 (mul_left_cancel₀ hx1_pos.ne' (heq1 ▸ h))
   have hsub_img:(K_d ×ˢ R_set).image (fun x:ℕ × ℕ=>x.1*x.2) ⊆ D_y:=by
    intro m hm
    obtain ⟨⟨k,r⟩,hkr,rfl⟩:=mem_image.mp hm
    simp only [mem_product,K_d,R_set,mf,nmd] at hkr
    have hcop:Nat.Coprime k r:=hkr.2.2.1.coprime_dvd_left hkr.1.2
    have hkr_dvd:k*r ∣ s.prodPrimes:=hcop.mul_dvd_of_dvd_of_dvd hkr.1.1.1 hkr.2.1.1
    have hk_le_d:k<=d:=nld (nPos hd_sqf.ne_zero) hkr.1.2
    have hkr_le:((k*r:ℕ):V)<=y :=
     (by exact_mod_cast Nat.mul_le_mul_right r hk_le_d:((k*r:ℕ):V)<=((d*r:ℕ):V)).trans hkr.2.2.2
    exact mf.mpr ⟨nmd.mpr ⟨hkr_dvd,s.prodPrimes_ne_zero⟩,hkr_le⟩
   have hterm_kr:∀ x∈K_d ×ˢ R_set,s.selbergTerms x.1*s.selbergTerms x.2=s.selbergTerms (x.1*x.2):=by
    intro ⟨k,r⟩ hkr
    simp only [mem_product,K_d,R_set,mf] at hkr
    exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime (hkr.2.2.1.coprime_dvd_left hkr.1.2)).symm
   calc
    ∑ x∈K_d ×ˢ R_set,s.selbergTerms x.1*s.selbergTerms x.2
     = ∑ x∈K_d ×ˢ R_set,s.selbergTerms (x.1*x.2):=sc rfl hterm_kr
    _=∑ m∈(K_d ×ˢ R_set).image (fun x:ℕ × ℕ=>x.1*x.2),s.selbergTerms m:=(sum_image hinj).symm
    _<=S:=sln hsub_img fun l hl _ =>
      (hst_nn l (mf.mp hl).1).le
  . simp
 have herr:s.errSum (BoundingSieve.lambdaSquared w)<=∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|:=by
  unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
  calc
   ∑ d∈s.prodPrimes.divisors,
     |∑ d1∈d.divisors,∑ d2∈d.divisors,if d=Nat.lcm d1 d2 then w d1*w d2 else 0| * |s.rem d|
    <= ∑ d∈s.prodPrimes.divisors,(∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,
       if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0)*|s.rem d|:=by
     refine sls fun d hd=>mlr ?_ (abs_nonneg _)
     have hd_sub:d.divisors ⊆ s.prodPrimes.divisors:=Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (dmd hd)
     calc
      |∑ d1∈d.divisors,∑ d2∈d.divisors,if d=Nat.lcm d1 d2 then w d1*w d2 else 0|
       <= ∑ d1∈d.divisors,∑ d2∈d.divisors,|if d=Nat.lcm d1 d2 then w d1*w d2 else 0|:=(aSa _ _).trans (sls fun _ _=>aSa _ _)
      _=∑ d1∈d.divisors,∑ d2∈d.divisors,if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0:=by
        refine sc rfl fun d1 _=>sc rfl fun d2 _=>?_
        split_ifs <;> simp [abs_mul]
      _<=∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,
         if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0:=by
        have hstep1:(∑ d1∈d.divisors,∑ d2∈d.divisors,if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0)<=∑ d1∈d.divisors,∑ d2∈s.prodPrimes.divisors,if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0 :=
         sls fun d1 _=>sln hd_sub fun d2 _ _=>by
          split_ifs
          . exact mn (abs_nonneg _) (abs_nonneg _)
          . exact le_rfl
        have hstep2:(∑ d1∈d.divisors,∑ d2∈s.prodPrimes.divisors,if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0)<=∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0 :=
         sln hd_sub fun d1 _ _=>sN fun d2 _=>by
          split_ifs
          . exact mn (abs_nonneg _) (abs_nonneg _)
          . exact le_rfl
        exact hstep1.trans hstep2
   _=∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,(|w d1| * |w d2|)*|s.rem (Nat.lcm d1 d2)|:=by
     simp_rw [sum_mul,ite_mul,zero_mul]
     rw [sum_comm]
     refine sc rfl fun d1 hd1=>?_
     rw [sum_comm]
     refine sc rfl fun d2 hd2=>?_
     have hlcm_mem:Nat.lcm d1 d2∈s.prodPrimes.divisors:=nmd.mpr ⟨Nat.lcm_dvd (dmd hd1) (dmd hd2),s.prodPrimes_ne_zero⟩
     rw [Finset.sum_ite_eq_of_mem' _ _ _ hlcm_mem]
   _<=∑ d1∈D_y,∑ d2∈D_y,|s.rem (Nat.lcm d1 d2)|:=by
     have hsub:D_y ⊆ s.prodPrimes.divisors:=fsF _ _
     rw [<-sum_subset hsub]
     .
      refine sls fun d1 hd1=>?_
      rw [<-sum_subset hsub]
      .
       refine sls fun d2 hd2=>?_
       have hprod1:|w d1| * |w d2| <= 1:=by
        have:=hw_le1 d1;have:=hw_le1 d2;nlinarith [abs_nonneg (w d1),abs_nonneg (w d2)]
       exact mul_le_of_le_one_left (abs_nonneg _) hprod1
      . intro d2 _ hnot;dsimp [w];rw [if_neg hnot,abs_zero,mul_zero,zero_mul]
     . intro d1 _ hnot;exact Finset.sum_eq_zero fun d2 _=>by dsimp [w];rw [if_neg hnot,abs_zero,zero_mul,zero_mul]
 refine ⟨hS_pos,?_⟩
 have hsift:=s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
  (BoundingSieve.upperMoebius_lambdaSquared w hw1)
 rw [hmain,mul_one_div] at hsift
 linarith
lemma z76 (s:BoundingSieve) {y z:V} (hy:1<=y) (hz:exp 1<=z) (hP_le_z:∀ p∈s.prodPrimes.primeFactors,(p:V)<=z) (hrankin:y^(-(1/log z))*exp (2*(∑ p∈s.prodPrimes.primeFactors,s.nu p*log (p:V))/log z)<=1/2):(1/2:V)*(∏ p∈s.prodPrimes.primeFactors,(1 - s.nu p)⁻¹)<=∑ l∈s.prodPrimes.divisors.filter (fun (l:ℕ)=>(l:V)<=y),s.selbergTerms l:=by
 have hlogz_ge1:1<=log z:=by
  rw [<-log_exp 1];exact lll (exp_pos 1) hz
 have hlogz_pos:0 < log z:=lTl zero_lt_one hlogz_ge1
 let β:V:=1/log z
 have hβ_pos:0 < β:=one_div_pos.mpr hlogz_pos
 let P:=s.prodPrimes
 have hdiv_prod:∀ (g:ℕ->V),g 1=1->(∀ a b,Nat.Coprime a b->g (a*b)=g a*g b)->(∑ l∈P.divisors,g l)=∏ p∈P.primeFactors,(1+g p):=by
  intro g hg1 hg_mult
  have hP_sqf:Squarefree P:=s.prodPrimes_squarefree
  rw [Finset.prod_one_add]
  refine sum_bij (fun l _=>l.primeFactors) ?_ ?_ ?_ ?_
  .
   intro l hl
   rw [Finset.mem_powerset]
   intro p hp
   exact nmp.mpr ⟨ppf hp,dTr (dpf hp) (dmd hl),s.prodPrimes_ne_zero⟩
  .
   intro l₁ hl₁ l₂ hl₂ h
   have hsq1:Squarefree l₁:=hP_sqf.squarefree_of_dvd (dmd hl₁)
   have hsq2:Squarefree l₂:=hP_sqf.squarefree_of_dvd (dmd hl₂)
   rw [<-npf hsq1,<-npf hsq2,h]
  .
   intro T hT
   rw [Finset.mem_powerset] at hT
   have hT_pr:∀ p∈T,p.Prime:=fun p hp=>ppf (hT hp)
   have hdvd:(∏ p∈T,p) ∣ P:=by
    rw [<-npf hP_sqf]
    exact pDp T P.primeFactors id hT
   refine ⟨∏ p∈T,p,nmd.mpr ⟨hdvd,s.prodPrimes_ne_zero⟩,?_⟩
   ext p;rw [nmp]
   have hprod_ne:(∏ q∈T,q) ≠ 0:=Finset.prod_ne_zero_iff.mpr fun q hq=>(hT_pr q hq).ne_zero
   constructor
   .
    rintro ⟨hp,hp_dvd,_⟩
    obtain ⟨q,hq,hpq⟩:=hp.prime.exists_mem_finset_dvd hp_dvd
    rwa [(npd hp (hT_pr q hq)).mp hpq]
   . intro hp;exact ⟨hT_pr p hp,dPm _ hp,hprod_ne⟩
  .
   intro l hl
   have hsq:Squarefree l:=hP_sqf.squarefree_of_dvd (dmd hl)
   conv_lhs=>rw [<-npf hsq]
   have hprod_g:∀ (T:Finset ℕ),(∀ p∈T,p.Prime)->g (∏ p∈T,p)=∏ p∈T,g p:=by
    intro T hT
    induction T using Finset.induction_on with
    | empty=>simp [hg1]
    | insert a T ha ih =>
     have hcop:Nat.Coprime a (∏ b∈T,b):=nCr fun b hb =>
       (ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr
        (fun h=>ha (h ▸ hb))
     rw [pIn ha,pIn ha,hg_mult _ _ hcop,ih (fun b hb=>hT b (miO hb))]
   exact hprod_g l.primeFactors fun p hp=>ppf hp
 have hst_p:∀ p∈P.primeFactors,1+s.selbergTerms p=(1 - s.nu p)⁻¹:=by
  intro p hp
  have hpr:=ppf hp
  have hdvd:=dpf hp
  have hlt1:=s.nu_lt_one_of_prime p hpr hdvd
  rw [s.selbergTerms_apply,hpr.primeFactors,Finset.prod_singleton]
  field_simp [(sPs.mpr hlt1).ne'];ring
 let S_inf:V:=∏ p∈P.primeFactors,(1 - s.nu p)⁻¹
 have hS_inf_eq:S_inf=∑ l∈P.divisors,s.selbergTerms l:=by
  rw [hdiv_prod s.selbergTerms s.selbergTerms_isMultiplicative.map_one (fun a b h=>s.selbergTerms_isMultiplicative.map_mul_of_coprime h)]
  exact prod_congr rfl fun p hp=>(hst_p p hp).symm
 have hS_inf_pos:0 < S_inf:=Finset.prod_pos fun p hp =>
  inv_pos.mpr (sPs.mpr (s.nu_lt_one_of_prime p (ppf hp) (dpf hp)))
 have htail_le:(∑ l∈P.divisors.filter (fun (l:ℕ)=>¬ (l:V)<=y),s.selbergTerms l)<=(1/2:V)*S_inf:=by
  have h1:(∑ l∈P.divisors.filter (fun (l:ℕ)=>¬ (l:V)<=y),s.selbergTerms l)<=y^(-β)*∑ l∈P.divisors,s.selbergTerms l*(l:V)^β:=by
   rw [sm]
   refine (sls fun l hl=>?_).trans
    (sln (fsF _ _) fun l hl _ =>
     mn (rn (by linarith) _)
      (mn (s.selbergTerms_pos (dmd hl)).le (rn (cn _) _)))
   rw [mf] at hl
   have hl_gt:y < (l:V):=not_le.mp hl.2
   have hpow:1<=y^(-β)*(l:V)^β:=by
    rw [rpow_neg (by linarith),inv_mul_eq_div,one_le_div (rp (by linarith) _)]
    exact rle (by linarith) hl_gt.le hβ_pos.le
   have hst_nn:=(s.selbergTerms_pos (dmd hl.1)).le
   nlinarith [mll hpow hst_nn]
  have h2:(∑ l∈P.divisors,s.selbergTerms l*(l:V)^β)=S_inf*∏ p∈P.primeFactors,(1+s.nu p*((p:V)^β - 1)):=by
   rw [hdiv_prod (fun l=>s.selbergTerms l*(l:V)^β) (by simp [s.selbergTerms_isMultiplicative.map_one]) (fun a b hcop=>by
     rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop,ncm,mul_rpow (cn _) (cn _)];ring)]
   dsimp [S_inf];rw [<-prod_mul_distrib]
   refine prod_congr rfl fun p hp=>?_
   have hpr:=ppf hp
   have hdvd:=dpf hp
   have hlt1:=s.nu_lt_one_of_prime p hpr hdvd
   rw [s.selbergTerms_apply,hpr.primeFactors,Finset.prod_singleton]
   field_simp [(sPs.mpr hlt1).ne'];ring
  have hexp_sub:∀ u:V,0<=u->u<=1->exp u - 1<=2*u:=by
   intro u hu0 hu1
   have hconv:=convexOn_exp.2 (Set.mem_univ (0:V)) (Set.mem_univ (1:V)) (by linarith:0<=1 - u) hu0 (by ring)
   simp only [smul_eq_mul,mul_zero,zero_add,mul_one,exp_zero] at hconv
   have he:exp 1 < 3:=lt_trans exp_one_lt_d9 (by norm_num)
   nlinarith
  have hprod_le:(∏ p∈P.primeFactors,(1+s.nu p*((p:V)^β - 1)))<=exp (2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z):=by
   calc
    ∏ p∈P.primeFactors,(1+s.nu p*((p:V)^β - 1))
     <= ∏ p∈P.primeFactors,exp (2*(s.nu p*log (p:V))/log z):=by
      refine pLp (fun p hp=>?_) fun p hp=>?_
      .
       have hpr:=ppf hp
       have hnu:=(s.nu_pos_of_prime p hpr (dpf hp)).le
       have hp1:1<=(p:V)^β:=one_le_rpow (by exact_mod_cast hpr.one_le) hβ_pos.le
       linarith [mn hnu (sNn.mpr hp1)]
      .
       have hpr:=ppf hp
       have hp_pos:(0:V) < (p:V):=by exact_mod_cast hpr.pos
       have hnu:=(s.nu_pos_of_prime p hpr (dpf hp)).le
       have hu0:0<=β*log (p:V):=mn hβ_pos.le (lnn (by exact_mod_cast hpr.one_le))
       have hu1:β*log (p:V)<=1:=by
        dsimp [β];rw [one_div_mul_eq_div,div_le_one hlogz_pos]
        exact lll hp_pos (hP_le_z p hp)
       have hp_exp:(p:V)^β - 1<=2*(β*log (p:V)):=by
        rw [rpd hp_pos,mCm (log (p:V)) β]
        exact hexp_sub _ hu0 hu1
       have h1':1+s.nu p*((p:V)^β - 1)<=1+2*(s.nu p*log (p:V))/log z:=by
        have:=mll hp_exp hnu
        have heq:s.nu p*(2*(β*log (p:V)))=2*(s.nu p*log (p:V))/log z:=by
         dsimp [β];ring
        linarith
       exact h1'.trans (by linarith [a1e (2*(s.nu p*log (p:V))/log z)])
    _=exp (∑ p∈P.primeFactors,2*(s.nu p*log (p:V))/log z):=(Real.exp_sum _ _).symm
    _=exp (2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z):=by
      congr 1;rw [sm,Finset.sum_div]
  calc
   ∑ l∈P.divisors.filter (fun (l:ℕ)=>¬ (l:V)<=y),s.selbergTerms l
    <= y^(-β)*(S_inf*∏ p∈P.primeFactors,(1+s.nu p*((p:V)^β - 1))):=by rw [<-h2];exact h1
   _<=y^(-β)*(S_inf*exp (2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z)) :=
     mll (mll hprod_le hS_inf_pos.le) (rn (by linarith) _)
   _=(y^(-β)*exp (2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z))*S_inf:=by ring
   _<=(1/2:V)*S_inf:=mlr hrankin hS_inf_pos.le
 have hsplit:=sFa P.divisors (fun (l:ℕ)=>(l:V)<=y) (fun l=>s.selbergTerms l)
 linarith [hS_inf_eq]
end
section
open scoped BigOperators Classical
open Finset Real
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
lemma z80 (k:ℕ):k+1<=2^k:=by
 induction k with
 | zero=>norm_num
 | succ n ih=>rw [_root_.pow_succ'];omega
lemma z81 {ε:V} (hε:0 < ε):∃ C_ε:V,0 < C_ε/\∀ m:ℕ,1<=m->(m.divisors.card:V)<=C_ε*(m:V)^ε:=by
 let B:ℕ:=⌈(2:V)^(1/ε)⌉₊
 let K:V:=max 1 ((2:V)^ε/(ε*log 2))
 have hK_ge1:1<=K:=lml _ _
 have hK_pos:0 < K:=lTl zero_lt_one hK_ge1
 refine ⟨K^B,pow_pos hK_pos B,?_⟩
 intro m hm
 have hm0:m ≠ 0:=by omega
 have hfac:(m.divisors.card:V)=∏ p∈m.primeFactors,((m.factorization p+1:ℕ):V):=by
  rw [z9 hm0,Nat.cast_prod]
 have hm_pow:(m:V)^ε=∏ p∈m.primeFactors,(((p^m.factorization p:ℕ):V)^ε):=by
  conv_lhs=>rw [<-(npff hm0).symm]
  rw [Nat.cast_prod,finsetProd_rpow _ _ (fun _ _=>cn _)]
 rw [hfac,hm_pow]
 have hlarge:∀ p∈m.primeFactors,B < p->((m.factorization p+1:ℕ):V)<=((p^m.factorization p:ℕ):V)^ε:=by
  intro p _ hB
  have h2_le_p:(2:V)^(1/ε)<=(p:V) :=
   (Nat.le_ceil _).trans (by exact_mod_cast hB.le)
  have h2_le_pε:(2:V)<=(p:V)^ε:=by
   have h:=rle (by positivity) h2_le_p hε.le
   rwa [<-rmul (by norm_num),oDm hε.ne',rp1] at h
  have h1:((m.factorization p+1:ℕ):V)<=(2:V)^m.factorization p:=by
   exact_mod_cast z80 (m.factorization p)
  have h2:(2:V)^m.factorization p<=((p:V)^ε)^m.factorization p :=
   pL (by norm_num) h2_le_pε _
  have h3:((p:V)^ε)^m.factorization p=((p^m.factorization p:ℕ):V)^ε:=by
   rw [nCp,<-rnc,<-rmul (cn _),
    <- rnc,<-rmul (cn _),mCm]
  linarith
 have hsmall:∀ p∈m.primeFactors,((m.factorization p+1:ℕ):V)<=K*((p^m.factorization p:ℕ):V)^ε:=by
  intro p hp
  have hpr:p.Prime:=ppf hp
  have hlog2:0 < log 2:=lpos (by norm_num)
  let k:=m.factorization p
  have hu:(ε*log 2)*((k+1:ℕ):V)<=exp ((ε*log 2)*((k+1:ℕ):V)):=by
   linarith [a1e ((ε*log 2)*((k+1:ℕ):V))]
  have hexp_eq:exp ((ε*log 2)*((k+1:ℕ):V))=(2:V)^ε*((2:V)^k)^ε:=by
   have harg:(ε*log 2)*((k+1:ℕ):V)=log 2*ε+log 2*((k:V)*ε):=by
    push_cast;ring
   rw [harg,exp_add,<-rpd (by norm_num:(0:V) < 2),
    <- rpd (by norm_num:(0:V) < 2),
    <- rnc (2:V) k,<-rmul (by norm_num)]
  rw [hexp_eq] at hu
  have hk_le:((k+1:ℕ):V)<=((2:V)^ε/(ε*log 2))*((2:V)^k)^ε:=by
   rw [div_mul_eq_mul_div,lDi (mul_pos hε hlog2)]
   linarith
  have h2_le_p:((2:V)^k)^ε<=((p^k:ℕ):V)^ε:=by
   rw [nCp]
   exact rle (by positivity) (pL (by norm_num) (by exact_mod_cast hpr.two_le) k) hε.le
  calc
   ((k+1:ℕ):V)
    <= ((2:V)^ε/(ε*log 2))*((2:V)^k)^ε:=hk_le
   _<=K*((p^k:ℕ):V)^ε :=
     mLm (lmr _ _) h2_le_p (by positivity) hK_pos.le
 rw [<-pFm m.primeFactors (fun p=>p<=B),
  <- pFm m.primeFactors (fun p=>p<=B)]
 have h1:(∏ p∈m.primeFactors.filter (fun p=>p<=B),((m.factorization p+1:ℕ):V))<=K^B*∏ p∈m.primeFactors.filter (fun p=>p<=B),((p^m.factorization p:ℕ):V)^ε:=by
  calc
   ∏ p∈m.primeFactors.filter (fun p=>p<=B),((m.factorization p+1:ℕ):V)
    <= ∏ p∈m.primeFactors.filter (fun p=>p<=B),(K*((p^m.factorization p:ℕ):V)^ε):=pLp (fun _ _=>cn _) fun p hp=>hsmall p (mf.mp hp).1
   _=K^(m.primeFactors.filter (fun p=>p<=B)).card*∏ p∈m.primeFactors.filter (fun p=>p<=B),((p^m.factorization p:ℕ):V)^ε:=by
     rw [prod_mul_distrib,pCt]
   _<=K^B*∏ p∈m.primeFactors.filter (fun p=>p<=B),((p^m.factorization p:ℕ):V)^ε:=by
     refine mlr (pLr hK_ge1 ?_) (prod_nonneg fun _ _=>by positivity)
     have hsub:m.primeFactors.filter (fun p=>p<=B) ⊆ Icc 1 B:=fun p hp =>
      mI.mpr ⟨(ppf (mf.mp hp).1).one_le,(mf.mp hp).2⟩
     exact (cLc hsub).trans (by simp)
 have h2:(∏ p∈m.primeFactors.filter (fun p=>¬ p<=B),((m.factorization p+1:ℕ):V))<=∏ p∈m.primeFactors.filter (fun p=>¬ p<=B),((p^m.factorization p:ℕ):V)^ε:=pLp (fun _ _=>cn _) fun p hp =>
   hlarge p (mf.mp hp).1 (by have:=(mf.mp hp).2;omega)
 calc
  (∏ p∈m.primeFactors.filter (fun p=>p<=B),((m.factorization p+1:ℕ):V)) *
    (∏ p∈m.primeFactors.filter (fun p=>¬ p<=B),((m.factorization p+1:ℕ):V))
   <= (K^B*∏ p∈m.primeFactors.filter (fun p=>p<=B),((p^m.factorization p:ℕ):V)^ε)*(∏ p∈m.primeFactors.filter (fun p=>¬ p<=B),((p^m.factorization p:ℕ):V)^ε) :=
    mLm h1 h2 (prod_nonneg fun _ _=>cn _) (by positivity)
  _=K^B*((∏ p∈m.primeFactors.filter (fun p=>p<=B),((p^m.factorization p:ℕ):V)^ε)*(∏ p∈m.primeFactors.filter (fun p=>¬ p<=B),((p^m.factorization p:ℕ):V)^ε)):=by ring
lemma z120 {ρ:ℕ->ℕ} {C_pow:ℕ} (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow)
  {m:ℕ} (hm:1<=m) :
  ρ m<=(m.divisors.card)^C_pow:=by
 have hm0:m ≠ 0:=by omega
 have hmul:ρ m=∏ p∈m.primeFactors,ρ (p^m.factorization p):=by
  conv_lhs=>rw [<-(npff hm0).symm]
  have hprod:∀ (T:Finset ℕ),(∀ p∈T,p.Prime)->ρ (∏ p∈T,p^m.factorization p)=∏ p∈T,ρ (p^m.factorization p):=by
   intro T hT
   induction T using Finset.induction_on with
   | empty=>simp [hρ1]
   | insert a T ha ih =>
    have hcop:Nat.Coprime (a^m.factorization a) (∏ b∈T,b^m.factorization b):=nCr fun b hb =>
      ((ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr (fun h=>ha (h ▸ hb))).pow _ _
    rw [pIn ha,pIn ha,hρ_mult _ _ hcop,ih fun b hb=>hT b (miO hb)]
  exact hprod m.primeFactors fun p hp=>ppf hp
 rw [hmul,z9 hm0,<-prod_pow]
 refine Finset.prod_le_prod' fun p hp=>?_
 have hpr:=ppf hp
 have hv1:1<=m.factorization p:=(hpr.dvd_iff_one_le_factorization hm0).mp (dpf hp)
 have h1:ρ (p^m.factorization p)<=C_pow:=hρ_pp p (m.factorization p) hpr
 have h2:C_pow<=2^C_pow:=(nL2 (n:=C_pow)).le
 have h3:2^C_pow<=(m.factorization p+1)^C_pow:=npl (by omega) C_pow
 exact h1.trans (h2.trans h3)
def z128 (z:V) (m:ℕ):ℕ:=∏ p∈m.primeFactors.filter (fun (p:ℕ)=>(p:V)<=z),p^(m.factorization p)
def z130 (z:V) (m:ℕ):ℕ:=∏ p∈m.primeFactors.filter (fun (p:ℕ)=>¬ (p:V)<=z),p^(m.factorization p)
lemma z58 (z:V) {m:ℕ} (hm:1<=m):z128 z m*z130 z m=m/\Nat.Coprime (z128 z m) (z130 z m)/\1<=z128 z m/\1<=z130 z m/\(∀ p∈(z128 z m).primeFactors,(p:V)<=z)/\(∀ p∈(z130 z m).primeFactors,z < (p:V)):=by
 have hm0:m ≠ 0:=by omega
 have hmul:z128 z m*z130 z m=m:=by
  dsimp [z128,z130]
  rw [pFm]
  exact (npff hm0).symm
 have hcop:Nat.Coprime (z128 z m) (z130 z m):=by
  dsimp [z128,z130]
  refine Nat.Coprime.prod_left fun p hp=>nCr fun q hq=>?_
  rw [mf] at hp hq
  have hne:p ≠ q:=fun h=>hq.2 (h ▸ hp.2)
  exact ((ncpr (ppf hp.1) (ppf hq.1)).mpr hne).pow _ _
 have ha1:1<=z128 z m:=n1.mpr (fun h=>by rw [h,zero_mul] at hmul;omega)
 have hb1:1<=z130 z m:=n1.mpr (fun h=>by rw [h,mul_zero] at hmul;omega)
 have hsm_pf:∀ p∈(z128 z m).primeFactors,(p:V)<=z:=by
  intro p hp
  have hpr:=ppf hp
  have hdvd:=dpf hp
  obtain ⟨q,hq,hpdvd⟩:=hpr.prime.exists_mem_finset_dvd hdvd
  rw [mf] at hq
  have hqp:p=q:=(npd hpr (ppf hq.1)).mp
   (hpr.dvd_of_dvd_pow hpdvd)
  exact hqp ▸ hq.2
 have hrg_pf:∀ p∈(z130 z m).primeFactors,z < (p:V):=by
  intro p hp
  have hpr:=ppf hp
  have hdvd:=dpf hp
  obtain ⟨q,hq,hpdvd⟩:=hpr.prime.exists_mem_finset_dvd hdvd
  rw [mf] at hq
  have hqp:p=q:=(npd hpr (ppf hq.1)).mp
   (hpr.dvd_of_dvd_pow hpdvd)
  exact not_le.mp (hqp ▸ hq.2)
 exact ⟨hmul,hcop,ha1,hb1,hsm_pf,hrg_pf⟩
lemma z87 {val ρ:ℕ->ℕ} {g C_f C_pow:ℕ} (hg:2<=g) (_hCf:1<=C_f) (hval_le:∀ n:ℕ,1<=n->val n<=C_f*n^g) (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N:V)/(m:V)+1)*(ρ m:V)) (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂)
  (hLandreau:∀ {m k s:ℕ},1<=m->1<=k->1<=s->(m.divisors.card)^s<=k^((k - 1)*s)*∑ d∈m.divisors.filter (fun d=>d^k<=m),(d.divisors.card)^((2*k^2+1)*s))
  (hEuler:∀ (M:ℕ) (Pset:Finset ℕ),(∀ p∈Pset,p.Prime)->∀ {N:ℕ},(∀ p∈Pset,p<=N)->∀ {α:V},0<=α->α<=1/4->∃ C_tail:V,0 < C_tail/\∀ (S:Finset ℕ),S ⊆ Icc 1 N->(∀ d∈S,∀ p∈d.primeFactors,p∈Pset)->(∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))<=C_tail*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)))
  (hEuler_unif:∀ (M:ℕ),∃ C_tail:V,0 < C_tail/\∀ (Pset:Finset ℕ),(∀ p∈Pset,p.Prime)->∀ {N:ℕ},(∀ p∈Pset,p<=N)->∀ {α:V},0<=α->α<=1/4->∀ (S:Finset ℕ),S ⊆ Icc 1 N->(∀ d∈S,∀ p∈d.primeFactors,p∈Pset)->(∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))<=C_tail*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α))) :
  ∃ (K1:ℕ) (C_W X_W:V),0 < C_W/\exp 2<=X_W/\∀ x:V,X_W<=x->(∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),((val n).divisors.card:V)^3)<=C_W*x*(log x)^K1:=by
 let _:=hEuler;let _:=C_pow
 obtain ⟨C₂,hC₂_pos,hC₂⟩:=hM2
 let k:ℕ:=2*g+1
 let u₁:ℕ:=(2*k^2+1)*3
 obtain ⟨C_tail,hCtail_pos,hCtail⟩:=hEuler_unif u₁
 let K1:ℕ:=2^u₁
 let C_W:V:=(k:V)^((k - 1)*3)*(2*C_tail*exp ((2:V)^u₁*C₂))
 let X_W:V:=max (exp 2) (C_f:V)
 have hCW_pos:0 < C_W:=by
  dsimp [C_W]
  have hk_pos:(0:V) < (k:V):=by dsimp [k];positivity
  positivity
 refine ⟨K1,C_W,X_W,hCW_pos,lml _ _,?_⟩
 intro x hx
 have hx_e2:exp 2<=x:=(lml _ _).trans hx
 have hx_Cf:(C_f:V)<=x:=(lmr _ _).trans hx
 have hx_ge2:2<=x:=lTr (by
  have h:=a1e (2:V);linarith) hx_e2
 have hx_pos:0 < x:=by linarith
 have hlogx_pos:0 < log x:=lpos (by linarith)
 have hd_le_fl:∀ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),∀ d∈(val n).divisors.filter (fun d=>d^k<=val n),d∈Icc 1 ⌊x⌋₊:=by
  intro n hn d hd
  rw [mf,mI] at hn
  rw [mf,nmd] at hd
  have hd1:1<=d:=nPos (nZd hd.1.2 hd.1.1)
  have hval_bd:(val n:V)<=x^k:=by
   have h1:(val n:V)<=(C_f:V)*(n:V)^g:=by exact_mod_cast hval_le n hn.1.1
   have hn_le:(n:V)<=x:=(by exact_mod_cast hn.1.2:(n:V)<=(⌊x⌋₊:V)).trans (nfl hx_pos.le)
   have h2:(C_f:V)*(n:V)^g<=x*x^g :=
    mLm hx_Cf (pL (cn _) hn_le g) (by positivity) hx_pos.le
   have h3:x*x^g<=x^k:=by
    rw [mCm,<-pow_succ]
    exact pLr (by linarith) (by dsimp [k];omega)
   linarith
  have hdk_le:(d:V)^k<=x^k:=(by exact_mod_cast hd.2:(d:V)^k<=(val n:V)).trans hval_bd
  have hd_le_x:(d:V)<=x:=by
   by_contra hlt
   push Not at hlt
   have:=pow_lt_pow_left₀ hlt hx_pos.le (by dsimp [k];omega:k ≠ 0)
   linarith
  exact mI.mpr ⟨hd1,(nlf hx_pos.le).mpr hd_le_x⟩
 have hsum_swap:(∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),((val n).divisors.card:V)^3)<=(k:V)^((k - 1)*3)*∑ d∈Icc 1 ⌊x⌋₊,((d.divisors.card:V)^u₁)*(((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V):=by
  calc
   ∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),((val n).divisors.card:V)^3
    <= ∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),(k:V)^((k - 1)*3)*∑ d∈Icc 1 ⌊x⌋₊,
       if d ∣ val n then ((d.divisors.card:V)^u₁) else 0:=by
     refine sls fun n hn=>?_
     have hvn1:1<=val n:=n1.mpr (mf.mp hn).2
     have hL:((val n).divisors.card:V)^3<=(k:V)^((k - 1)*3)*∑ d∈(val n).divisors.filter (fun d=>d^k<=val n),((d.divisors.card:V)^u₁):=by
      exact_mod_cast hLandreau hvn1 (by dsimp [k];omega) (by norm_num)
     refine hL.trans (mll ?_ (by positivity))
     rw [<-sFt]
     refine sln (fun d hd=>mf.mpr ⟨hd_le_fl n hn d hd,(nmd.mp (mf.mp hd).1).1⟩)
      fun _ _ _=>by positivity
   _=(k:V)^((k - 1)*3)*∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),∑ d∈Icc 1 ⌊x⌋₊,if d ∣ val n then ((d.divisors.card:V)^u₁) else 0:=(sm _ _ _).symm
   _<=(k:V)^((k - 1)*3)*∑ n∈Icc 1 ⌊x⌋₊,∑ d∈Icc 1 ⌊x⌋₊,if d ∣ val n then ((d.divisors.card:V)^u₁) else 0:=mll (sln (fsF _ _) fun _ _ _=>sN fun _ _=>by split_ifs <;> positivity) (by positivity)
   _=(k:V)^((k - 1)*3)*∑ d∈Icc 1 ⌊x⌋₊,((d.divisors.card:V)^u₁)*(((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V):=by
     congr 1
     rw [sum_comm]
     refine sc rfl fun d _=>?_
     rw [<-sFt,sCt,nSm,mCm]
 have hcnt2:∀ d∈Icc 1 ⌊x⌋₊,(((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V)<=2*x*((ρ d:V)/(d:V)):=by
  intro d hd
  rw [mI] at hd
  have hd_pos:(0:V) < (d:V):=by exact_mod_cast (by omega:0 < d)
  have hd_le_x:(d:V)<=x:=(by exact_mod_cast hd.2:(d:V)<=(⌊x⌋₊:V)).trans (nfl hx_pos.le)
  have hfl_le:(⌊x⌋₊:V)<=x:=nfl hx_pos.le
  have h1:=hcnt_le ⌊x⌋₊ d hd.1
  have hdiv_ge1:1<=x/(d:V):=(one_le_div hd_pos).mpr hd_le_x
  have hdiv_fl:(⌊x⌋₊:V)/(d:V)<=x/(d:V):=ddr hfl_le hd_pos.le
  calc
   (((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V)
    <= ((⌊x⌋₊:V)/(d:V)+1)*(ρ d:V):=h1
   _<=(2*(x/(d:V)))*(ρ d:V):=mlr (by linarith) (cn _)
   _=2*x*((ρ d:V)/(d:V)):=by ring
 let Pset:=(Icc 1 ⌊x⌋₊).filter Nat.Prime
 have heuler:=hCtail Pset (fun p hp=>(mf.mp hp).2) (N:=⌊x⌋₊)
  (fun p hp=>(mI.mp (mf.mp hp).1).2) (α:=0) le_rfl (by norm_num)
  (Icc 1 ⌊x⌋₊) subset_rfl (fun d hd p hp=>by
   have hpr:=ppf hp
   have hd1:=(mI.mp hd).1
   have hdN:=(mI.mp hd).2
   exact mf.mpr ⟨mI.mpr ⟨hpr.one_le,(nld (by omega) (dpf hp)).trans hdN⟩,hpr⟩)
 simp only [sub_zero,rp1] at heuler
 have hexp_le:exp ((2:V)^u₁*∑ p∈Pset,(ρ p:V)/(p:V))<=exp ((2:V)^u₁*C₂)*(log x)^K1:=by
  have hM:=(aLe.mp (hC₂ x hx_ge2)).2
  have h1:(2:V)^u₁*∑ p∈Pset,(ρ p:V)/(p:V)<=(2:V)^u₁*C₂+(K1:V)*log (log x):=by
   have hK1:(K1:V)=(2:V)^u₁:=by dsimp [K1];push_cast;rfl
   rw [hK1]
   nlinarith [pNn (by norm_num:(0:V)<=2) u₁]
  calc
   exp ((2:V)^u₁*∑ p∈Pset,(ρ p:V)/(p:V))
    <= exp ((2:V)^u₁*C₂+(K1:V)*log (log x)):=eLe.mpr h1
   _=exp ((2:V)^u₁*C₂)*exp ((K1:V)*log (log x)):=exp_add _ _
   _=exp ((2:V)^u₁*C₂)*(log x)^K1:=by
     rw [mCm (K1:V),<-rpd hlogx_pos,rnc]
 calc
  ∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),((val n).divisors.card:V)^3
   <= (k:V)^((k - 1)*3)*∑ d∈Icc 1 ⌊x⌋₊,((d.divisors.card:V)^u₁)*(2*x*((ρ d:V)/(d:V))):=hsum_swap.trans (mll (sls fun d hd=>mll (hcnt2 d hd) (by positivity)) (by positivity))
  _=(k:V)^((k - 1)*3)*(2*x*∑ d∈Icc 1 ⌊x⌋₊,((d.divisors.card:V)^u₁)*(ρ d:V)/(d:V)):=by
    congr 1;rw [sm];refine sc rfl fun d _=>by ring
  _<=(k:V)^((k - 1)*3)*(2*x*(C_tail*(exp ((2:V)^u₁*C₂)*(log x)^K1))):=mll (mll (heuler.trans (mll hexp_le hCtail_pos.le)) (by positivity)) (by positivity)
  _=C_W*x*(log x)^K1:=by dsimp [C_W];ring
lemma z55 {val ρ Δ:ℕ->ℕ} {K1:ℕ} {C_W X_W:V} (hCW_pos:0 < C_W) (_hXW_ge:exp 2<=X_W) (hWolke:∀ x:V,X_W<=x->(∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),((val n).divisors.card:V)^3)<=C_W*x*(log x)^K1) (hΔ_le_tau:∀ m:ℕ,1<=m->Δ m<=m.divisors.card) (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N:V)/(m:V)+1)*(ρ m:V)) (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
  (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂)
  (hEuler0:∃ C_tail0:V,0 < C_tail0/\∀ (Pset:Finset ℕ),(∀ p∈Pset,p.Prime)->∀ {N:ℕ},(∀ p∈Pset,p<=N)->∀ {α:V},0<=α->α<=1/4->∀ (S:Finset ℕ),S ⊆ Icc 1 N->(∀ d∈S,∀ p∈d.primeFactors,p∈Pset)->(∑ d∈S,((d.divisors.card:V)^(0:ℕ))*(ρ d:V)/(d:V)^(1 - α))<=C_tail0*exp ((2:V)^(0:ℕ)*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)))
  {h:V} (hh_pos:0 < h) (hh_le1:h<=1/100) (hh_le2:h<=1/(3*((K1:V)+1))) :
  ∃ C_sm X_sm:V,0 < C_sm/\max X_W 16<=X_sm/\∀ x:V,X_sm<=x ->
   let z:=exp (h*log x/log (log x))
   (∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\x^((1:V)/3) < (z128 z (val n):V)),(Δ (val n):V)^((3:V)/2))<=C_sm*x:=by
 obtain ⟨C1,hC₁_pos,hC1⟩:=hM1
 obtain ⟨C₂,hC₂_pos,hC₂⟩:=hM2
 obtain ⟨C_tail0,hCtail0_pos,hCtail0⟩:=hEuler0
 let L₀:V:=max 16 ((4/h)^2+16)
 let X_sm:V:=max (max X_W 16) (exp L₀)
 let C_cnt:V:=2*C_tail0*exp (C₂+2+2*C1)
 let C_sm:V:=sqrt (C_W*C_cnt)
 have hCcnt_pos:0 < C_cnt:=by dsimp [C_cnt];positivity
 have hCsm_pos:0 < C_sm:=sqrt_pos.mpr (mul_pos hCW_pos hCcnt_pos)
 refine ⟨C_sm,X_sm,hCsm_pos,lml _ _,?_⟩
 intro x hx z
 have hx_XW:X_W<=x:=(lml _ _).trans ((lml _ _).trans hx)
 have hx_16:16<=x:=(lmr _ _).trans ((lml _ _).trans hx)
 have hx_expL:exp L₀<=x:=(lmr _ _).trans hx
 have hx_pos:0 < x:=by linarith
 have hlogx_geL:L₀<=log x:=by
  rw [<-log_exp L₀];exact lll (exp_pos _) hx_expL
 have hlogx_ge16:16<=log x:=(lml _ _).trans hlogx_geL
 have hlogx_pos:0 < log x:=by linarith
 have hllx_le_sqrt:log (log x)<=sqrt (log x):=by
  have hsq_pos:0 < sqrt (log x):=sqrt_pos.mpr hlogx_pos
  have h1:=ll1 (div_pos hsq_pos (by norm_num:(0:V) < 2))
  rw [log_div hsq_pos.ne' (by norm_num)] at h1
  have hlog2_lt1:log 2 < 1:=by
   rw [log_lt_iff_lt_exp (by norm_num)];linarith [exp_one_gt_d9]
  have hsq_log:log (log x)=2*log (sqrt (log x)):=by
   have hsq:log x=sqrt (log x)^2:=(sq_sqrt hlogx_pos.le).symm
   conv_lhs=>rw [hsq,log_pow]
   push_cast;rfl
  linarith
 have hllx_ge1:1<=log (log x):=by
  rw [<-log_exp 1]
  exact lll (exp_pos 1) ((exp_one_lt_d9.trans (by norm_num:(2.7182818286:V) < 16)).le.trans hlogx_ge16)
 have hllx_pos:0 < log (log x):=by linarith
 have hlogz_eq:log z=h*log x/log (log x):=log_exp _
 have hlogz_ge4:4<=log z:=by
  rw [hlogz_eq,lDi hllx_pos]
  have hsq_ge:4/h<=sqrt (log x):=by
   rw [le_sqrt (by positivity) hlogx_pos.le]
   have:(4/h)^2+16<=log x:=(lmr _ _).trans hlogx_geL
   linarith
  have h1:4*sqrt (log x)<=h*log x:=by
   have hm:=mlr hsq_ge (sqrt_nonneg (log x))
   rw [mul_self_sqrt hlogx_pos.le] at hm
   have h2:=mll hm hh_pos.le
   have hlhs:h*(4/h*sqrt (log x))=4*sqrt (log x):=by
    field_simp [hh_pos.ne']
   linarith
  linarith
 have hlogz_pos:0 < log z:=by linarith
 have hz_ge2:2<=z:=by
  have hlog2:log 2 < 1:=(log_lt_iff_lt_exp (by norm_num:(0:V) < 2)).mpr (by linarith [exp_one_gt_d9])
  exact (log_le_log_iff (by norm_num) (exp_pos _)).mp (by linarith)
 have hz_le_x:z<=x:=by
  rw [<-log_le_log_iff (exp_pos _) hx_pos,hlogz_eq]
  have h1:h*log x/log (log x)<=h*log x:=div_le_self (by positivity) hllx_ge1
  nlinarith
 have hz_le_x16:z<=x^((1:V)/6):=by
  rw [<-log_le_log_iff (exp_pos _) (rp hx_pos _),hlogz_eq,log_rpow hx_pos]
  have h1:h*log x/log (log x)<=h*log x:=div_le_self (by positivity) hllx_ge1
  nlinarith
 let T:=(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\x^((1:V)/3) < (z128 z (val n):V))
 have hcard_T:(T.card:V)<=C_cnt*x*(log x)^(1 - 1/(3*h)):=by
  let D_mid:=(Icc 1 ⌊x⌋₊).filter (fun (d:ℕ) =>
   x^((1:V)/3) < (d:V)/\(d:V)<=x^((1:V)/2)/\∀ p∈d.primeFactors,(p:V)<=z)
  have hex_d:∀ n∈T,∃ d∈D_mid,d ∣ val n:=by
   intro n hn
   rw [mf,mI] at hn
   have hvn1:1<=val n:=n1.mpr hn.2.1
   obtain ⟨hmul,_,ha1,_,ha_pf,_⟩:=z58 z hvn1
   let a:=z128 z (val n)
   let A_lo:=a.divisors.filter (fun (d:ℕ)=>(d:V)<=x^((1:V)/3))
   have h1_mem:1∈A_lo:=mf.mpr
    ⟨nom.mpr (by omega),by simpa using one_le_rpow (by linarith:(1:V)<=x) (by norm_num)⟩
   obtain ⟨d',hd'_mem,hd'_max⟩:=exists_max_image A_lo id ⟨1,h1_mem⟩
   rw [mf,nmd] at hd'_mem
   have hd'_lt_a:d' < a:=by
    have h1:(d':V) < (a:V):=lLt hd'_mem.2 hn.2.2
    exact_mod_cast h1
   have hq_ge2:2<=a/d':=by
    have hpos:0 < d':=nPos (nZd (by omega) hd'_mem.1.1)
    have hmul_eq:d'*(a/d')=a:=nmdC hd'_mem.1.1
    by_contra hlt
    have hle1:a/d'<=1:=by omega
    have:a<=d':=by nlinarith
    omega
   let p:=(a/d').minFac
   have hp_pr:p.Prime:=Nat.minFac_prime (by omega)
   have hp_dvd_q:p ∣ a/d':=Nat.minFac_dvd _
   have hpd'_dvd_a:d'*p ∣ a:=by
    rw [<-nmdC hd'_mem.1.1];exact nMd d' hp_dvd_q
   have hp_dvd_a:p ∣ a:=dTr (dvd_mul_left p d') hpd'_dvd_a
   have hp_le_z:(p:V)<=z:=ha_pf p (nmp.mpr ⟨hp_pr,hp_dvd_a,by omega⟩)
   have hpd'_gt:x^((1:V)/3) < ((d'*p:ℕ):V):=by
    by_contra hle
    push Not at hle
    have hmem:d'*p∈A_lo:=mf.mpr ⟨nmd.mpr ⟨hpd'_dvd_a,by omega⟩,hle⟩
    have hmax:=hd'_max (d'*p) hmem
    have hd'_pos:0 < d':=nPos (nZd (by omega) hd'_mem.1.1)
    have:d' < d'*p:=lt_mul_of_one_lt_right hd'_pos hp_pr.one_lt
    dsimp at hmax;omega
   have hpd'_le:((d'*p:ℕ):V)<=x^((1:V)/2):=by
    calc
     ((d'*p:ℕ):V)=(d':V)*(p:V):=by push_cast;rfl
     _<=x^((1:V)/3)*z:=mLm hd'_mem.2 hp_le_z (cn _) (by positivity)
     _<=x^((1:V)/3)*x^((1:V)/6):=mll hz_le_x16 (by positivity)
     _=x^((1:V)/2):=by rw [<-rpa hx_pos];norm_num
   have hpd'_le_fl:d'*p<=⌊x⌋₊:=by
    refine (nlf hx_pos.le).mpr (hpd'_le.trans ?_)
    conv_rhs=>rw [<-rp1 x]
    exact rlex (by linarith) (by norm_num)
   have hpd'_pos:1<=d'*p:=nPos (nZd (by omega) hpd'_dvd_a)
   have hpd'_pf:∀ q∈(d'*p).primeFactors,(q:V)<=z:=fun q hq =>
    ha_pf q (nmp.mpr ⟨ppf hq,dTr (dpf hq) hpd'_dvd_a,by omega⟩)
   refine ⟨d'*p,mf.mpr ⟨mI.mpr ⟨hpd'_pos,hpd'_le_fl⟩,hpd'_gt,hpd'_le,hpd'_pf⟩,dTr hpd'_dvd_a (hmul ▸ dMR a _)⟩
  have hcard_le_sum:(T.card:V)<=∑ d∈D_mid,(((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V):=by
   have hsub:T ⊆ D_mid.biUnion (fun d=>(Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)):=by
    intro n hn
    obtain ⟨d,hd,hdvd⟩:=hex_d n hn
    exact Finset.mem_biUnion.mpr ⟨d,hd,mf.mpr ⟨(mf.mp hn).1,hdvd⟩⟩
   exact_mod_cast (cLc hsub).trans Finset.card_biUnion_le
  let α:V:=1/log z
  have hα_pos:0 < α:=one_div_pos.mpr hlogz_pos
  have hα_le14:α<=1/4:=oDl (by norm_num) hlogz_ge4
  let Pz:=(Icc 1 ⌊z⌋₊).filter Nat.Prime
  have hDmid_pf:∀ d∈D_mid,∀ p∈d.primeFactors,p∈Pz:=by
   intro d hd p hp
   have hpr:=ppf hp
   have hpz:=(mf.mp hd).2.2.2 p hp
   exact mf.mpr ⟨mI.mpr ⟨hpr.one_le,(nlf (by linarith)).mpr hpz⟩,hpr⟩
  have hrankin_sum:(∑ d∈D_mid,(ρ d:V)/(d:V))<=x^(-α/3)*∑ d∈D_mid,((d.divisors.card:V)^(0:ℕ))*(ρ d:V)/(d:V)^(1 - α):=by
   rw [sm]
   refine sls fun d hd=>?_
   have hd1:1<=d:=(mI.mp (mf.mp hd).1).1
   have hd_pos:(0:V) < (d:V):=by exact_mod_cast (by omega:0 < d)
   have hd_gt:x^((1:V)/3) < (d:V):=(mf.mp hd).2.1
   have h1:1<=x^(-α/3)*(d:V)^α:=by
    have hpow:=rle (by positivity) hd_gt.le hα_pos.le
    rw [<-rmul hx_pos.le] at hpow
    have heq:x^(-α/3)=(x^((1:V)/3*α))⁻¹:=by
     rw [<-rpow_neg hx_pos.le];congr 1;ring
    rw [heq,inv_mul_eq_div,one_le_div (rp hx_pos _)]
    exact hpow
   have hrew:x^(-α/3)*(((d.divisors.card:V)^(0:ℕ))*(ρ d:V)/(d:V)^(1 - α))=((ρ d:V)/(d:V))*(x^(-α/3)*(d:V)^α):=by
    simp only [pow_zero,one_mul]
    have hd_split:(d:V)^(1 - α)=(d:V)/(d:V)^α:=by
     rw [rpow_sub hd_pos,rp1]
    rw [hd_split];field_simp [hd_pos.ne',(rp hd_pos α).ne']
   rw [hrew]
   exact le_mul_of_one_le_right (by positivity) h1
  have hPz_le_fl:∀ p∈Pz,p<=⌊x⌋₊:=fun p hp =>
   (mI.mp (mf.mp hp).1).2.trans (Nat.floor_mono hz_le_x)
  have heuler:=hCtail0 Pz (fun p hp=>(mf.mp hp).2) hPz_le_fl hα_pos.le hα_le14
   D_mid (fsF _ _) hDmid_pf
  simp only [pow_zero,one_mul] at heuler
  have hprime_sum:(∑ p∈Pz,(ρ p:V)/(p:V)^(1 - α))<=log (log x)+C₂+2+2*C1:=by
   have hexp_sub:∀ u:V,0<=u->u<=1->exp u - 1<=2*u:=by
    intro u hu0 hu1
    have hconv:=convexOn_exp.2 (Set.mem_univ (0:V)) (Set.mem_univ (1:V)) (by linarith:0<=1 - u) hu0 (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one,exp_zero] at hconv
    have he:exp 1 < 3:=lt_trans exp_one_lt_d9 (by norm_num)
    nlinarith
   have hterm_p:∀ p∈Pz,(ρ p:V)/(p:V)^(1 - α)<=(ρ p:V)/(p:V)+(2/log z)*((ρ p:V)*log (p:V)/(p:V)):=by
    intro p hp
    have hpr:=(mf.mp hp).2
    have hp_pos:(0:V) < (p:V):=by exact_mod_cast hpr.pos
    have hp_le_z:(p:V)<=z:=(by exact_mod_cast (mI.mp (mf.mp hp).1).2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (by linarith))
    have hu0:0<=α*log (p:V):=mn hα_pos.le (lnn (by exact_mod_cast hpr.one_le))
    have hu1:α*log (p:V)<=1:=by
     dsimp [α];rw [one_div_mul_eq_div,div_le_one hlogz_pos];exact lll hp_pos hp_le_z
    have hp_pow:(p:V)^α - 1<=2*(α*log (p:V)):=by
     rw [rpd hp_pos,mCm (log (p:V)) α]
     exact hexp_sub _ hu0 hu1
    have hrew:(ρ p:V)/(p:V)^(1 - α)=((ρ p:V)/(p:V))*(p:V)^α:=by
     rw [rpow_sub hp_pos,rp1,div_div_eq_mul_div,mul_div_right_comm]
    rw [hrew]
    have hmul:=mll (show (p:V)^α<=1+2*(α*log (p:V)) by linarith)
     (dn (cn (ρ p)) hp_pos.le)
    refine hmul.trans_eq ?_
    dsimp [α];ring
   calc
    ∑ p∈Pz,(ρ p:V)/(p:V)^(1 - α)
     <= (∑ p∈Pz,(ρ p:V)/(p:V))+(2/log z)*∑ p∈Pz,(ρ p:V)*log (p:V)/(p:V):=by
       rw [sm,<-sA]
       exact sls hterm_p
    _<=(log (log z)+C₂)+(2/log z)*(log z+C1):=by
      have hM2':∑ p∈Pz,(ρ p:V)/(p:V)<=log (log z)+C₂:=by
       linarith [(aLe.mp (hC₂ z hz_ge2)).2]
      have hM1':∑ p∈Pz,(ρ p:V)*log (p:V)/(p:V)<=log z+C1:=by
       linarith [(aLe.mp (hC1 z (by linarith))).2]
      exact aLa hM2' (mll hM1' (by positivity))
    _<=log (log x)+C₂+2+2*C1:=by
      have hll_le:log (log z)<=log (log x):=lll hlogz_pos (lll (exp_pos _) hz_le_x)
      have h2:(2/log z)*(log z+C1)=2+2*C1/log z:=by
       field_simp [hlogz_pos.ne']
      have h3:2*C1/log z<=2*C1:=div_le_self (by positivity) (by linarith)
      linarith
  have hx_neg_pow:x^(-α/3)=(log x)^(-(1/(3*h))):=by
   rw [rpd hx_pos,rpd hlogx_pos]
   congr 1;dsimp [α];rw [hlogz_eq];field_simp [hh_pos.ne',hllx_pos.ne',hlogx_pos.ne']
  have hexp_bound:exp (∑ p∈Pz,(ρ p:V)/(p:V)^(1 - α))<=exp (C₂+2+2*C1)*log x:=by
   calc
    exp (∑ p∈Pz,(ρ p:V)/(p:V)^(1 - α))
     <= exp (log (log x)+(C₂+2+2*C1)):=eLe.mpr (by linarith)
    _=exp (log (log x))*exp (C₂+2+2*C1):=exp_add _ _
    _=exp (C₂+2+2*C1)*log x:=by rw [exp_log hlogx_pos];ring
  have hcnt2:∀ d∈D_mid,(((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V)<=2*x*((ρ d:V)/(d:V)):=by
   intro d hd
   have hd1:1<=d:=(mI.mp (mf.mp hd).1).1
   have hd_pos:(0:V) < (d:V):=by exact_mod_cast (by omega:0 < d)
   have hd_le_x:(d:V)<=x:=(by exact_mod_cast (mI.mp (mf.mp hd).1).2:(d:V)<=(⌊x⌋₊:V)).trans (nfl hx_pos.le)
   have h1:=hcnt_le ⌊x⌋₊ d hd1
   have hdiv_ge1:1<=x/(d:V):=(one_le_div hd_pos).mpr hd_le_x
   have hdiv_fl:(⌊x⌋₊:V)/(d:V)<=x/(d:V):=ddr (nfl hx_pos.le) hd_pos.le
   calc
    (((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V)
     <= ((⌊x⌋₊:V)/(d:V)+1)*(ρ d:V):=h1
    _<=(2*(x/(d:V)))*(ρ d:V):=mlr (by linarith) (cn _)
    _=2*x*((ρ d:V)/(d:V)):=by ring
  simp only [pow_zero,one_mul] at hrankin_sum
  calc
   (T.card:V)
    <= ∑ d∈D_mid,2*x*((ρ d:V)/(d:V)):=hcard_le_sum.trans (sls hcnt2)
   _=2*x*∑ d∈D_mid,(ρ d:V)/(d:V):=(sm _ _ _).symm
   _<=2*x*(x^(-α/3)*(C_tail0*(exp (C₂+2+2*C1)*log x))):=mll (hrankin_sum.trans (mll (heuler.trans (mll hexp_bound hCtail0_pos.le)) (by positivity))) (by positivity)
   _=C_cnt*x*(log x*(log x)^(-(1/(3*h)))):=by
     rw [hx_neg_pow];dsimp [C_cnt];ring
   _=C_cnt*x*(log x)^(1 - 1/(3*h)):=by
     congr 1
     conv_lhs=>arg 1;rw [<-rp1 (log x)]
     rw [<-rpa hlogx_pos,sub_eq_add_neg]
 have hcs:=sum_mul_le_sqrt_mul_sqrt T (fun n=>(Δ (val n):V)^((3:V)/2)) (fun _=>(1:V))
 simp only [mul_one,one_pow,sCt,nSm] at hcs
 have hsq_le:(∑ n∈T,((Δ (val n):V)^((3:V)/2))^2)<=C_W*x*(log x)^K1:=by
  have h1:(∑ n∈T,((Δ (val n):V)^((3:V)/2))^2)<=∑ n∈T,((val n).divisors.card:V)^3:=by
   refine sls fun n hn=>?_
   have hvn1:1<=val n:=n1.mpr (mf.mp hn).2.1
   rw [<-rnc _ 2,<-rmul (cn _),show (3:V)/2*(2:ℕ)=3 by norm_num,
    show (3:V)=(3:ℕ) by norm_num,rnc]
   exact pL (cn _) (by exact_mod_cast hΔ_le_tau (val n) hvn1) 3
  have hsubT:T ⊆ (Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0):=fun n hn=>mf.mpr ⟨(mf.mp hn).1,(mf.mp hn).2.1⟩
  exact h1.trans ((sln hsubT fun _ _ _=>by positivity).trans (hWolke x hx_XW))
 have hprod_le:(∑ n∈T,((Δ (val n):V)^((3:V)/2))^2)*(T.card:V)<=(C_W*C_cnt)*x^2:=by
  have hexp_le0:(K1:V)+(1 - 1/(3*h))<=0:=by
   have h1:3*((K1:V)+1)<=1/h:=by
    rw [lDi hh_pos]
    have:=mll hh_le2 (by positivity:(0:V)<=3*((K1:V)+1))
    rwa [mul_one_div_cancel (by positivity:3*((K1:V)+1) ≠ 0)] at this
   have h2:(K1:V)+1<=1/(3*h):=by
    rw [show (1:V)/(3*h)=(1/h)/3 by ring,lDi (by norm_num)];linarith
   linarith
  have hpow_le1:(log x)^K1*(log x)^(1 - 1/(3*h))<=1:=by
   rw [<-rnc,<-rpa hlogx_pos]
   exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hexp_le0
  calc
   (∑ n∈T,((Δ (val n):V)^((3:V)/2))^2)*(T.card:V)
    <= (C_W*x*(log x)^K1)*(C_cnt*x*(log x)^(1 - 1/(3*h))) :=
     mLm hsq_le hcard_T (cn _) (by positivity)
   _=(C_W*C_cnt*x^2)*((log x)^K1*(log x)^(1 - 1/(3*h))):=by ring
   _<=(C_W*C_cnt*x^2)*1:=mll hpow_le1 (by positivity)
   _=(C_W*C_cnt)*x^2:=by ring
 calc
  ∑ n∈T,(Δ (val n):V)^((3:V)/2)
   <= sqrt (∑ n∈T,((Δ (val n):V)^((3:V)/2))^2)*sqrt (T.card:V):=hcs
  _=sqrt ((∑ n∈T,((Δ (val n):V)^((3:V)/2))^2)*(T.card:V)):=(sqrt_mul (sN fun _ _=>sq_nonneg _) _).symm
  _<=sqrt ((C_W*C_cnt)*x^2):=sqrt_le_sqrt hprod_le
  _=C_sm*x:=by rw [sqrt_mul (by positivity),sqrt_sq hx_pos.le]
lemma z71 {P_set:Finset ℕ} (hP:∀ p∈P_set,p.Prime):Squarefree (∏ p∈P_set,p)/\(∏ p∈P_set,p).primeFactors=P_set:=by
 have hsq:Squarefree (∏ p∈P_set,p):=by
  induction P_set using Finset.induction_on with
  | empty=>simp
  | insert a T ha ih =>
   rw [pIn ha,Nat.squarefree_mul_iff]
   exact ⟨nCr fun b hb =>
    (ncpr (hP a (miS _ _)) (hP b (miO hb))).mpr
     (fun h=>ha (h ▸ hb)),(hP a (miS _ _)).squarefree,
    ih fun b hb=>hP b (miO hb)⟩
 have hpf:(∏ p∈P_set,p).primeFactors=P_set:=by
  ext p;rw [nmp]
  have hne:(∏ q∈P_set,q) ≠ 0:=hsq.ne_zero
  constructor
  .
   rintro ⟨hp,hdvd,_⟩
   obtain ⟨q,hq,hpq⟩:=hp.prime.exists_mem_finset_dvd hdvd
   rwa [(npd hp (hP q hq)).mp hpq]
  . intro hp;exact ⟨hP p hp,dPm _ hp,hne⟩
 exact ⟨hsq,hpf⟩
set_option maxHeartbeats 600000 in
lemma z105 {val ρ:ℕ->ℕ} {g C_pow:ℕ} {h:V} (hg:2<=g) (hCpow:1<=C_pow) (hh_pos:0 < h) (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (hcnt_abs:∀ (N m:ℕ),1<=m ->
   |(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V))
  (hroots_le:∀ N:ℕ,((Icc 1 N).filter (fun n=>val n=0)).card<=g)
  (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
  (hM_prod:∃ c₁:V,0 < c₁/\∀ z:V,(max (g+2) 3:V)<=z->c₁*log z<=∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹)
  (hPf_prod:∃ C_pf:V,0 < C_pf/\∀ x:V,16<=x->∀ a:ℕ,1<=a->(a:V)<=x->(∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹)<=C_pf*log (log x))
  (hSelberg:∀ (s:BoundingSieve) {y:V},1<=y ->
   let D_y:Finset ℕ:=s.prodPrimes.divisors.filter (fun (d:ℕ)=>(d:V)<=y)
   let S:=∑ l∈D_y,s.selbergTerms l
   0 < S/\s.siftedSum<=s.totalMass/S+∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|)
  (hRankinS:∀ (s:BoundingSieve) {y z:V},1<=y->exp 1<=z->(∀ p∈s.prodPrimes.primeFactors,(p:V)<=z)->(y^(-(1/log z))*exp (2*(∑ p∈s.prodPrimes.primeFactors,s.nu p*log (p:V))/log z)<=1/2)->(1/2:V)*(∏ p∈s.prodPrimes.primeFactors,(1 - s.nu p)⁻¹)<=∑ l∈s.prodPrimes.divisors.filter (fun (l:ℕ)=>(l:V)<=y),s.selbergTerms l) :
  ∃ (C_sieve C_err X_s:V),0 < C_sieve/\0 < C_err/\16<=X_s/\∀ x:V,X_s<=x ->
   let z:=exp (h*log x/log (log x))
   ∀ a d:ℕ,1<=a->(a:V)<=x^((1:V)/3)->(∀ p∈a.primeFactors,(p:V)<=z)->1<=d->(d:V)<=x^((1:V)/3)->(∀ p∈d.primeFactors,z < (p:V))->(((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\z128 z (val n)=a/\d ∣ z130 z (val n))).card:V)<=C_sieve*(x*(log (log x))^2/log x)*((ρ a:V)/(a:V))*((ρ d:V)/(d:V))+C_err*x^((7:V)/48):=by
 obtain ⟨C1,hC₁_pos,hC1⟩:=hM1
 obtain ⟨c₁,hc₁_pos,hc₁⟩:=hM_prod
 obtain ⟨C_pf,hCpf_pos,hCpf⟩:=hPf_prod
 let ε_e:V:=1/(48*(C_pow:V))
 have hεe_pos:0 < ε_e:=by dsimp [ε_e];positivity
 obtain ⟨C_ε,hCε_pos,hCε⟩:=z81 hεe_pos
 let C_sieve:V:=2*C_pf/(c₁*h)
 let C_err:V:=C_ε^C_pow*C_ε^C_pow+(g:V)+1
 let M_ll:V:=max 1 (16*h*(2+2*C1+log 2))
 let L_z:V:=max 1 (log (max (g+2) 3:V))
 let L_s:V:=max (exp M_ll) ((L_z/h)^2+16)
 let X_s:V:=max 16 (exp L_s)
 refine ⟨C_sieve,C_err,X_s,by dsimp [C_sieve];positivity,by dsimp [C_err];positivity,lml _ _,?_⟩
 intro x hx z a d ha1 ha_le ha_pf hd1 hd_le hd_pf
 have hx16:16<=x:=(lml _ _).trans hx
 have hx_pos:0 < x:=by linarith
 have hlogx_geL:L_s<=log x:=by
  rw [<-log_exp L_s];exact lll (exp_pos _) ((lmr _ _).trans hx)
 have hlogx_ge16:16<=log x:=lTr (by
  have:16<=(L_z/h)^2+16:=by linarith [sq_nonneg (L_z/h)]
  exact this.trans (lmr _ _)) hlogx_geL
 have hlogx_pos:0 < log x:=by linarith
 have hllx_geM:M_ll<=log (log x):=by
  rw [<-log_exp M_ll];exact lll (exp_pos _) ((lml _ _).trans hlogx_geL)
 have hllx_ge1:1<=log (log x):=(lml _ _).trans hllx_geM
 have hllx_pos:0 < log (log x):=by linarith
 have hllx_le_sqrt:log (log x)<=sqrt (log x):=by
  have hsq_pos:0 < sqrt (log x):=sqrt_pos.mpr hlogx_pos
  have h1:=ll1 (div_pos hsq_pos (by norm_num:(0:V) < 2))
  rw [log_div hsq_pos.ne' (by norm_num)] at h1
  have hlog2_lt1:log 2 < 1:=by
   rw [log_lt_iff_lt_exp (by norm_num)];linarith [exp_one_gt_d9]
  have hsq_log:log (log x)=2*log (sqrt (log x)):=by
   have hsq:log x=sqrt (log x)^2:=(sq_sqrt hlogx_pos.le).symm
   conv_lhs=>rw [hsq,log_pow]
   push_cast;rfl
  linarith
 have hlogz_eq:log z=h*log x/log (log x):=log_exp _
 have hlogz_geLz:L_z<=log z:=by
  have hLz_pos:0 < L_z:=lTl zero_lt_one (lml _ _)
  rw [hlogz_eq,lDi hllx_pos]
  have hsq_ge:L_z/h<=sqrt (log x):=by
   rw [le_sqrt (by positivity) hlogx_pos.le]
   have:(L_z/h)^2+16<=log x:=(lmr _ _).trans hlogx_geL
   linarith
  have hm:=mlr hsq_ge (sqrt_nonneg (log x))
  rw [mul_self_sqrt hlogx_pos.le] at hm
  have h2:=mll hm hh_pos.le
  have hlhs:h*(L_z/h*sqrt (log x))=L_z*sqrt (log x):=by
   field_simp [hh_pos.ne']
  nlinarith
 have hlogz_ge1:1<=log z:=(lml _ _).trans hlogz_geLz
 have hlogz_pos:0 < log z:=by linarith
 have hz_ge_e:exp 1<=z:=by
  rw [<-log_le_log_iff (exp_pos 1) (exp_pos _),log_exp];exact hlogz_ge1
 have hz_ge_max:(max (g+2) 3:V)<=z:=by
  have hpos_m:(0:V) < (max (g+2) 3:V):=by positivity
  rw [<-log_le_log_iff hpos_m (exp_pos _)]
  exact (lmr _ _).trans hlogz_geLz
 let N:ℕ:=⌊x⌋₊
 let y:V:=x^((1:V)/16)
 have hy_ge1:1<=y:=one_le_rpow (by linarith) (by norm_num)
 let P_set:Finset ℕ:=(Icc (g+1) ⌊z⌋₊).filter (fun p=>p.Prime/\¬ p ∣ a/\0 < ρ p)
 let P:ℕ:=∏ p∈P_set,p
 have hP_prop:=z71 (P_set:=P_set) (fun p hp=>(mf.mp hp).2.1)
 have hP_sqf:Squarefree P:=hP_prop.1
 have hP_pf:P.primeFactors=P_set:=hP_prop.2
 have hcop_ad:Nat.Coprime a d:=by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  let p:=(Nat.gcd a d).minFac
  have hp_pr:p.Prime:=Nat.minFac_prime hne
  have hp_a:p ∣ a:=dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_left a d)
  have hp_d:p ∣ d:=dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_right a d)
  have h1:=ha_pf p (nmp.mpr ⟨hp_pr,hp_a,by omega⟩)
  have h2:=hd_pf p (nmp.mpr ⟨hp_pr,hp_d,by omega⟩)
  linarith
 have hcop_P_ad:Nat.Coprime P (a*d):=by
  refine Nat.Coprime.prod_left fun p hp=>?_
  rw [mf,mI] at hp
  have hnd_a:¬ p ∣ a:=hp.2.2.1
  have hnd_d:¬ p ∣ d:=fun hdvd=>by
   have hgt:=hd_pf p (nmp.mpr ⟨hp.2.1,hdvd,by omega⟩)
   have hle:(p:V)<=z:=(by exact_mod_cast hp.1.2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (exp_pos _).le)
   linarith
  exact (hp.2.1.coprime_iff_not_dvd.mpr hnd_a).mul_right (hp.2.1.coprime_iff_not_dvd.mpr hnd_d)
 let A_ad:Finset ℕ:=(Icc 1 N).filter (fun n=>val n ≠ 0/\a*d ∣ val n)
 let nu_fn:ArithmeticFunction V :=
  ⟨fun e=>if e=0 then 0 else (ρ e:V)/(e:V),by simp⟩
 have hnu_mult:nu_fn.IsMultiplicative:=by
  refine ⟨by simp [nu_fn,hρ1],fun {m n} hcop=>?_⟩
  by_cases hm0:m=0
  . simp [nu_fn,hm0]
  by_cases hn0:n=0
  . simp [nu_fn,hn0]
  simp only [nu_fn,ArithmeticFunction.coe_mk,if_neg (mul_ne_zero hm0 hn0),if_neg hm0,if_neg hn0]
  rw [hρ_mult m n hcop,ncm,ncm];ring
 let s:BoundingSieve :=
  {
   support:=A_ad.image val
   prodPrimes:=P
   prodPrimes_squarefree:=hP_sqf
   weights:=fun v=>((A_ad.filter (fun n=>val n=v)).card:V)
   weights_nonneg:=fun _=>cn _
   totalMass:=(N:V)*(ρ (a*d):V)/((a*d:ℕ):V)
   nu:=nu_fn
   nu_mult:=hnu_mult
   nu_pos_of_prime:=fun p hp hdvd=>by
    have hmem:p∈P_set:=hP_pf ▸ nmp.mpr ⟨hp,hdvd,hP_sqf.ne_zero⟩
    have hpos:0 < ρ p:=(mf.mp hmem).2.2.2
    simp only [nu_fn,ArithmeticFunction.coe_mk,if_neg hp.ne_zero]
    exact div_pos (by exact_mod_cast hpos) (by exact_mod_cast hp.pos)
   nu_lt_one_of_prime:=fun p hp hdvd=>by
    have hmem:p∈P_set:=hP_pf ▸ nmp.mpr ⟨hp,hdvd,hP_sqf.ne_zero⟩
    have hgt:g+1<=p:=(mI.mp (mf.mp hmem).1).1
    simp only [nu_fn,ArithmeticFunction.coe_mk,if_neg hp.ne_zero]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast lLt (hρ_prime p hp) (by omega) }
 have hNad_le:(((Icc 1 N).filter (fun n=>val n ≠ 0/\z128 z (val n)=a/\d ∣ z130 z (val n))).card:V)<=s.siftedSum:=by
  have hsift_eq:s.siftedSum=((A_ad.filter (fun n=>Nat.Coprime P (val n))).card:V):=by
   unfold BoundingSieve.siftedSum
   dsimp [s]
   rw [<-sFt]
   have hfib:=card_eq_sum_card_fiberwise
    (s:=A_ad.filter (fun n=>Nat.Coprime P (val n)))
    (t:=(A_ad.image val).filter (fun v=>Nat.Coprime P v))
    (f:=val) (fun n hn=>mf.mpr ⟨mem_image_of_mem val (mf.mp hn).1,(mf.mp hn).2⟩)
   rw [hfib,Nat.cast_sum]
   refine sc rfl fun v hv=>?_
   congr 1;congr 1
   ext n;simp only [mf]
   constructor
   . rintro ⟨hn,rfl⟩;exact ⟨⟨hn,(mf.mp hv).2⟩,rfl⟩
   . rintro ⟨⟨hn,_⟩,rfl⟩;exact ⟨hn,rfl⟩
  rw [hsift_eq]
  refine Nat.cast_le.mpr (cLc fun n hn=>?_)
  rw [mf] at hn
  obtain ⟨hnI,hvn0,hsm_eq,hd_dvd⟩:=hn
  have hvn1:1<=val n:=n1.mpr hvn0
  obtain ⟨hmul,_,_,_,_,hrg_pf⟩:=z58 z hvn1
  have had_dvd:a*d ∣ val n:=by
   rw [<-hmul,hsm_eq];exact nMd a hd_dvd
  have hcop_P:Nat.Coprime P (val n):=by
   refine Nat.Coprime.prod_left fun p hp=>?_
   rw [mf,mI] at hp
   refine hp.2.1.coprime_iff_not_dvd.mpr fun hdvd=>?_
   rw [<-hmul,hsm_eq] at hdvd
   rcases hp.2.1.dvd_mul.mp hdvd with h1 | h2
   . exact hp.2.2.1 h1
   .
    have hgt:=hrg_pf p (nmp.mpr ⟨hp.2.1,h2,by
     have:=(z58 z hvn1).2.2.2.1;omega⟩)
    have hle:(p:V)<=z:=(by exact_mod_cast hp.1.2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (exp_pos _).le)
    linarith
  exact mf.mpr ⟨mf.mpr ⟨hnI,hvn0,had_dvd⟩,hcop_P⟩
 obtain ⟨hS_pos,hselb⟩:=hSelberg s hy_ge1
 let D_y:Finset ℕ:=P.divisors.filter (fun (e:ℕ)=>(e:V)<=y)
 let S:V:=∑ l∈D_y,s.selbergTerms l
 have hS_ge:(c₁*h/(2*C_pf))*(log x/(log (log x))^2)<=S:=by
  have hrankin_cond:y^(-(1/log z))*exp (2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z)<=1/2:=by
   have hsum_p:(∑ p∈P.primeFactors,s.nu p*log (p:V))<=log z+C1:=by
    have hsub:P.primeFactors ⊆ (Icc 1 ⌊z⌋₊).filter Nat.Prime:=by
     rw [hP_pf];intro p hp;rw [mf,mI] at hp
     exact mf.mpr ⟨mI.mpr ⟨hp.2.1.one_le,hp.1.2⟩,hp.2.1⟩
    have hcongr:(∑ p∈P.primeFactors,s.nu p*log (p:V))=∑ p∈P.primeFactors,(ρ p:V)*log (p:V)/(p:V):=by
     refine sc rfl fun p hp=>?_
     have hpr:=ppf hp
     simp only [s,nu_fn,ArithmeticFunction.coe_mk,if_neg hpr.ne_zero];ring
    rw [hcongr]
    have hz1:(1:V)<=z:=lTr (by linarith [a1e (1:V)]) hz_ge_e
    have hle_sub:(∑ p∈P.primeFactors,(ρ p:V)*log (p:V)/(p:V))<=∑ p∈(Icc 1 ⌊z⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V):=sln hsub fun p hp _ =>
      dn (mn (cn (ρ p)) (lnn (show (1:V)<=(p:V) by exact_mod_cast (mf.mp hp).2.one_le)))
       (cn p)
    linarith [(aLe.mp (hC1 z hz1)).2]
   have hexp_arg:2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z<=2+2*C1:=by
    calc
     2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z
      <= 2*(log z+C1)/log z:=ddr (by linarith) hlogz_pos.le
     _=2+2*C1/log z:=by field_simp [hlogz_pos.ne']
     _<=2+2*C1:=by linarith [div_le_self (by positivity:(0:V)<=2*C1) hlogz_ge1]
   have hy_pow:y^(-(1/log z))=exp (-(log (log x)/(16*h))):=by
    dsimp [y]
    rw [<-rmul hx_pos.le,rpd hx_pos,hlogz_eq]
    congr 1;field_simp [hh_pos.ne',hllx_pos.ne',hlogx_pos.ne']
   rw [hy_pow,<-exp_add]
   have hll_big:2+2*C1+log 2<=log (log x)/(16*h):=by
    rw [lDi (by positivity:(0:V) < 16*h)]
    have:=(lmr (1:V) _).trans hllx_geM
    linarith
   calc
    exp (-(log (log x)/(16*h))+2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z)
     <= exp (-log 2):=eLe.mpr (by linarith)
    _=1/2:=by rw [exp_neg,exp_log (by norm_num),one_div]
  have hP_le_z:∀ p∈P.primeFactors,(p:V)<=z:=fun p hp=>by
   rw [hP_pf,mf,mI] at hp
   exact (by exact_mod_cast hp.1.2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (exp_pos _).le)
  have hR:=hRankinS s hy_ge1 hz_ge_e hP_le_z hrankin_cond
  have hprod_all:(∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹)<=(∏ p∈P.primeFactors,(1 - s.nu p)⁻¹)*(C_pf*log (log x)):=by
   let Q_all:=(Icc (g+1) ⌊z⌋₊).filter Nat.Prime
   have hQ_pos:∀ p∈Q_all,0 < (1 - (ρ p:V)/(p:V))⁻¹:=fun p hp=>by
    rw [mf,mI] at hp
    rw [inv_pos,sPs,div_lt_one (by exact_mod_cast hp.2.pos)]
    exact_mod_cast lLt (hρ_prime p hp.2) (by omega)
   have hQ_ge1:∀ p∈Q_all,1<=(1 - (ρ p:V)/(p:V))⁻¹:=fun p hp =>
    (one_le_inv₀ (inv_pos.mp (hQ_pos p hp))).mpr (by linarith [show (0:V)<=(ρ p:V)/(p:V) by positivity])
   rw [<-pFm Q_all (fun p=>¬ p ∣ a)]
   have hfac1:(∏ p∈Q_all.filter (fun p=>¬ p ∣ a),(1 - (ρ p:V)/(p:V))⁻¹)=∏ p∈P.primeFactors,(1 - s.nu p)⁻¹:=by
    rw [hP_pf]
    have hsub:P_set ⊆ Q_all.filter (fun p=>¬ p ∣ a):=fun p hp=>by
     simp only [P_set,Q_all,mf] at hp ⊢;exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2.1⟩
    rw [<-prod_subset hsub]
    .
     refine prod_congr rfl fun p hp=>?_
     have hpr:=(mf.mp hp).2.1
     simp only [s,nu_fn,ArithmeticFunction.coe_mk,if_neg hpr.ne_zero]
    .
     intro p hp hnot
     simp only [P_set,Q_all,mf] at hp hnot
     have h0:ρ p=0:=by
      by_contra hne
      exact hnot ⟨hp.1.1,hp.1.2,hp.2,nPos hne⟩
     simp [h0]
   have hfac2:(∏ p∈Q_all.filter (fun p=>¬ ¬ p ∣ a),(1 - (ρ p:V)/(p:V))⁻¹)<=C_pf*log (log x):=by
    have hsub:Q_all.filter (fun p=>¬ ¬ p ∣ a) ⊆ a.primeFactors.filter (fun p=>g < p):=by
     intro p hp
     simp only [Q_all,mf,mI,not_not] at hp
     exact mf.mpr ⟨nmp.mpr ⟨hp.1.2,hp.2,by omega⟩,by omega⟩
    have ha_le_x:(a:V)<=x:=ha_le.trans (by
     conv_rhs=>rw [<-rp1 x]
     exact rlex (by linarith) (by norm_num))
    have hge1:∀ p∈a.primeFactors.filter (fun p=>g < p),(1:V)<=(1 - (ρ p:V)/(p:V))⁻¹:=by
     intro p hp
     rw [mf] at hp
     have hpr:=ppf hp.1
     have hpos:0 < 1 - (ρ p:V)/(p:V):=by
      rw [sPs,div_lt_one (by exact_mod_cast hpr.pos)]
      exact_mod_cast lLt (hρ_prime p hpr) hp.2
     exact (one_le_inv₀ hpos).mpr (by linarith [show (0:V)<=(ρ p:V)/(p:V) by positivity])
    have hprod_le:(∏ p∈Q_all.filter (fun p=>¬ ¬ p ∣ a),(1 - (ρ p:V)/(p:V))⁻¹)<=∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹:=by
     rw [<-prod_sdiff hsub]
     have hone_sdiff:∀ (T:Finset ℕ),(∀ p∈T,(1:V)<=(1 - (ρ p:V)/(p:V))⁻¹)->1<=∏ p∈T,(1 - (ρ p:V)/(p:V))⁻¹:=fun T hT=>by
      induction T using Finset.induction_on with
      | empty=>simp
      | insert q U hq ih =>
       rw [pIn hq]
       exact one_le_mul_of_one_le_of_one_le (hT q (miS _ _))
        (ih fun p hp=>hT p (miO hp))
     refine le_mul_of_one_le_left (prod_nonneg fun p hp=>by linarith [hge1 p (hsub hp)]) ?_
     exact hone_sdiff _ fun p hp=>hge1 p (mSd.mp hp).1
    exact hprod_le.trans (hCpf x hx16 a ha1 ha_le_x)
   rw [hfac1]
   exact mll hfac2 (prod_nonneg fun p hp =>
    inv_nonneg.mpr (sPs.mpr (s.nu_lt_one_of_prime p (ppf hp) (dpf hp))).le)
  have hprod_ge:(c₁*h/C_pf)*(log x/(log (log x))^2)<=∏ p∈P.primeFactors,(1 - s.nu p)⁻¹:=by
   have h1:=hc₁ z hz_ge_max
   have h2:c₁*log z<=(∏ p∈P.primeFactors,(1 - s.nu p)⁻¹)*(C_pf*log (log x)):=h1.trans hprod_all
   rw [hlogz_eq] at h2
   have hdiv:=ddr h2 (mul_pos hCpf_pos hllx_pos).le
   rw [mul_div_cancel_right₀ _ (mul_pos hCpf_pos hllx_pos).ne'] at hdiv
   refine lTr ?_ hdiv
   apply le_of_eq;field_simp [hCpf_pos.ne',hllx_pos.ne']
  calc
   (c₁*h/(2*C_pf))*(log x/(log (log x))^2)
    = (1/2:V)*((c₁*h/C_pf)*(log x/(log (log x))^2)):=by ring
   _<=(1/2:V)*(∏ p∈P.primeFactors,(1 - s.nu p)⁻¹):=mll hprod_ge (by norm_num)
   _<=S:=hR
 have hmain_le:s.totalMass/S<=C_sieve*(x*(log (log x))^2/log x)*((ρ a:V)/(a:V))*((ρ d:V)/(d:V)):=by
  have htm_le:s.totalMass<=x*((ρ a:V)/(a:V))*((ρ d:V)/(d:V)):=by
   dsimp [s]
   rw [hρ_mult a d hcop_ad,ncm,ncm]
   have hfl:(N:V)<=x:=nfl hx_pos.le
   calc
    (N:V)*((ρ a:V)*(ρ d:V))/((a:V)*(d:V))
     = (N:V)*(((ρ a:V)/(a:V))*((ρ d:V)/(d:V))):=by ring
    _<=x*(((ρ a:V)/(a:V))*((ρ d:V)/(d:V))) :=
      mlr hfl (by positivity)
    _=x*((ρ a:V)/(a:V))*((ρ d:V)/(d:V)):=by ring
  have hS_lo_pos:0 < (c₁*h/(2*C_pf))*(log x/(log (log x))^2):=by positivity
  calc
   s.totalMass/S
    <= (x*((ρ a:V)/(a:V))*((ρ d:V)/(d:V)))/((c₁*h/(2*C_pf))*(log x/(log (log x))^2)):=div_le_div₀ (mn (mn hx_pos.le (dn (cn _) (cn _))) (dn (cn _) (cn _))) htm_le hS_lo_pos hS_ge
   _=C_sieve*(x*(log (log x))^2/log x)*((ρ a:V)/(a:V))*((ρ d:V)/(d:V)):=by
     dsimp [C_sieve];field_simp [hc₁_pos.ne',hh_pos.ne',hCpf_pos.ne',hlogx_pos.ne',hllx_pos.ne']
 have herr_le:(∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|)<=C_err*x^((7:V)/48):=by
  have hrem_e:∀ e:ℕ,e ∣ P->|s.rem e| <= (ρ e:V)*(ρ (a*d):V)+(g:V):=by
   intro e heP
   have he_ne0:e ≠ 0:=nZd hP_sqf.ne_zero heP
   have hcop_e:Nat.Coprime e (a*d):=hcop_P_ad.coprime_dvd_left heP
   have hmult_eq:s.multSum e=(((Icc 1 N).filter (fun n=>val n ≠ 0/\e*(a*d) ∣ val n)).card:V):=by
    unfold BoundingSieve.multSum
    dsimp [s]
    rw [<-sFt]
    have hfib:=card_eq_sum_card_fiberwise
     (s:=A_ad.filter (fun n=>e ∣ val n))
     (t:=(A_ad.image val).filter (fun v=>e ∣ v))
     (f:=val) (fun n hn=>mf.mpr ⟨mem_image_of_mem val (mf.mp hn).1,(mf.mp hn).2⟩)
    have heq_set:A_ad.filter (fun n=>e ∣ val n)=(Icc 1 N).filter (fun n=>val n ≠ 0/\e*(a*d) ∣ val n):=by
     ext n;simp only [A_ad,mf]
     constructor
     .
      rintro ⟨⟨hnI,hvn0,had⟩,he⟩
      exact ⟨hnI,hvn0,hcop_e.mul_dvd_of_dvd_of_dvd he had⟩
     .
      rintro ⟨hnI,hvn0,head⟩
      exact ⟨⟨hnI,hvn0,dTr (dvd_mul_left _ _) head⟩,dTr (dMR _ _) head⟩
    rw [<-heq_set,hfib,Nat.cast_sum]
    refine sc rfl fun v hv=>?_
    congr 1;congr 1
    ext n;simp only [mf]
    constructor
    . rintro ⟨hn,rfl⟩;exact ⟨⟨hn,(mf.mp hv).2⟩,rfl⟩
    . rintro ⟨⟨hn,_⟩,rfl⟩;exact ⟨hn,rfl⟩
   have hnu_mass:s.nu e*s.totalMass=(N:V)*(ρ (e*(a*d)):V)/((e*(a*d):ℕ):V):=by
    simp only [s,nu_fn,ArithmeticFunction.coe_mk,if_neg he_ne0]
    rw [hρ_mult e (a*d) hcop_e]
    simp only [ncm,div_eq_mul_inv,mul_inv]
    ring
   have hdiff_nz:|(((Icc 1 N).filter (fun n=>val n ≠ 0/\e*(a*d) ∣ val n)).card:V) - (((Icc 1 N).filter (fun n=>e*(a*d) ∣ val n)).card:V)| <= (g:V):=by
    let S_all:=(Icc 1 N).filter (fun n=>e*(a*d) ∣ val n)
    have hsplit:=card_filter_add_card_filter_not (s:=S_all) (p:=fun n=>val n ≠ 0)
    have h1:S_all.filter (fun n=>val n ≠ 0)=(Icc 1 N).filter (fun n=>val n ≠ 0/\e*(a*d) ∣ val n):=by
     ext n;simp only [S_all,mf];tauto
    have h2:(S_all.filter (fun n=>¬ val n ≠ 0)).card<=g:=by
     refine (cLc fun n hn=>?_).trans (hroots_le N)
     simp only [S_all,mf,not_not] at hn ⊢;exact ⟨hn.1.1,hn.2⟩
    rw [h1] at hsplit
    have hsub:(((Icc 1 N).filter (fun n=>val n ≠ 0/\e*(a*d) ∣ val n)).card:V) - (S_all.card:V)=-((S_all.filter (fun n=>¬ val n ≠ 0)).card:V):=by
     have:(((Icc 1 N).filter (fun n=>val n ≠ 0/\e*(a*d) ∣ val n)).card:V)+((S_all.filter (fun n=>¬ val n ≠ 0)).card:V)=(S_all.card:V):=by exact_mod_cast hsplit
     linarith
    rw [hsub,abs_neg,aOn (cn _)]
    exact_mod_cast h2
   have hcnt_m:=hcnt_abs N (e*(a*d)) (Nat.mul_pos (nPos he_ne0) (Nat.mul_pos (by omega) (by omega)))
   unfold BoundingSieve.rem
   rw [hmult_eq,hnu_mass]
   have htri:=abs_sub_le
    (((Icc 1 N).filter (fun n=>val n ≠ 0/\e*(a*d) ∣ val n)).card:V)
    (((Icc 1 N).filter (fun n=>e*(a*d) ∣ val n)).card:V)
    ((N:V)*(ρ (e*(a*d)):V)/((e*(a*d):ℕ):V))
   have hρ_split:(ρ (e*(a*d)):V)=(ρ e:V)*(ρ (a*d):V):=by
    rw [hρ_mult e (a*d) hcop_e,ncm]
   linarith
  have hρ_ad_le:(ρ (a*d):V)<=C_ε^C_pow*x^((1:V)/72):=by
   have had1:1<=a*d:=Nat.mul_pos (by omega) (by omega)
   have had_le:((a*d:ℕ):V)<=x^((2:V)/3):=by
    rw [ncm]
    calc
     (a:V)*(d:V)<=x^((1:V)/3)*x^((1:V)/3) :=
       mLm ha_le hd_le (cn _) (by positivity)
     _=x^((2:V)/3):=by rw [<-rpa hx_pos];norm_num
   calc
    (ρ (a*d):V)<=(((a*d).divisors.card:V))^C_pow:=by exact_mod_cast z120 hρ1 hρ_mult hρ_pp had1
    _<=(C_ε*((a*d:ℕ):V)^ε_e)^C_pow:=pL (cn _) (hCε (a*d) had1) C_pow
    _=C_ε^C_pow*(((a*d:ℕ):V)^ε_e)^C_pow:=mul_pow _ _ _
    _<=C_ε^C_pow*((x^((2:V)/3))^ε_e)^C_pow :=
      mll (pL (by positivity) (rle (cn _) had_le hεe_pos.le) C_pow) (by positivity)
    _=C_ε^C_pow*x^((1:V)/72):=by
      congr 1
      rw [<-rnc,<-rmul (by positivity),<-rmul hx_pos.le]
      congr 1;dsimp [ε_e];field_simp [(ncp.mpr hCpow).ne'];ring
  have hterm_le:∀ d₁∈D_y,∀ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)| <= C_err*x^((1:V)/48):=by
   intro d₁ hd₁ d₂ hd₂
   have hd1_dvd:d₁ ∣ P:=dmd (mf.mp hd₁).1
   have hd2_dvd:d₂ ∣ P:=dmd (mf.mp hd₂).1
   have hlcm_dvd:Nat.lcm d₁ d₂ ∣ P:=Nat.lcm_dvd hd1_dvd hd2_dvd
   have hlcm1:1<=Nat.lcm d₁ d₂:=nPos (nZd hP_sqf.ne_zero hlcm_dvd)
   have hlcm_le:((Nat.lcm d₁ d₂:ℕ):V)<=x^((1:V)/8):=by
    have h1:Nat.lcm d₁ d₂<=d₁*d₂:=nld
     (Nat.mul_pos (nPos (nZd hP_sqf.ne_zero hd1_dvd)) (nPos (nZd hP_sqf.ne_zero hd2_dvd))) (Nat.lcm_dvd_mul d₁ d₂)
    have h1R:((Nat.lcm d₁ d₂:ℕ):V)<=(d₁:V)*(d₂:V):=by exact_mod_cast h1
    calc
     ((Nat.lcm d₁ d₂:ℕ):V)<=(d₁:V)*(d₂:V):=h1R
     _<=y*y:=mLm (mf.mp hd₁).2 (mf.mp hd₂).2 (cn _) (by positivity)
     _=x^((1:V)/8):=by dsimp [y];rw [<-rpa hx_pos];norm_num
   have hρ_lcm_le:(ρ (Nat.lcm d₁ d₂):V)<=C_ε^C_pow*x^((1:V)/384):=by
    calc
     (ρ (Nat.lcm d₁ d₂):V)<=(((Nat.lcm d₁ d₂).divisors.card:V))^C_pow:=by
       exact_mod_cast z120 hρ1 hρ_mult hρ_pp hlcm1
     _<=(C_ε*((Nat.lcm d₁ d₂:ℕ):V)^ε_e)^C_pow:=pL (cn _) (hCε (Nat.lcm d₁ d₂) hlcm1) C_pow
     _=C_ε^C_pow*(((Nat.lcm d₁ d₂:ℕ):V)^ε_e)^C_pow:=mul_pow _ _ _
     _<=C_ε^C_pow*((x^((1:V)/8))^ε_e)^C_pow :=
       mll (pL (by positivity) (rle (cn _) hlcm_le hεe_pos.le) C_pow) (by positivity)
     _=C_ε^C_pow*x^((1:V)/384):=by
       congr 1
       rw [<-rnc,<-rmul (by positivity),<-rmul hx_pos.le]
       congr 1;dsimp [ε_e];field_simp [(ncp.mpr hCpow).ne'];ring
   have hxpow_le:x^((1:V)/384)*x^((1:V)/72)<=x^((1:V)/48):=by
    rw [<-rpa hx_pos]
    exact rlex (by linarith) (by norm_num)
   have hxpow_ge1:1<=x^((1:V)/48):=one_le_rpow (by linarith) (by norm_num)
   calc
    |s.rem (Nat.lcm d₁ d₂)|
     <= (ρ (Nat.lcm d₁ d₂):V)*(ρ (a*d):V)+(g:V):=hrem_e _ hlcm_dvd
    _<=(C_ε^C_pow*x^((1:V)/384))*(C_ε^C_pow*x^((1:V)/72))+(g:V) :=
      aLa (mLm hρ_lcm_le hρ_ad_le (cn _) (by positivity)) le_rfl
    _=(C_ε^C_pow*C_ε^C_pow)*(x^((1:V)/384)*x^((1:V)/72))+(g:V):=by ring
    _<=(C_ε^C_pow*C_ε^C_pow)*x^((1:V)/48)+(g:V)*x^((1:V)/48) :=
      aLa (mll hxpow_le (by positivity))
       (le_mul_of_one_le_right (cn _) hxpow_ge1)
    _<=C_err*x^((1:V)/48):=by
      dsimp [C_err];nlinarith [rp hx_pos ((1:V)/48)]
  have hDy_card:(D_y.card:V)<=x^((1:V)/16):=by
   have hsub:D_y ⊆ Icc 1 ⌊y⌋₊:=fun e he=>by
    rw [mf,nmd] at he
    exact mI.mpr ⟨nPos (nZd he.1.2 he.1.1),(nlf (by positivity)).mpr he.2⟩
   have hc:D_y.card<=⌊y⌋₊:=(cLc hsub).trans (by simp)
   exact (by exact_mod_cast hc:(D_y.card:V)<=(⌊y⌋₊:V)).trans (nfl (by positivity))
  calc
   ∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|
    <= ∑ _d₁∈D_y,∑ _d₂∈D_y,(C_err*x^((1:V)/48)):=sls fun d₁ hd₁=>sls fun d₂ hd₂=>hterm_le d₁ hd₁ d₂ hd₂
   _=(D_y.card:V)*(D_y.card:V)*(C_err*x^((1:V)/48)):=by
     simp only [sCt,nSm];ring
   _<=(x^((1:V)/16)*x^((1:V)/16))*(C_err*x^((1:V)/48)) :=
     mlr (mLm hDy_card hDy_card (cn _) (by positivity)) (by positivity)
   _=C_err*(x^((1:V)/16)*x^((1:V)/16)*x^((1:V)/48)):=by ring
   _=C_err*x^((7:V)/48):=by
     rw [<-rpa hx_pos,<-rpa hx_pos];congr 2;norm_num
 exact hNad_le.trans (hselb.trans (aLa hmain_le herr_le))
set_option maxHeartbeats 600000 in
theorem z92 {val ρ Δ:ℕ->ℕ} {g C_f C_pow:ℕ} (hg:2<=g) (hCf:1<=C_f) (hCpow:1<=C_pow) (hval_le:∀ n:ℕ,1<=n->val n<=C_f*n^g) (hΔ_zero:Δ 0=0) (hΔ_le_tau:∀ m:ℕ,1<=m->Δ m<=m.divisors.card) (hΔ_mul:∀ a b:ℕ,1<=a->1<=b->Δ (a*b)<=Δ a*b.divisors.card) (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (hcnt_abs:∀ (N m:ℕ),1<=m ->
   |(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V))
  (hroots_le:∀ N:ℕ,((Icc 1 N).filter (fun n=>val n=0)).card<=g)
  (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
  (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂)
  (hM_prod:∃ c₁:V,0 < c₁/\∀ z:V,(max (g+2) 3:V)<=z->c₁*log z<=∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹)
  (hPf_prod:∃ C_pf:V,0 < C_pf/\∀ x:V,16<=x->∀ a:ℕ,1<=a->(a:V)<=x->(∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹)<=C_pf*log (log x))
  (hLemma22:∃ C22:V,0 < C22/\∀ x:V,exp 1<=x->(∑ n∈Icc 1 ⌊x⌋₊,((Δ n:V)^((3:V)/2))*(ρ n:V)/(n:V))<=C22*(log x)^((2:V)^((3:V)/2) - 29/20))
  (hLandreau:∀ {m k s:ℕ},1<=m->1<=k->1<=s->(m.divisors.card)^s<=k^((k - 1)*s)*∑ d∈m.divisors.filter (fun d=>d^k<=m),(d.divisors.card)^((2*k^2+1)*s))
  (hEuler_unif:∀ (M:ℕ),∃ C_tail:V,0 < C_tail/\∀ (Pset:Finset ℕ),(∀ p∈Pset,p.Prime)->∀ {N:ℕ},(∀ p∈Pset,p<=N)->∀ {α:V},0<=α->α<=1/4->∀ (S:Finset ℕ),S ⊆ Icc 1 N->(∀ d∈S,∀ p∈d.primeFactors,p∈Pset)->(∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))<=C_tail*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)))
  (hSelberg:∀ (s:BoundingSieve) {y:V},1<=y ->
   let D_y:Finset ℕ:=s.prodPrimes.divisors.filter (fun (d:ℕ)=>(d:V)<=y)
   let S:=∑ l∈D_y,s.selbergTerms l
   0 < S/\s.siftedSum<=s.totalMass/S+∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|)
  (hRankinS:∀ (s:BoundingSieve) {y z:V},1<=y->exp 1<=z->(∀ p∈s.prodPrimes.primeFactors,(p:V)<=z)->(y^(-(1/log z))*exp (2*(∑ p∈s.prodPrimes.primeFactors,s.nu p*log (p:V))/log z)<=1/2)->(1/2:V)*(∏ p∈s.prodPrimes.primeFactors,(1 - s.nu p)⁻¹)<=∑ l∈s.prodPrimes.divisors.filter (fun (l:ℕ)=>(l:V)<=y),s.selbergTerms l) :
  ∃ (C_T:V) (M_T:ℕ) (X_T:V),0 < C_T/\16<=X_T/\∀ x:V,X_T<=x->(∑ n∈Icc 1 ⌊x⌋₊,(Δ (val n):V)^((3:V)/2))<=C_T*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
 have hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N:V)/(m:V)+1)*(ρ m:V):=fun N m hm=>by
  have h:=(aLe.mp (hcnt_abs N m hm)).2
  linarith [show (N:V)*(ρ m:V)/(m:V)+(ρ m:V)=((N:V)/(m:V)+1)*(ρ m:V) by ring]
 obtain ⟨K1,C_W,X_W,hCW_pos,hXW_ge,hWolke⟩:=z87 hg hCf hval_le hcnt_le hM2
  (fun hm hk hs=>hLandreau hm hk hs) (fun M P hP N hN α hα0 hα1=>by
   obtain ⟨C,hC,h⟩:=hEuler_unif M;exact ⟨C,hC,h P hP hN hα0 hα1⟩) hEuler_unif (C_pow:=C_pow)
 let h:V:=min (1/100) (1/(3*((K1:V)+1)))
 have hh_pos:0 < h:=lt_min (by norm_num) (by positivity)
 obtain ⟨C_sm,X_sm,hCsm_pos,hXsm_ge,hSmooth⟩:=z55 hCW_pos hXW_ge hWolke
  hΔ_le_tau hcnt_le hM1 hM2 (hEuler_unif 0) hh_pos (min_le_left _ _) (min_le_right _ _)
 obtain ⟨C_sieve,C_err,X_s,hCsieve_pos,hCerr_pos,hXs_ge,hSieveAD⟩:=z105 hg hCpow hh_pos
  hρ1 hρ_mult hρ_prime hρ_pp hcnt_abs hroots_le hM1 hM_prod hPf_prod hSelberg hRankinS
 let k:ℕ:=3*g+1
 let u:ℕ:=(2*k^2+1)*2
 obtain ⟨C_tail_u,hCtailu_pos,hCtailu⟩:=hEuler_unif u
 obtain ⟨C₂,hC₂_pos,hC₂⟩:=hM2
 obtain ⟨C22,hC₂₂_pos,hC22⟩:=hLemma22
 let ε_w:V:=1/(48*((u:V)+2))
 have hεw_pos:0 < ε_w:=by dsimp [ε_w];positivity
 obtain ⟨C_w,hCw_pos,hCw⟩:=z81 hεw_pos
 let M_T:ℕ:=2+2^u
 let C_rough:V:=C_tail_u*(exp (2*C₂)/h)^(2^u)
 let C_main:V:=(k:V)^((k - 1)*2)*C_sieve*C22*C_rough
 let C_errmain:V:=(k:V)^((k - 1)*2)*(C_w^2*C_w^u*C_err)
 let C_T:V:=C_sm+C_main+C_errmain
 let L_t:V:=max (exp 1) ((1/h)^2+16)
 let X_T:V:=max (max X_sm X_s) (max ((C_f:V)^3) (exp L_t))
 have hCT_pos:0 < C_T:=by
  dsimp [C_T,C_main,C_rough,C_errmain]
  have hk_pos:(0:V) < (k:V):=by dsimp [k];positivity
  positivity
 have hXT_ge16:16<=X_T:=lTr ((lmr X_W 16).trans hXsm_ge) ((lml _ _).trans (lml _ _))
 refine ⟨C_T,M_T,X_T,hCT_pos,hXT_ge16,?_⟩
 intro x hx
 have hx_sm:X_sm<=x:=((lml _ _).trans (lml _ _)).trans hx
 have hx_s:X_s<=x:=((lmr _ _).trans (lml _ _)).trans hx
 have hx_Cf3:(C_f:V)^3<=x:=((lml _ _).trans (lmr _ _)).trans hx
 have hx_expL:exp L_t<=x:=((lmr _ _).trans (lmr _ _)).trans hx
 have hx16:16<=x:=hXT_ge16.trans hx
 have hx_pos:0 < x:=by linarith
 have hlogx_geL:L_t<=log x:=by
  rw [<-log_exp L_t];exact lll (exp_pos _) hx_expL
 have hlogx_ge_e:exp 1<=log x:=(lml _ _).trans hlogx_geL
 have hlogx_pos:0 < log x:=lTl (exp_pos 1) hlogx_ge_e
 have hllx_ge1:1<=log (log x):=by
  rw [<-log_exp 1];exact lll (exp_pos 1) hlogx_ge_e
 have hllx_pos:0 < log (log x):=by linarith
 have hγ_sub1_pos:0 < (2:V)^((3:V)/2) - 29/20 - 1:=by
  have hsq:((282:V)/100)^2 < 8:=by norm_num
  have h8:(8:V)=((2:V)^((3:V)/2))^2:=by
   rw [<-rnc,<-rmul (by norm_num)];norm_num
  rw [h8] at hsq
  nlinarith [rp (by norm_num:(0:V) < 2) ((3:V)/2)]
 have hpow_ge1:1<=(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hllx_ge1)
   (one_le_rpow (by linarith [a1e (1:V)]) hγ_sub1_pos.le)
 let z:V:=exp (h*log x/log (log x))
 have hlogz_eq:log z=h*log x/log (log x):=log_exp _
 have hllx_le_sqrt:log (log x)<=sqrt (log x):=by
  have hsq_pos:0 < sqrt (log x):=sqrt_pos.mpr hlogx_pos
  have h1:=ll1 (div_pos hsq_pos (by norm_num:(0:V) < 2))
  rw [log_div hsq_pos.ne' (by norm_num)] at h1
  have hlog2_lt1:log 2 < 1:=by
   rw [log_lt_iff_lt_exp (by norm_num)];linarith [exp_one_gt_d9]
  have hsq_log:log (log x)=2*log (sqrt (log x)):=by
   have hsq:log x=sqrt (log x)^2:=(sq_sqrt hlogx_pos.le).symm
   conv_lhs=>rw [hsq,log_pow]
   push_cast;rfl
  linarith
 have hlogz_ge1:1<=log z:=by
  rw [hlogz_eq,one_le_div hllx_pos]
  have hsq_ge:1/h<=sqrt (log x):=by
   rw [le_sqrt (by positivity) hlogx_pos.le]
   have:(1/h)^2+16<=log x:=(lmr _ _).trans hlogx_geL
   linarith
  have hm:=mlr hsq_ge (sqrt_nonneg (log x))
  rw [mul_self_sqrt hlogx_pos.le] at hm
  have h2:=mll hm hh_pos.le
  have hlhs:h*(1/h*sqrt (log x))=sqrt (log x):=by field_simp [hh_pos.ne']
  linarith
 have hz_ge2:2<=z:=by
  have hlog2:log 2 < 1:=(log_lt_iff_lt_exp (by norm_num:(0:V) < 2)).mpr (by linarith [exp_one_gt_d9])
  exact (log_le_log_iff (by norm_num) (exp_pos _)).mp (by linarith)
 have hz_le_x:z<=x:=by
  rw [<-log_le_log_iff (exp_pos _) hx_pos,hlogz_eq]
  have h1:h*log x/log (log x)<=h*log x:=div_le_self (by positivity) hllx_ge1
  have hh1:h<=1/100:=min_le_left _ _
  nlinarith
 have hdrop0:(∑ n∈Icc 1 ⌊x⌋₊,(Δ (val n):V)^((3:V)/2))=∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0),(Δ (val n):V)^((3:V)/2):=by
  symm
  refine sum_subset (fsF _ _) fun n _ hnot=>?_
  have h0:val n=0:=by by_contra hne;exact hnot (mf.mpr ⟨by assumption,hne⟩)
  rw [h0,hΔ_zero,nC0,zero_rpow (by norm_num)]
 rw [hdrop0,<-sFa ((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0)) (fun n=>x^((1:V)/3) < (z128 z (val n):V))]
 have hTail:(∑ n∈((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0)).filter (fun n=>x^((1:V)/3) < (z128 z (val n):V)),(Δ (val n):V)^((3:V)/2))<=C_sm*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
  have h1:=hSmooth x hx_sm
  have heq:((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0)).filter
     (fun n=>x^((1:V)/3) < (z128 z (val n):V)) =
    (Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\x^((1:V)/3) < (z128 z (val n):V)):=by
   ext n;simp only [mf];tauto
  rw [heq]
  calc
   _<=C_sm*x:=h1
   _<=(C_sm*x)*((log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)) :=
     le_mul_of_one_le_right (by positivity) hpow_ge1
   _=_:=by ring
 let S_main:=((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0)).filter
  (fun n=>¬ x^((1:V)/3) < (z128 z (val n):V))
 let A_set:=(Icc 1 ⌊x^((1:V)/3)⌋₊).filter (fun (a:ℕ)=>∀ p∈a.primeFactors,(p:V)<=z)
 let D_set:=(Icc 1 ⌊x^((1:V)/3)⌋₊).filter (fun (d:ℕ)=>∀ p∈d.primeFactors,z < (p:V))
 have hMain_swap:(∑ n∈S_main,(Δ (val n):V)^((3:V)/2))<=(k:V)^((k - 1)*2)*∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,((d.divisors.card:V)^u)*(((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\z128 z (val n)=a/\d ∣ z130 z (val n))).card:V):=by
  have hpt:∀ n∈S_main,(Δ (val n):V)^((3:V)/2)<=(k:V)^((k - 1)*2)*∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,if z128 z (val n)=a/\d ∣ z130 z (val n) then ((d.divisors.card:V)^u) else 0:=by
   intro n hn
   simp only [S_main,mf,mI,not_lt] at hn
   have hvn1:1<=val n:=n1.mpr hn.1.2
   obtain ⟨hmul,_,ha1,hb1,ha_pf,hb_pf⟩:=z58 z hvn1
   have ha_mem:z128 z (val n)∈A_set :=
    mf.mpr ⟨mI.mpr ⟨ha1,(nlf (by positivity)).mpr hn.2⟩,ha_pf⟩
   have hbn_le:(z130 z (val n):V)<=x^((g:V)+1/3):=by
    have h1:z130 z (val n)<=val n:=(Nat.le_mul_of_pos_left _ (by omega:0 < z128 z (val n))).trans_eq hmul
    have h2:(val n:V)<=(C_f:V)*(n:V)^g:=by exact_mod_cast hval_le n hn.1.1.1
    have hn_le:(n:V)<=x:=(by exact_mod_cast hn.1.1.2:(n:V)<=(⌊x⌋₊:V)).trans (nfl hx_pos.le)
    have hCf_le:(C_f:V)<=x^((1:V)/3):=by
     have h:=rle (by positivity) hx_Cf3 (show (0:V)<=1/3 by norm_num)
     rw [<-rnc,<-rmul (by positivity)] at h
     norm_num at h;exact h
    calc
     (z130 z (val n):V)<=(val n:V):=by exact_mod_cast h1
     _<=(C_f:V)*(n:V)^g:=h2
     _<=x^((1:V)/3)*x^g :=
       mLm hCf_le (pL (cn _) hn_le g) (by positivity) (by positivity)
     _=x^((g:V)+1/3):=by rw [<-rnc,<-rpa hx_pos];congr 1;ring
   have hd_in_D:∀ d∈(z130 z (val n)).divisors.filter (fun d=>d^k<=z130 z (val n)),d∈D_set:=by
    intro d hd
    rw [mf,nmd] at hd
    have hd1:1<=d:=nPos (nZd hd.1.2 hd.1.1)
    have hdk_le:(d:V)^k<=(x^((1:V)/3))^k:=by
     have h1:(d:V)^k<=x^((g:V)+1/3) :=
      (by exact_mod_cast hd.2:(d:V)^k<=(z130 z (val n):V)).trans hbn_le
     have h2:(x^((1:V)/3))^k=x^((g:V)+1/3):=by
      rw [<-rnc,<-rmul hx_pos.le]
      congr 1;dsimp [k];push_cast;ring
     linarith
    have hd_le_x13:(d:V)<=x^((1:V)/3):=by
     by_contra hlt;push Not at hlt
     have:=pow_lt_pow_left₀ hlt (by positivity) (by dsimp [k];omega:k ≠ 0)
     linarith
    have hd_pf:∀ p∈d.primeFactors,z < (p:V):=fun p hp =>
     hb_pf p (nmp.mpr ⟨ppf hp,dTr (dpf hp) hd.1.1,by omega⟩)
    exact mf.mpr ⟨mI.mpr ⟨hd1,(nlf (by positivity)).mpr hd_le_x13⟩,hd_pf⟩
   have hΔ_bound:(Δ (val n):V)^((3:V)/2)<=(Δ (z128 z (val n)):V)^((3:V)/2)*((z130 z (val n)).divisors.card:V)^2:=by
    have h1:(Δ (val n):V)^((3:V)/2)<=(Δ (z128 z (val n)):V)^((3:V)/2)*((z130 z (val n)).divisors.card:V)^((3:V)/2):=by
     rw [<-mul_rpow (cn _) (cn _),<-ncm]
     exact rle (cn _)
      (by exact_mod_cast (hmul ▸ hΔ_mul (z128 z (val n)) (z130 z (val n)) ha1 hb1)) (by norm_num)
    have hτ1:(1:V)<=((z130 z (val n)).divisors.card:V):=by
     exact_mod_cast Finset.card_pos.mpr ⟨1,nom.mpr (by omega)⟩
    have h2:((z130 z (val n)).divisors.card:V)^((3:V)/2)<=((z130 z (val n)).divisors.card:V)^(2:ℕ):=by
     rw [<-rnc]
     exact rlex hτ1 (by norm_num)
    exact h1.trans (mll h2 (rn (cn _) _))
   have hLan:((z130 z (val n)).divisors.card:V)^2<=(k:V)^((k - 1)*2)*∑ d∈(z130 z (val n)).divisors.filter (fun d=>d^k<=z130 z (val n)),((d.divisors.card:V)^u):=by
    exact_mod_cast hLandreau hb1 (by dsimp [k];omega) (by norm_num)
   have hsum_d:(∑ d∈(z130 z (val n)).divisors.filter (fun d=>d^k<=z130 z (val n)),((d.divisors.card:V)^u))<=∑ d∈D_set,if z128 z (val n)=z128 z (val n)/\d ∣ z130 z (val n) then
      ((d.divisors.card:V)^u) else 0:=by
    rw [<-sFt]
    refine sln (fun d hd=>mf.mpr ⟨hd_in_D d hd,rfl,(nmd.mp (mf.mp hd).1).1⟩) fun _ _ _=>by positivity
   have hsingle_a:(Δ (z128 z (val n)):V)^((3:V)/2)*(∑ d∈D_set,if z128 z (val n)=z128 z (val n)/\d ∣ z130 z (val n) then
       ((d.divisors.card:V)^u) else 0) <=
     ∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,if z128 z (val n)=a/\d ∣ z130 z (val n) then ((d.divisors.card:V)^u) else 0 :=
    Finset.single_le_sum (f:=fun a=>(Δ a:V)^((3:V)/2)*∑ d∈D_set,if z128 z (val n)=a/\d ∣ z130 z (val n) then ((d.divisors.card:V)^u) else 0)
     (fun _ _=>mn (rn (cn _) _) (sN fun _ _=>by split_ifs <;> positivity)) ha_mem
   calc
    (Δ (val n):V)^((3:V)/2)
     <= (Δ (z128 z (val n)):V)^((3:V)/2)*((k:V)^((k - 1)*2)*∑ d∈D_set,
        if z128 z (val n)=z128 z (val n)/\d ∣ z130 z (val n) then
         ((d.divisors.card:V)^u) else 0) :=
      hΔ_bound.trans (mll (hLan.trans (mll hsum_d (by positivity))) (rn (cn _) _))
    _=(k:V)^((k - 1)*2)*((Δ (z128 z (val n)):V)^((3:V)/2)*∑ d∈D_set,if z128 z (val n)=z128 z (val n)/\d ∣ z130 z (val n) then
        ((d.divisors.card:V)^u) else 0):=by ring
    _<=_:=mll hsingle_a (by positivity)
  calc
   ∑ n∈S_main,(Δ (val n):V)^((3:V)/2)
    <= (k:V)^((k - 1)*2)*∑ n∈S_main,∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,if z128 z (val n)=a/\d ∣ z130 z (val n) then ((d.divisors.card:V)^u) else 0:=by
     rw [sm];exact sls hpt
   _=(k:V)^((k - 1)*2)*∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,((d.divisors.card:V)^u)*((S_main.filter (fun n=>z128 z (val n)=a/\d ∣ z130 z (val n))).card:V):=by
     congr 1
     rw [sum_comm]
     refine sc rfl fun a _=>?_
     rw [<-sm]
     congr 1
     rw [sum_comm]
     refine sc rfl fun d _=>?_
     rw [<-sFt,sCt,nSm,mCm]
   _<=(k:V)^((k - 1)*2)*∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,((d.divisors.card:V)^u)*(((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\z128 z (val n)=a/\d ∣ z130 z (val n))).card:V):=by
     refine mll (sls fun a _ =>
      mll (sls fun d _=>mll ?_ (pNn (cn _) _))
       (rn (cn _) _)) (pNn (cn _) _)
     refine Nat.cast_le.mpr (cLc fun n hn=>?_)
     simp only [S_main,mf] at hn ⊢
     exact ⟨hn.1.1.1,hn.1.1.2,hn.2.1,hn.2.2⟩
 have hSieve_plug:(∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,((d.divisors.card:V)^u)*(((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\z128 z (val n)=a/\d ∣ z130 z (val n))).card:V))<=(C_sieve*(x*(log (log x))^2/log x))*(∑ a∈A_set,(Δ a:V)^((3:V)/2)*((ρ a:V)/(a:V)))*(∑ d∈D_set,((d.divisors.card:V)^u)*((ρ d:V)/(d:V)))+(C_err*x^((7:V)/48))*(∑ a∈A_set,(Δ a:V)^((3:V)/2))*(∑ d∈D_set,((d.divisors.card:V)^u)):=by
  have h1:(∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,((d.divisors.card:V)^u)*(((Icc 1 ⌊x⌋₊).filter (fun n=>val n ≠ 0/\z128 z (val n)=a/\d ∣ z130 z (val n))).card:V))<=∑ a∈A_set,(Δ a:V)^((3:V)/2)*∑ d∈D_set,((d.divisors.card:V)^u)*(C_sieve*(x*(log (log x))^2/log x)*((ρ a:V)/(a:V))*((ρ d:V)/(d:V))+C_err*x^((7:V)/48)):=by
   refine sls fun a ha=>mll (sls fun d hd=>?_) (by positivity)
   rw [mf,mI] at ha hd
   have ha_le:(a:V)<=x^((1:V)/3) :=
    (by exact_mod_cast ha.1.2:(a:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))
   have hd_le:(d:V)<=x^((1:V)/3) :=
    (by exact_mod_cast hd.1.2:(d:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))
   exact mll (hSieveAD x hx_s a d ha.1.1 ha_le ha.2 hd.1.1 hd_le hd.2) (by positivity)
  refine h1.trans_eq ?_
  simp_rw [mul_add,sA,mul_add,sA]
  congr 1
  .
   rw [mul_assoc,sum_mul_sum,sm]
   refine sc rfl fun a _=>?_
   rw [sm,sm]
   refine sc rfl fun d _=>by ring
  .
   rw [mul_assoc,sum_mul_sum,sm]
   refine sc rfl fun a _=>?_
   rw [sm,sm]
   refine sc rfl fun d _=>by ring
 have hA_sum:(∑ a∈A_set,(Δ a:V)^((3:V)/2)*((ρ a:V)/(a:V)))<=C22*(log x)^((2:V)^((3:V)/2) - 29/20):=by
  have hsub:A_set ⊆ Icc 1 ⌊x⌋₊:=fun a ha=>by
   rw [mf,mI] at ha
   refine mI.mpr ⟨ha.1.1,ha.1.2.trans (Nat.floor_mono ?_)⟩
   conv_rhs=>rw [<-rp1 x]
   exact rlex (by linarith) (by norm_num)
  calc
   ∑ a∈A_set,(Δ a:V)^((3:V)/2)*((ρ a:V)/(a:V))
    = ∑ a∈A_set,((Δ a:V)^((3:V)/2))*(ρ a:V)/(a:V) :=
     sc rfl fun _ _=>by ring
   _<=∑ a∈Icc 1 ⌊x⌋₊,((Δ a:V)^((3:V)/2))*(ρ a:V)/(a:V) :=
     sln hsub fun _ _ _=>by positivity
   _<=C22*(log x)^((2:V)^((3:V)/2) - 29/20) :=
     hC22 x (lTr (lt_trans exp_one_lt_d9 (by norm_num)).le hx16)
 have hD_sum:(∑ d∈D_set,((d.divisors.card:V)^u)*((ρ d:V)/(d:V)))<=C_rough*(log (log x))^(2^u):=by
  let P_rough:=(Icc (⌊z⌋₊+1) ⌊x⌋₊).filter Nat.Prime
  have hD_sub:D_set ⊆ Icc 1 ⌊x⌋₊:=fun d hd=>by
   rw [mf,mI] at hd
   refine mI.mpr ⟨hd.1.1,hd.1.2.trans (Nat.floor_mono ?_)⟩
   conv_rhs=>rw [<-rp1 x]
   exact rlex (by linarith) (by norm_num)
  have hD_pf:∀ d∈D_set,∀ p∈d.primeFactors,p∈P_rough:=by
   intro d hd p hp
   have hpr:=ppf hp
   have hgt:=(mf.mp hd).2 p hp
   have hp_gt_fl:⌊z⌋₊+1<=p:=by
    by_contra hle;push Not at hle
    have:(p:V)<=z:=(by exact_mod_cast (by omega:p<=⌊z⌋₊):(p:V)<=(⌊z⌋₊:V)).trans (nfl (by linarith))
    linarith
   have hd1:=(mI.mp (hD_sub hd)).1
   have hd_le:=(mI.mp (hD_sub hd)).2
   exact mf.mpr ⟨mI.mpr ⟨hp_gt_fl,(nld (by omega) (dpf hp)).trans hd_le⟩,hpr⟩
  have heuler:=hCtailu P_rough (fun p hp=>(mf.mp hp).2) (N:=⌊x⌋₊)
   (fun p hp=>(mI.mp (mf.mp hp).1).2) (α:=0) le_rfl (by norm_num)
   D_set hD_sub hD_pf
  simp only [sub_zero,rp1] at heuler
  have hsum_rough_p:(∑ p∈P_rough,(ρ p:V)/(p:V))<=log (log (log x))+log (1/h)+2*C₂:=by
   have hfl_le:⌊z⌋₊<=⌊x⌋₊:=Nat.floor_mono hz_le_x
   have hsplit:(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V))=(∑ p∈(Icc 1 ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V))+(∑ p∈P_rough,(ρ p:V)/(p:V)):=by
    have hu:(Icc 1 ⌊x⌋₊).filter Nat.Prime=(Icc 1 ⌊z⌋₊).filter Nat.Prime ∪ P_rough:=by
     ext p;simp only [P_rough,mem_union,mf,mI]
     constructor
     .
      rintro ⟨⟨h1,h2⟩,hpr⟩
      by_cases hp:p<=⌊z⌋₊
      . exact Or.inl ⟨⟨h1,hp⟩,hpr⟩
      . exact Or.inr ⟨⟨by omega,h2⟩,hpr⟩
     .
      rintro (⟨⟨h1,h2⟩,hpr⟩ | ⟨⟨h1,h2⟩,hpr⟩)
      . exact ⟨⟨h1,h2.trans hfl_le⟩,hpr⟩
      . exact ⟨⟨by omega,h2⟩,hpr⟩
    have hdisj:Disjoint ((Icc 1 ⌊z⌋₊).filter Nat.Prime) P_rough:=by
     rw [dLr];intro p h1 h2
     simp only [P_rough,mf,mI] at h1 h2;omega
    rw [hu,sum_union hdisj]
   have hMx:=(aLe.mp (hC₂ x (by linarith))).2
   have hMz:=(aLe.mp (hC₂ z hz_ge2)).1
   have hlog_diff:log (log x) - log (log z)=log (log (log x))+log (1/h):=by
    rw [<-log_div hlogx_pos.ne' (by linarith:log z ≠ 0),hlogz_eq]
    have hrew:log x/(h*log x/log (log x))=log (log x)*(1/h):=by
     field_simp [hlogx_pos.ne',hh_pos.ne',hllx_pos.ne']
    rw [hrew,log_mul hllx_pos.ne' (by positivity)]
   linarith
  have hexp_rough:exp ((2:V)^u*∑ p∈P_rough,(ρ p:V)/(p:V))<=(exp (2*C₂)/h)^(2^u)*(log (log x))^(2^u):=by
   have h1:(2:V)^u*∑ p∈P_rough,(ρ p:V)/(p:V)<=((2^u:ℕ):V)*(log (log (log x))+log (exp (2*C₂)/h)):=by
    rw [log_div (exp_pos _).ne' hh_pos.ne',log_exp]
    have hlog_inv:log (1/h)=-log h:=by rw [one_div,log_inv]
    push_cast
    have hstep:=mll hsum_rough_p (pNn (by norm_num:(0:V)<=2) u)
    rw [hlog_inv] at hstep
    linarith
   calc
    exp ((2:V)^u*∑ p∈P_rough,(ρ p:V)/(p:V))
     <= exp (((2^u:ℕ):V)*(log (log (log x))+log (exp (2*C₂)/h))):=eLe.mpr h1
    _=(exp (log (log (log x))+log (exp (2*C₂)/h)))^(2^u):=by
      rw [exp_nat_mul]
    _=(log (log x)*(exp (2*C₂)/h))^(2^u):=by
      rw [exp_add,exp_log hllx_pos,exp_log (by positivity)]
    _=(exp (2*C₂)/h)^(2^u)*(log (log x))^(2^u):=by rw [mul_pow];ring
  calc
   ∑ d∈D_set,((d.divisors.card:V)^u)*((ρ d:V)/(d:V))
    = ∑ d∈D_set,((d.divisors.card:V)^u)*(ρ d:V)/(d:V) :=
     sc rfl fun _ _=>by ring
   _<=C_tail_u*exp ((2:V)^u*∑ p∈P_rough,(ρ p:V)/(p:V)):=heuler
   _<=C_tail_u*((exp (2*C₂)/h)^(2^u)*(log (log x))^(2^u)):=mll hexp_rough hCtailu_pos.le
   _=C_rough*(log (log x))^(2^u):=by dsimp [C_rough];ring
 have hA_err:(∑ a∈A_set,(Δ a:V)^((3:V)/2))<=C_w^2*x^((1:V)/3+2*ε_w):=by
  have hpt_a:∀ a∈A_set,(Δ a:V)^((3:V)/2)<=C_w^2*x^(2*ε_w):=by
   intro a ha
   rw [mf,mI] at ha
   have h13:x^((1:V)/3)<=x:=by
    conv_rhs=>rw [<-rp1 x]
    exact rlex (by linarith) (by norm_num)
   have ha_le:(a:V)<=x :=
    ((by exact_mod_cast ha.1.2:(a:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))).trans h13
   have h1:(Δ a:V)^((3:V)/2)<=(a.divisors.card:V)^(2:ℕ):=by
    have hτ1:(1:V)<=(a.divisors.card:V):=by
     exact_mod_cast Finset.card_pos.mpr ⟨1,nom.mpr (by omega)⟩
    calc
     (Δ a:V)^((3:V)/2)
      <= (a.divisors.card:V)^((3:V)/2) :=
       rle (cn _) (by exact_mod_cast hΔ_le_tau a ha.1.1) (by norm_num)
     _<=(a.divisors.card:V)^(2:ℕ):=by
       rw [<-rnc];exact rlex hτ1 (by norm_num)
   calc
    (Δ a:V)^((3:V)/2)<=(a.divisors.card:V)^2:=h1
    _<=(C_w*(a:V)^ε_w)^2:=pL (cn _) (hCw a ha.1.1) 2
    _=C_w^2*((a:V)^ε_w)^2:=mul_pow _ _ _
    _<=C_w^2*(x^ε_w)^2:=mll
      (pL (by positivity) (rle (cn _) ha_le hεw_pos.le) 2) (by positivity)
    _=C_w^2*x^(2*ε_w):=by
      congr 1;rw [<-rnc,<-rmul hx_pos.le];congr 1;ring
  have hcard_A:(A_set.card:V)<=x^((1:V)/3):=by
   have hc:A_set.card<=⌊x^((1:V)/3)⌋₊ :=
    (cLc (fsF _ _)).trans (by simp)
   exact (by exact_mod_cast hc:(A_set.card:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))
  calc
   ∑ a∈A_set,(Δ a:V)^((3:V)/2)
    <= ∑ _a∈A_set,(C_w^2*x^(2*ε_w)):=sls hpt_a
   _=(A_set.card:V)*(C_w^2*x^(2*ε_w)):=by simp [sCt,nSm]
   _<=x^((1:V)/3)*(C_w^2*x^(2*ε_w)):=mlr hcard_A (by positivity)
   _=C_w^2*x^((1:V)/3+2*ε_w):=by rw [rpa hx_pos];ring
 have hD_err:(∑ d∈D_set,((d.divisors.card:V)^u))<=C_w^u*x^((1:V)/3+(u:V)*ε_w):=by
  have hpt_d:∀ d∈D_set,((d.divisors.card:V)^u)<=C_w^u*x^((u:V)*ε_w):=by
   intro d hd
   rw [mf,mI] at hd
   have h13:x^((1:V)/3)<=x:=by
    conv_rhs=>rw [<-rp1 x]
    exact rlex (by linarith) (by norm_num)
   have hd_le:(d:V)<=x :=
    ((by exact_mod_cast hd.1.2:(d:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))).trans h13
   calc
    ((d.divisors.card:V)^u)
     <= (C_w*(d:V)^ε_w)^u:=pL (cn _) (hCw d hd.1.1) u
    _=C_w^u*((d:V)^ε_w)^u:=mul_pow _ _ _
    _<=C_w^u*(x^ε_w)^u:=mll
      (pL (by positivity) (rle (cn _) hd_le hεw_pos.le) u) (by positivity)
    _=C_w^u*x^((u:V)*ε_w):=by
      congr 1;rw [<-rnc,<-rmul hx_pos.le];congr 1;ring
  have hcard_D:(D_set.card:V)<=x^((1:V)/3):=by
   have hc:D_set.card<=⌊x^((1:V)/3)⌋₊ :=
    (cLc (fsF _ _)).trans (by simp)
   exact (by exact_mod_cast hc:(D_set.card:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))
  calc
   ∑ d∈D_set,((d.divisors.card:V)^u)
    <= ∑ _d∈D_set,(C_w^u*x^((u:V)*ε_w)):=sls hpt_d
   _=(D_set.card:V)*(C_w^u*x^((u:V)*ε_w)):=by simp [sCt,nSm]
   _<=x^((1:V)/3)*(C_w^u*x^((u:V)*ε_w)):=mlr hcard_D (by positivity)
   _=C_w^u*x^((1:V)/3+(u:V)*ε_w):=by rw [rpa hx_pos];ring
 have hMain_final:(∑ n∈S_main,(Δ (val n):V)^((3:V)/2))<=(C_main+C_errmain)*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
  have hMT:(k:V)^((k - 1)*2)*((C_sieve*(x*(log (log x))^2/log x))*(∑ a∈A_set,(Δ a:V)^((3:V)/2)*((ρ a:V)/(a:V)))*(∑ d∈D_set,((d.divisors.card:V)^u)*((ρ d:V)/(d:V))))<=C_main*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
   have hprod_AD:(∑ a∈A_set,(Δ a:V)^((3:V)/2)*((ρ a:V)/(a:V)))*(∑ d∈D_set,((d.divisors.card:V)^u)*((ρ d:V)/(d:V)))<=(C22*(log x)^((2:V)^((3:V)/2) - 29/20))*(C_rough*(log (log x))^(2^u)) :=
    mLm hA_sum hD_sum (sN fun _ _=>by positivity) (by positivity)
   have hstep:=mll
    (mll hprod_AD (by positivity:0<=C_sieve*(x*(log (log x))^2/log x)))
    (by positivity:0<=(k:V)^((k - 1)*2))
   rw [mul_assoc (C_sieve*(x*(log (log x))^2/log x))]
   refine hstep.trans_eq ?_
   have hlog_div:(log x)^((2:V)^((3:V)/2) - 29/20)/log x=(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
    conv_rhs=>rw [rpow_sub hlogx_pos,rp1]
   have hll_pow:(log (log x))^2*(log (log x))^(2^u)=(log (log x))^M_T:=by dsimp [M_T];rw [pow_add]
   dsimp [C_main]
   rw [<-hll_pow,<-hlog_div];ring
  have hET:(k:V)^((k - 1)*2)*((C_err*x^((7:V)/48))*(∑ a∈A_set,(Δ a:V)^((3:V)/2))*(∑ d∈D_set,((d.divisors.card:V)^u)))<=C_errmain*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
   have hprod_err:(∑ a∈A_set,(Δ a:V)^((3:V)/2))*(∑ d∈D_set,((d.divisors.card:V)^u))<=(C_w^2*x^((1:V)/3+2*ε_w))*(C_w^u*x^((1:V)/3+(u:V)*ε_w)) :=
    mLm hA_err hD_err (sN fun _ _=>by positivity) (by positivity)
   have hxpow:x^((7:V)/48)*x^((1:V)/3+2*ε_w)*x^((1:V)/3+(u:V)*ε_w)<=x:=by
    rw [<-rpa hx_pos,<-rpa hx_pos]
    conv_rhs=>rw [<-rp1 x]
    refine rlex (by linarith) ?_
    have hε_sum:(2+(u:V))*ε_w=1/48:=by
     dsimp [ε_w];field_simp [(by positivity:(u:V)+2 ≠ 0)];ring
    linarith
   calc
    (k:V)^((k - 1)*2)*((C_err*x^((7:V)/48))*(∑ a∈A_set,(Δ a:V)^((3:V)/2)) *
      (∑ d∈D_set,((d.divisors.card:V)^u)))
     = (k:V)^((k - 1)*2)*((C_err*x^((7:V)/48))*((∑ a∈A_set,(Δ a:V)^((3:V)/2))*(∑ d∈D_set,((d.divisors.card:V)^u)))):=by ring
    _<=(k:V)^((k - 1)*2)*((C_err*x^((7:V)/48))*((C_w^2*x^((1:V)/3+2*ε_w))*(C_w^u*x^((1:V)/3+(u:V)*ε_w)))) :=
      mll (mll hprod_err (by positivity)) (by positivity)
    _=C_errmain*(x^((7:V)/48)*x^((1:V)/3+2*ε_w)*x^((1:V)/3+(u:V)*ε_w)):=by
      dsimp [C_errmain];ring
    _<=C_errmain*x:=mll hxpow (by dsimp [C_errmain];positivity)
    _<=(C_errmain*x)*((log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)) :=
      le_mul_of_one_le_right (by dsimp [C_errmain];positivity) hpow_ge1
    _=_:=by ring
  have hcomb:=hMain_swap.trans (mll hSieve_plug (by positivity))
  rw [mul_add] at hcomb
  linarith
 have htot:=aLa hTail hMain_final
 dsimp [C_T]
 linarith
end
section
open scoped BigOperators Classical
open Finset Real Polynomial Filter Asymptotics
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
lemma z44 {f:ℤ[X]} (hf:Irreducible f) (hd:2<=f.natDegree) (m:ℤ):f.eval m ≠ 0:=by
 intro hroot
 have hdvd:Polynomial.X - Polynomial.C m ∣ f:=Polynomial.dvd_iff_isRoot.mpr hroot
 obtain ⟨q,hq⟩:=hdvd
 have hlin_deg:(Polynomial.X - Polynomial.C m).natDegree=1:=Polynomial.natDegree_X_sub_C m
 have hlin_ne0:Polynomial.X - Polynomial.C m ≠ 0:=Polynomial.X_sub_C_ne_zero m
 have hq_ne0:q ≠ 0:=fun h0=>hf.ne_zero (by rw [hq,h0,mul_zero])
 rcases hf.isUnit_or_isUnit hq with hu | hu
 .
  have hdeg0:=Polynomial.natDegree_eq_zero_of_isUnit hu
  omega
 .
  have hdeg0:=Polynomial.natDegree_eq_zero_of_isUnit hu
  have hdeg_mul:f.natDegree=(Polynomial.X - Polynomial.C m).natDegree+q.natDegree:=by
   rw [hq,Polynomial.natDegree_mul hlin_ne0 hq_ne0]
  omega
lemma z102 {f:ℤ[X]} (hf0:f ≠ 0) (hd:2<=f.natDegree):∃ (C_f N_low:ℕ),1<=C_f/\1<=N_low/\(∀ n:ℕ,1<=n->(f.eval (n:ℤ)).natAbs<=C_f*n^f.natDegree)/\(∀ n:ℕ,N_low<=n->((n:V)^f.natDegree)/2<=((f.eval (n:ℤ)).natAbs:V)):=by
 let g:=f.natDegree
 let A:ℕ:=∑ i∈range g,(f.coeff i).natAbs
 let C_f:ℕ:=f.leadingCoeff.natAbs+A+1
 let N_low:ℕ:=2*A+2
 refine ⟨C_f,N_low,by dsimp [C_f];omega,by dsimp [N_low];omega,?_,?_⟩
 .
  intro n hn
  have heval:f.eval (n:ℤ)=f.leadingCoeff*(n:ℤ)^g+∑ i∈range g,f.coeff i*(n:ℤ)^i:=by
   rw [Polynomial.eval_eq_sum_range,sum_range_succ,add_comm,Polynomial.leadingCoeff]
  have hlow_sum:(∑ i∈range g,f.coeff i*(n:ℤ)^i).natAbs<=A*n^g:=by
   have h1:((∑ i∈range g,f.coeff i*(n:ℤ)^i).natAbs:ℤ)<=∑ i∈range g,((f.coeff i).natAbs:ℤ)*(n:ℤ)^i:=by
    rw [<-Int.abs_eq_natAbs]
    refine (aSa _ _).trans (sls fun i _=>?_)
    rw [abs_mul,Int.abs_eq_natAbs,aOn (pNn (Int.natCast_nonneg n) i)]
   have h2:∑ i∈range g,((f.coeff i).natAbs:ℤ)*(n:ℤ)^i<=∑ i∈range g,((f.coeff i).natAbs:ℤ)*(n:ℤ)^g:=by
    refine sls fun i hi=>mll ?_ (Int.natCast_nonneg _)
    exact_mod_cast npr hn (mR.mp hi).le
   rw [<-sum_mul] at h2
   have hA:(∑ i∈range g,((f.coeff i).natAbs:ℤ))=(A:ℤ):=by
    dsimp [A];rw [Nat.cast_sum]
   rw [hA] at h2
   exact_mod_cast h1.trans h2
  have htri:(f.eval (n:ℤ)).natAbs<=f.leadingCoeff.natAbs*n^g+A*n^g:=by
   rw [heval]
   refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ hlow_sum)
   rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  calc
   (f.eval (n:ℤ)).natAbs<=(f.leadingCoeff.natAbs+A)*n^g:=by rw [add_mul];exact htri
   _<=C_f*n^g:=Nat.mul_le_mul_right _ (by dsimp [C_f];omega)
 .
  intro n hn
  have hn1:1<=n:=by dsimp [N_low] at hn;omega
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  have hlc1:(1:V)<=(f.leadingCoeff.natAbs:V):=by
   have hne:f.leadingCoeff ≠ 0:=Polynomial.leadingCoeff_ne_zero.mpr hf0
   exact_mod_cast Int.natAbs_pos.mpr hne
  have heval:((f.eval (n:ℤ):ℤ):V)=(f.leadingCoeff:V)*(n:V)^g+∑ i∈range g,(f.coeff i:V)*(n:V)^i:=by
   have h:f.eval (n:ℤ)=∑ i∈range (f.natDegree+1),f.coeff i*(n:ℤ)^i:=Polynomial.eval_eq_sum_range (n:ℤ)
   rw [sum_range_succ,add_comm,<-Polynomial.leadingCoeff] at h
   exact_mod_cast h
  have hsum_le:|∑ i∈range g,(f.coeff i:V)*(n:V)^i| <= (A:V)*(n:V)^(g - 1):=by
   calc
    |∑ i∈range g,(f.coeff i:V)*(n:V)^i|
     <= ∑ i∈range g,|(f.coeff i:V)*(n:V)^i|:=aSa _ _
    _<=∑ i∈range g,((f.coeff i).natAbs:V)*(n:V)^(g - 1):=by
      refine sls fun i hi=>?_
      rw [abs_mul,aOn (pNn hn_pos.le i)]
      have habs:|(f.coeff i:V)| = ((f.coeff i).natAbs:V):=by
       rw [<-Int.cast_abs,Int.abs_eq_natAbs,iCn]
      rw [habs]
      exact mll
       (pLr (by exact_mod_cast hn1) (by have:=mR.mp hi;omega))
       (cn _)
    _=(A:V)*(n:V)^(g - 1):=by rw [<-sum_mul];dsimp [A];rw [Nat.cast_sum]
  have hA_small:(A:V)*(n:V)^(g - 1)<=((n:V)^g)/2:=by
   have h2A:2*(A:V)<=(n:V):=by exact_mod_cast (by dsimp [N_low] at hn;omega:2*A<=n)
   have hpow:(n:V)^g=(n:V)*(n:V)^(g - 1):=by
    conv_lhs=>rw [show g=(g - 1)+1 by omega,_root_.pow_succ']
   rw [hpow]
   have hnn:0<=(n:V)^(g - 1):=pNn hn_pos.le _
   nlinarith
  have hlead_ge:(n:V)^g<=|(f.leadingCoeff:V)*(n:V)^g|:=by
   rw [abs_mul,aOn (pNn hn_pos.le g)]
   have habs:|(f.leadingCoeff:V)| = (f.leadingCoeff.natAbs:V):=by
    rw [<-Int.cast_abs,Int.abs_eq_natAbs,iCn]
   rw [habs]
   nlinarith [pNn hn_pos.le g]
  have habs_eval:((f.eval (n:ℤ)).natAbs:V)=|((f.eval (n:ℤ):ℤ):V)|:=by
   rw [<-Int.cast_abs,Int.abs_eq_natAbs,iCn]
  rw [habs_eval,heval]
  have hrev:=abs_sub_abs_le_abs_add ((f.leadingCoeff:V)*(n:V)^g)
   (∑ i∈range g,(f.coeff i:V)*(n:V)^i)
  linarith
lemma z116 (N:ℕ) (hN:1<=N):(N:V)*log (N:V) - (N:V)<=∑ n∈Icc 1 N,log (n:V):=by
 induction N with
 | zero=>omega
 | succ k ih =>
  by_cases hk:k=0
  . subst hk;simp
  have hk1:1<=k:=n1.mpr hk
  have hk_pos:(0:V) < (k:V):=by exact_mod_cast (by omega:0 < k)
  have hk1_pos:(0:V) < ((k+1:ℕ):V):=by exact_mod_cast (by omega:0 < k+1)
  rw [sIt (by omega:1<=k+1)]
  have hstep:(k:V)*(log ((k+1:ℕ):V) - log (k:V))<=1:=by
   rw [<-log_div hk1_pos.ne' hk_pos.ne']
   have h1:=ll1 (div_pos hk1_pos hk_pos)
   have h2:((k+1:ℕ):V)/(k:V) - 1=1/(k:V):=by
    push_cast;field_simp [hk_pos.ne'];ring
   have h3:=mll (by linarith:log (((k+1:ℕ):V)/(k:V))<=1/(k:V)) hk_pos.le
   rw [mul_one_div_cancel hk_pos.ne'] at h3
   exact h3
  have ihk:=ih hk1
  push_cast at hstep ⊢
  linarith
lemma z17 {val ρ Δ:ℕ->ℕ} (hval_pos:∀ n:ℕ,1<=val n) (hΔ_Ioc:∀ (m:ℕ) (y:V),1<=m->0 < y->(m.divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card<=Δ m) (hcnt_abs:∀ (N m:ℕ),1<=m ->
   |(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V))
  (hDyadic:∃ (S0:ℕ) (c₀ X0:V),1<=S0/\0 < c₀/\1<=X0/\∀ x:V,X0<=x->∃ s∈Icc 1 S0,c₀*x<=∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V))
  (hThm3:∃ (C_T:V) (M_T:ℕ) (X_T:V),0 < C_T/\16<=X_T/\∀ x:V,X_T<=x->(∑ n∈Icc 1 ⌊x⌋₊,(Δ (val n):V)^((3:V)/2))<=C_T*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)) :
  ∃ (S0:ℕ) (c_H X_H:V),1<=S0/\0 < c_H/\16<=X_H/\∀ x:V,X_H<=x->∃ y:V,x/(8*(S0:V))<=y/\y<=x/8/\c_H*x*(log x)^(-(9:V)/10)<=(((Icc 1 ⌊x⌋₊).filter (fun n=>∃ d∈(val n).divisors,y < (d:V)/\(d:V)<=2*y)).card:V):=by
 obtain ⟨S0,c₀,X0,hS0,hc₀_pos,hX₀,hDy⟩:=hDyadic
 obtain ⟨C_T,M_T,X_T,hCT_pos,hXT_16,hT3⟩:=hThm3
 have hexp_neg:(2:V)^((3:V)/2) - 29/20 - 1 - 9/20<=-(1:V)/20:=by
  have hsq:(8:V) < ((283:V)/100)^2:=by norm_num
  have h8:(8:V)=((2:V)^((3:V)/2))^2:=by
   rw [<-rnc,<-rmul (by norm_num)];norm_num
  rw [h8] at hsq
  nlinarith [rp (by norm_num:(0:V) < 2) ((3:V)/2)]
 let r:V:=1/(40*((M_T:V)+1))
 have hr_pos:0 < r:=by dsimp [r];positivity
 let C_ll:V:=(1/r)^M_T
 have hCll_pos:0 < C_ll:=by dsimp [C_ll];positivity
 let L_H:V:=max 4 ((8*C_T*C_ll/c₀)^40+1)
 let X_H:V:=max (max (max X_T (4*X0)) (16*(S0:V))) (exp L_H)
 refine ⟨S0,c₀/8,X_H,hS0,by positivity,lTr hXT_16 ((lml _ _).trans ((lml _ _).trans (lml _ _))),?_⟩
 intro x hx
 have hx_XT:X_T<=x:=((lml _ _).trans ((lml _ _).trans (lml _ _))).trans hx
 have hx_4X0:4*X0<=x:=((lmr _ _).trans ((lml _ _).trans (lml _ _))).trans hx
 have hx_16S:16*(S0:V)<=x:=((lmr _ _).trans (lml _ _)).trans hx
 have hx_expL:exp L_H<=x:=(lmr _ _).trans hx
 have hx16:16<=x:=hXT_16.trans hx_XT
 have hx_pos:0 < x:=by linarith
 have hlogx_geL:L_H<=log x:=by
  rw [<-log_exp L_H];exact lll (exp_pos _) hx_expL
 have hlogx_ge4:4<=log x:=(lml _ _).trans hlogx_geL
 have hlogx_pos:0 < log x:=by linarith
 obtain ⟨s,hs_mem,hsum_rho⟩:=hDy (x/4) (by linarith)
 rw [mI] at hs_mem
 have hs_pos:(0:V) < (s:V):=by exact_mod_cast (by omega:0 < s)
 let y:V:=x/(8*(s:V))
 have hy_lo:x/(8*(S0:V))<=y :=
  dLl hx_pos.le (by positivity) (mll (by exact_mod_cast hs_mem.2) (by norm_num))
 have hy_hi:y<=x/8:=by
  dsimp [y];rw [show x/8=x/(8*1) by ring]
  exact dLl hx_pos.le (by norm_num) (mll (by exact_mod_cast hs_mem.1) (by norm_num))
 have hy_pos:0 < y:=by dsimp [y];positivity
 have hy_ge2:2<=y:=by
  refine lTr ?_ hy_lo
  rw [lDi (by positivity:(0:V) < 8*(S0:V))];linarith
 refine ⟨y,hy_lo,hy_hi,?_⟩
 have h2y_eq:(x/4)/(s:V)=2*y:=by dsimp [y];ring
 have hy_eq:(x/4)/(2*(s:V))=y:=by dsimp [y];ring
 rw [hy_eq,h2y_eq] at hsum_rho
 let D_sum:V:=∑ n∈Icc 1 ⌊x⌋₊,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)
 have hD_ge:(c₀/4)*x<=D_sum:=by
  have hswap:D_sum=∑ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊,(((Icc 1 ⌊x⌋₊).filter (fun n=>m ∣ val n)).card:V):=by
   dsimp [D_sum]
   have hterm_n:∀ n∈Icc 1 ⌊x⌋₊,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)=∑ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊,if m ∣ val n then (1:V) else 0:=by
    intro n _
    rw [<-sFt,sCt,nSm,mul_one]
    congr 1;congr 1
    ext m;simp only [mf,nmd,mem_Ioc]
    have hvn0:val n ≠ 0:=by have:=hval_pos n;omega
    constructor
    .
     rintro ⟨⟨hdvd,_⟩,h1,h2⟩
     refine ⟨⟨?_,(nlf (by linarith)).mpr h2⟩,hdvd⟩
     by_contra hle;push Not at hle
     have:(m:V)<=y:=(by exact_mod_cast hle:(m:V)<=(⌊y⌋₊:V)).trans (nfl hy_pos.le)
     linarith
    .
     rintro ⟨⟨h1,h2⟩,hdvd⟩
     refine ⟨⟨hdvd,hvn0⟩,?_,(by exact_mod_cast h2:(m:V)<=(⌊2*y⌋₊:V)).trans (nfl (by linarith))⟩
     by_contra hle;push Not at hle
     have:m<=⌊y⌋₊:=(nlf hy_pos.le).mpr hle
     omega
   rw [sc rfl hterm_n,sum_comm]
   refine sc rfl fun m _=>?_
   rw [<-sFt,sCt,nSm,mul_one]
  rw [hswap]
  have hterm_m:∀ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊,(ρ m:V)<=(((Icc 1 ⌊x⌋₊).filter (fun n=>m ∣ val n)).card:V):=by
   intro m hm
   rw [mem_Ioc] at hm
   have hm1:1<=m:=by omega
   have hm_pos:(0:V) < (m:V):=by exact_mod_cast (by omega:0 < m)
   have hm_le:(m:V)<=x/4 :=
    ((by exact_mod_cast hm.2:(m:V)<=(⌊2*y⌋₊:V)).trans (nfl (by linarith))).trans (by linarith)
   have hfl_ge:x - 1<=(⌊x⌋₊:V):=by linarith [Nat.lt_floor_add_one x]
   have hdiv_ge2:(2:V)<=(⌊x⌋₊:V)/(m:V):=by
    rw [lDi hm_pos];linarith
   have hlo:=(aLe.mp (hcnt_abs ⌊x⌋₊ m hm1)).1
   have h1:2*(ρ m:V)<=(⌊x⌋₊:V)*(ρ m:V)/(m:V):=by
    rw [mul_div_right_comm]
    exact mlr hdiv_ge2 (cn _)
   linarith
  calc
   (c₀/4)*x=c₀*(x/4):=by ring
   _<=∑ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊,(ρ m:V):=hsum_rho
   _<=∑ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊,(((Icc 1 ⌊x⌋₊).filter (fun n=>m ∣ val n)).card:V):=sls hterm_m
 let H_set:=(Icc 1 ⌊x⌋₊).filter (fun n=>∃ d∈(val n).divisors,y < (d:V)/\(d:V)<=2*y)
 let T_lo:=(Icc 1 ⌊x⌋₊).filter (fun n=>(Δ (val n):V)<=(log x)^((9:V)/10))
 let T_hi:=(Icc 1 ⌊x⌋₊).filter (fun n=>¬ (Δ (val n):V)<=(log x)^((9:V)/10))
 have hD_split:D_sum=(∑ n∈T_lo,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V))+(∑ n∈T_hi,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)):=(sFa _ _ _).symm
 have hD_lo:(∑ n∈T_lo,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V))<=(H_set.card:V)*(log x)^((9:V)/10):=by
  calc
   ∑ n∈T_lo,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)
    <= ∑ n∈T_lo,if n∈H_set then (log x)^((9:V)/10) else 0:=by
     refine sls fun n hn=>?_
     split_ifs with hmem
     .
      exact (by exact_mod_cast hΔ_Ioc (val n) y (hval_pos n) hy_pos :
       (((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)<=(Δ (val n):V)).trans
       (mf.mp hn).2
     .
      have hempty:(val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)=∅:=by
       rw [eq_empty_iff_forall_notMem]
       intro d hd
       rw [mf] at hd
       exact hmem (mf.mpr ⟨(mf.mp hn).1,⟨d,hd.1,hd.2⟩⟩)
      rw [hempty,card_empty,nC0]
   _<=∑ n∈Icc 1 ⌊x⌋₊,if n∈H_set then (log x)^((9:V)/10) else 0 :=
     sln (fsF _ _) fun _ _ _=>by split_ifs <;> positivity
   _=(H_set.card:V)*(log x)^((9:V)/10):=by
     rw [<-sFt,sCt,nSm]
     have hfilt:(Icc 1 ⌊x⌋₊).filter (fun n=>n∈H_set)=H_set:=by
      ext n;simp only [H_set,mf];tauto
     rw [hfilt]
 have hD_hi:(∑ n∈T_hi,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V))<=(c₀/8)*x:=by
  have hpt:∀ n∈T_hi,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)<=(log x)^(-(9:V)/20)*(Δ (val n):V)^((3:V)/2):=by
   intro n hn
   have hgt:(log x)^((9:V)/10) < (Δ (val n):V):=not_le.mp (mf.mp hn).2
   have hΔ_pos:(0:V) < (Δ (val n):V):=lt_trans (by positivity) hgt
   have h1:(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)<=(Δ (val n):V):=by
    exact_mod_cast hΔ_Ioc (val n) y (hval_pos n) hy_pos
   have hpow_half:(log x)^((9:V)/20)<=(Δ (val n):V)^((1:V)/2):=by
    have h:=rle (by positivity) hgt.le (show (0:V)<=1/2 by norm_num)
    rw [<-rmul hlogx_pos.le] at h;norm_num at h;exact h
   have h2:(Δ (val n):V)<=(log x)^(-(9:V)/20)*(Δ (val n):V)^((3:V)/2):=by
    have hmul:=mll hpow_half hΔ_pos.le
    have hrhs:(Δ (val n):V)*(Δ (val n):V)^((1:V)/2)=(Δ (val n):V)^((3:V)/2):=by
     conv_lhs=>arg 1;rw [<-rp1 (Δ (val n):V)]
     rw [<-rpa hΔ_pos];norm_num
    rw [hrhs] at hmul
    have hmul2:=mll hmul (rn hlogx_pos.le (-(9:V)/20))
    have hlhs:(log x)^(-(9:V)/20)*((Δ (val n):V)*(log x)^((9:V)/20))=(Δ (val n):V):=by
     rw [mul_left_comm,<-rpa hlogx_pos];norm_num
    linarith
   exact h1.trans h2
  have hll_le:(log (log x))^M_T<=C_ll*(log x)^((1:V)/40):=by
   have h1:log (log x)<=(1/r)*(log x)^r:=by
    have:=log_le_rpow_div hlogx_pos.le hr_pos
    linarith [show (log x)^r/r=(1/r)*(log x)^r by ring]
   have hpow:=pL (lnn (by linarith)) h1 M_T
   rw [mul_pow,<-rnc ((log x)^r) M_T,<-rmul hlogx_pos.le] at hpow
   refine hpow.trans (mll (rlex (by linarith) ?_) hCll_pos.le)
   dsimp [r]
   rw [one_div_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)]
   linarith
  have hlog_small:C_T*C_ll*(log x)^(-(1:V)/40)<=c₀/8:=by
   have hge:(8*C_T*C_ll/c₀)^40<=log x:=by
    have:=(lmr (4:V) _).trans hlogx_geL;linarith
   have hp:=rle (by positivity) hge (show (0:V)<=1/40 by norm_num)
   rw [<-rnc,<-rmul (by positivity)] at hp
   norm_num at hp
   have hinv:(log x)^(-(1:V)/40)=((log x)^((1:V)/40))⁻¹:=by
    rw [show -(1:V)/40=-(1/40) by ring,rpow_neg hlogx_pos.le]
   rw [hinv,mul_inv_le_iff₀ (rp hlogx_pos _)]
   have h1:=(div_le_iff₀ hc₀_pos).mp hp
   linarith
  calc
   ∑ n∈T_hi,(((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card:V)
    <= ∑ n∈T_hi,(log x)^(-(9:V)/20)*(Δ (val n):V)^((3:V)/2):=sls hpt
   _=(log x)^(-(9:V)/20)*∑ n∈T_hi,(Δ (val n):V)^((3:V)/2):=(sm _ _ _).symm
   _<=(log x)^(-(9:V)/20)*∑ n∈Icc 1 ⌊x⌋₊,(Δ (val n):V)^((3:V)/2) :=
     mll (sln (fsF _ _) fun _ _ _=>by positivity) (by positivity)
   _<=(log x)^(-(9:V)/20)*(C_T*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)) :=
     mll (hT3 x hx_XT) (by positivity)
   _=C_T*x*(log (log x))^M_T*((log x)^(-(9:V)/20)*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)):=by ring
   _<=C_T*x*(C_ll*(log x)^((1:V)/40))*(log x)^(-(1:V)/20):=by
     have hexp_le:(log x)^(-(9:V)/20)*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)<=(log x)^(-(1:V)/20):=by
      rw [<-rpa hlogx_pos]
      exact rlex (by linarith) (by linarith)
     exact mLm (mll hll_le (by positivity)) hexp_le (by positivity) (by positivity)
   _=(C_T*C_ll*(log x)^(-(1:V)/40))*x:=by
     have:(log x)^((1:V)/40)*(log x)^(-(1:V)/20)=(log x)^(-(1:V)/40):=by
      rw [<-rpa hlogx_pos];congr 1;ring
     rw [show C_T*x*(C_ll*(log x)^((1:V)/40))*(log x)^(-(1:V)/20)=C_T*C_ll*((log x)^((1:V)/40)*(log x)^(-(1:V)/20))*x by ring,this]
   _<=(c₀/8)*x:=mlr hlog_small hx_pos.le
 have hH_mul:(c₀/8)*x<=(H_set.card:V)*(log x)^((9:V)/10):=by linarith
 have hmul:=mlr hH_mul (rn hlogx_pos.le (-(9:V)/10))
 have hrhs:(H_set.card:V)*(log x)^((9:V)/10)*(log x)^(-(9:V)/10)=(H_set.card:V):=by
  rw [mul_assoc,<-rpa hlogx_pos];norm_num
 linarith
def z123 (N m:ℕ):ℕ:=∏ p∈m.primeFactors.filter (fun p=>p<=N),p^(m.factorization p)
def z125 (N m:ℕ):ℕ:=∏ p∈m.primeFactors.filter (fun p=>¬ p<=N),p^(m.factorization p)
lemma z28 (N:ℕ) {m:ℕ} (hm:1<=m):z123 N m*z125 N m=m/\1<=z123 N m/\1<=z125 N m/\(∀ p∈(z123 N m).primeFactors,p<=N)/\(∀ p∈(z125 N m).primeFactors,N < p):=by
 have hm0:m ≠ 0:=by omega
 have hmul:z123 N m*z125 N m=m:=by
  dsimp [z123,z125]
  rw [pFm]
  exact (npff hm0).symm
 have ha1:1<=z123 N m:=n1.mpr (fun h=>by rw [h,zero_mul] at hmul;omega)
 have hb1:1<=z125 N m:=n1.mpr (fun h=>by rw [h,mul_zero] at hmul;omega)
 have hsm:∀ p∈(z123 N m).primeFactors,p<=N:=fun p hp=>by
  have hpr:=ppf hp
  obtain ⟨q,hq,hpdvd⟩:=hpr.prime.exists_mem_finset_dvd (dpf hp)
  rw [mf] at hq
  have hqp:p=q:=(npd hpr (ppf hq.1)).mp (hpr.dvd_of_dvd_pow hpdvd)
  exact hqp ▸ hq.2
 have hrg:∀ p∈(z125 N m).primeFactors,N < p:=fun p hp=>by
  have hpr:=ppf hp
  obtain ⟨q,hq,hpdvd⟩:=hpr.prime.exists_mem_finset_dvd (dpf hp)
  rw [mf] at hq
  have hqp:p=q:=(npd hpr (ppf hq.1)).mp (hpr.dvd_of_dvd_pow hpdvd)
  have:¬ q<=N:=hq.2
  omega
 exact ⟨hmul,ha1,hb1,hsm,hrg⟩
lemma z57 {val ρ:ℕ->ℕ} {g C_f C_pow:ℕ} (hg:2<=g) (hCf:1<=C_f) (hval_pos:∀ n:ℕ,1<=val n) (hval_le:∀ n:ℕ,1<=n->val n<=C_f*n^g) (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N/m:ℕ)+1:V)*(ρ m:V)) (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
  (hlog_sq:∀ N:ℕ,(∑ n∈Icc 2 N,log (n:V)/((n:V)^2))<=4) :
  ∃ C_6:V,0 < C_6/\∀ N:ℕ,2<=N->(∑ n∈Icc 1 N,log (z123 N (val n):V))<=(N:V)*log (N:V)+C_6*(N:V):=by
 obtain ⟨C1,hC₁_pos,hC1⟩:=hM1
 let C_6:V:=C1+(g:V)*(log 4+4)+16*(C_pow:V)+(C_pow:V)*(log (C_f:V)+2*(g:V))+(C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4)+1
 have hC6_pos:0 < C_6:=by
  dsimp [C_6]
  have:0 < log 4:=lpos (by norm_num)
  have:0<=log (C_f:V):=lnn (by exact_mod_cast hCf)
  positivity
 refine ⟨C_6,hC6_pos,?_⟩
 intro N hN2
 have hN_pos:(0:V) < (N:V):=by exact_mod_cast (by omega:0 < N)
 let K_max:ℕ:=C_f*N^g
 let P_N:=(Icc 1 N).filter Nat.Prime
 have htheta_le:(∑ p∈P_N,log (p:V))<=(log 4+4)*(N:V):=by
  have h1:(∑ p∈P_N,log (p:V))=∑ p∈P_N,ArithmeticFunction.vonMangoldt p:=sc rfl fun p hp=>(ArithmeticFunction.vonMangoldt_apply_prime (mf.mp hp).2).symm
  rw [h1]
  have hsub:P_N ⊆ Ioc 0 ⌊(N:V)⌋₊:=by
   intro p hp;rw [mf,mI] at hp
   rw [nFn,mem_Ioc];omega
  exact (sln hsub fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg).trans
   (Chebyshev.psi_le_const_mul_self (cn N))
 have hexpand:(∑ n∈Icc 1 N,log (z123 N (val n):V))=∑ p∈P_N,log (p:V)*∑ k∈(Icc 1 K_max).filter (fun k=>p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V):=by
  have hpt:∀ n∈Icc 1 N,log (z123 N (val n):V)=∑ p∈P_N,log (p:V)*∑ k∈(Icc 1 K_max).filter (fun k=>p^k ∣ val n/\p^k<=K_max),(1:V):=by
   intro n hn
   have hvn1:1<=val n:=hval_pos n
   have hvn_le:val n<=K_max:=(hval_le n (mI.mp hn).1).trans (nML C_f (npl (mI.mp hn).2 g))
   dsimp [z123]
   rw [Nat.cast_prod,log_prod fun p hp=>Nat.cast_ne_zero.mpr (pow_ne_zero _ (ppf (mf.mp hp).1).ne_zero)]
   have hsub:(val n).primeFactors.filter (fun p=>p<=N) ⊆ P_N:=fun p hp=>by
    rw [mf] at hp
    have hpr:=ppf hp.1
    exact mf.mpr ⟨mI.mpr ⟨hpr.one_le,hp.2⟩,hpr⟩
   rw [<-sum_subset hsub]
   .
    refine sc rfl fun p hp=>?_
    have hpr:=ppf (mf.mp hp).1
    rw [nCp,log_pow,mCm,sCt,nSm,mul_one]
    congr 1;congr 1
    have hfilt:(Icc 1 K_max).filter (fun k=>p^k ∣ val n/\p^k<=K_max)=Icc 1 ((val n).factorization p):=by
     ext k;simp only [mf,mI]
     constructor
     .
      rintro ⟨⟨hk1,_⟩,hdvd,_⟩
      exact ⟨hk1,(hpr.pow_dvd_iff_le_factorization (by omega)).mp hdvd⟩
     .
      rintro ⟨hk1,hkle⟩
      have hdvd:p^k ∣ val n:=(hpr.pow_dvd_iff_le_factorization (by omega)).mpr hkle
      have hpk_le:p^k<=K_max:=(nld (by omega) hdvd).trans hvn_le
      have hk_le:k<=K_max:=((nL2 (n:=k)).le.trans (npl hpr.two_le k)).trans hpk_le
      exact ⟨⟨hk1,hk_le⟩,hdvd,hpk_le⟩
    rw [hfilt,Nat.card_Icc];omega
   .
    intro p hp hnot
    have hpr:=(mf.mp hp).2
    have hndvd:¬ p ∣ val n:=fun hdvd =>
     hnot (mf.mpr ⟨nmp.mpr ⟨hpr,hdvd,by omega⟩,(mI.mp (mf.mp hp).1).2⟩)
    have hempty:(Icc 1 K_max).filter (fun k=>p^k ∣ val n/\p^k<=K_max)=∅:=by
     rw [eq_empty_iff_forall_notMem];intro k hk
     rw [mf,mI] at hk
     exact hndvd (dTr (dvd_pow_self p (by omega)) hk.2.1)
    rw [hempty,sum_empty,mul_zero]
  rw [sc rfl hpt,sum_comm]
  refine sc rfl fun p _=>?_
  rw [<-sm]
  congr 1
  have hrew:∀ n∈Icc 1 N,(∑ k∈(Icc 1 K_max).filter (fun k=>p^k ∣ val n/\p^k<=K_max),(1:V))=∑ k∈(Icc 1 K_max).filter (fun k=>p^k<=K_max),if p^k ∣ val n then (1:V) else 0:=by
   intro n _
   rw [<-sFt]
   refine sc ?_ fun _ _=>rfl
   ext k;simp only [mf];tauto
  rw [sc rfl hrew,sum_comm]
  refine sc rfl fun k _=>?_
  rw [<-sFt,sCt,nSm,mul_one]
 rw [hexpand]
 let S1:V:=∑ p∈P_N,log (p:V)*(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V)
 let S2:V:=∑ p∈P_N,log (p:V)*∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=N),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
 let S3:V:=∑ p∈P_N,log (p:V)*∑ k∈(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
 have hsplit_all:(∑ p∈P_N,log (p:V)*∑ k∈(Icc 1 K_max).filter (fun k=>p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=S1+S2+S3:=by
  dsimp [S1,S2,S3]
  rw [<-sA,<-sA]
  refine sls fun p hp=>?_
  have hpr:=(mf.mp hp).2
  have hlog_nn:0<=log (p:V):=lnn (by exact_mod_cast hpr.one_le)
  rw [<-mul_add,<-mul_add]
  refine mll ?_ hlog_nn
  have hp_le_K:p^1<=K_max:=by
   rw [pow_one]
   have hpN:=(mI.mp (mf.mp hp).1).2
   calc
    p<=N:=hpN
    _=1*N^1:=by ring
    _<=C_f*N^g:=Nat.mul_le_mul hCf (npr (by omega) (by omega))
  have hK_ge1:1<=K_max:=lTr hpr.one_le (by simpa using hp_le_K)
  have hsplit_k:(Icc 1 K_max).filter (fun k=>p^k<=K_max)=insert 1 ((Icc 2 K_max).filter (fun k=>p^k<=K_max)):=by
   ext k;simp only [mem_insert,mf,mI]
   constructor
   .
    rintro ⟨⟨hk1,hkK⟩,hpk⟩
    by_cases h1:k=1
    . exact Or.inl h1
    . exact Or.inr ⟨⟨by omega,hkK⟩,hpk⟩
   .
    rintro (rfl | ⟨⟨hk2,hkK⟩,hpk⟩)
    . exact ⟨⟨le_rfl,hK_ge1⟩,hp_le_K⟩
    . exact ⟨⟨by omega,hkK⟩,hpk⟩
  rw [hsplit_k,sum_insert (by simp),pow_one,add_assoc]
  refine aLa le_rfl ?_
  rw [<-sFa ((Icc 2 K_max).filter (fun k=>p^k<=K_max)) (fun k=>p^k<=N)]
  refine aLa (le_of_eq (sc (by
   ext k;simp only [mf];constructor
   . rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,h3⟩
   .
    rintro ⟨h1,h3⟩;exact ⟨⟨h1,h3.trans (by
     calc
      N=1*N^1:=by ring
      _<=C_f*N^g:=Nat.mul_le_mul hCf (npr (by omega) (by omega)))⟩,h3⟩) fun _ _=>rfl))
   (le_of_eq (sc (by ext k;simp only [mf,not_le];tauto) fun _ _=>rfl))
 have hS1:S1<=(N:V)*log (N:V)+(C1+(g:V)*(log 4+4))*(N:V):=by
  have hpt:∀ p∈P_N,log (p:V)*(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V)<=(N:V)*((ρ p:V)*log (p:V)/(p:V))+(g:V)*log (p:V):=by
   intro p hp
   have hpr:=(mf.mp hp).2
   have h1:=hcnt_le N p hpr.one_le
   have hdiv_le:((N/p:ℕ):V)<=(N:V)/(p:V):=Nat.cast_div_le
   have hρ_le:(ρ p:V)<=(g:V):=by exact_mod_cast hρ_prime p hpr
   have hlog_nn:0<=log (p:V):=lnn (by exact_mod_cast hpr.one_le)
   have h2:(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V)<=(N:V)*(ρ p:V)/(p:V)+(g:V):=by
    have hstep:=mlr (by linarith:((N/p:ℕ):V)+1<=(N:V)/(p:V)+1) (cn (ρ p))
    have heq:((N:V)/(p:V)+1)*(ρ p:V)=(N:V)*(ρ p:V)/(p:V)+(ρ p:V):=by ring
    linarith
   have h3:=mll h2 hlog_nn
   linarith [show log (p:V)*((N:V)*(ρ p:V)/(p:V)+(g:V))=(N:V)*((ρ p:V)*log (p:V)/(p:V))+(g:V)*log (p:V) by ring]
  have hM1_N:(∑ p∈P_N,(ρ p:V)*log (p:V)/(p:V))<=log (N:V)+C1:=by
   have h:=(aLe.mp (hC1 (N:V) (by exact_mod_cast (by omega:1<=N)))).2
   rw [nFn] at h;linarith
  calc
   S1<=∑ p∈P_N,((N:V)*((ρ p:V)*log (p:V)/(p:V))+(g:V)*log (p:V)) :=
     sls hpt
   _=(N:V)*(∑ p∈P_N,(ρ p:V)*log (p:V)/(p:V))+(g:V)*∑ p∈P_N,log (p:V):=by
     rw [sA,<-sm,<-sm]
   _<=(N:V)*(log (N:V)+C1)+(g:V)*((log 4+4)*(N:V)):=aLa (mll hM1_N hN_pos.le) (mll htheta_le (cn _))
   _=(N:V)*log (N:V)+(C1+(g:V)*(log 4+4))*(N:V):=by ring
 have hS2:S2<=16*(C_pow:V)*(N:V):=by
  have hpt_p:∀ p∈P_N,log (p:V)*(∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=N),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=4*(C_pow:V)*(N:V)*(log (p:V)/((p:V)^2)):=by
   intro p hp
   have hpr:=(mf.mp hp).2
   have hp2:(2:V)<=(p:V):=by exact_mod_cast hpr.two_le
   have hlog_nn:0<=log (p:V):=lnn (by exact_mod_cast hpr.one_le)
   have hinner:(∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=N),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=4*(C_pow:V)*(N:V)/((p:V)^2):=by
    have hterm_k:∀ k∈(Icc 2 K_max).filter (fun k=>p^k<=N),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)<=(2*(C_pow:V)*(N:V)/((p:V)^2))*((1/2:V)^(k - 2)):=by
     intro k hk
     rw [mf,mI] at hk
     have hpk_pos:(0:V) < ((p^k:ℕ):V):=by exact_mod_cast pow_pos hpr.pos k
     have h1:=hcnt_le N (p^k) (pow_pos hpr.pos k)
     have hdiv_le:((N/p^k:ℕ):V)<=(N:V)/((p^k:ℕ):V):=Nat.cast_div_le
     have hge1:1<=(N:V)/((p^k:ℕ):V):=(one_le_div hpk_pos).mpr (by exact_mod_cast hk.2)
     have hρ_le:(ρ (p^k):V)<=(C_pow:V):=by exact_mod_cast hρ_pp p k hpr
     have hpk_ge:(p:V)^2*(2:V)^(k - 2)<=((p^k:ℕ):V):=by
      conv_rhs=>rw [nCp,show k=2+(k - 2) by omega,pow_add]
      exact mll (pL (by norm_num) hp2 _) (sq_nonneg _)
     calc
      (((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
       <= (2*((N:V)/((p^k:ℕ):V)))*(C_pow:V) :=
        h1.trans (mLm (by linarith) hρ_le (cn _) (by positivity))
      _=(2*(C_pow:V)*(N:V))/((p^k:ℕ):V):=by ring
      _<=(2*(C_pow:V)*(N:V))/((p:V)^2*(2:V)^(k - 2)) :=
        dLl (by positivity) (by positivity) hpk_ge
      _=(2*(C_pow:V)*(N:V)/((p:V)^2))*((1/2:V)^(k - 2)):=by
        rw [one_div_pow];ring
    calc
     ∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=N),
        (((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
      <= (2*(C_pow:V)*(N:V)/((p:V)^2))*∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=N),((1/2:V)^(k - 2)):=by
       rw [sm];exact sls hterm_k
     _<=(2*(C_pow:V)*(N:V)/((p:V)^2))*2:=by
       refine mll ?_ (by positivity)
       have hinj:Set.InjOn (fun k:ℕ=>k - 2)
         (((Icc 2 K_max).filter (fun k=>p^k<=N)):Set ℕ):=by
        intro a ha b hb h;simp only [mem_coe,mf,mI] at ha hb
        change a - 2=b - 2 at h;omega
       rw [<-sum_image (f:=fun j=>(1/2:V)^j) hinj]
       have hsub:((Icc 2 K_max).filter (fun k=>p^k<=N)).image (fun k=>k - 2) ⊆
         range (K_max+1):=by
        intro j hj;obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
        rw [mf,mI] at hk;exact mR.mpr (by omega)
       refine (sln hsub fun _ _ _=>by positivity).trans ?_
       rw [geom_sum_eq (by norm_num:(1/2:V) ≠ 1),div_le_iff_of_neg (by norm_num)]
       linarith [show (0:V)<=(1/2:V)^(K_max+1) by positivity]
     _=4*(C_pow:V)*(N:V)/((p:V)^2):=by ring
   have hmul:=mll hinner hlog_nn
   linarith [show log (p:V)*(4*(C_pow:V)*(N:V)/(p:V)^2)=4*(C_pow:V)*(N:V)*(log (p:V)/(p:V)^2) by ring]
  have hsub2:P_N ⊆ Icc 2 N:=fun p hp=>by
   rw [mf,mI] at hp;exact mI.mpr ⟨hp.2.two_le,hp.1.2⟩
  calc
   S2<=∑ p∈P_N,4*(C_pow:V)*(N:V)*(log (p:V)/((p:V)^2)):=sls hpt_p
   _<=∑ n∈Icc 2 N,4*(C_pow:V)*(N:V)*(log (n:V)/((n:V)^2)):=sln hsub2 fun n hn _ =>
      mn (by positivity) (dn (lnn (by exact_mod_cast (by have:=(mI.mp hn).1;omega:1<=n))) (sq_nonneg _))
   _=4*(C_pow:V)*(N:V)*∑ n∈Icc 2 N,log (n:V)/((n:V)^2):=(sm _ _ _).symm
   _<=4*(C_pow:V)*(N:V)*4:=mll (hlog_sq N) (by positivity)
   _=16*(C_pow:V)*(N:V):=by ring
 have hS3:S3<=((C_pow:V)*(log (C_f:V)+2*(g:V))+(C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4))*(N:V):=by
  dsimp [S3]
  rw [<-sFa P_N (fun p=>p^2<=N)]
  have h3a:(∑ p∈P_N.filter (fun p=>p^2<=N),log (p:V)*∑ k∈(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=(C_pow:V)*(log (C_f:V)+2*(g:V))*(N:V):=by
   have hpt:∀ p∈P_N.filter (fun p=>p^2<=N),log (p:V)*(∑ k∈(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=(C_pow:V)*(log (C_f:V)+(g:V)*log (N:V)):=by
    intro p hp
    have hpr:=(mf.mp (mf.mp hp).1).2
    have hlogp_pos:0 < log (p:V):=lpos (by exact_mod_cast hpr.one_lt)
    let Ks:=(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max)
    have hcard_Ks:(Ks.card:V)*log (p:V)<=log (C_f:V)+(g:V)*log (N:V):=by
     by_cases hne:Ks.Nonempty
     .
      obtain ⟨k_m,hkm_mem,hkm_max⟩:=exists_max_image Ks id hne
      have hcard_le:Ks.card<=k_m:=by
       have hsub:Ks ⊆ Icc 1 k_m:=fun k hk =>
        mI.mpr ⟨by have:=(mI.mp (mf.mp hk).1).1;omega,hkm_max k hk⟩
       exact (cLc hsub).trans (by simp)
      have hpk_le:((p:V)^k_m)<=(C_f:V)*(N:V)^g:=by
       exact_mod_cast (mf.mp hkm_mem).2.2
      have hlog:=lll (pow_pos (by exact_mod_cast hpr.pos) k_m) hpk_le
      rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hlog
      exact (mlr (by exact_mod_cast hcard_le) hlogp_pos.le).trans hlog
     .
      rw [fNe.mp hne,card_empty,nC0,zero_mul]
      exact add_nonneg (lnn (by exact_mod_cast hCf))
       (mn (cn _) (lnn (by exact_mod_cast (by omega:1<=N))))
    have hinner:(∑ k∈Ks,(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=(Ks.card:V)*(C_pow:V):=by
     calc
      ∑ k∈Ks,(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
       <= ∑ _k∈Ks,(C_pow:V):=by
        refine sls fun k hk=>?_
        have hgt:N < p^k:=(mf.mp hk).2.1
        have hdiv0:N/p^k=0:=Nat.div_eq_of_lt hgt
        have h1:=hcnt_le N (p^k) (pow_pos hpr.pos k)
        rw [hdiv0,nC0,zero_add,one_mul] at h1
        exact h1.trans (by exact_mod_cast hρ_pp p k hpr)
      _=(Ks.card:V)*(C_pow:V):=by rw [sCt,nSm]
    calc
     log (p:V)*∑ k∈Ks,(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
      <= log (p:V)*((Ks.card:V)*(C_pow:V)):=mll hinner hlogp_pos.le
     _=(C_pow:V)*((Ks.card:V)*log (p:V)):=by ring
     _<=(C_pow:V)*(log (C_f:V)+(g:V)*log (N:V)):=mll hcard_Ks (cn _)
   have hcard_sq:((P_N.filter (fun p=>p^2<=N)).card:V)<=sqrt (N:V):=by
    have hsub:P_N.filter (fun p=>p^2<=N) ⊆ Icc 1 (Nat.sqrt N):=fun p hp=>by
     rw [mf] at hp
     exact mI.mpr ⟨(mf.mp hp.1).2.one_le,Nat.le_sqrt.mpr (by rw [<-sq];exact hp.2)⟩
    have hc:(P_N.filter (fun p=>p^2<=N)).card<=Nat.sqrt N:=(cLc hsub).trans (by simp)
    have hsq:((Nat.sqrt N:ℕ):V)<=sqrt (N:V):=by
     rw [le_sqrt (cn _) hN_pos.le]
     exact_mod_cast (by rw [sq];exact Nat.sqrt_le N)
    exact (by exact_mod_cast hc:((P_N.filter (fun p=>p^2<=N)).card:V)<=(Nat.sqrt N:V)).trans hsq
   have hsqrt_le:sqrt (N:V)<=(N:V):=by
    rw [Real.sqrt_le_iff];exact ⟨hN_pos.le,by nlinarith [show (1:V)<=(N:V) by exact_mod_cast (by omega:1<=N)]⟩
   have hsqrt_log:sqrt (N:V)*log (N:V)<=2*(N:V):=by
    have hlog:log (N:V)<=2*sqrt (N:V):=by
     have h:=log_le_rpow_div hN_pos.le (show (0:V) < 1/2 by norm_num)
     rw [<-sqrt_eq_rpow] at h;linarith [show sqrt (N:V)/(1/2)=2*sqrt (N:V) by ring]
    calc
     sqrt (N:V)*log (N:V)<=sqrt (N:V)*(2*sqrt (N:V)) :=
       mll hlog (sqrt_nonneg _)
     _=2*(sqrt (N:V)*sqrt (N:V)):=by ring
     _=2*(N:V):=by rw [mul_self_sqrt hN_pos.le]
   calc
    ∑ p∈P_N.filter (fun p=>p^2<=N),log (p:V) *
       ∑ k∈(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
     <= ((P_N.filter (fun p=>p^2<=N)).card:V)*((C_pow:V)*(log (C_f:V)+(g:V)*log (N:V))):=by
      rw [<-nSm,<-sCt];exact sls hpt
    _<=sqrt (N:V)*((C_pow:V)*(log (C_f:V)+(g:V)*log (N:V))):=mlr hcard_sq (mn (cn _) (add_nonneg (lnn (by exact_mod_cast hCf)) (mn (cn _) (lnn (by exact_mod_cast (by omega:1<=N))))))
    _=(C_pow:V)*(sqrt (N:V)*log (C_f:V)+(g:V)*(sqrt (N:V)*log (N:V))):=by ring
    _<=(C_pow:V)*((N:V)*log (C_f:V)+(g:V)*(2*(N:V))) :=
      mll (aLa (mlr hsqrt_le (lnn (by exact_mod_cast hCf))) (mll hsqrt_log (cn _))) (cn _)
    _=(C_pow:V)*(log (C_f:V)+2*(g:V))*(N:V):=by ring
  have h3b:(∑ p∈P_N.filter (fun p=>¬ p^2<=N),log (p:V)*∑ k∈(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=(C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4)*(N:V):=by
   have hpt:∀ p∈P_N.filter (fun p=>¬ p^2<=N),log (p:V)*(∑ k∈(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=((C_pow:V)*((C_f:V)+2*(g:V)))*log (p:V):=by
    intro p hp
    have hpr:=(mf.mp (mf.mp hp).1).2
    have hp2_gt:N < p^2:=not_le.mp (mf.mp hp).2
    let Ks:=(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max)
    have hcard_Ks:Ks.card<=C_f+2*g:=by
     have hsub:Ks ⊆ Icc 1 (C_f+2*g):=by
      intro k hk
      rw [mf,mI] at hk
      refine mI.mpr ⟨by omega,?_⟩
      have hCf_pow:C_f<=p^C_f:=(nL2 (n:=C_f)).le.trans (npl hpr.two_le C_f)
      have hNg_pow:N^g<=p^(2*g):=by
       rw [pow_mul];exact npl hp2_gt.le g
      have hpk_le:p^k<=p^(C_f+2*g):=by
       rw [pow_add];exact hk.2.2.trans (Nat.mul_le_mul hCf_pow hNg_pow)
      exact (Nat.pow_le_pow_iff_right hpr.one_lt).mp hpk_le
     exact (cLc hsub).trans (by simp)
    have hinner:(∑ k∈Ks,(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V))<=((C_f:V)+2*(g:V))*(C_pow:V):=by
     calc
      ∑ k∈Ks,(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
       <= ∑ _k∈Ks,(C_pow:V):=by
        refine sls fun k hk=>?_
        have hgt:N < p^k:=(mf.mp hk).2.1
        have hdiv0:N/p^k=0:=Nat.div_eq_of_lt hgt
        have h1:=hcnt_le N (p^k) (pow_pos hpr.pos k)
        rw [hdiv0,nC0,zero_add,one_mul] at h1
        exact h1.trans (by exact_mod_cast hρ_pp p k hpr)
      _=(Ks.card:V)*(C_pow:V):=by rw [sCt,nSm]
      _<=((C_f:V)+2*(g:V))*(C_pow:V) :=
        mlr (by exact_mod_cast hcard_Ks) (cn _)
    have hmul:=mll hinner
     (lnn (show (1:V)<=(p:V) by exact_mod_cast hpr.one_le))
    linarith [show log (p:V)*(((C_f:V)+2*(g:V))*(C_pow:V))=(C_pow:V)*((C_f:V)+2*(g:V))*log (p:V) by ring]
   calc
    ∑ p∈P_N.filter (fun p=>¬ p^2<=N),log (p:V) *
       ∑ k∈(Icc 2 K_max).filter (fun k=>N < p^k/\p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)
     <= ∑ p∈P_N.filter (fun p=>¬ p^2<=N),((C_pow:V)*((C_f:V)+2*(g:V)))*log (p:V):=sls hpt
    _<=∑ p∈P_N,((C_pow:V)*((C_f:V)+2*(g:V)))*log (p:V):=sln (fsF _ _) fun p hp _ =>
       mn (by positivity) (lnn (by exact_mod_cast (mf.mp hp).2.one_le))
    _=((C_pow:V)*((C_f:V)+2*(g:V)))*∑ p∈P_N,log (p:V):=(sm _ _ _).symm
    _<=((C_pow:V)*((C_f:V)+2*(g:V)))*((log 4+4)*(N:V)) :=
      mll htheta_le (by positivity)
    _=(C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4)*(N:V):=by ring
  linarith
 dsimp [C_6];linarith
lemma z108 {l:List ℕ} {L U:ℕ} (h:∀ p∈l,L < p/\p<=U):L^l.length<=l.prod/\l.prod<=U^l.length:=by
 induction l with
 | nil=>simp
 | cons a t ih =>
  have ha:=h a lMs
  have ht:=ih fun p hp=>h p (lMo _ hp)
  simp only [List.length_cons,List.prod_cons,_root_.pow_succ']
  exact ⟨Nat.mul_le_mul ha.1.le ht.1,Nat.mul_le_mul ha.2 ht.2⟩
set_option maxHeartbeats 600000 in
theorem z12 (f:ℤ[X]) (hf:Irreducible f) (hd:2<=f.natDegree)
  {ρ:ℕ->ℕ} {C_pow:ℕ}
  (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=f.natDegree)
  (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ (f.eval (n:ℤ)).natAbs)).card:V)<=((N/m:ℕ)+1:V)*(ρ m:V))
  (hNagell:∃ C_6:V,0 < C_6/\∀ N:ℕ,2<=N->(∑ n∈Icc 1 N,log (z123 N (f.eval (n:ℤ)).natAbs:V))<=(N:V)*log (N:V)+C_6*(N:V))
  (hDivisorInt:∃ (S0:ℕ) (c_H X_H:V),1<=S0/\0 < c_H/\16<=X_H/\∀ x:V,X_H<=x->∃ y:V,x/(8*(S0:V))<=y/\y<=x/8/\c_H*x*(log x)^(-(9:V)/10)<=(((Icc 1 ⌊x⌋₊).filter (fun (n:ℕ) =>
      ∃ d∈(f.eval (n:ℤ)).natAbs.divisors,y < (d:V)/\(d:V)<=2*y)).card:V)) :
  ∃ c > (0:V),(fun n:ℕ ↦ (n:V)*exp ((log (n:V))^c)) =O[atTop]
   fun n ↦ (Erdos976.F f n:V):=by
 let _:=C_pow
 let g:=f.natDegree
 let val:ℕ->ℕ:=fun n=>(f.eval (n:ℤ)).natAbs
 have hval_pos:∀ n:ℕ,1<=val n:=fun n =>
  Int.natAbs_pos.mpr (z44 hf hd (n:ℤ))
 obtain ⟨C_f,N_low,hCf,hNlow,hval_hi,hval_lo⟩:=z102 hf.ne_zero hd
 obtain ⟨C_6,hC6_pos,hNag⟩:=hNagell
 obtain ⟨S0,c_H,X_H,hS0,hcH_pos,hXH_16,hInt⟩:=hDivisorInt
 let C_2:ℕ:=8*S0*C_f+2
 have hC2_ge2:2<=C_2:=by dsimp [C_2];omega
 let C_const:V:=C_6+(g:V)+log 2+2*(g:V)*(log 4+4)*(C_2:V)+2*(N_low:V)
 have hCconst_pos:0 < C_const:=by
  dsimp [C_const]
  have:0 < log 2:=lpos (by norm_num)
  have:0 < log 4:=lpos (by norm_num)
  positivity
 let T₀:V:=max 2 (((g:V)+C_const+1)/c_H+1)
 let N_final:ℕ:=max (max ⌈X_H⌉₊ (N_low+2)) (⌈exp (T₀^20)⌉₊+2)
 refine ⟨(1:V)/20,by norm_num,?_⟩
 rw [Asymptotics.isBigO_iff]
 refine ⟨1,Filter.eventually_atTop.mpr ⟨N_final,fun N hN=>?_⟩⟩
 have hN_ge_XH:X_H<=(N:V):=(Nat.le_ceil X_H).trans
  (by exact_mod_cast ((lml _ _).trans (lml _ _)).trans hN)
 have hN_ge16:16<=(N:V):=hXH_16.trans hN_ge_XH
 have hN_pos:(0:V) < (N:V):=by linarith
 have hN_ge2:2<=N:=by
  have:(2:V)<=(N:V):=by linarith
  exact_mod_cast this
 have hN_ge_exp:exp (T₀^20)<=(N:V):=by
  have h1:⌈exp (T₀^20)⌉₊<=N:=lTr (Nat.le_add_right _ 2) ((lmr _ _).trans hN)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
 have hlogN_ge_T:T₀^20<=log (N:V):=by
  rw [<-log_exp (T₀^20)];exact lll (exp_pos _) hN_ge_exp
 have hT0_ge2:2<=T₀:=lml _ _
 have hlogN_pos:0 < log (N:V):=lTl (by positivity) hlogN_ge_T
 have hT_ge_T0:T₀<=(log (N:V))^((1:V)/20):=by
  have hp:=rle (by positivity) hlogN_ge_T (show (0:V)<=1/20 by norm_num)
  rw [<-rnc,<-rmul (by positivity)] at hp
  norm_num at hp;exact hp
 suffices hF_ge:(N:V)*exp ((log (N:V))^((1:V)/20))<=(Erdos976.F f N:V) by
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (cn _),one_mul]
  exact hF_ge
 by_contra hF_lt
 push Not at hF_lt
 obtain ⟨y,hy_lo,hy_hi,hS_card⟩:=hInt (N:V) hN_ge_XH
 rw [nFn] at hS_card
 let S:=(Icc 1 N).filter (fun n=>∃ d∈(val n).divisors,y < (d:V)/\(d:V)<=2*y)
 let P_mid:=(Icc (N+1) (C_2*N)).filter Nat.Prime
 let E:=(Icc 1 N).filter (fun n=>∃ p∈P_mid,p ∣ val n)
 have hcard_E:(E.card:V)<=(g:V)*(log 4+4)*(C_2:V)*((N:V)/log (N:V)):=by
  have hcard_Pmid:(P_mid.card:V)<=(log 4+4)*(C_2:V)*(N:V)/log (N:V):=by
   have h1:(P_mid.card:V)*log (N:V)<=∑ p∈P_mid,log (p:V):=by
    rw [<-nSm,<-sCt]
    refine sls fun p hp=>lll hN_pos ?_
    exact_mod_cast (by have:=(mI.mp (mf.mp hp).1).1;omega:N<=p)
   have h2:(∑ p∈P_mid,log (p:V))<=(log 4+4)*((C_2*N:ℕ):V):=by
    have hrew:(∑ p∈P_mid,log (p:V))=∑ p∈P_mid,ArithmeticFunction.vonMangoldt p:=sc rfl fun p hp=>(ArithmeticFunction.vonMangoldt_apply_prime (mf.mp hp).2).symm
    rw [hrew]
    have hsub:P_mid ⊆ Ioc 0 ⌊((C_2*N:ℕ):V)⌋₊:=fun p hp=>by
     rw [mf,mI] at hp
     rw [nFn,mem_Ioc];omega
    exact (sln hsub fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg).trans
     (Chebyshev.psi_le_const_mul_self (cn _))
   rw [lDi hlogN_pos]
   have hcast:((C_2*N:ℕ):V)=(C_2:V)*(N:V):=ncm _ _
   rw [hcast,<-mul_assoc] at h2
   linarith
  have hE_sub:E ⊆ P_mid.biUnion (fun p=>(Icc 1 N).filter (fun n=>p ∣ val n)):=by
   intro n hn
   rw [mf] at hn
   obtain ⟨p,hp,hdvd⟩:=hn.2
   exact Finset.mem_biUnion.mpr ⟨p,hp,mf.mpr ⟨hn.1,hdvd⟩⟩
  have hE_sum:(E.card:V)<=∑ p∈P_mid,(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V):=by
   exact_mod_cast (cLc hE_sub).trans Finset.card_biUnion_le
  have hpt_p:∀ p∈P_mid,(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V)<=(g:V):=by
   intro p hp
   rw [mf,mI] at hp
   have hdiv0:N/p=0:=Nat.div_eq_of_lt (by omega)
   have h1:=hcnt_le N p hp.2.one_le
   rw [hdiv0,nC0,zero_add,one_mul] at h1
   exact h1.trans (by exact_mod_cast hρ_prime p hp.2)
  calc
   (E.card:V)<=∑ _p∈P_mid,(g:V):=hE_sum.trans (sls hpt_p)
   _=(P_mid.card:V)*(g:V):=by rw [sCt,nSm]
   _<=((log 4+4)*(C_2:V)*(N:V)/log (N:V))*(g:V):=mlr hcard_Pmid (cn _)
   _=(g:V)*(log 4+4)*(C_2:V)*((N:V)/log (N:V)):=by ring
 have hprod_ne0:(∏ m∈Icc 1 N,f.eval (m:ℤ)).natAbs ≠ 0:=by
  rw [Int.natAbs_ne_zero,Finset.prod_ne_zero_iff]
  intro m _;exact z44 hf hd (m:ℤ)
 have hprime_le_F:∀ n∈Icc 1 N,∀ p:ℕ,p.Prime->p ∣ val n->p<=Erdos976.F f N:=by
  intro n hn p hp hdvd
  unfold Erdos976.F
  refine Nat.le_maxPrimeFac hprod_ne0 hp ?_
  have h1:val n ∣ (∏ m∈Icc 1 N,f.eval (m:ℤ)).natAbs:=by
   have hd:f.eval (n:ℤ) ∣ ∏ m∈Icc 1 N,f.eval (m:ℤ):=dPm _ hn
   exact Int.natAbs_dvd_natAbs.mpr hd
  exact dTr hdvd h1
 let Good:=(Icc N_low N) \ E
 let Bad:=(Icc 1 N) \ Good
 have hB_bound_all:∀ n∈Good,(z125 N (val n):V)<=((N:V)*exp ((log (N:V))^((1:V)/20)))^(g - 1):=by
  intro n hn
  rw [mSd,mI] at hn
  have hn_Icc:n∈Icc 1 N:=mI.mpr ⟨by omega,hn.1.2⟩
  obtain ⟨hmul,_,hB1,_,hB_pf⟩:=z28 N (hval_pos n)
  let B:=z125 N (val n)
  have hlist_bd:∀ p∈B.primeFactorsList,C_2*N < p/\p<=Erdos976.F f N:=by
   intro p hp
   have hpr:p.Prime:=Nat.prime_of_mem_primeFactorsList hp
   have hpB:p ∣ B:=Nat.dvd_of_mem_primeFactorsList hp
   have hp_val:p ∣ val n:=dTr hpB (hmul ▸ dvd_mul_left B _)
   have hp_gtN:N < p:=hB_pf p (nmp.mpr ⟨hpr,hpB,by omega⟩)
   have hp_gtC2:C_2*N < p:=by
    by_contra hle;push Not at hle
    exact hn.2 (mf.mpr ⟨hn_Icc,p,mf.mpr ⟨mI.mpr ⟨by omega,hle⟩,hpr⟩,hp_val⟩)
   exact ⟨hp_gtC2,hprime_le_F n hn_Icc p hpr hp_val⟩
  obtain ⟨hB_lo,hB_hi⟩:=z108 hlist_bd
  rw [Nat.prod_primeFactorsList (by omega:B ≠ 0)] at hB_lo hB_hi
  have hΩ_le:B.primeFactorsList.length<=g - 1:=by
   by_contra hgt
   have hge:g<=B.primeFactorsList.length:=by omega
   have h1:(C_2*N)^g<=B:=(npr (Nat.mul_pos (by omega) (by omega)) hge).trans hB_lo
   have h2:B<=C_f*N^g :=
    ((Nat.le_mul_of_pos_left B (by have:=(z28 N (hval_pos n)).2.1;omega)).trans_eq hmul).trans
     ((hval_hi n (by omega)).trans (nML C_f (npl hn.1.2 g)))
   have h3:C_f*N^g < (C_2*N)^g:=by
    rw [mul_pow]
    have hC_lt:C_f < C_2^g :=
     lTl (by dsimp [C_2];nlinarith:C_f < C_2) (Nat.le_self_pow (by omega) C_2)
    exact Nat.mul_lt_mul_of_pos_right hC_lt (pow_pos (by omega) g)
   omega
  have hB_powF:(B:V)<=(Erdos976.F f N:V)^B.primeFactorsList.length:=by exact_mod_cast hB_hi
  have h1_le_exp:1<=(N:V)*exp ((log (N:V))^((1:V)/20)):=by
   have:=one_le_exp (rn hlogN_pos.le ((1:V)/20))
   nlinarith
  calc
   (B:V)<=(Erdos976.F f N:V)^B.primeFactorsList.length:=hB_powF
   _<=((N:V)*exp ((log (N:V))^((1:V)/20)))^B.primeFactorsList.length:=pL (cn _) hF_lt.le _
   _<=((N:V)*exp ((log (N:V))^((1:V)/20)))^(g - 1):=pLr h1_le_exp hΩ_le
 have hB_bound_S:∀ n∈S ∩ Good,(z125 N (val n):V)<=((N:V)*exp ((log (N:V))^((1:V)/20)))^(g - 2):=by
  intro n hn
  rw [Finset.mem_inter,mSd,mI] at hn
  obtain ⟨hnS,⟨hn_lo,hn_hi⟩,hn_notE⟩:=hn
  have hn_Icc:n∈Icc 1 N:=mI.mpr ⟨by omega,hn_hi⟩
  obtain ⟨hmul,hA1,hB1,_,hB_pf⟩:=z28 N (hval_pos n)
  let A:=z123 N (val n)
  let B:=z125 N (val n)
  obtain ⟨d,hd_div,hd_gt,hd_le⟩:=(mf.mp hnS).2
  have hd_dvd_val:d ∣ val n:=(nmd.mp hd_div).1
  have hd_le_N:d<=N:=by
   have:(d:V)<=(N:V):=hd_le.trans (by linarith)
   exact_mod_cast this
  have hcop_dB:Nat.Coprime d B:=by
   refine Nat.coprime_iff_gcd_eq_one.mpr ?_
   by_contra hne
   let p:=(Nat.gcd d B).minFac
   have hp_pr:p.Prime:=Nat.minFac_prime hne
   have hp_d:p ∣ d:=dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_left d B)
   have hp_B:p ∣ B:=dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_right d B)
   have h1:p<=N:=(nld (nPD hd_div) hp_d).trans hd_le_N
   have h2:N < p:=hB_pf p (nmp.mpr ⟨hp_pr,hp_B,by omega⟩)
   omega
  have hd_dvd_A:d ∣ A:=hcop_dB.dvd_of_dvd_mul_right (hmul.symm ▸ hd_dvd_val)
  have hA_gt:(N:V)/(8*(S0:V)) < (A:V) :=
   lLt hy_lo (lTl hd_gt (by exact_mod_cast nld (by omega) hd_dvd_A))
  have hlist_bd:∀ p∈B.primeFactorsList,C_2*N < p/\p<=Erdos976.F f N:=by
   intro p hp
   have hpr:p.Prime:=Nat.prime_of_mem_primeFactorsList hp
   have hpB:p ∣ B:=Nat.dvd_of_mem_primeFactorsList hp
   have hp_val:p ∣ val n:=dTr hpB (hmul ▸ dvd_mul_left B _)
   have hp_gtN:N < p:=hB_pf p (nmp.mpr ⟨hpr,hpB,by omega⟩)
   have hp_gtC2:C_2*N < p:=by
    by_contra hle;push Not at hle
    exact hn_notE (mf.mpr ⟨hn_Icc,p,mf.mpr ⟨mI.mpr ⟨by omega,hle⟩,hpr⟩,hp_val⟩)
   exact ⟨hp_gtC2,hprime_le_F n hn_Icc p hpr hp_val⟩
  obtain ⟨hB_lo,hB_hi⟩:=z108 hlist_bd
  rw [Nat.prod_primeFactorsList (by omega:B ≠ 0)] at hB_lo hB_hi
  have hΩ_le:B.primeFactorsList.length<=g - 2:=by
   by_contra hgt
   have hge:g - 1<=B.primeFactorsList.length:=by omega
   have h1:((C_2*N:ℕ):V)^(g - 1)<=(B:V):=by
    exact_mod_cast (npr (Nat.mul_pos (by omega) (by omega)) hge).trans hB_lo
   have hAB_le:(A:V)*(B:V)<=(C_f:V)*(N:V)^g:=by
    have:A*B<=C_f*N^g :=
     hmul.le.trans ((hval_hi n (by omega)).trans (nML C_f (npl hn_hi g)))
    exact_mod_cast this
   have hB_lt:(B:V) < (8*(S0:V)*(C_f:V))*(N:V)^(g - 1):=by
    have hmul_gt:(N:V)/(8*(S0:V))*(B:V) < (A:V)*(B:V) :=
     mul_lt_mul_of_pos_right hA_gt (by exact_mod_cast (by omega:0 < B))
    have hpow_g:(N:V)^g=(N:V)*(N:V)^(g - 1):=by
     conv_lhs=>rw [show g=(g - 1)+1 by omega,_root_.pow_succ']
    have hstep:(N:V)/(8*(S0:V))*(B:V) < (C_f:V)*((N:V)*(N:V)^(g - 1)):=by
     rw [<-hpow_g];linarith
    have hpos_coef:(0:V) < (N:V)/(8*(S0:V)):=by positivity
    have hdiv:=(lt_div_iff₀' hpos_coef).mpr hstep
    refine hdiv.trans_eq ?_
    field_simp [hN_pos.ne',(by positivity:(S0:V) ≠ 0)]
   have hC2_ge:(8*(S0:V)*(C_f:V))*(N:V)^(g - 1)<=((C_2*N:ℕ):V)^(g - 1):=by
    rw [ncm,mul_pow]
    refine mlr ?_ (pNn hN_pos.le _)
    have h1':(8*(S0:V)*(C_f:V))<=(C_2:V):=by dsimp [C_2];push_cast;linarith
    have h2':(C_2:V)<=(C_2:V)^(g - 1):=by
     exact_mod_cast Nat.le_self_pow (by omega:g - 1 ≠ 0) C_2
    linarith
   linarith
  have h1_le_exp:1<=(N:V)*exp ((log (N:V))^((1:V)/20)):=by
   have:=one_le_exp (rn hlogN_pos.le ((1:V)/20))
   nlinarith
  calc
   (B:V)<=(Erdos976.F f N:V)^B.primeFactorsList.length:=by exact_mod_cast hB_hi
   _<=((N:V)*exp ((log (N:V))^((1:V)/20)))^B.primeFactorsList.length:=pL (cn _) hF_lt.le _
   _<=((N:V)*exp ((log (N:V))^((1:V)/20)))^(g - 2):=pLr h1_le_exp hΩ_le
 have hGood_sub:Good ⊆ Icc 1 N:=fun n hn=>by
  rw [mSd,mI] at hn;exact mI.mpr ⟨by omega,hn.1.2⟩
 have hlogA_Good:∀ n∈Good,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V)) - (log 2+((g - 1:ℕ):V)*(log (N:V))^((1:V)/20))+(if n∈S then log (N:V) else 0)<=log (z123 N (val n):V):=by
  intro n hn
  have hn_lo:N_low<=n:=(mI.mp (mSd.mp hn).1).1
  have hn_pos:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
  obtain ⟨hmul,hA1,hB1,_,_⟩:=z28 N (hval_pos n)
  have hlog_eq:log (val n:V)=log (z123 N (val n):V)+log (z125 N (val n):V):=by
   conv_lhs=>rw [<-hmul]
   rw [ncm,log_mul (by exact_mod_cast (by omega:z123 N (val n) ≠ 0)) (by exact_mod_cast (by omega:z125 N (val n) ≠ 0))]
  have hlog_val:(g:V)*log (n:V) - log 2<=log (val n:V):=by
   have h1:=lll (by positivity) (hval_lo n hn_lo)
   rw [log_div (pow_pos hn_pos g).ne' (by norm_num),log_pow] at h1
   exact h1
  split_ifs with hnS
  .
   have hB:=hB_bound_S n (Finset.mem_inter.mpr ⟨hnS,hn⟩)
   have hlogB:=lll (by exact_mod_cast (by omega:0 < z125 N (val n))) hB
   rw [log_pow,log_mul hN_pos.ne' (exp_pos _).ne',log_exp] at hlogB
   have hcast:((g - 2:ℕ):V)+1=((g - 1:ℕ):V):=by exact_mod_cast (by omega:(g - 2)+1=g - 1)
   have hpow_nn:0<=(log (N:V))^((1:V)/20):=rn hlogN_pos.le _
   nlinarith
  .
   have hB:=hB_bound_all n hn
   have hlogB:=lll (by exact_mod_cast (by omega:0 < z125 N (val n))) hB
   rw [log_pow,log_mul hN_pos.ne' (exp_pos _).ne',log_exp] at hlogB
   linarith
 have hcard_Bad:(Bad.card:V)<=(N_low:V)+(E.card:V):=by
  have hsub:Bad ⊆ Icc 1 N_low ∪ E:=by
   intro n hn
   rw [mSd,mI] at hn
   rw [mem_union]
   by_cases hle:n<=N_low
   . exact Or.inl (mI.mpr ⟨hn.1.1,hle⟩)
   .
    right;by_contra hnotE
    exact hn.2 (mSd.mpr ⟨mI.mpr ⟨by omega,hn.1.2⟩,hnotE⟩)
  have h1:Bad.card<=(Icc 1 N_low).card+E.card:=(cLc hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at h1
  have h2:Bad.card<=N_low+E.card:=by omega
  exact_mod_cast h2
 have hsum_Bad_le:(∑ n∈Bad,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V)))<=(Bad.card:V)*log (N:V):=by
  calc
   ∑ n∈Bad,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V))
    <= ∑ _n∈Bad,log (N:V):=by
     refine sls fun n hn=>?_
     rw [mSd,mI] at hn
     have hlog_le:log (n:V)<=log (N:V) :=
      lll (by exact_mod_cast (by omega:0 < n)) (by exact_mod_cast hn.1.2)
     have hcast:((g - 1:ℕ):V)+1=(g:V):=by exact_mod_cast (by omega:(g - 1)+1=g)
     nlinarith [cn (α:=V) g]
   _=(Bad.card:V)*log (N:V):=by rw [sCt,nSm]
 have hsum_all_ge:(N:V)*log (N:V) - (g:V)*(N:V)<=∑ n∈Icc 1 N,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V)):=by
  rw [sum_sub_distrib,<-sm,sCt,Nat.card_Icc,nSm]
  have hst:=z116 N (by omega)
  have hcast:((g - 1:ℕ):V)+1=(g:V):=by exact_mod_cast (by omega:(g - 1)+1=g)
  have hsub:((N+1 - 1:ℕ):V)=(N:V):=by simp
  rw [hsub]
  have hmul_st:=mll hst (cn (α:=V) g)
  rw [<-hcast] at hmul_st ⊢
  nlinarith
 have hsum_Good_ge:(N:V)*log (N:V) - (g:V)*(N:V) - (Bad.card:V)*log (N:V)<=∑ n∈Good,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V)):=by
  have hsplit:(∑ n∈Good,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V)))+(∑ n∈Bad,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V)))=∑ n∈Icc 1 N,((g:V)*log (n:V) - ((g - 1:ℕ):V)*log (N:V)):=by
   rw [<-sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset hGood_sub]
  linarith
 have hcard_SGood:(S.card:V) - (Bad.card:V)<=((Good.filter (fun n=>n∈S)).card:V):=by
  have hsub:S ⊆ Good.filter (fun n=>n∈S) ∪ Bad:=by
   intro n hn
   rw [mem_union]
   by_cases hG:n∈Good
   . exact Or.inl (mf.mpr ⟨hG,hn⟩)
   . exact Or.inr (mSd.mpr ⟨(mf.mp hn).1,hG⟩)
  have hc:S.card<=(Good.filter (fun n=>n∈S)).card+Bad.card:=(cLc hsub).trans (card_union_le _ _)
  have hcR:(S.card:V)<=((Good.filter (fun n=>n∈S)).card:V)+(Bad.card:V):=by exact_mod_cast hc
  linarith
 have hsumA_lo:(N:V)*log (N:V) - (g:V)*(N:V) - 2*(Bad.card:V)*log (N:V) - (N:V)*(log 2+((g - 1:ℕ):V)*(log (N:V))^((1:V)/20))+(S.card:V)*log (N:V)<=∑ n∈Icc 1 N,log (z123 N (val n):V):=by
  have hdrop:(∑ n∈Good,log (z123 N (val n):V))<=∑ n∈Icc 1 N,log (z123 N (val n):V):=sln hGood_sub fun n _ _ =>
    lnn (by exact_mod_cast (z28 N (hval_pos n)).2.1)
  have hGood_card:(Good.card:V)<=(N:V):=by
   have:Good.card<=N:=(cLc hGood_sub).trans (by simp)
   exact_mod_cast this
  have h1:=sls hlogA_Good
  rw [sA,sum_sub_distrib,sCt,nSm,
   <- sFt,sCt,nSm] at h1
  have hconst_nn:0<=log 2+((g - 1:ℕ):V)*(log (N:V))^((1:V)/20) :=
   add_nonneg (lnn (by norm_num)) (mn (cn _) (rn hlogN_pos.le _))
  have h2:(Good.card:V)*(log 2+((g - 1:ℕ):V)*(log (N:V))^((1:V)/20))<=(N:V)*(log 2+((g - 1:ℕ):V)*(log (N:V))^((1:V)/20)):=mlr hGood_card hconst_nn
  have h3:((S.card:V) - (Bad.card:V))*log (N:V)<=((Good.filter (fun n=>n∈S)).card:V)*log (N:V):=mlr hcard_SGood hlogN_pos.le
  linarith
 have hNagN:=hNag N hN_ge2
 have hBad_log:2*(Bad.card:V)*log (N:V)<=(2*(N_low:V)+2*(g:V)*(log 4+4)*(C_2:V))*(N:V):=by
  have hlogN_le_N:log (N:V)<=(N:V):=by linarith [ll1 hN_pos]
  have h1:(E.card:V)*log (N:V)<=(g:V)*(log 4+4)*(C_2:V)*(N:V):=by
   have hm:=mlr hcard_E hlogN_pos.le
   refine hm.trans_eq ?_
   field_simp [hlogN_pos.ne']
  have h2:(N_low:V)*log (N:V)<=(N_low:V)*(N:V):=mll hlogN_le_N (cn _)
  nlinarith [mlr hcard_Bad hlogN_pos.le]
 have hS_log:c_H*(N:V)*(log (N:V))^((1:V)/10)<=(S.card:V)*log (N:V):=by
  have hm:=mlr hS_card hlogN_pos.le
  refine lTr ?_ hm
  apply le_of_eq
  have hpow:(log (N:V))^(-(9:V)/10)*log (N:V)=(log (N:V))^((1:V)/10):=by
   conv_lhs=>arg 2;rw [<-rp1 (log (N:V))]
   rw [<-rpa hlogN_pos];norm_num
  rw [<-hpow];ring
 have hcontra_mul:c_H*(N:V)*(log (N:V))^((1:V)/10)<=(N:V)*(((g:V)*(log (N:V))^((1:V)/20))+C_const):=by
  have hg1_le:((g - 1:ℕ):V)<=(g:V):=by exact_mod_cast Nat.sub_le g 1
  have hpow_nn:0<=(log (N:V))^((1:V)/20):=rn hlogN_pos.le _
  have hcomb:=hsumA_lo.trans hNagN
  have hg_mul:(N:V)*(((g - 1:ℕ):V)*(log (N:V))^((1:V)/20))<=(N:V)*((g:V)*(log (N:V))^((1:V)/20)):=mll (mlr hg1_le hpow_nn) hN_pos.le
  dsimp [C_const]
  linarith
 have hcontra:c_H*(log (N:V))^((1:V)/10)<=(g:V)*(log (N:V))^((1:V)/20)+C_const:=by
  have hdiv:=ddr hcontra_mul hN_pos.le
  rw [show c_H*(N:V)*(log (N:V))^((1:V)/10)/(N:V)=c_H*(log (N:V))^((1:V)/10) by field_simp [hN_pos.ne'],mul_div_cancel_left₀ _ hN_pos.ne'] at hdiv
  exact hdiv
 let T:V:=(log (N:V))^((1:V)/20)
 have hT_sq:(log (N:V))^((1:V)/10)=T^2:=by
  dsimp [T];rw [<-rnc,<-rmul hlogN_pos.le];norm_num
 rw [hT_sq] at hcontra
 have hT_big:((g:V)+C_const+1)/c_H < T:=by
  have:((g:V)+C_const+1)/c_H+1<=T₀:=lmr _ _
  linarith
 have hT_ge2:2<=T:=lTr hT0_ge2 hT_ge_T0
 have hmul_cH:(g:V)+C_const+1 < c_H*T:=by
  have:=(div_lt_iff₀ hcH_pos).mp hT_big;linarith
 have hmul_T:((g:V)+C_const+1)*T < c_H*T^2:=by
  have:=mul_lt_mul_of_pos_right hmul_cH (by linarith:0 < T)
  linarith [show c_H*T*T=c_H*T^2 by ring]
 nlinarith
end
section FinalGlue
open scoped BigOperators Classical nonZeroDivisors
open Finset Filter Real Polynomial NumberField
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
private lemma z14 (K:Type*) [Field K] [NumberField K] {n:ℕ} (hn:1<=n):z115 K n=z117 K n:=by
 refine Nat.card_congr ?_
 refine Equiv.ofBijective (fun I=>⟨⟨I.1,mNZ (fun h0=>by
   have h:=I.2;rw [h0,Ideal.zero_eq_bot,Ideal.absNorm_bot] at h;omega)⟩,I.2⟩) ⟨?_,?_⟩
 . intro a b hab;exact Subtype.ext (congrArg (fun x=>x.1.1) hab)
 . rintro ⟨⟨I,_⟩,hI⟩;exact ⟨⟨I,hI⟩,rfl⟩
private lemma z107:z126 0=0:=by simp [z126]
private lemma z19 (m:ℕ) (y:V) (_hm:1<=m) (hy:0 < y):(m.divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card<=z126 m:=by
 refine lTr ?_ (z35 m (log y))
 unfold z122
 refine cLc fun d hd=>?_
 rw [mf] at hd ⊢
 refine ⟨hd.1,?_,?_⟩
 . rw [exp_log hy];exact hd.2.1
 .
  rw [exp_add,exp_log hy]
  have h2e:(2:V)<=exp 1:=by linarith [a1e (1:V)]
  linarith [mll h2e hy.le,hd.2.2]
private lemma z83 (f:ℤ[X]) (N m:ℕ) (hm:1<=m) :
  |(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ (f.eval (n:ℤ)).natAbs)).card:V) - (N:V)*(z129 f m:V)/(m:V)| <= (z129 f m:V):=by
 have heq:(Icc 1 N).filter (fun (n:ℕ)=>m ∣ (f.eval (n:ℤ)).natAbs)=(Icc 1 N).filter (fun (n:ℕ)=>(m:ℤ) ∣ f.eval (n:ℤ)):=by
  ext n;simp only [mf,Int.natCast_dvd]
 rw [heq]
 obtain ⟨hlo,hhi⟩:=z60 f (by omega:0 < m) N
 have hloR:((N/m:ℕ):V)*(z129 f m:V)<=(((Icc 1 N).filter (fun (n:ℕ)=>(m:ℤ) ∣ f.eval (n:ℤ))).card:V):=by exact_mod_cast hlo
 have hhiR:(((Icc 1 N).filter (fun (n:ℕ)=>(m:ℤ) ∣ f.eval (n:ℤ))).card:V)<=(((N/m:ℕ):V)+1)*(z129 f m:V):=by exact_mod_cast hhi
 have hm_pos:(0:V) < (m:V):=by exact_mod_cast (by omega:0 < m)
 have hdiv_le:((N/m:ℕ):V)<=(N:V)/(m:V):=Nat.cast_div_le
 have hdiv_gt:(N:V)/(m:V) - 1 < ((N/m:ℕ):V):=by
  have hlt:N < (N/m+1)*m:=by
   have:=Nat.div_add_mod N m
   have:=Nat.mod_lt N (by omega:0 < m)
   nlinarith
  have hltR:(N:V) < (((N/m:ℕ):V)+1)*(m:V):=by exact_mod_cast hlt
  have h1:=(div_lt_iff₀ hm_pos).mpr hltR
  linarith
 have hρ_nn:(0:V)<=(z129 f m:V):=cn _
 rw [aLe]
 constructor
 .
  have h1:=mlr hdiv_gt.le hρ_nn
  have h2:((N:V)/(m:V) - 1)*(z129 f m:V)=(N:V)*(z129 f m:V)/(m:V) - (z129 f m:V):=by ring
  linarith
 .
  have h1:=mlr (by linarith:((N/m:ℕ):V)+1<=(N:V)/(m:V)+1) hρ_nn
  have h2:((N:V)/(m:V)+1)*(z129 f m:V)=(N:V)*(z129 f m:V)/(m:V)+(z129 f m:V):=by ring
  linarith
lemma main_proof (f:ℤ[X]) (hf:Irreducible f) (hd:2<=f.natDegree):∃ c > (0:V),(fun n:ℕ ↦ (n:V)*exp ((log (n:V))^c)) =O[atTop] fun n ↦ (Erdos976.F f n:V):=by
 let g:=f.natDegree
 let val:ℕ->ℕ:=fun n=>(f.eval (n:ℤ)).natAbs
 let ρ:ℕ->ℕ:=z129 f
 have hval_pos:∀ n:ℕ,1<=val n:=fun n =>
  Int.natAbs_pos.mpr (z44 hf hd (n:ℤ))
 obtain ⟨C_f,N_low,hCf,_,hval_hi,_⟩:=z102 hf.ne_zero hd
 have hρ1:ρ 1=1:=z121 f
 have hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b:=fun _ _ h =>
  z85 f h
 have hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g:=fun _ hp =>
  z40 hf (by omega) hp
 obtain ⟨C_pow,hCpow_pos,hCpow_ge1⟩:=z15 hf (by omega)
 have hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow:=fun p k hp=>by
  by_cases hk0:k=0
  . subst hk0;simp [ρ,z121];omega
  . exact hCpow_ge1 p k hp (by omega)
 have hcnt_abs:∀ (N m:ℕ),1<=m ->
   |(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V) :=
  z83 f
 have hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ val n)).card:V)<=((N/m:ℕ)+1:V)*(ρ m:V):=fun N m hm=>by
  have heq:(Icc 1 N).filter (fun (n:ℕ)=>m ∣ val n)=(Icc 1 N).filter (fun (n:ℕ)=>(m:ℤ) ∣ f.eval (n:ℤ)):=by
   ext n;simp only [mf,val,Int.natCast_dvd]
  rw [heq];exact_mod_cast (z60 f (by omega) N).2
 have hroots_le:∀ N:ℕ,((Icc 1 N).filter (fun n=>val n=0)).card<=g:=fun N=>by
  have hempty:(Icc 1 N).filter (fun n=>val n=0)=∅:=by
   rw [eq_empty_iff_forall_notMem];intro n hn
   have h1:=hval_pos n;have h2:=(mf.mp hn).2;omega
  rw [hempty,card_empty];omega
 obtain ⟨K,hFieldK,hNFK,D1,hD₁_pos,_,heq_K0⟩:=z0 hf hd
 have heq_K:∀ p:ℕ,p.Prime->¬ p ∣ D1->@z115 K hFieldK hNFK p=ρ p:=fun p hp hnd=>by
  rw [@z14 K hFieldK hNFK p hp.one_le]
  exact heq_K0 p hp hnd
 have haC_one:@z115 K hFieldK hNFK 1=1:=by
  rw [@z14 K hFieldK hNFK 1 le_rfl]
  exact @z98 K hFieldK hNFK
 have haC_mult:∀ a b:ℕ,Nat.Coprime a b->@z115 K hFieldK hNFK (a*b)=@z115 K hFieldK hNFK a*@z115 K hFieldK hNFK b:=fun a b hcop=>by
  by_cases ha0:a=0
  . subst ha0;simp [Nat.coprime_zero_left] at hcop;subst hcop;simp [haC_one]
  by_cases hb0:b=0
  . subst hb0;simp [Nat.coprime_zero_right] at hcop;subst hcop;simp [haC_one]
  rw [@z14 K hFieldK hNFK (a*b) (Nat.mul_pos (nPos ha0) (nPos hb0)),@z14 K hFieldK hNFK a (nPos ha0),@z14 K hFieldK hNFK b (nPos hb0)]
  exact @z45 K hFieldK hNFK a b hcop
 have haC_pp:∀ p k:ℕ,p.Prime->@z115 K hFieldK hNFK (p^k)<=(k+1)^Module.finrank ℚ K:=fun p k hp=>by
  rw [@z14 K hFieldK hNFK (p^k) (pow_pos hp.pos k)]
  exact @z42 K hFieldK hNFK p hp k
 have hI_asymp:=@z21 K hFieldK hNFK
  (@z2 K hFieldK hNFK)
 have hM1_K:=@z63 K hFieldK hNFK hI_asymp
 have hM1:=z104 (by omega:1<=D1) heq_K hM1_K
 have hM2:=z86 hM1
 have hM_prod:=z95 hρ_prime hM2
 have hPf_prod:=z16 hρ_prime hM2
 have h211:=z49 hM1
 have h212:=z47 hρ_prime h211
  (rp (by norm_num:(0:V) < 2) ((3:V)/2))
 have hDyadic:=@z30 K hFieldK hNFK ρ D1 (by omega)
  hρ1 hρ_mult haC_one haC_mult haC_pp heq_K hI_asymp
 have hE_sum:∃ C_HT:V,0 < C_HT/\∀ (m N:ℕ),1<=m->(∑ p∈((Icc 1 N).filter Nat.Prime).filter (fun p=>¬ p ∣ m),(log (p:V)/(p:V))*z127 30 m p)<=C_HT*(m.divisors.card:V)^((30:V)/29)*(z124 30 m)^((28:V)/29):=by
  refine ⟨(2*exp 1*log 4)*(3:V)^(30:ℕ),by
   have:0 < log 4:=lpos (by norm_num);positivity,fun m N hm=>?_⟩
  have h1:=z99 (q:=30) (by omega) hm N
  have h2:(∑ p∈((Icc 1 N).filter Nat.Prime).filter (fun p=>¬ p ∣ m),(log (p:V)/(p:V))*z127 30 m p)<=∑ p∈(Icc 1 N).filter Nat.Prime,z127 30 m p*(log (p:V)/(p:V)):=by
   have hcomm:(∑ p∈((Icc 1 N).filter Nat.Prime).filter (fun p=>¬ p ∣ m),(log (p:V)/(p:V))*z127 30 m p)=∑ p∈((Icc 1 N).filter Nat.Prime).filter (fun p=>¬ p ∣ m),z127 30 m p*(log (p:V)/(p:V)):=sc rfl fun _ _=>mCm _ _
   rw [hcomm]
   exact sln (fsF _ _) fun p hp _ =>
    mn (z100 30 m p)
     (dn (lnn (show (1:V)<=(p:V) by exact_mod_cast (mf.mp hp).2.one_le)) (cn _))
  refine h2.trans (h1.trans_eq ?_)
  norm_num
 have hLemma22:=z90 z126 (z124 30) (z127 30)
  ρ g C_pow hρ1 hρ_mult hρ_prime hρ_pp
  (fun _ _ ha hb=>z103 ha hb)
  (z93 30)
  (z110 (by omega))
  (fun _ hn=>z68 hn (by omega))
  (fun _ hn=>z23 hn (by omega))
  (fun _ _ hp hpm hm=>z77 (by omega) hm hp hpm)
  (z100 30)
  hE_sum h211 h212 z106
  z88
  z75
  z7
  z41
  z53
 have hThm3:=z92 (val:=val) (ρ:=ρ) (Δ:=z126)
  (g:=g) (C_f:=C_f) (C_pow:=C_pow) hd hCf (by omega:1<=C_pow) hval_hi
  z107
  (fun m _=>z33 m)
  (fun _ _ ha hb=>z103 ha hb)
  hρ1 hρ_mult hρ_prime hρ_pp hcnt_abs hroots_le
  hM1 hM2 hM_prod hPf_prod hLemma22
  z94
  (fun M=>z29 (M:=M) hρ1 hρ_mult hρ_pp z73)
  z52
  z76
 have hNagell:=z57 (val:=val) (ρ:=ρ)
  (g:=g) (C_f:=C_f) (C_pow:=C_pow) hd hCf hval_pos hval_hi hρ_prime hρ_pp hcnt_le hM1
  z82
 have hDivInt:=z17 (val:=val) (ρ:=ρ) (Δ:=z126)
  hval_pos z19 hcnt_abs hDyadic hThm3
 exact z12 f hf hd (ρ:=ρ) (C_pow:=C_pow)
  hρ_prime hcnt_le hNagell hDivInt
end FinalGlue
end
end Erdos976Proof
theorem OMA.solution : OMA.R_Erdos976_erdos_976_variants_erdos_R1.H1 := Erdos976Proof.main_proof
