import OMAReductions.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1
/-! Port of openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (OAI.Combinatorics.SquareDifference,Apache-2.0),adapted to the pinned Mathlib. -/
alias Q0:=Nat.cast_nonneg
alias Q1:=Fintype.expect_const
alias Q2:=Fintype.expect_equiv
alias Q3:=ZMod.natCast_zmod_val
alias Q4:=AddChar.map_add_eq_mul
alias Q5:=Real.rpow_le_rpow_of_exponent_le
alias Q6:=dvd_mul_right
alias Q7:=sq_nonneg
alias Q8:=Fact.out
alias Q9:=Int.cast_natCast
alias Qa:=norm_nonneg
alias Qb:=Real.rpow_nonneg
alias Qc:=nsmul_eq_mul
alias Qd:=mul_assoc
alias Qe:=Finset.induction_on
alias Qf:=Real.rpow_add
alias Q10:=mul_one
alias Q11:=mul_comm
alias Q12:=AddChar.map_zero_eq_one
alias Q13:=ZMod.isPrimitive_stdAddChar
alias Q14:=Fintype.card_ne_zero
alias Q15:=Real.rpow_mul_natCast
alias Q16:=smul_eq_mul
alias Q17:=Real.norm_eq_abs
alias Q18:=Complex.ofReal_natCast
alias Q19:=NeZero.ne
alias Q1a:=AddChar.map_neg_eq_conj
alias Q1b:=ZMod.card
alias Q1c:=map_natCast
alias Q1d:=Complex.norm_real
alias Q1e:=norm_sum_le
alias Q1f:=ite_false
alias Q20:=abs_of_nonneg
alias Q21:=add_le_add
alias Q22:=Fintype.sum_equiv
alias Q23:=Fintype.expect_eq_sum_div_card
alias Q24:=AddChar.compAddMonoidHom_apply
alias Q25:=ite_true
alias Q26:=Nat.cast_mul
alias Q27:=Nat.cast_add
alias Q28:=AddChar.sum_mulShift
alias Q29:=Nat.pos_of_ne_zero
alias Q2a:=Finset.prod_le_one
alias Q2b:=sub_eq_add_neg
alias Q2c:=one_mul
alias Q2d:=Function.update_of_ne
alias Q2e:=Nat.cast_prod
alias Q2f:=norm_sub_le_norm_sub_add_norm_sub
alias Q30:=Real.sq_sqrt
alias Q31:=div_eq_mul_inv
alias Q32:=pow_nonneg
alias Q33:=Nat.mod_eq_of_lt
alias Q34:=Real.norm_of_nonneg
alias Q35:=Fin.sum_univ_eq_sum_range
alias Q36:=norm_mul
alias Q37:=Nat.cast_one
alias Q38:=abs_nonneg
alias Q39:=AddChar.map_nsmul_eq_pow
alias Q3a:=Fintype.prod_sum
alias Q3b:=Complex.norm_natCast
alias Q3c:=mul_pow
alias Q3d:=tendsto_natCast_atTop_atTop
alias Q3e:=Real.rpow_le_rpow_of_nonpos
alias Q3f:=Real.rpow_natCast
alias Q40:=Nat.succ_le_of_lt
alias Q41:=mul_left_comm
alias Q42:=lt_of_le_of_ne
alias Q43:=le_add_of_nonneg_right
alias Q44:=Fintype.card_pi
alias Q45:=ZMod.intCast_zmod_eq_zero_iff_dvd
alias Q46:=div_le_iff₀
alias Q47:=Complex.ofReal_one
alias Q48:=Complex.ofReal_mul
alias Q49:=Real.rpow_mul
alias Q4a:=ZMod.natCast_eq_zero_iff
alias Q4b:=LinearMap.smul_apply
alias Q4c:=Complex.mul_conj'
alias Q4d:=AddChar.one_apply
alias Q4e:=le_max_left
alias Q4f:=Finset.prod_le_prod
alias Q50:=Complex.ofReal_zero
alias Q51:=AddChar.IsPrimitive.of_ne_one
alias Q52:=pow_mul
alias Q53:=RingHom.id_apply
alias Q54:=Real.rpow_one
alias Q55:=AddChar.mulShift_apply
alias Q56:=Nat.sub_add_cancel
alias Q57:=Complex.ofReal_sum
alias Q58:=div_nonneg
alias Q59:=Subsingleton.elim
alias Q5a:=Real.rpow_pos_of_pos
alias Q5b:=Real.finsetProd_rpow
alias Q5c:=Function.update_self
alias Q5d:=one_ne_zero
alias Q5e:=div_le_div_of_nonneg_left
alias Q5f:=abs_mul
alias Q60:=Pi.smul_apply
alias Q61:=Nat.cast_zero
alias Q62:=true_and
alias Q63:=one_div_le_one_div_of_le
alias Q64:=lt_of_lt_of_le
alias Q65:=le_trans
alias Q66:=Real.one_le_rpow
alias Q67:=Fintype.card_fin
alias Q68:=Finset.sum_apply
alias Q69:=ZMod.ringHom_surjective
alias Q6a:=tendsto_rpow_atTop
alias Q6b:=mul_le_of_le_one_right
alias Q6c:=add_nonneg
alias Q6d:=ZMod.prodEquivPi_apply
alias Q6e:=ZMod.natCast_self
alias Q6f:=Function.Periodic.mul
alias Q70:=AddChar.sum_eq_zero_of_ne_one
alias Q71:=sub_eq_zero
alias Q72:=ZMod.val_natCast
alias Q73:=Real.sqrt_nonneg
alias Q74:=Pi.sub_apply
alias Q75:=Pi.add_apply
alias Q76:=Nat.cast_sub
alias Q77:=Fintype.card_pos
alias Q78:=left_ne_zero_of_mul
alias Q79:=Real.rpow_sub
alias Q7a:=RingEquiv.apply_symm_apply
alias Q7b:=Nat.mod_add_div
alias Q7c:=pow_two
alias Q7d:=norm_sub_le
alias Q7e:=Ne.symm
alias Q7f:=Nat.zero_le
alias Q80:=Complex.ofReal_pow
alias Q81:=Complex.ofReal_div
alias Q82:=lt_of_not_ge
alias Q83:=le_max_right
alias Q84:=Rat.cast_def
alias Q85:=Real.sqrt_eq_rpow
alias Q86:=Real.rpow_le_rpow
alias Q87:=sub_self
alias Q88:=starRingEnd_self_apply
alias Q89:=sq_pos_of_pos
alias Q8a:=pow_succ
alias Q8b:=norm_div
alias Q8c:=mul_sub
alias Q8d:=Nat.le_of_dvd
alias Q8e:=Fintype.card_coe
alias Q8f:=Fintype.bijective_iff_injective_and_card
alias Q90:=zero_le_one
alias Q91:=pow_ne_zero
alias Q92:=one_le_pow₀
alias Q93:=norm_smul
alias Q94:=Nat.le_ceil
alias Q95:=PiLp.norm_sq_eq_of_L2
alias Q96:=sub_mul
alias Q97:=one_pow
alias Q98:=map_sum
alias Q99:=Complex.norm_exp_I_mul_ofReal_sub_one
alias Q9a:=map_smul
alias Q9b:=ZMod.ringChar_zmod_n
alias Q9c:=Nat.floor_le
alias Q9d:=Nat.add_comm
alias Q9e:=Int.cast_mul
alias Q9f:=Fintype.card_subtype
alias Qa0:=sq_le_sq₀
alias Qa1:=norm_zero
alias Qa2:=norm_prod
alias Qa3:=mul_add
alias Qa4:=ite_mul
alias Qa5:=Rat.add_intCast_den
alias Qa6:=Nat.mul_le_mul_left
alias Qa7:=Nat.ceil_lt_add_one
alias Qa8:=Finset.sum_coe_sort
alias Qa9:=div_mul_eq_mul_div
alias Qaa:=ZMod.val_injective
alias Qab:=Real.mul_self_sqrt
alias Qac:=Pi.single_eq_of_ne
alias Qad:=Nat.coprime_primes
alias Qae:=Fintype.prod_equiv
alias Qaf:=Complex.re_le_norm
alias Qb0:=Complex.ofReal_sub
alias Qb1:=Complex.exp_int_mul_two_pi_mul_I
alias Qb2:=Function.Injective.extend_apply
alias Qb3:=one_le_mul_of_one_le_of_one_le
alias Qb4:=Real.rpow_neg_one
alias Qb5:=Nat.add_left_comm
alias Qb6:=Complex.real_smul
alias Qb7:=Fintype.card_le_of_injective
alias Qb8:=Real.le_rpow_inv_iff_of_pos
alias Qb9:=Fintype.card_subtype_compl
alias Qba:=injective_iff_map_eq_zero
alias Qbb:=ZMod.injective_stdAddChar
alias Qbc:=Nat.add_mul_mod_self_left
noncomputable section
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zls {F:Type*} [Field F] [Fintype F]
  {χ:MulChar F ℂ} (hχ:χ≠1) {ψ:AddChar F ℂ}
  (hψ:ψ.IsPrimitive):‖gaussSum χ ψ‖^2=Fintype.card F:=by
 have h:=gaussSum_mul_gaussSum_eq_card hχ hψ
 rw [← star_gaussSum_eq] at h
 have hr:=congrArg Complex.re h
 simpa [Complex.mul_conj,Complex.sq_norm] using hr
lemma zhq {F:Type*} [Field F] [Fintype F] [DecidableEq F]
  (hF:ringChar F≠2) {ψ:AddChar F ℂ} (hψ:ψ≠1) :
  ∑ a:F,ψ (a^2) =
   gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ:=by
 classical
 calc
  ∑ a:F,ψ (a^2) =
    ∑ b:F,∑ a∈(univ.filter fun a:F=>a^2=b),ψ (a^2) :=
   (sum_fiberwise univ (fun a:F=>a^2) (fun a=>ψ (a^2))).symm
  _=∑ b:F,((quadraticChar F b:ℂ)+1)*ψ b:=by
   apply sum_congr rfl
   intro b _
   have hc:((univ.filter fun a:F=>a^2=b).card:ℂ) =
     (quadraticChar F b:ℂ)+1:=by
    have hc':=quadraticChar_card_sqrts hF b
    simp only [Set.toFinset_ofPred] at hc'
    exact_mod_cast hc'
   simp_rw [sum_congr rfl (fun a ha=>congrArg ψ (mem_filter.mp ha).2)]
   simp only [sum_const,Qc,hc]
  _=gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ:=by
   simp [add_mul,sum_add_distrib,Q70 hψ,gaussSum]
lemma zlt {F:Type*} [Field F] [Fintype F] [DecidableEq F]
  (hF:ringChar F≠2) {ψ:AddChar F ℂ} (hψ:ψ.IsPrimitive) :
  ‖∑ a:F,ψ (a^2)‖^2=Fintype.card F:=by
 have hp:ψ≠1:=by simpa using hψ (show (1:F)≠0 from Q5d)
 rw [zhq hF hp]
 apply zls _ hψ
 exact (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).mpr (quadraticChar_ne_one hF)
def zJ {F:Type*} [Field F] (x:F):ℝ :=
 by
 classical
 exact if x≠0∧IsSquare x then 1 else 0
lemma zhr {F:Type*} [Field F] [Fintype F] [DecidableEq F]
  (x:F):zJ x =
   ((quadraticChar F x:ℝ)+1 - if x=0 then 1 else 0)/2:=by
 classical
 by_cases hx:x=0
 · simp [hx,zJ]
 by_cases hs:IsSquare x
 · simp [zJ,hx,hs,(quadraticChar_one_iff_isSquare hx).mpr hs]
 · simp [zJ,hx,hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
lemma zcN {F:Type*} [Field F] (x:F) :
  0≤zJ x:=by
 classical
 unfold zJ
 split_ifs <;> norm_num
lemma zep {F:Type*} [Field F] (x:F) :
  zJ x≤1:=by
 classical
 unfold zJ
 split_ifs <;> norm_num
lemma zlu {F:Type*} [Field F] [Fintype F] [DecidableEq F]
  (hF:ringChar F≠2) :
  ∑ x:F,zJ x=(Fintype.card F - 1:ℝ)/2:=by
 classical
 simp_rw [zhr,sub_div,add_div,sum_sub_distrib,sum_add_distrib,
  ← sum_div]
 have hz:∑ x:F,(quadraticChar F x:ℝ)=0:=by
  exact_mod_cast quadraticChar_sum_zero hF
 rw [hz]
 simp only [zero_div,zero_add,sum_const,card_univ,Qc,Q10,
  sum_ite_eq',mem_univ,Q25]
lemma zlv {F:Type*} [Field F] [Fintype F] [DecidableEq F]
  (hF:ringChar F≠2) {ψ:AddChar F ℂ} (hψ:ψ≠1) :
  ∑ x:F,(zJ x:ℂ)*ψ x =
   (∑ x:F,ψ (x^2) - 1)/2:=by
 classical
 rw [zhq hF hψ]
 simp_rw [zhr,Q81,Qb0,
  Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_ofNat]
 simp_rw [sub_div,add_div,Q96,add_mul,sum_sub_distrib,sum_add_distrib]
 have hcast (x:F):((if x=0 then 1 else 0:ℝ):ℂ) =
   if x=0 then 1 else 0:=by split_ifs <;> simp
 simp_rw [hcast,Qa9,← sum_div]
 simp [Q70 hψ,gaussSum]
lemma zlw {F:Type*} [Field F] [Fintype F] [DecidableEq F]
  (hF:ringChar F≠2) {ψ:AddChar F ℂ} (hψ:ψ.IsPrimitive) :
  ‖∑ x:F,(zJ x:ℂ)*ψ x‖ ≤
   (Real.sqrt (Fintype.card F)+1)/2:=by
 have hp:ψ≠1:=by simpa using hψ (show (1:F)≠0 from Q5d)
 have hnorm:‖∑ a:F,ψ (a^2)‖=Real.sqrt (Fintype.card F):=by
  rw [← zlt hF hψ,Real.sqrt_sq (Qa _)]
 rw [zlv hF hp,Q8b]
 norm_num only [Complex.norm_ofNat]
 apply div_le_div_of_nonneg_right _ (by norm_num:(0:ℝ)≤2)
 calc
  ‖(∑ a:F,ψ (a^2)) - 1‖≤‖∑ a:F,ψ (a^2)‖+‖(1:ℂ)‖:=Q7d _ _
  _=Real.sqrt (Fintype.card F)+1:=by rw [hnorm,norm_one]
lemma zlx {N:ℕ} [NeZero N] (f g:ZMod N→ℂ) :
  ∑ k:ZMod N,star (ZMod.dft f k)*ZMod.dft g k =
   (N:ℂ)*∑ x:ZMod N,star (f x)*g x:=by
 classical
 have hs (x:ZMod N):star (ZMod.stdAddChar x)=ZMod.stdAddChar (-x) :=
  (Q1a _ x).symm
 simp_rw [ZMod.dft_apply,Q16,star_sum,star_mul,hs,neg_neg,
  sum_mul,mul_sum]
 have hprod (k x y:ZMod N) :
   star (f x)*ZMod.stdAddChar (x*k) *
    (ZMod.stdAddChar (-(y*k))*g y) =
   ZMod.stdAddChar (k*(x - y))*(star (f x)*g y):=by
  rw [Q11 (star (f x)),mul_mul_mul_comm,← Q4]
  congr 2
  ring
 simp_rw [hprod]
 rw [sum_comm]
 simp_rw [sum_comm (f:=fun k y:ZMod N =>
  ZMod.stdAddChar (k*( _ - y))*(star (f _)*g y))]
 simp_rw [← sum_mul,Q28 _ (Q13 N)]
 simp only [Nat.cast_ite,Q1b,Q61,Qa4,zero_mul,
  Q71,sum_ite_eq,mem_univ,Q25]
lemma zhs {N:ℕ} [NeZero N] (f:ZMod N→ℂ) :
  ∑ k:ZMod N,‖ZMod.dft f k‖^2 =
   (N:ℝ)*∑ x:ZMod N,‖f x‖^2:=by
 have h:=zlx f f
 simp_rw [← starRingEnd_apply,Complex.conj_mul'] at h
 exact_mod_cast h
lemma zly {N:ℕ} [NeZero N] (a b:ZMod N→ℂ) (k:ZMod N) :
  ZMod.dft (fun x=>∑ y:ZMod N,a (x - y)*b y) k =
   ZMod.dft a k*ZMod.dft b k:=by
 classical
 simp only [ZMod.dft_apply,Q16,mul_sum]
 rw [sum_comm]
 have hshift (y:ZMod N) :
   ∑ x:ZMod N,ZMod.stdAddChar (-(x*k))*(a (x - y)*b y) =
    ∑ t:ZMod N,ZMod.stdAddChar (-((t+y)*k))*(a t*b y):=by
  apply Q22 (Equiv.subRight y)
  intro x
  simp
 simp_rw [hshift,add_mul,neg_add,Q4]
 apply sum_congr rfl
 intro y _
 rw [sum_mul]
 apply sum_congr rfl
 intro x _
 ring
lemma zlz {N:ℕ} [NeZero N] (a b:ZMod N→ℂ)
  {M:ℝ} (ha:∀ k,‖ZMod.dft a k‖≤M) :
  ∑ x:ZMod N,‖∑ y:ZMod N,a (x - y)*b y‖^2 ≤
   M^2*∑ y:ZMod N,‖b y‖^2:=by
 have hm:0≤M:=(Qa _).trans (ha 0)
 have hbnd:∑ k:ZMod N,
   ‖ZMod.dft (fun x=>∑ y:ZMod N,a (x - y)*b y) k‖^2 ≤
   M^2*∑ k:ZMod N,‖ZMod.dft b k‖^2:=by
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [zly,Q36,Q3c]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Qa _) (ha k) 2)
   (Q7 _)
 rw [zhs,zhs] at hbnd
 have hN:(0:ℝ)<N:=Nat.cast_pos.mpr (NeZero.pos N)
 nlinarith
lemma zlA {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ZMod p) :
    ‖ZMod.dft (fun x : ZMod p => (zJ x : ℂ) - 1 / 2) k‖ ≤
      (Real.sqrt p + 1) / 2 := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [Q9b] using hp
  by_cases hk : k = 0
  · subst k
    rw [ZMod.dft_apply_zero, sum_sub_distrib]
    have hs : ∑ x : ZMod p, (zJ x : ℂ) = (p - 1 : ℂ) / 2 := by
      have hsum := zlu hF
      rw [Q1b] at hsum
      exact_mod_cast hsum
    rw [hs]
    simp only [sum_const, card_univ, Q1b, Qc]
    have heq : (p - 1 : ℂ) / 2 - (p : ℂ) * (1 / 2) = -(1 / 2) := by ring
    rw [heq, norm_neg, Q8b, norm_one]
    norm_num only [Complex.norm_ofNat]
    linarith [Q73 (p : ℝ)]
  · let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar.mulShift (-k)
    have hn : ψ ≠ 1 := Q13 p (neg_ne_zero.mpr hk)
    have hψ : ψ.IsPrimitive := Q51 hn
    have hdft : ZMod.dft (fun x : ZMod p => (zJ x : ℂ) - 1 / 2) k =
        ∑ x : ZMod p, (zJ x : ℂ) * ψ x := by
      simp only [ZMod.dft_apply, Q16, Q8c, sum_sub_distrib]
      have heq (x : ZMod p) : ZMod.stdAddChar (-(x * k)) = ψ x := by
        simp [ψ, Q55, Q11]
      simp_rw [heq]
      rw [← sum_mul, Q70 hn, zero_mul, sub_zero]
      apply sum_congr rfl
      intro x _
      exact Q11 _ _
    rw [hdft]
    simpa only [Q1b] using zlw hF hψ
lemma zlB {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (f:ZMod p→ℝ) :
  ∑ x:ZMod p,(∑ y:ZMod p,(zJ (x - y) - 1/2)*f y)^2 ≤
   ((Real.sqrt p+1)/2)^2*∑ y:ZMod p,(f y)^2:=by
 have h:=zlz
  (fun x:ZMod p=>(zJ x:ℂ) - 1/2)
  (fun x:ZMod p=>(f x:ℂ)) (zlA hp)
 have hsum (x:ZMod p) :
   ∑ y:ZMod p,((zJ (x - y):ℂ) - 1/2)*(f y:ℂ) =
    ((∑ y:ZMod p,(zJ (x - y) - 1/2)*f y:ℝ):ℂ):=by
  push_cast
  rfl
 simp_rw [hsum,Q1d,Q17,sq_abs] at h
 exact h
lemma zlC {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (f g:ZMod p→ℝ) :
  |∑ x:ZMod p,∑ y:ZMod p,
    f x*g y*(zJ (y - x) - 1/2)| ≤
   ((Real.sqrt p+1)/2)*Real.sqrt (∑ x:ZMod p,(f x)^2) *
    Real.sqrt (∑ y:ZMod p,(g y)^2):=by
 let c (y:ZMod p):=∑ x:ZMod p,(zJ (y - x) - 1/2)*f x
 have hc:=zlB hp f
 have hcs:=sum_mul_sq_le_sq_mul_sq univ g c
 have hf:0≤∑ x:ZMod p,(f x)^2:=sum_nonneg (fun _ _=>Q7 _)
 have hg:0≤∑ y:ZMod p,(g y)^2:=sum_nonneg (fun _ _=>Q7 _)
 have hM:0≤(Real.sqrt (p:ℝ)+1)/2:=by positivity
 have hbnd:(∑ y:ZMod p,g y*c y)^2 ≤
   (((Real.sqrt p+1)/2)*Real.sqrt (∑ x:ZMod p,(f x)^2) *
    Real.sqrt (∑ y:ZMod p,(g y)^2))^2:=by
  simp only [Q3c,Q30 hf,Q30 hg]
  calc
   _≤(∑ y:ZMod p,(g y)^2)*(∑ y:ZMod p,(c y)^2):=hcs
   _≤(∑ y:ZMod p,(g y)^2) *
     (((Real.sqrt p+1)/2)^2*∑ x:ZMod p,(f x)^2) :=
    mul_le_mul_of_nonneg_left hc hg
   _=_:=by ring
 have heq:(∑ x:ZMod p,∑ y:ZMod p,
    f x*g y*(zJ (y - x) - 1/2)) =
   ∑ y:ZMod p,g y*c y:=by
  rw [sum_comm]
  simp only [c,mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring
 rw [heq]
 exact abs_le_of_sq_le_sq hbnd (mul_nonneg (mul_nonneg hM (Q73 _))
  (Q73 _))
lemma zlD {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (f g:ZMod p→ℝ) (hf:∀ x,|f x|≤1) (hg:∀ x,|g x|≤1) :
  |(∑ x:ZMod p,∑ y:ZMod p,
    f x*g y*(zJ (y - x) - 1/2))/(p:ℝ)^2| ≤
   (Real.sqrt p+1)/(2*p):=by
 have hnp:(0:ℝ)<p:=Nat.cast_pos.mpr (Nat.Prime.pos Q8)
 have hfp:∑ x:ZMod p,(f x)^2≤(p:ℝ):=by
  calc
   _≤∑ _x:ZMod p,(1:ℝ):=sum_le_sum (fun x _=>by
    have:=(Qa0 (Q38 (f x)) Q90).mpr (hf x)
    simpa only [sq_abs,Q97] using this)
   _=_:=by simp
 have hgp:∑ x:ZMod p,(g x)^2≤(p:ℝ):=by
  calc
   _≤∑ _x:ZMod p,(1:ℝ):=sum_le_sum (fun x _=>by
    have:=(Qa0 (Q38 (g x)) Q90).mpr (hg x)
    simpa only [sq_abs,Q97] using this)
   _=_:=by simp
 have h:=zlC hp f g
 have hh:|∑ x:ZMod p,∑ y:ZMod p,
    f x*g y*(zJ (y - x) - 1/2)| ≤
   ((Real.sqrt p+1)/2)*p:=by
  calc
   _≤_:=h
   _≤((Real.sqrt p+1)/2)*Real.sqrt (p:ℝ)*Real.sqrt (p:ℝ):=by
    gcongr
   _=_:=by rw [Qd,← Q7c,Q30 hnp.le]
 rw [abs_div,abs_of_pos (pow_pos hnp 2)]
 calc
  _≤(((Real.sqrt p+1)/2)*p)/(p:ℝ)^2 :=
   div_le_div_of_nonneg_right hh (by positivity)
  _=_:=by field_simp
lemma zht {W X : Type*} [Fintype W] [Fintype X] [Nonempty X]
    [DecidableEq W] (u : W) (H : (W → X) → ℝ) :
    (𝔼 z : W → X, 𝔼 x : X, H (Function.update z u x)) = 𝔼 z : W → X, H z := by
  let e : ((W → X) × X) ≃ ((W → X) × X) :=
    { toFun := fun a => (Function.update a.1 u a.2, a.1 u)
      invFun := fun a => (Function.update a.1 u a.2, a.1 u)
      left_inv := by rintro ⟨z, x⟩; simp
      right_inv := by rintro ⟨z, x⟩; simp }
  have he := Q2 e
    (fun a : (W → X) × X => H (Function.update a.1 u a.2))
    (fun a : (W → X) × X => H a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [expect_const univ_nonempty] using he
lemma zlE {W X:Type*} [Fintype W] [Fintype X] [Nonempty X]
  [DecidableEq W] (u v:W) (H:(W→X)→ℝ) :
  (𝔼 z:W→X,𝔼 x:X,𝔼 y:X,
   H (Function.update (Function.update z u x) v y))=𝔼 z:W→X,H z:=by
 calc
  _=𝔼 z:W→X,𝔼 y:X,H (Function.update z v y) :=
   zht u (fun z=>𝔼 y:X,H (Function.update z v y))
  _=_:=zht v H
lemma zlF {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (f g:ZMod p→ℝ) (hf:∀ x,|f x|≤1) (hg:∀ x,|g x|≤1) :
  |𝔼 x:ZMod p,𝔼 y:ZMod p,
    f x*g y*(zJ (y - x) - 1/2)| ≤
   (Real.sqrt p+1)/(2*p):=by
 have h:=zlD hp f g hf hg
 simpa only [Q23,Q1b,← sum_div,div_div,
  ← Q7c] using h
lemma zlG {W X : Type*} [DecidableEq W]
    (E : Finset (W × W)) (A : X → X → ℝ) {u v : W} (huv : u ≠ v)
    (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)))
    (z : W → X) (x y : X) :
    (∏ e ∈ E, A ((Function.update (Function.update z u x) v y) e.1)
        ((Function.update (Function.update z u x) v y) e.2)) =
      (∏ e ∈ E, if e.1 = v ∨ e.2 = v then 1 else
        A ((Function.update z u x) e.1) ((Function.update z u x) e.2)) *
      (∏ e ∈ E, if e.1 = v ∨ e.2 = v then
        A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1) := by
  classical
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro e heE
  by_cases hv : e.1 = v ∨ e.2 = v
  · have hne1 : e.1 ≠ u := by
      have := he e heE
      aesop
    have hne2 : e.2 ≠ u := by
      have := he e heE
      aesop
    simp [hv, Function.update_apply, hne1, hne2]
  · have hv1 := (not_or.mp hv).1
    have hv2 := (not_or.mp hv).2
    simp [Function.update_apply, hv1, hv2]
lemma zlH {W X : Type*} [Fintype W] [Fintype X] [Nonempty X]
    [DecidableEq W] (E : Finset (W × W)) (A : X → X → ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    {δ : ℝ} (hmix : ∀ f g : X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |𝔼 x : X, 𝔼 y : X, f x * g y * (A x y - 1 / 2)| ≤ δ)
    {u v : W} (huv : u ≠ v)
    (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) :
    |𝔼 z : W → X, (A (z u) (z v) - 1 / 2) * ∏ e ∈ E, A (z e.1) (z e.2)| ≤ δ := by
  classical
  let F (z : W → X) (x : X) := ∏ e ∈ E, if e.1 = v ∨ e.2 = v then 1 else
    A ((Function.update z u x) e.1) ((Function.update z u x) e.2)
  let G (z : W → X) (y : X) := ∏ e ∈ E, if e.1 = v ∨ e.2 = v then
    A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1
  have hF (z : W → X) (x : X) : |F z x| ≤ 1 := by
    dsimp [F]
    rw [abs_prod]
    apply Q2a (fun _ _ => Q38 _)
    intro e _
    split_ifs
    · norm_num
    · rw [Q20 (hA0 _ _)]
      exact hA1 _ _
  have hG (z : W → X) (y : X) : |G z y| ≤ 1 := by
    dsimp [G]
    rw [abs_prod]
    apply Q2a (fun _ _ => Q38 _)
    intro e _
    split_ifs
    · rw [Q20 (hA0 _ _)]
      exact hA1 _ _
    · norm_num
  let H (z : W → X) := (A (z u) (z v) - 1 / 2) * ∏ e ∈ E, A (z e.1) (z e.2)
  have hH (z : W → X) (x y : X) :
      H (Function.update (Function.update z u x) v y) =
        F z x * G z y * (A x y - 1 / 2) := by
    dsimp [H, F, G]
    rw [zlG E A huv he]
    simp only [Q2d huv, Q5c]
    ring
  change |𝔼 z : W → X, H z| ≤ δ
  rw [← zlE u v H]
  simp_rw [hH]
  calc
    _ ≤ 𝔼 z : W → X, |𝔼 x : X, 𝔼 y : X,
        F z x * G z y * (A x y - 1 / 2)| := abs_expect_le _ _
    _ ≤ δ := expect_le univ_nonempty (fun z _ => hmix (F z) (G z) (hF z) (hG z))
lemma zlI {W X : Type*} [Fintype W] [Fintype X] [Nonempty X]
    [DecidableEq W] (E : Finset (W × W)) (A : X → X → ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hmix : ∀ f g : X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |𝔼 x : X, 𝔼 y : X, f x * g y * (A x y - 1 / 2)| ≤ δ)
    (hnoloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hnoopp : ∀ e ∈ E, (e.2, e.1) ∉ E) :
    |(𝔼 z : W → X, ∏ e ∈ E, A (z e.1) (z e.2)) - (1 / 2 : ℝ) ^ E.card| ≤
      E.card * δ := by
  classical
  induction E using Qe with
  | empty => simp
  | @insert e E hne ih =>
    have hloop := hnoloop e (mem_insert_self e E)
    have hcross : ∀ a ∈ E, ¬ ((a.1 = e.1 ∧ a.2 = e.2) ∨
        (a.1 = e.2 ∧ a.2 = e.1)) := by
      intro a ha h
      rcases h with h | h
      · have hae : a = e := Prod.ext h.1 h.2
        exact hne (hae ▸ ha)
      · have hae : a = (e.2, e.1) := Prod.ext h.1 h.2
        exact hnoopp e (mem_insert_self e E) (mem_insert_of_mem (hae ▸ ha))
    have herr := zlH E A hA0 hA1 hmix hloop hcross
    have hind := ih (fun a ha => hnoloop a (mem_insert_of_mem ha))
      (fun a ha hop => hnoopp a (mem_insert_of_mem ha) (mem_insert_of_mem hop))
    let S : ℝ := 𝔼 z : W → X, ∏ a ∈ E, A (z a.1) (z a.2)
    let R : ℝ := 𝔼 z : W → X,
      (A (z e.1) (z e.2) - 1 / 2) * ∏ a ∈ E, A (z a.1) (z a.2)
    have heq : (𝔼 z : W → X, ∏ a ∈ insert e E, A (z a.1) (z a.2)) =
        R + (1 / 2) * S := by
      dsimp [R, S]
      simp only [prod_insert hne, Q96, expect_sub_distrib, ← mul_expect]
      ring
    rw [heq, card_insert_of_notMem hne, Q8a, Q27, Q37]
    have hrewrite : R + 1 / 2 * S - (1 / 2 : ℝ) ^ E.card * (1 / 2) =
        R + 1 / 2 * (S - (1 / 2 : ℝ) ^ E.card) := by ring
    rw [hrewrite]
    calc
      _ ≤ |R| + |1 / 2 * (S - (1 / 2 : ℝ) ^ E.card)| := abs_add_le _ _
      _ = |R| + 1 / 2 * |S - (1 / 2 : ℝ) ^ E.card| := by
        rw [Q5f]
        norm_num
      _ ≤ δ + 1 / 2 * (E.card * δ) := Q21 herr (mul_le_mul_of_nonneg_left hind (by norm_num))
      _ ≤ (E.card + 1) * δ := by nlinarith [mul_nonneg (Q0 E.card) hδ]
lemma zhu {W:Type*} [Fintype W] [DecidableEq W]
  {p:ℕ} [Fact p.Prime] (hp:p≠2) (E:Finset (W×W))
  (hnoloop:∀ e∈E,e.1≠e.2) (hnoopp:∀ e∈E,(e.2,e.1)∉E) :
  |(𝔼 z:W→ZMod p,∏ e∈E,zJ (z e.2 - z e.1)) -
   (1/2:ℝ)^E.card|≤E.card*((Real.sqrt p+1)/(2*p)):=by
 exact zlI E (fun x y:ZMod p=>zJ (y - x))
  (fun _ _=>zcN _) (fun _ _=>zep _)
  (by positivity) (zlF hp) hnoloop hnoopp
lemma zlJ {X Y:Type*} [Fintype X] [Fintype Y]
  (B:X→Y→ℝ) (f:X→ℝ) (g:Y→ℝ) :
  (𝔼 x:X,𝔼 y:Y,f x*B x y*g y)^4 ≤
   (𝔼 x:X,𝔼 x':X,𝔼 y:Y,𝔼 y':Y,
    B x y*B x y'*B x' y*B x' y') *
   (𝔼 x:X,(f x)^2)^2*(𝔼 y:Y,(g y)^2)^2:=by
 classical
 let T (x:X):=𝔼 y:Y,B x y*g y
 let C (y y':Y):=𝔼 x:X,B x y*B x y'
 have h1:=expect_mul_sq_le_sq_mul_sq univ f T
 have h2:=expect_mul_sq_le_sq_mul_sq (univ:Finset (Y×Y))
  (fun yy=>g yy.1*g yy.2) (fun yy=>C yy.1 yy.2)
 have hT:(𝔼 x:X,(T x)^2) =
   𝔼 yy:Y×Y,(g yy.1*g yy.2)*C yy.1 yy.2:=by
  rw [← univ_product_univ,expect_product]
  dsimp [T,C]
  simp_rw [sq,expect_mul,mul_expect]
  rw [expect_comm]
  congr 1
  ext y
  rw [expect_comm]
  congr 1
  ext y'
  apply expect_congr rfl
  intro x _
  ring
 have hgg:(𝔼 yy:Y×Y,(g yy.1*g yy.2)^2) =
   (𝔼 y:Y,(g y)^2)^2:=by
  rw [← univ_product_univ,expect_product]
  simp_rw [Q3c,← mul_expect,← expect_mul]
  ring
 have hC:(𝔼 yy:Y×Y,(C yy.1 yy.2)^2) =
   𝔼 x:X,𝔼 x':X,𝔼 y:Y,𝔼 y':Y,
    B x y*B x y'*B x' y*B x' y':=by
  rw [← univ_product_univ,expect_product]
  dsimp [C]
  simp_rw [sq,expect_mul,mul_expect]
  rw [expect_comm]
  simp_rw [expect_comm (univ:Finset Y) (univ:Finset X)]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro x' _
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro y' _
  ring
 rw [hgg,hC,← hT] at h2
 have hF:0≤𝔼 x:X,(f x)^2:=expect_nonneg (fun _ _=>Q7 _)
 have hT0:0≤𝔼 x:X,(T x)^2:=expect_nonneg (fun _ _=>Q7 _)
 have hrewrite:(𝔼 x:X,𝔼 y:Y,f x*B x y*g y) =
   𝔼 x:X,f x*T x:=by
  dsimp [T]
  simp_rw [mul_expect,Qd]
 rw [hrewrite,show (4:ℕ)=2*2 from rfl,Q52]
 calc
  _≤((𝔼 x:X,(f x)^2)*(𝔼 x:X,(T x)^2))^2 :=
   (Qa0 (Q7 _) (mul_nonneg hF hT0)).mpr h1
  _=(𝔼 x:X,(f x)^2)^2*(𝔼 x:X,(T x)^2)^2:=Q3c _ _ _
  _≤(𝔼 x:X,(f x)^2)^2 *
    ((𝔼 y:Y,(g y)^2)^2 *
     (𝔼 x:X,𝔼 x':X,𝔼 y:Y,𝔼 y':Y,
      B x y*B x y'*B x' y*B x' y')) :=
   mul_le_mul_of_nonneg_left h2 (Q7 _)
  _=_:=by ring
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zck {I J A B:Type*} (dir:I→J→Bool)
  (e:(I×J)×(A×B)):((I×A) ⊕ (J×B))×((I×A) ⊕ (J×B)) :=
 if dir e.1.1 e.1.2 then
  (Sum.inl (e.1.1,e.2.1),Sum.inr (e.1.2,e.2.2))
 else (Sum.inr (e.1.2,e.2.2),Sum.inl (e.1.1,e.2.1))
lemma zhv {I J A B:Type*} (dir:I→J→Bool) :
  Function.Injective (zck (A:=A) (B:=B) dir):=by
 rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ ⟨⟨i',j'⟩,⟨a',b'⟩⟩ h
 dsimp [zck] at h
 split_ifs at h <;> simp_all only [Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
  Sum.inl_ne_inr,Sum.inr_ne_inl,and_false]
lemma zlK {I J A B:Type*} (dir:I→J→Bool)
  (e:(I×J)×(A×B)) :
  (zck dir e).1≠(zck dir e).2:=by
 dsimp [zck]
 split_ifs <;> simp
lemma zlL {I J A B:Type*} (dir:I→J→Bool)
  (e e':(I×J)×(A×B)) :
  zck dir e'≠((zck dir e).2,(zck dir e).1):=by
 rcases e with ⟨⟨i,j⟩,⟨a,b⟩⟩
 rcases e' with ⟨⟨i',j'⟩,⟨a',b'⟩⟩
 dsimp [zck]
 split_ifs <;> simp_all only [Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
  Sum.inl_ne_inr,Sum.inr_ne_inl,and_false,not_false_eq_true]
 all_goals rintro ⟨⟨hi,ha⟩,⟨hj,hb⟩⟩; subst_vars; simp_all
def zL {I J:Type*} {p:ℕ} [Fact p.Prime]
  (E:Finset (I×J)) (dir:I→J→Bool) (x:I→ZMod p) (y:J→ZMod p):ℝ :=
 ∏ e∈E,if dir e.1 e.2 then zJ (y e.2 - x e.1)
  else zJ (x e.1 - y e.2)
lemma zlM {I J A B:Type*}
  [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (E:Finset (I×J)) (dir:I→J→Bool) (F:Finset (A×B)) :
  |(𝔼 z:(I×A) ⊕ (J×B)→ZMod p,
    ∏ ab∈F,zL E dir (fun i=>z (Sum.inl (i,ab.1)))
     (fun j=>z (Sum.inr (j,ab.2)))) - (1/2:ℝ)^(E.card*F.card)| ≤
   (E.card*F.card:ℕ)*((Real.sqrt p+1)/(2*p)):=by
 classical
 let G:=(E ×ˢ F).image (zck dir)
 have hnoloop:∀ e∈G,e.1≠e.2:=by
  intro e he
  obtain ⟨a,_,rfl⟩:=mem_image.mp he
  exact zlK dir a
 have hnoopp:∀ e∈G,(e.2,e.1)∉G:=by
  intro e he h
  obtain ⟨a,_,rfl⟩:=mem_image.mp he
  obtain ⟨a',_,ha'⟩:=mem_image.mp h
  exact zlL dir a a' ha'
 have hc:G.card=E.card*F.card:=by
  rw [card_image_of_injective _ (zhv dir),card_product]
 have hprod (z:(I×A) ⊕ (J×B)→ZMod p) :
   (∏ e∈G,zJ (z e.2 - z e.1)) =
    ∏ ab∈F,zL E dir (fun i=>z (Sum.inl (i,ab.1)))
     (fun j=>z (Sum.inr (j,ab.2))):=by
  rw [prod_image (zhv dir).injOn,prod_product,prod_comm]
  apply prod_congr rfl
  intro ab _
  dsimp [zL]
  apply prod_congr rfl
  intro ij _
  dsimp [zck]
  split_ifs <;> rfl
 have h:=zhu hp G hnoloop hnoopp
 simpa only [hc,hprod] using h
lemma zlN {T X:Type*} [Fintype X] [Nonempty X]
  [DecidableEq T] (S:Finset T) (hS:S.Nonempty) (K:T→X→ℝ)
  {c δ:ℝ} (hc:|c|≤1) (hδ:0≤δ)
  (hmom:∀ F⊆S,|(𝔼 x:X,∏ i∈F,K i x) - c^F.card|≤F.card*δ) :
  |𝔼 x:X,∏ i∈S,(K i x - c)| ≤
   (∑ F∈S.powerset,(F.card:ℝ))*δ:=by
 classical
 have hmain:(∑ F∈S.powerset,c^F.card*(-c)^(S \ F).card)=0:=by
  have h:=prod_add (fun _:T=>c) (fun _:T=>-c) S
  simpa [hS.card_pos.ne'] using h.symm
 have hexpand:(𝔼 x:X,∏ i∈S,(K i x - c)) =
   ∑ F∈S.powerset,(𝔼 x:X,∏ i∈F,K i x)*(-c)^(S \ F).card:=by
  simp_rw [Q2b,prod_add,prod_const,expect_sum_comm,← expect_mul]
 rw [hexpand,← sub_zero (∑ F∈S.powerset,
  (𝔼 x:X,∏ i∈F,K i x)*(-c)^(S \ F).card),← hmain,← sum_sub_distrib]
 simp_rw [← Q96]
 calc
  _≤∑ F∈S.powerset,
    |((𝔼 x:X,∏ i∈F,K i x) - c^F.card)*(-c)^(S \ F).card| :=
   abs_sum_le_sum_abs _ _
  _≤∑ F∈S.powerset,(F.card:ℝ)*δ:=by
   apply sum_le_sum
   intro F hF
   rw [Q5f]
   have hpow:|(-c)^(S \ F).card|≤1:=by
    rw [abs_pow,abs_neg]
    exact pow_le_one₀ (Q38 _) hc
   calc
    _≤(F.card*δ)*1 :=
     mul_le_mul (hmom F (mem_powerset.mp hF)) hpow (Q38 _)
      (mul_nonneg (Q0 _) hδ)
    _=_:=Q10 _
  _=_:=(sum_mul _ _ _).symm
def zlO (I J X:Type*) :
  ((I×Bool) ⊕ (J×Bool)→X)≃((I→X)×(I→X))×((J→X)×(J→X)) where
 toFun z:=((fun i=>z (.inl (i,false)),fun i=>z (.inl (i,true))),
  (fun j=>z (.inr (j,false)),fun j=>z (.inr (j,true))))
 invFun z:=fun w=>match w with
  | .inl (i,false)=>z.1.1 i
  | .inl (i,true)=>z.1.2 i
  | .inr (j,false)=>z.2.1 j
  | .inr (j,true)=>z.2.2 j
 left_inv z:=by funext w; rcases w with ⟨i,b⟩ | ⟨j,b⟩ <;> cases b <;> rfl
 right_inv z:=rfl
lemma zlP {I J X:Type*} [Fintype I] [Fintype J] [Fintype X]
  [DecidableEq I] [DecidableEq J]
  (H:(I→X)→(I→X)→(J→X)→(J→X)→ℝ) :
  (𝔼 z:(I×Bool) ⊕ (J×Bool)→X,
   H (fun i=>z (.inl (i,false))) (fun i=>z (.inl (i,true)))
    (fun j=>z (.inr (j,false))) (fun j=>z (.inr (j,true)))) =
   𝔼 x:I→X,𝔼 x':I→X,𝔼 y:J→X,𝔼 y':J→X,H x x' y y':=by
 classical
 calc
  _=𝔼 z:((I→X)×(I→X))×((J→X)×(J→X)),
    H z.1.1 z.1.2 z.2.1 z.2.2 :=
   Q2 (zlO I J X) _ _ (fun _=>rfl)
  _=_:=by simp_rw [← univ_product_univ,expect_product]
lemma zlQ {I J:Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (E:Finset (I×J)) (dir:I→J→Bool) :
  |𝔼 x:I→ZMod p,𝔼 x':I→ZMod p,
   𝔼 y:J→ZMod p,𝔼 y':J→ZMod p,
    (zL E dir x y - (1/2:ℝ)^E.card) *
    (zL E dir x y' - (1/2:ℝ)^E.card) *
    (zL E dir x' y - (1/2:ℝ)^E.card) *
    (zL E dir x' y' - (1/2:ℝ)^E.card)| ≤
   32*E.card*((Real.sqrt p+1)/(2*p)):=by
 classical
 let S:Finset (Bool×Bool):=univ
 let K (ab:Bool×Bool) (z:(I×Bool) ⊕ (J×Bool)→ZMod p) :=
  zL E dir (fun i=>z (.inl (i,ab.1))) (fun j=>z (.inr (j,ab.2)))
 have h:=zlN S univ_nonempty K
  (c:=(1/2:ℝ)^E.card) (δ:=E.card*((Real.sqrt p+1)/(2*p)))
  (by rw [Q20 (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num))
  (by positivity) (fun F _=>by
   have h:=zlM hp E dir F
   simpa only [K,Q52,Q26,Qd,Q41,Q11] using h)
 have hsum:(∑ F∈S.powerset,(F.card:ℝ))=32:=by
  rw [sum_powerset_apply_card]
  norm_num [S,Fintype.card_prod,Fintype.card_bool,sum_range_succ,Nat.choose]
 rw [hsum] at h
 have heq:(𝔼 z:(I×Bool) ⊕ (J×Bool)→ZMod p,
   ∏ ab∈S,(K ab z - (1/2:ℝ)^E.card)) =
   𝔼 x:I→ZMod p,𝔼 x':I→ZMod p,
    𝔼 y:J→ZMod p,𝔼 y':J→ZMod p,
     (zL E dir x y - (1/2:ℝ)^E.card) *
     (zL E dir x y' - (1/2:ℝ)^E.card) *
     (zL E dir x' y - (1/2:ℝ)^E.card) *
     (zL E dir x' y' - (1/2:ℝ)^E.card):=by
  rw [← zlP]
  apply expect_congr rfl
  intro z _
  simp only [S,K,Fintype.prod_prod_type,Fintype.prod_bool]
  ring
 rw [heq] at h
 simpa only [Qd] using h
lemma zhw {p:ℕ} [Fact p.Prime] :
  (Real.sqrt p+1)/(2*p)≤(p:ℝ)^(-(1:ℝ)/2):=by
 have hp:(0:ℝ)<p:=Nat.cast_pos.mpr (Nat.Prime.pos Q8)
 have hp1:(1:ℝ)≤p:=by exact_mod_cast (Nat.Prime.one_lt Q8).le
 have hs:(1:ℝ)≤Real.sqrt p:=by simpa using Real.sqrt_le_sqrt hp1
 rw [show -(1:ℝ)/2=1/2 - 1 by norm_num,Q79 hp,
  Q54,← Q85]
 apply (div_le_div_iff₀ (by positivity) hp).mpr
 nlinarith
lemma zhx {I J:Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (E:Finset (I×J)) (dir:I→J→Bool)
  (f:(I→ZMod p)→ℝ) (g:(J→ZMod p)→ℝ) :
  |𝔼 x:I→ZMod p,𝔼 y:J→ZMod p,
   f x*(zL E dir x y - (1/2:ℝ)^E.card)*g y| ≤
   (32*E.card:ℝ)^((1:ℝ)/4)*(p:ℝ)^(-(1:ℝ)/8) *
    Real.sqrt (𝔼 x:I→ZMod p,(f x)^2) *
    Real.sqrt (𝔼 y:J→ZMod p,(g y)^2):=by
 let B (x:I→ZMod p) (y:J→ZMod p) :=
  zL E dir x y - (1/2:ℝ)^E.card
 let C:ℝ:=(32*E.card:ℝ)^((1:ℝ)/4)*(p:ℝ)^(-(1:ℝ)/8)
 have hC:0≤C:=by dsimp [C]; positivity
 have hCp:C^4=32*E.card*(p:ℝ)^(-(1:ℝ)/2):=by
  dsimp [C]
  rw [Q3c,← Q15 (by positivity),
   ← Q15 (by positivity)]
  norm_num
 have ht:=zlQ hp E dir
 have ht':(𝔼 x:I→ZMod p,𝔼 x':I→ZMod p,
   𝔼 y:J→ZMod p,𝔼 y':J→ZMod p,
    B x y*B x y'*B x' y*B x' y')≤C^4:=by
  calc
   _≤|𝔼 x:I→ZMod p,𝔼 x':I→ZMod p,
    𝔼 y:J→ZMod p,𝔼 y':J→ZMod p,
     B x y*B x y'*B x' y*B x' y'|:=le_abs_self _
   _≤32*E.card*((Real.sqrt p+1)/(2*p)):=ht
   _≤32*E.card*(p:ℝ)^(-(1:ℝ)/2) :=
    mul_le_mul_of_nonneg_left zhw (by positivity)
   _=_:=hCp.symm
 have hF:0≤𝔼 x:I→ZMod p,(f x)^2 :=
  expect_nonneg (fun _ _=>Q7 _)
 have hG:0≤𝔼 y:J→ZMod p,(g y)^2 :=
  expect_nonneg (fun _ _=>Q7 _)
 have h4:(𝔼 x:I→ZMod p,𝔼 y:J→ZMod p,f x*B x y*g y)^4 ≤
   (C*Real.sqrt (𝔼 x:I→ZMod p,(f x)^2) *
    Real.sqrt (𝔼 y:J→ZMod p,(g y)^2))^4:=by
  calc
   _≤(𝔼 x:I→ZMod p,𝔼 x':I→ZMod p,
     𝔼 y:J→ZMod p,𝔼 y':J→ZMod p,
      B x y*B x y'*B x' y*B x' y') *
     (𝔼 x:I→ZMod p,(f x)^2)^2 *
     (𝔼 y:J→ZMod p,(g y)^2)^2:=zlJ B f g
   _≤C^4*(𝔼 x:I→ZMod p,(f x)^2)^2 *
     (𝔼 y:J→ZMod p,(g y)^2)^2:=by gcongr
   _=_:=by
    have hf4:(Real.sqrt (𝔼 x:I→ZMod p,(f x)^2))^4 =
      (𝔼 x:I→ZMod p,(f x)^2)^2:=by
     rw [show (4:ℕ)=2*2 from rfl,Q52,Q30 hF]
    have hg4:(Real.sqrt (𝔼 y:J→ZMod p,(g y)^2))^4 =
      (𝔼 y:J→ZMod p,(g y)^2)^2:=by
     rw [show (4:ℕ)=2*2 from rfl,Q52,Q30 hG]
    calc
     _=C^4*(Real.sqrt (𝔼 x:I→ZMod p,(f x)^2))^4 *
       (Real.sqrt (𝔼 y:J→ZMod p,(g y)^2))^4:=by rw [hf4,hg4]
     _=_:=by ring
 apply (pow_le_pow_iff_left₀ (Q38 _) (by positivity) (by norm_num:(4:ℕ)≠0)).mp
 have habs (a:ℝ):|a|^4=a^4:=by
  rw [show (4:ℕ)=2*2 from rfl,Q52,sq_abs,← Q52]
 simpa only [habs] using h4
def zap {I J:Type*} [Fintype I] [DecidableEq J]
  (A:Matrix I I ℝ) (j k:I→J):ℝ :=
 ∑ x:I,∑ y:I,A x y*(if j x=k y then 1 else 0)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
abbrev zu (B:Type*) (h:ℕ):=B→Equiv.Perm (Fin h)
abbrev zaU (h:ℕ):={p:Fin h×Fin h // p.1<p.2}
def zaF {B:Type*} [DecidableEq B] {h:ℕ}
  (v:zu B h) (b:B) (p:zaU h):zu B h :=
 Function.update v b (v b*Equiv.swap p.1.1 p.1.2)
def zab {B:Type*} [Fintype B] [DecidableEq B] {h:ℕ}
  (S:Finset B) (δ:ℝ) (v w:zu B h):ℝ :=
 ∑ b∈S,∑ p:zaU h,
  if w=zaF v b p then δ^(p.1.2.val - p.1.1.val) else 0
lemma zeq {B:Type*} [Fintype B] [DecidableEq B] {h:ℕ}
  (S:Finset B) {δ:ℝ} (hδ:0≤δ) (v w:zu B h) :
  0≤zab S δ v w:=by
 unfold zab
 positivity
def zn:ℕ:=24
def zx:ℕ:=80
def zc:ℕ:=2*zx+1
def zam:ℝ:=1/(10*(zn:ℝ)^2)
def zcP:ℝ:=(9/10)*zam^(zn - 1)
lemma zdf:0<zam:=by norm_num [zam,zn]
lemma zhC:zam≤1:=by norm_num [zam,zn]
def zbS {B G:Type*} [Fintype B] [DecidableEq G] [Group G]
  (c:G) (T:ℕ) (u v:B→G):Prop :=
 T≤(univ.filter fun b=>v b=u b*c).card
lemma zmp {B G:Type*} [Fintype B] [DecidableEq G] [Group G]
  {c:G} (hc:c≠1) {T:ℕ} (hT:0<T) (u:B→G):¬ zbS c T u u:=by
 have hh (b:B):u b≠u b*c:=by
  intro hh
  apply hc
  exact (mul_left_cancel (show u b*c=u b*1 by simpa using hh.symm))
 simp [zbS,hh,hT.not_ge]
lemma zmq {B G:Type*} [Fintype B] [DecidableEq G] [Group G]
  {c:G} (hc:c ^ 2 ≠ 1) {T:ℕ} (hT:Fintype.card B < 2 * T)
  {u v:B → G} (huv:zbS c T u v):¬ zbS c T v u:=by
 classical
 intro hvu
 let s:=univ.filter fun b:B=>v b = u b * c
 let t:=univ.filter fun b:B=>u b = v b * c
 have hdis:Disjoint s t:=by
  rw [disjoint_left]
  intro b hbs hbt
  have hs:v b = u b * c:=(mem_filter.mp hbs).2
  have ht:u b = v b * c:=(mem_filter.mp hbt).2
  apply hc
  apply mul_left_cancel (a:=u b)
  calc
   u b * c ^ 2 = (u b * c) * c:=by rw [Q7c,Qd]
   _ = u b:=by rw [← hs,← ht]
   _ = u b * 1:=(Q10 _).symm
 have hcard:s.card + t.card ≤ Fintype.card B:=by
  rw [← card_union_of_disjoint hdis]
  exact card_le_univ _
 change T ≤ s.card at huv
 change T ≤ t.card at hvu
 omega
lemma zmt {B G:Type*} [Fintype B] [DecidableEq G] [Group G]
  (c:G) (T:ℕ) (hT:T≤Fintype.card B) (u:B→G) :
  zbS c T u (fun b=>u b*c):=by
 simpa [zbS] using hT
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zdg {I J:Type*} [Fintype I] [DecidableEq J]
 (H:Matrix I I ℝ) (j:I→J):ℝ:=(1/2)*zap H j j
def zaJ {I J:Type*} [Fintype I] [DecidableEq J]
 (H:Matrix I I ℝ) (j:I→J):ℝ:=Real.exp (zdg H j)
lemma zmv {I J:Type*} [Fintype I] [DecidableEq J]
  (H:Matrix I I ℝ) (hH:∀ x y,0≤H x y) (j:I→J) :
  0≤zdg H j:=by
 unfold zdg zap
 apply mul_nonneg (by norm_num)
 exact sum_nonneg fun x _=>sum_nonneg fun y _=>mul_nonneg (hH x y) (by positivity)
lemma zfP {I J:Type*} [Fintype I] [DecidableEq J]
 (H:Matrix I I ℝ) (hH:∀ x y,0≤H x y) (j:I→J) :
 1≤zaJ H j:=Real.one_le_exp_iff.mpr (zmv H hH j)
lemma zmA (h:ℕ):Fintype.card (zaU h)=h.choose 2:=by
 simpa [Q9f] using (Fintype.card_product_filter_lt (α:=Fin h))
lemma zmB {B:Type*} [Fintype B] [DecidableEq B] {h:ℕ}
  (S:Finset B) (δ:ℝ) (v:zu B h) :
  ∑ w:zu B h,zab S δ v w =
   ∑ _b∈S,∑ p:zaU h,δ^(p.1.2.val - p.1.1.val):=by
 classical
 unfold zab
 rw [sum_comm]
 apply sum_congr rfl
 intro b _
 rw [sum_comm]
 simp
lemma zmC {B:Type*} [Fintype B] [DecidableEq B] {h:ℕ}
  (S:Finset B) {δ:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (v:zu B h) :
  ∑ w:zu B h,zab S δ v w≤(S.card:ℝ)*(h.choose 2:ℝ)*δ:=by
 rw [zmB]
 calc
  _≤∑ _b∈S,∑ _p:zaU h,δ:=by
   apply sum_le_sum
   intro b _
   apply sum_le_sum
   intro p _
   have hg:1≤p.1.2.val - p.1.1.val:=by have:=p.2; omega
   simpa using pow_le_pow_of_le_one hδ hδ1 hg
  _=_:=by simp [zmA,Qd]
abbrev za:=zu (Fin zc) zn
abbrev zbT (S:Finset (Fin zc)) :=
 {b:Fin zc // b∉S}→Equiv.Perm (Fin zn)
def zbK:ℕ:=Nat.factorial zn/2
abbrev zS (S:Finset (Fin zc)):=Fin (zbK^S.card)
abbrev zag (S:Finset (Fin zc)):=zbT S×zS S
def zax (S:Finset (Fin zc)) (v:za):zbT S :=
 fun b=>v b.1
def zbh:Equiv.Perm (Fin zn):=finRotate zn
def zf (j:ℕ):za:=fun _=>zbh^j
lemma zfR:zbh≠1:=by decide
lemma zmD:zbh^2≠1:=by decide
lemma zmE:zbh^zn=1:=by
 have ho:orderOf zbh=zn:=by
  change orderOf (finRotate zn)=zn
  rw [(isCycle_finRotate_of_le (show 2≤zn by decide)).orderOf,
   support_finRotate_of_le (show 2≤zn by decide)]
  simp
 simpa only [ho] using pow_orderOf_eq_one zbh
lemma zer:0<zbK:=by norm_num [zbK,zn]
instance zAF (S:Finset (Fin zc)):Nonempty (zS S) :=
 Fin.pos_iff_nonempty.mp (pow_pos zer _)
lemma zhF (S:Finset (Fin zc)) :
  Fintype.card {b:Fin zc // b∉S}=zc - S.card:=by
 classical
 rw [Q9f]
 have heq:(univ.filter fun b:Fin zc=>b∉S)=univ \ S:=by ext; simp
 rw [heq,card_sdiff_of_subset (subset_univ S)]
 simp
def zay (S:Finset (Fin zc)) :
  Finset (zag S×zag S):=by
 classical
 exact if S.card≤zx then
  univ.filter fun e=>zbS zbh (zx+1) e.1.1 e.2.1 else ∅
lemma zhG (S : Finset (Fin zc))
    (e : zag S × zag S) (he : e ∈ zay S) : e.1 ≠ e.2 := by
  classical
  unfold zay at he
  split_ifs at he with hs
  · intro heq
    have hh := (mem_filter.mp he).2
    rw [heq] at hh
    exact zmp zfR (by norm_num [zx]) e.2.1 hh
  · simp at he
lemma zfS (S : Finset (Fin zc))
    (e : zag S × zag S) (he : e ∈ zay S) :
    (e.2, e.1) ∉ zay S := by
  classical
  unfold zay at he ⊢
  split_ifs at he ⊢ with hs
  · intro hop
    apply zmq zmD _ (mem_filter.mp he).2 (mem_filter.mp hop).2
    rw [zhF]
    simp only [zc, zx]
    omega
  · simp at he
lemma zmH (S:Finset (Fin zc)) (hs:S.card≤zx) (j:ℕ) :
  zbS zbh (zx+1)
   (zax S (zf j)) (zax S (zf (j+1))):=by
 have hh:zx+1≤Fintype.card {b:Fin zc // b∉S}:=by
  rw [zhF]
  change zx+1≤(2*zx+1) - S.card
  omega
 convert zmt zbh (zx+1) hh
  (zax S (zf j)) using 1
 funext b
 exact Q8a zbh j
lemma zmI (S:Finset (Fin zc)) (hs:S.card≤zx)
  (j:ℕ) (i k:zS S) :
  ((zax S (zf j),i),(zax S (zf (j+1)),k)) ∈
   zay S:=by
 classical
 simp only [zay,if_pos hs,mem_filter,mem_univ,Q62]
 exact zmH S hs j
lemma zdv {I K J M:Type*} [Fintype I] [Fintype K] [Fintype J]
  [DecidableEq I] [DecidableEq K] [AddCommMonoid M] [Module ℚ≥0 M]
  (e:I≃K) (f:(I→J)→M) :
  (𝔼 j:I→J,f j)=𝔼 j:K→J,f (j∘e):=by
 apply Q2 (Equiv.arrowCongr e (Equiv.refl J))
 intro j
 congr 1
 funext i
 simp
def zbu (S:Finset (Fin zc))
 (j:za→zS S):ℝ:=zaJ (zab S zam) j
def zaz {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (Y:zag S→ZMod p):ℝ :=
 ∏ e∈zay S,zJ (Y e.2 - Y e.1)
def zbv {p:ℕ} (S:Finset (Fin zc))
 (Y:zag S→ZMod p) (j:za→zS S) :
 za→ZMod p:=fun v=>Y (zax S v,j v)
def zM {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (G:(za→ZMod p)→ℝ):ℝ :=
 𝔼 Y:zag S→ZMod p,𝔼 j:za→zS S,
  zaz S Y*zbu S j*G (zbv S Y j)
lemma zfe {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (Y:zag S→ZMod p):0≤zaz S Y:=by
 unfold zaz
 exact prod_nonneg fun e _=>zcN _
lemma zmK {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (Y:zag S→ZMod p):zaz S Y≤1:=by
 unfold zaz
 exact Q2a (fun e _=>zcN _) (fun e _=>zep _)
lemma zmN {I J:Type*} [Fintype I] [DecidableEq J]
  (H:Matrix I I ℝ) (hH:∀ x y,0≤H x y) (C:ℝ)
  (hC:∀ x,∑ y,H x y≤C) (j:I→J) :
  zdg H j≤(Fintype.card I:ℝ)*C/2:=by
 unfold zdg zap
 calc
  _≤(1/2:ℝ)*∑ x,∑ y,H x y:=by
   apply mul_le_mul_of_nonneg_left _ (by norm_num)
   apply sum_le_sum
   intro x _
   apply sum_le_sum
   intro y _
   split_ifs <;> simp_all
  _≤(1/2:ℝ)*∑ _x:I,C :=
   mul_le_mul_of_nonneg_left (sum_le_sum fun x _=>hC x) (by norm_num)
  _=_:=by simp; ring
def zaN:ℝ :=
 Real.exp ((Fintype.card za:ℝ)*(zx+1) *
  (zn.choose 2:ℝ)*zam/2)
lemma zdL:0<zaN:=Real.exp_pos _
lemma zhH (S:Finset (Fin zc))
  (j:za→zS S):1≤zbu S j :=
 zfP _ (zeq S zdf.le) j
lemma zhI (S:Finset (Fin zc)) (hS:S.card≤zx+1)
  (j:za→zS S):zbu S j≤zaN:=by
 unfold zbu zaN zaJ
 apply Real.exp_le_exp.mpr
 refine (zmN (zab S zam) (zeq S zdf.le)
  ((S.card:ℝ)*(zn.choose 2:ℝ)*zam)
  (zmC S zdf.le zhC) j).trans ?_
 have hSc:(S.card:ℝ)≤(zx:ℝ)+1:=by exact_mod_cast hS
 have hδ:=zdf.le
 calc
  _≤(Fintype.card za:ℝ) *
   (((zx:ℝ)+1)*(zn.choose 2:ℝ)*zam)/2:=by gcongr
  _=_:=by ring
lemma zdw {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (G:(za→ZMod p)→ℝ) (hG:∀ z,0≤G z) :
  0≤zM S G:=by
 apply expect_nonneg
 intro Y _
 apply expect_nonneg
 intro j _
 exact mul_nonneg (mul_nonneg (zfe S Y)
  (Q65 (by norm_num) (zhH S j))) (hG _)
lemma zhJ {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (hS:S.card≤zx+1):zM (p:=p) S (fun _=>1)≤zaN:=by
 unfold zM
 calc
  _≤𝔼 _Y:zag S→ZMod p,
    𝔼 _j:za→zS S,zaN:=by
   apply expect_le_expect
   intro Y _
   apply expect_le_expect
   intro j _
   rw [Q10]
   calc
    zaz S Y*zbu S j≤1*zbu S j :=
     mul_le_mul_of_nonneg_right (zmK S Y)
      (Q65 (by norm_num) (zhH S j))
    _≤zaN:=by simpa using zhI S hS j
  _=_:=by simp
lemma zmO {F:Type*} [Field F] (x:F) :
  zJ x≠0↔x≠0∧IsSquare x:=by
 classical
 simp only [zJ]
 split_ifs with h <;> simp_all
lemma zmP {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (Y:zag S→ZMod p) (hY:zaz S Y≠0)
  (e:zag S×zag S) (he:e∈zay S) :
  Y e.2 - Y e.1≠0∧IsSquare (Y e.2 - Y e.1):=by
 exact (zmO _).mp (prod_ne_zero_iff.mp hY e he)
lemma zmQ {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (hS:S.card≤zx) (Y:zag S→ZMod p)
  (hY:zaz S Y≠0) (j:za→zS S) (k:ℕ) :
  zbv S Y j (zf (k+1)) - zbv S Y j (zf k)≠0 ∧
  IsSquare (zbv S Y j (zf (k+1)) - zbv S Y j (zf k)):=by
 exact zmP S Y hY _
  (zmI S hS k (j (zf k)) (j (zf (k+1))))
lemma zhK (j:ℕ):zf (j+zn)=zf j:=by
 funext b
 simp [zf,pow_add,zmE]
lemma zhL (j:za→zS ∅):zbu ∅ j=1:=by
 simp [zbu,zaJ,zdg,zap,zab]
lemma zmR {p:ℕ} [Fact p.Prime] (hp:p≠2) :
  |zM (p:=p) ∅ (fun _=>1) -
    (1/2:ℝ)^(zay ∅).card| ≤
   ((zay ∅).card:ℝ)*((Real.sqrt p+1)/(2*p)):=by
 have heq:zM (p:=p) ∅ (fun _=>1) =
   𝔼 Y:zag ∅→ZMod p,zaz ∅ Y:=by
  simp [zM,zhL]
 rw [heq]
 exact zhu hp (zay ∅) (zhG ∅) (zfS ∅)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zff (S:Finset (Fin zc))
  (b:Fin zc) (α β:Fin zn):Equiv.Perm (zbT S) :=
 Function.Involutive.toPerm
  (fun u a=>(if a.1=b then Equiv.swap α β else 1)*u a)
  (by
   intro u
   funext a
   by_cases ha:a.1=b <;> simp [ha,← Qd])
def zaq {I:Type*} {p:ℕ} [Fact p.Prime]
  (E:Finset (I×I)) (z:I→ZMod p):ℝ :=
 ∏ e∈E,zJ (z e.2 - z e.1)
lemma zfh {I:Type*} [Fintype I] [DecidableEq I]
  {p:ℕ} [Fact p.Prime] (E:Finset (I×I)) (z:I→ZMod p) :
  zaq E z=∏ i,∏ j,if (i,j)∈E then zJ (z j - z i) else 1:=by
 classical
 rw [zaq,← Fintype.prod_ite_mem]
 rw [← univ_product_univ,prod_product]
open scoped Classical
def zbi {I K:Type*} [Fintype I]
  (e:I≃K) (E:Finset (K×K)):Finset (I×I):=by
 classical
 exact univ.filter fun ij=>(e ij.1,e ij.2)∈E
lemma zfi {I K : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]
    (e : I ≃ K) (E : Finset (K × K)) (z : K → ZMod p) :
    zaq (zbi e E) (z ∘ e) = zaq E z := by
  classical
  apply prod_equiv (Equiv.prodCongr e e)
  · intro ij
    simp only [zbi, mem_filter, mem_univ, Q62, Equiv.prodCongr_apply]
    rfl
  · intro ij _
    rfl
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
def zdy:ℝ :=
 (32*(Fintype.card za:ℝ)^2)^((1:ℝ)/4)*zaN^2
def zcR:ℕ:=(Nat.factorial zn)^zc/2
def zdz:ℝ :=
 (Real.exp zcP - 1)^zcR /
  ((zbK:ℝ)^(zx+1))^zcR
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
def zbj:ℝ :=
 max 3 ((zdy*(zbK:ℝ)^zcR /
  zdz)^16)
def zaW (p:ℕ) (S:Finset (Fin zc)):ℝ :=
 (p:ℝ)^(-(S.card:ℝ)/16)
lemma zdh (p:ℕ) (S:Finset (Fin zc)) :
 0≤zaW p S:=Qb (Q0 _) _
def zaP {p:ℕ} [Fact p.Prime]
  (G:(za→ZMod p)→ℝ):ℝ :=
 ∑ S∈(univ:Finset (Fin zc)).powerset,
  if S.card≤zx+1 then zaW p S*zM S G else 0
def zbC {p:ℕ} [Fact p.Prime]
  (S:Finset (Fin zc)):((za→ZMod p)→ℝ) →ₗ[ℝ] ℝ where
 toFun:=zM S
 map_add' F G:=by simp [zM,Qa3,expect_add_distrib]
 map_smul' c F:=by
  simp only [zM,Q60,Q16]
  simp_rw [show ∀ a b d:ℝ,a*b*(c*d)=c*(a*b*d) by intros; ring]
  simp_rw [← mul_expect]
  rfl
def zex {p : ℕ} [Fact p.Prime] :
    ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ where
  toFun := zaP
  map_add' F G := by
    unfold zaP
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    split_ifs with hs
    · change _ * zbC S (F+G) = _
      rw [map_add, Qa3]
      rfl
    · simp
  map_smul' c F := by
    change zaP (c • F) = c * zaP F
    unfold zaP
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    split_ifs with hs
    · change _ * zbC S (c • F) = _
      rw [Q9a, Q16]
      change zaW p S * (c * zM S F) =
        c * (zaW p S * zM S F)
      ring
    · simp
def zey:ℕ:=(zay ∅).card
def zdj:ℝ:=(1/2:ℝ)^(zey+1)
def zG:ℝ :=
 max 3 (((2:ℝ)^(zey+1)*zey)^2)
lemma zcn:0<zdj:=pow_pos (by norm_num) _
lemma zoa {E c p:ℝ} (hE:0≤E) (hc:0<c)
  (hp:0<p) (h:(E/c)^2≤p):E*p^(-(1:ℝ)/2)≤c:=by
 have hh:=Q86 (Q7 (E/c)) h (by norm_num:0≤(1:ℝ)/2)
 have he:((E/c)^2)^((1:ℝ)/2)=E/c:=by
  rw [← Q3f,← Q49 (Q58 hE hc.le)]
  norm_num
 rw [he] at hh
 have hh':=mul_le_mul_of_nonneg_right hh
  (mul_nonneg hc.le (Qb hp.le (-(1:ℝ)/2)))
 have hp':p^((1:ℝ)/2)*p^(-(1:ℝ)/2)=1:=by
  rw [← Qf hp]
  norm_num
 calc
  _=(E/c)*(c*p^(-(1:ℝ)/2)):=by field_simp
  _≤p^((1:ℝ)/2)*(c*p^(-(1:ℝ)/2)):=hh'
  _=c:=by rw [Q41,hp',Q10]
lemma zob (e:ℕ) {m p:ℝ}
  (hp:max 3 (((2:ℝ)^(e+1) * e)^2) ≤ p)
  (hcount:|m-(1/2:ℝ)^e| ≤ (e:ℝ)*p^(-(1:ℝ)/2)) :
  (1/2:ℝ)^(e+1) ≤ m:=by
 have hp0:0 < p:=Q64 (by norm_num:(0:ℝ)<3) ((Q4e _ _).trans hp)
 have hc0:0 < (1/2:ℝ)^(e+1):=pow_pos (by norm_num) _
 have he:(e:ℝ) / (1/2:ℝ)^(e+1) = (2:ℝ)^(e+1)*e:=by
  rw [one_div_pow]
  field_simp
 have hc:=zoa (Q0 e) hc0 hp0
  (by rw [he]; exact (Q83 _ _).trans hp)
 have hc2:(1/2:ℝ)^e = 2*(1/2:ℝ)^(e+1):=by rw [Q8a]; ring
 have he':=hcount.trans hc
 rw [abs_le,hc2] at he'
 linarith [he'.1]
lemma zib {p : ℕ} [Fact p.Prime]
  (hp : zG ≤ (p : ℝ)) :
  zdj ≤ zM (p := p) ∅ (fun _ => 1) := by
 apply zob zey hp
 have hp3 : (3 : ℝ) ≤ p := (Q4e _ _).trans hp
 have hp2 : p ≠ 2 := by intro h; subst p; norm_num at hp3
 exact (zmR hp2).trans (mul_le_mul_of_nonneg_left
  (zhw (p := p)) (Q0 zey))
def zaj {p:ℕ} [Fact p.Prime] :
  ((za→ZMod p)→ℝ) →ₗ[ℝ] ℝ :=
 (zaP (p:=p) (fun _=>1))⁻¹•zex
lemma zdk {X:Type*} [Fintype X] [DecidableEq X]
  (L:(X→ℝ) →ₗ[ℝ] ℝ) (f:X→ℝ) :
  L f=∑ x,L (fun y=>if y=x then 1 else 0)*f x:=by
 classical
 have hf:f=∑ x,f x•(fun y=>if y=x then (1:ℝ) else 0):=by
  ext y
  simp
 conv_lhs=>rw [hf,Q98]
 apply sum_congr rfl
 intro x _
 simp [Q11]
def zj {V X:Type*} [Fintype V]
  (L:((V→X)→ℝ) →ₗ[ℝ] ℝ) (a:V→X→ℝ):ℝ :=
 L (fun z=>∏ v,a v (z v))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zii {J I:Type*} [Fintype J] [Fintype I]
  (K:J→Matrix I I ℝ) (hK:∀ j,(K j).PosSemidef) :
  Matrix.PosSemidef (fun x y=>∏ j,K j x y):=by
 classical
 have hs (s:Finset J):Matrix.PosSemidef (fun x y=>∏ j∈s,K j x y):=by
  induction s using Qe with
  | empty =>
   have he:(fun x y=>∏ j∈(∅:Finset J),K j x y) =
     Matrix.vecMulVec (fun _:I=>(1:ℝ)) (star (fun _:I=>(1:ℝ))):=by
    ext x y
    simp [Matrix.vecMulVec]
   rw [he]
   exact Matrix.posSemidef_vecMulVec_self_star (fun _:I=>(1:ℝ))
  | @insert j s hj ih =>
   have he:(fun x y=>∏ k∈insert j s,K k x y) =
     (K j).hadamard (fun x y=>∏ k∈s,K k x y):=by
    ext x y
    change (∏ k∈insert j s,K k x y)=K j x y*∏ k∈s,K k x y
    exact prod_insert hj
   rw [he]
   exact (hK j).hadamard ih
 exact hs univ
def zy {Ω:Type*} [DecidableEq Ω]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (x:Ω):ℝ :=
 L (fun y=>if y=x then 1 else 0)
def zm {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {X:J→Type*} [∀ j,Fintype (X j)]
  [∀ j,DecidableEq (X j)]
  (L:∀ j,((V→X j)→ℝ) →ₗ[ℝ] ℝ):((V→∀ j,X j)→ℝ) →ₗ[ℝ] ℝ where
 toFun F:=∑ z:∀ j,V→X j,(∏ j,zy (L j) (z j))*F (fun v j=>z j v)
 map_add' F G:=by simp only [Q75,Qa3,sum_add_distrib]
 map_smul' c F:=by simp only [Q60,Q16,Q41,← mul_sum,Q53]
lemma zcS {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {X:J→Type*} [∀ j,Fintype (X j)]
  [∀ j,DecidableEq (X j)]
  (L:∀ j,((V→X j)→ℝ) →ₗ[ℝ] ℝ) (F:∀ j,(V→X j)→ℝ) :
  zm L (fun z=>∏ j,F j (fun v=>z v j))=∏ j,L j (F j):=by
 change (∑ z:∀ j,V→X j,(∏ j,zy (L j) (z j))*∏ j,F j (z j))=_
 simp_rw [← prod_mul_distrib]
 rw [← Q3a (fun j z=>zy (L j) z*F j z)]
 apply prod_congr rfl
 intro j _
 exact (zdk (L j) (F j)).symm
lemma zdA {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {X:J→Type*} [∀ j,Fintype (X j)]
  [∀ j,DecidableEq (X j)]
  (L:∀ j,((V→X j)→ℝ) →ₗ[ℝ] ℝ)
  (hL:∀ j F,(∀ z,0≤F z)→0≤L j F)
  (F:(V→∀ j,X j)→ℝ) (hF:∀ z,0≤F z) :
  0≤zm L F:=by
 apply sum_nonneg
 intro z _
 apply mul_nonneg (prod_nonneg fun j _=>?_) (hF _)
 exact hL j _ (fun _=>by split_ifs <;> norm_num)
lemma zdP {J : Type*} [Fintype J] (P : J → Prop) [DecidablePred P]
    [Decidable (∀ j, P j)] :
    (∏ j, if P j then (1 : ℝ) else 0) = if ∀ j, P j then 1 else 0 := by
  classical
  by_cases h : ∀ j, P j
  · simp [h]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ j) (if_neg hj)
lemma zou {F : Type*} [Field F] (q : F) (hq : q ≠ 0) (x : F) :
    zJ (q^2*x) = zJ x := by
  classical
  have hs : IsSquare (q^2*x) ↔ IsSquare x := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y/q, ?_⟩
      apply (mul_right_cancel₀ (Q91 2 hq))
      calc
        x*q^2 = y*y := by rw [Q11]; exact hy
        _ = ((y/q)*(y/q))*q^2 := by field_simp
    · rintro ⟨y, rfl⟩
      exact ⟨q*y, by ring⟩
  unfold zJ
  rw [hs]
  have hn : q^2*x ≠ 0 ↔ x ≠ 0 := by
    rw [mul_ne_zero_iff]
    exact and_iff_right (Q91 2 hq)
  simp only [hn]
lemma zov {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (q a:ZMod p) (hq:q≠0) (Y:zag S→ZMod p) :
  zaz S (fun i=>q^2*Y i+a)=zaz S Y:=by
 unfold zaz
 apply prod_congr rfl
 intro e _
 rw [show (q^2*Y e.2+a)-(q^2*Y e.1+a)=q^2*(Y e.2-Y e.1) by ring]
 exact zou q hq _
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
def zil {F:Type*} [Field F] (q a:F) (hq:q≠0):F≃F where
 toFun x:=q^2*x+a
 invFun y:=(y-a)/q^2
 left_inv x:=by field_simp; ring
 right_inv y:=by field_simp; ring
lemma zfX {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
  (q a:ZMod p) (hq:q≠0) (F:(za→ZMod p)→ℝ) :
  zM S (fun z=>F (fun v=>q^2*z v+a))=zM S F:=by
 classical
 let e:(zag S→ZMod p)≃(zag S→ZMod p) :=
  Equiv.piCongrRight fun _=>zil q a hq
 unfold zM
 let g:=fun Y=>𝔼 j:za→zS S,
  zaz S Y*zbu S j*F (zbv S Y j)
 have hr:(𝔼 Y,g (e Y))=𝔼 Y,g Y :=
  Q2 e _ _ (fun _=>rfl)
 rw [← hr]
 apply expect_congr rfl
 intro Y _
 apply expect_congr rfl
 intro j _
 change _=zaz S (fun i=>q^2*Y i+a)*zbu S j *
  F (fun v=>q^2*zbv S Y j v+a)
 rw [zov S q a hq]
lemma zfY {V G:Type*} [Nonempty G] [Fintype G] [AddGroup G]
  (L:((V→G)→ℝ) →ₗ[ℝ] ℝ)
  (hinv:∀ a F,L (fun z=>F (fun v=>z v+a))=L F)
  (v:V) (f:G→ℝ):L (fun z=>f (z v))=L (fun _=>1)*𝔼 x,f x:=by
 classical
 have he (z:V→G):𝔼 a:G,f (z v+a)=𝔼 x,f x:=by
  exact Q2 (Equiv.addLeft (z v)) _ _ (fun _=>rfl)
 have hsum:(fun z:V→G=>𝔼 a:G,f (z v+a)) =
   (Fintype.card G:ℝ)⁻¹•∑ a:G,(fun z:V→G=>f (z v+a)):=by
  ext z
  rw [Q23]
  simp [Q31,Q11]
 have hlinear:=congrArg L hsum
 simp only [he,Q9a,Q98] at hlinear
 have hi (a:G):L (fun z=>f (z v+a))=L (fun z=>f (z v)) :=
  hinv a (fun z=>f (z v))
 simp_rw [hi] at hlinear
 have hcard:(Fintype.card G:ℝ)≠0:=Nat.cast_ne_zero.mpr Q14
 simp only [sum_const,card_univ,Qc,Q16,
  inv_mul_cancel_left₀ hcard] at hlinear
 rw [← hlinear]
 have hc:(fun _:V→G=>𝔼 x:G,f x)=(𝔼 x:G,f x)•(fun _=>(1:ℝ)):=by
  ext; simp
 rw [hc,Q9a]
 simp only [Q16,Q11]
lemma zeA {X:Type*} [Fintype X] (f k:X→ℝ)
  (hk:∀ x,0≤k x) :
  (𝔼 x,f x*k x)^2≤(𝔼 x,k x)*(𝔼 x,f x^2*k x):=by
 have hh:=expect_mul_sq_le_sq_mul_sq univ (fun x=>Real.sqrt (k x))
  (fun x=>f x*Real.sqrt (k x))
 have he (x:X):Real.sqrt (k x)*(f x*Real.sqrt (k x))=f x*k x:=by
  rw [Q41,Qab (hk x)]
 have he' (x:X):(f x*Real.sqrt (k x))^2=f x^2*k x:=by
  rw [Q3c,Q30 (hk x)]
 simpa only [he,he',Q30 (hk _)] using hh
lemma zoD {X:Type*} [Fintype X] (f k:X→ℝ)
  (hk:∀ x,0≤k x) (hk1:∀ x,k x≤1) :
  (𝔼 x,f x*k x)^2≤(𝔼 x,k x)*(𝔼 x,f x^2):=by
 apply (zeA f k hk).trans
 apply mul_le_mul_of_nonneg_left _ (expect_nonneg fun x _=>hk x)
 apply expect_le_expect
 intro x _
 exact Q6b (Q7 _) (hk1 x)
lemma zoE (a b c F : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hF : 0 ≤ F) (hb : b^2 ≤ a*F) :
    b^2/a ≤ (2/c)*b^2+(4/c^2)*(a-c)^2*F := by
  have hr : b^2/a ≤ F := by
    by_cases hz : a=0
    · simp [hz, hF]
    · exact (Q46 (Q42 ha (Q7e hz))).mpr (by nlinarith)
  by_cases hl : c/2 ≤ a
  · have hap : 0 < a := by linarith
    have hratio : b^2/a ≤ (2/c)*b^2 := by
      apply (Q46 hap).mpr
      have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2/c*b^2)
      have he : (2/c*b^2)*(c/2)=b^2 := by field_simp
      rw [he] at hm
      exact hm
    exact hratio.trans (Q43 (by positivity))
  · have hs : c^2 ≤ 4*(a-c)^2 := by nlinarith
    have hfrac : 1 ≤ (4/c^2)*(a-c)^2 := by
      rw [Qa9]
      exact (le_div_iff₀ (Q89 hc)).mpr (by simpa using hs)
    exact hr.trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ 2/c) (Q7 b)])
lemma zoF {Y:Type*} [Fintype Y] (a b L:Y→ℝ)
  (c δ F:ℝ) (hc:0<c) (hF:0≤F)
  (ha:∀ y,0≤a y) (hL:∀ y,L y≤1)
  (hpoint:∀ y,b y^2≤a y*F)
  (hb:(𝔼 y,b y^2)≤δ^2*F)
  (herror:(𝔼 y,(a y-c)^2)≤δ^2) :
  (𝔼 y,L y*(b y^2/a y))≤(2/c+4/c^2)*δ^2*F:=by
 calc
  _≤(𝔼 y,((2/c)*b y^2+(4/c^2)*(a y-c)^2*F)):=by
   apply expect_le_expect
   intro y _
   exact (mul_le_of_le_one_left (Q58 (Q7 _) (ha y)) (hL y)).trans
    (zoE (a y) (b y) c F (ha y) hc hF (hpoint y))
  _=(2/c)*(𝔼 y,b y^2)+(4/c^2)*(𝔼 y,(a y-c)^2)*F:=by
   rw [expect_add_distrib]
   congr 1
   · exact (mul_expect _ _ _).symm
   · rw [show (𝔼 y,4/c^2*(a y-c)^2*F)=(𝔼 y,4/c^2*(a y-c)^2)*F from (expect_mul _ _ _).symm,← mul_expect]
  _≤(2/c)*(δ^2*F)+(4/c^2)*δ^2*F:=by gcongr
  _=_:=by ring
def zB {X Y:Type*} [Fintype X] [Fintype Y]
  (W:X→Y→ℝ) (f:X→ℝ):ℝ :=
 𝔼 y,(𝔼 x,f x*W x y)^2/(𝔼 x,W x y)
lemma zin {X Y:Type*} [Fintype X] [Fintype Y]
  (W:X→Y→ℝ) (f:X→ℝ) (hW:∀ x y,0≤W x y) :
  0≤zB W f :=
 expect_nonneg fun y _=>Q58 (Q7 _) (expect_nonneg fun x _=>hW x y)
lemma zoG {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (f : X → ℝ) (hW : ∀ x y, 0 ≤ W x y) :
    zB W f ≤ 𝔼 x, f x^2*(𝔼 y, W x y) := by
  calc
    _ ≤ 𝔼 y, 𝔼 x, f x^2*W x y := by
      apply expect_le_expect
      intro y _
      have ha : 0 ≤ 𝔼 x, W x y := expect_nonneg (fun x _ => hW x y)
      have hb := zeA f (fun x => W x y) (fun x => hW x y)
      by_cases hz : (𝔼 x, W x y)=0
      · simp only [hz, div_zero]
        exact expect_nonneg fun x _ => mul_nonneg (Q7 _) (hW x y)
      · exact (Q46 (Q42 ha (Q7e hz))).mpr (by nlinarith)
    _ = _ := by rw [expect_comm]; simp only [mul_expect]
lemma zoH {X Y:Type*} [Fintype X] [Fintype Y]
  (W:X→Y→ℝ) (f:X→ℝ) (hW:∀ x y,0≤W x y)
  (M:ℝ) (hM:∀ x,(𝔼 y,W x y)=M) :
  zB W f≤M*(𝔼 x,f x^2):=by
 calc
  _≤𝔼 x,f x^2*(𝔼 y,W x y):=zoG W f hW
  _=_:=by simp only [hM,← expect_mul]; ring
lemma zoI (a b c d:ℝ) (ha:0≤a) (hc:0≤c)
  (hab:a=0→b=0) (hcd:c=0→d=0) :
  (b+d)^2/(a+c)≤b^2/a+d^2/c:=by
 by_cases ha0:a=0
 · simp [ha0,hab ha0]
 by_cases hc0:c=0
 · simp [hc0,hcd hc0]
 have hap:0<a:=Q42 ha (Q7e ha0)
 have hcp:0<c:=Q42 hc (Q7e hc0)
 apply (Q46 (add_pos hap hcp)).mpr
 have he:(b^2/a+d^2/c)*(a+c)-(b+d)^2=(b*c-d*a)^2/(a*c):=by
  field_simp
  ring
 have hnon:0≤(b*c-d*a)^2/(a*c):=by positivity
 linarith
lemma zoJ {X Y : Type*} [Fintype X] [Fintype Y]
    (W T : X → Y → ℝ) (f : X → ℝ)
    (hW : ∀ x y, 0 ≤ W x y) (hT : ∀ x y, 0 ≤ T x y) :
    zB (fun x y => W x y+T x y) f ≤
      zB W f+zB T f := by
  unfold zB
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro y _
  simp only [Qa3, expect_add_distrib]
  apply zoI
  · exact expect_nonneg fun x _ => hW x y
  · exact expect_nonneg fun x _ => hT x y
  · intro hz
    have hb := zeA f (fun x => W x y) (fun x => hW x y)
    rw [hz, zero_mul] at hb
    nlinarith [Q7 (𝔼 x, f x*W x y)]
  · intro hz
    have hb := zeA f (fun x => T x y) (fun x => hT x y)
    rw [hz, zero_mul] at hb
    nlinarith [Q7 (𝔼 x, f x*T x y)]
lemma zio {X Y:Type*} [Fintype X] [Fintype Y]
  (W:X→Y→ℝ) (f:X→ℝ) (c:ℝ) :
  zB (fun x y=>c*W x y) f=c*zB W f:=by
 unfold zB
 rw [mul_expect]
 apply expect_congr rfl
 intro y _
 simp only [Q41 (f _) c,← mul_expect,Q3c]
 by_cases hc:c=0
 · simp [hc]
 · field_simp
lemma zoK {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → ℝ) (L : Y → ℝ) (f : X → ℝ)
    (c δ : ℝ) (hc : 0 < c) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x y, K x y ≤ 1) (hL : ∀ y, L y ≤ 1)
    (hb : (𝔼 y, (𝔼 x, f x*K x y)^2) ≤ δ^2*(𝔼 x, f x^2))
    (he : (𝔼 y, ((𝔼 x, K x y)-c)^2) ≤ δ^2) :
    zB (fun x y => L y*K x y) f ≤
      (2/c+4/c^2)*δ^2*(𝔼 x, f x^2) := by
  have hid : zB (fun x y => L y*K x y) f =
      𝔼 y, L y*((𝔼 x, f x*K x y)^2/(𝔼 x, K x y)) := by
    unfold zB
    apply expect_congr rfl
    intro y _
    simp only [Q41 (f _) (L y), ← mul_expect, Q3c]
    by_cases hz : L y=0
    · simp [hz]
    · field_simp
  rw [hid]
  apply zoF _ _ L c δ (𝔼 x, f x^2) hc
    (expect_nonneg fun x _ => Q7 _) _ hL _ hb he
  · intro y; exact expect_nonneg fun x _ => hK x y
  · intro y; exact zoD f (fun x => K x y)
      (fun x => hK x y) (fun x => hK1 x y)
lemma zoL {X Y:Type*} [Fintype X] [Fintype Y]
  (K:X→Y→ℝ) (δ:ℝ) (_hδ:0≤δ)
  (h:∀ (f:X→ℝ) (g:Y→ℝ),|𝔼 x,𝔼 y,f x*K x y*g y| ≤
   δ*Real.sqrt (𝔼 x,f x^2)*Real.sqrt (𝔼 y,g y^2)) (f:X→ℝ) :
  (𝔼 y,(𝔼 x,f x*K x y)^2)≤δ^2*(𝔼 x,f x^2):=by
 let g:=fun y=>𝔼 x,f x*K x y
 let A:=𝔼 y,g y^2
 let F:=𝔼 x,f x^2
 have hA:0≤A:=expect_nonneg fun y _=>Q7 _
 have hF:0≤F:=expect_nonneg fun x _=>Q7 _
 have he:(𝔼 x,𝔼 y,f x*K x y*g y)=A:=by
  rw [expect_comm]
  dsimp only [A,g]
  simp only [← expect_mul,Q7c]
 have hh:=h f g
 rw [he,Q20 hA] at hh
 change A≤δ^2*F
 by_cases hA0:A=0
 · rw [hA0]; positivity
 have hAp:0<Real.sqrt A:=Real.sqrt_pos.mpr (Q42 hA (Q7e hA0))
 have hs:Real.sqrt A≤δ*Real.sqrt F:=by
  have hsq:=Q30 hA
  nlinarith
 have hs':=mul_self_le_mul_self (Q73 A) hs
 rw [← sq,← sq,Q3c,Q30 hA,Q30 hF] at hs'
 exact hs'
lemma ziq {I J:Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (E:Finset (I×J)) (dir:I→J→Bool)
  (f:(I→ZMod p)→ℝ) :
  (𝔼 y:J→ZMod p,(𝔼 x:I→ZMod p,
   f x*(zL E dir x y-(1/2:ℝ)^E.card))^2) ≤
   ((32*E.card:ℝ)^((1:ℝ)/4)*(p:ℝ)^(-(1:ℝ)/8))^2 *
   (𝔼 x,f x^2):=by
 apply zoL _ _ (by positivity)
 intro f g
 exact zhx hp E dir f g
lemma zoM {I J:Type*} {p:ℕ} [Fact p.Prime]
  (E:Finset (I×J)) (dir:I→J→Bool) (x:I→ZMod p) (y:J→ZMod p) :
  0≤zL E dir x y:=by
 apply prod_nonneg
 intro e _
 split <;> exact zcN _
lemma zoN {I J:Type*} {p:ℕ} [Fact p.Prime]
  (E:Finset (I×J)) (dir:I→J→Bool) (x:I→ZMod p) (y:J→ZMod p) :
  zL E dir x y≤1:=by
 apply Q2a
 · intro e _; split <;> exact zcN _
 · intro e _; split <;> exact zep _
lemma zoO {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Finset (I × J)) (dir : I → J → Bool)
    (L : (J → ZMod p) → ℝ) (hL : ∀ y, L y ≤ 1)
    (f : (I → ZMod p) → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (fun x y => L y*zL E dir x y) f ≤
      (2/(1/2 : ℝ)^E.card+4/((1/2 : ℝ)^E.card)^2)*
      ((32*E.card : ℝ)^((1 : ℝ)/4)*(p : ℝ)^(-(1 : ℝ)/8))^2 *
      (𝔼 x, f x^2) := by
  apply zoK (zL E dir) L f _ _ (by positivity)
    (zoM E dir) (zoN E dir) hL
  · have he (y : J → ZMod p) :
        (𝔼 x : I → ZMod p, f x*(zL E dir x y-(1/2 : ℝ)^E.card)) =
        (𝔼 x, f x*zL E dir x y) := by
      simp only [Q8c, expect_sub_distrib, ← expect_mul, hf, zero_mul, sub_zero]
    simpa only [he] using ziq hp E dir f
  · have he (y : J → ZMod p) :
        (𝔼 x : I → ZMod p, (1 : ℝ)*(zL E dir x y-(1/2 : ℝ)^E.card)) =
        (𝔼 x : I → ZMod p, zL E dir x y)-(1/2 : ℝ)^E.card := by
      simp only [Q2c, expect_sub_distrib, Q1]
    simpa only [he, Q97, Q1, Q10] using
      ziq hp E dir (fun _ => 1)
def zH {Ω X Y:Type*} [Fintype Ω] [DecidableEq Ω]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (e:Ω≃X×Y) (x:X) (y:Y):ℝ :=
 Fintype.card Ω*zy L (e.symm (x,y))
lemma zoP {Ω:Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (F:Ω→ℝ) :
  L F=𝔼 z,(Fintype.card Ω:ℝ)*zy L z*F z:=by
 rw [Q23]
 simp_rw [Qd]
 rw [← mul_sum]
 rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Q14)]
 exact zdk L F
lemma zgb {Ω X Y:Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  [Fintype X] [Fintype Y] (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (e:Ω≃X×Y)
  (F:X→Y→ℝ):L (fun z=>F (e z).1 (e z).2) =
   𝔼 x,𝔼 y,zH L e x y*F x y:=by
 rw [zoP]
 have h:=Q2 e
  (fun z=>(Fintype.card Ω:ℝ)*zy L z*F (e z).1 (e z).2)
  (fun xy=>zH L e xy.1 xy.2*F xy.1 xy.2) (by intro z; simp [zH])
 rw [h,← univ_product_univ,expect_product]
lemma zeB {Ω X Y:Type*} [Fintype Ω] [DecidableEq Ω]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (e:Ω≃X×Y)
  (hL:∀F,(∀z,0≤F z)→0≤L F) (x:X) (y:Y) :
  0≤zH L e x y:=by
 apply mul_nonneg (Q0 _) (hL _ _)
 intro z; split <;> norm_num
lemma zir {Ω X Y:Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  [Fintype X] [Nonempty X] [Fintype Y]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (e:Ω≃X×Y) (m:ℝ)
  (hL:∀f:X→ℝ,L (fun z=>f (e z).1)=m*(𝔼 x,f x)) (x:X) :
  (𝔼 y,zH L e x y)=m:=by
 classical
 have h:=zgb L e (fun a _=>if a=x then 1 else 0)
 rw [hL (fun a=>if a=x then 1 else 0)] at h
 simp only [mul_ite,Q10,mul_zero] at h
 have he:(𝔼 a:X,if a=x then (1:ℝ) else 0)=(Fintype.card X:ℝ)⁻¹:=by
  simp
 rw [he] at h
 have he':(𝔼 a,𝔼 y,if a=x then zH L e a y else 0)=
   (𝔼 y,zH L e x y)/(Fintype.card X:ℝ):=by
  rw [expect_comm,Q23]
  simp only [Q23,sum_ite_eq',mem_univ,Q25]
  rw [← sum_div]
  ring
 rw [he'] at h
 have hc:(Fintype.card X:ℝ)≠0:=Nat.cast_ne_zero.mpr Q14
 field_simp at h
 nlinarith
lemma zoQ {Ω X Y:Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (e:Ω≃X×Y) (w:Ω→ℝ)
  (hL:∀F,L F=𝔼 z,w z*F z) (x:X) (y:Y) :
  zH L e x y=w (e.symm (x,y)):=by
 unfold zH zy
 rw [hL,Q23]
 simp only [mul_ite,Q10,mul_zero,sum_ite_eq',mem_univ,Q25]
 exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Q14)
lemma zis {X X' Y Y':Type*}
  [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
  (e:X≃X') (d:Y≃Y') (W:X'→Y'→ℝ) (f:X'→ℝ) :
  zB (fun x y=>W (e x) (d y)) (fun x=>f (e x))=
   zB W f:=by
 unfold zB
 have hb y:(𝔼 x,f (e x)*W (e x) y)=(𝔼 x,f x*W x y) :=
  Q2 e _ _ (fun _=>rfl)
 have ha y:(𝔼 x,W (e x) y)=(𝔼 x,W x y) :=
  Q2 e _ _ (fun _=>rfl)
 simp only [hb,ha]
 exact Q2 d _ _ (fun _=>rfl)
def zco {V:Type*} [DecidableEq V] (v:V) :
  Unit ⊕ {w:V // w≠v}≃V where
 toFun:=Sum.elim (fun _=>v) Subtype.val
 invFun w:=if h:w=v then Sum.inl () else Sum.inr ⟨w,h⟩
 left_inv i:=by cases i with
  | inl i=>cases i; simp
  | inr i=>simp [i.property]
 right_inv w:=by by_cases h:w=v <;> simp [h]
def zdl {I J:Type*} [Fintype I] [Fintype J]
  (E:Finset ((I⊕J)×(I⊕J))):Finset (I×J) :=
 univ.filter fun e=>(Sum.inl e.1,Sum.inr e.2)∈E∨(Sum.inr e.2,Sum.inl e.1)∈E
def zdB {I J:Type*} (E:Finset ((I⊕J)×(I⊕J)))
 (i:I) (j:J):Bool:=decide ((Sum.inl i,Sum.inr j)∈E)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zoR {I J : Type*} [Fintype I] [Fintype J]
    {p : ℕ} [Fact p.Prime] (E : Finset ((I⊕J)×(I⊕J)))
    (hnoopp : ∀e∈E, (e.2,e.1)∉E) (x : I → ZMod p) (y : J → ZMod p) :
    zL (zdl E) (zdB E) x y =
      (∏i, ∏j, if (Sum.inl i,Sum.inr j)∈E then zJ (y j-x i) else 1)*
      (∏j, ∏i, if (Sum.inr j,Sum.inl i)∈E then zJ (x i-y j) else 1) := by
  classical
  rw [zL, ← Fintype.prod_ite_mem, ← univ_product_univ, prod_product]
  rw [prod_comm (f := fun j i => if (Sum.inr j,Sum.inl i)∈E then zJ (x i-y j) else 1)]
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro j _
  by_cases h : (Sum.inl i,Sum.inr j)∈E
  · have h' := hnoopp _ h
    simp [zdl, zdB, h, h']
  · by_cases h' : (Sum.inr j,Sum.inl i)∈E <;> simp [zdl, zdB, h, h']
lemma zoS {J:Type*} [Fintype J]
  {p:ℕ} [Fact p.Prime] (E:Finset ((Unit⊕J)×(Unit⊕J)))
  (hnoopp:∀e∈E,(e.2,e.1)∉E) (hloop:(Sum.inl (),Sum.inl ())∉E)
  (x:Unit→ZMod p) (y:J→ZMod p) :
  zaq E (Sum.elim x y)=
   (∏i,∏j,if (Sum.inr i,Sum.inr j)∈E then zJ (y j-y i) else 1)*
    zL (zdl E) (zdB E) x y:=by
 classical
 rw [zfh,Fintype.prod_sum_type]
 simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,prod_mul_distrib]
 rw [zoR E hnoopp]
 simp only [Fintype.prod_unique,show (default:Unit)=() from rfl,if_neg hloop,Q2c]
 ring
def zgc:zS ∅ :=
 ⟨0,by simp only [card_empty,pow_zero]; decide⟩
instance zAH:Subsingleton (zS ∅) where
 allEq i j:=by
  apply Fin.ext
  have hi:=i.isLt
  have hj:=j.isLt
  simp only [card_empty,pow_zero] at hi hj
  omega
def zcC:za≃zag ∅ where
 toFun v:=(zax ∅ v,zgc)
 invFun u b:=u.1 ⟨b,by simp⟩
 left_inv v:=rfl
 right_inv u:=by
  apply Prod.ext
  · rfl
  · exact Q59 _ _
def zbN:Finset (za×za) :=
 zbi zcC (zay ∅)
lemma zit {I K:Type*} [Fintype I] (e:I≃K)
  (E:Finset (K×K)) (hE:∀u∈E,(u.2,u.1)∉E) :
  ∀u∈zbi e E,(u.2,u.1)∉zbi e E:=by
 intro u hu hn
 have h1:(e u.1,e u.2)∈E:=(mem_filter.mp hu).2
 have h2:(e u.2,e u.1)∈E:=(mem_filter.mp hn).2
 exact hE (e u.1,e u.2) h1 h2
lemma zoT {I K:Type*} [Fintype I] (e:I≃K)
  (E:Finset (K×K)) (hE:∀u∈E,u.1≠u.2) (v:I) :
  (v,v)∉zbi e E:=by
 intro hv
 exact hE (e v,e v) (mem_filter.mp hv).2 rfl
lemma zoU:∀e∈zbN,(e.2,e.1)∉zbN :=
 zit zcC (zay ∅) (zfS ∅)
lemma zoV (v:za):(v,v)∉zbN :=
 zoT zcC (zay ∅) (zhG ∅) v
lemma zoW {p:ℕ} [Fact p.Prime]
  (F:(za→ZMod p)→ℝ) :
  zM ∅ F=𝔼 z,zaq zbN z*F z:=by
 classical
 have ho (Y:zag ∅→ZMod p) (j:za→zS ∅) :
   zbv ∅ Y j=Y∘zcC:=by
  funext v
  change Y (zax ∅ v,j v)=Y (zax ∅ v,zgc)
  rw [Q59 (j v) zgc]
 simp only [zM,zhL,Q10,ho,Q1]
 rw [zdv zcC.symm]
 apply expect_congr rfl; intro z _
 have he:(z∘zcC.symm)∘zcC=z:=by ext v; simp
 rw [he]
 change zaq (zay ∅) (z∘zcC.symm)*F z=_
 rw [← zfi zcC (zay ∅) (z∘zcC.symm)]
 rw [he]
 rfl
def zdm {V:Type*} [Fintype V] [DecidableEq V]
  (E:Finset (V×V)) (v:V):ℝ :=
 let m:=(zdl (zbi (zco v) E)).card
 (2/(1/2:ℝ)^m+4/((1/2:ℝ)^m)^2)*((32*m:ℝ)^((1:ℝ)/4))^2
lemma zfq {V:Type*} [Fintype V] [DecidableEq V]
  (E:Finset (V×V)) (v:V):0≤zdm E v:=by
 unfold zdm; positivity
lemma zoX {I K:Type*} [Fintype I] (e:I≃K)
  (E:Finset (K×K)) (u:I×I):u∈zbi e E↔(e u.1,e u.2)∈E:=by
 simp only [zbi,mem_filter,mem_univ,Q62]
def zeC {J:Type*} [Fintype J] {p:ℕ} [Fact p.Prime]
  (E:Finset ((Unit⊕J)×(Unit⊕J))) (y:J→ZMod p):ℝ :=
 ∏i,∏j,if (Sum.inr i,Sum.inr j)∈E then zJ (y j-y i) else 1
lemma zoY {J : Type*} [Fintype J] {p : ℕ} [Fact p.Prime]
    (E : Finset ((Unit⊕J)×(Unit⊕J))) (y : J → ZMod p) : zeC E y≤1 := by
  unfold zeC
  apply Q2a
  · intro i _; apply prod_nonneg; intro j _; split <;> first | exact zcN _ | norm_num
  · intro i _; apply Q2a
    · intro j _; split <;> first | exact zcN _ | norm_num
    · intro j _; split <;> first | exact zep _ | norm_num
lemma zoZ {V X:Type*} [DecidableEq V] (v:V)
  (x:Unit→X) (y:{w:V // w≠v}→X) :
  ((Equiv.funSplitAt v X).symm (x (),y))∘zco v=Sum.elim x y:=by
 funext i
 cases i with
 | inl i=>cases i; simp [Equiv.funSplitAt,Equiv.piSplitAt,zco]
 | inr i=>simp [Equiv.funSplitAt,Equiv.piSplitAt,zco,i.property]
lemma zpa {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} [Fact p.Prime] (E : Finset (V×V)) (hE : ∀u∈E, (u.2,u.1)∉E)
    (hl : ∀v, (v,v)∉E) (v : V) (x : Unit → ZMod p) (y : {w : V // w≠v} → ZMod p) :
    zaq E ((Equiv.funSplitAt v (ZMod p)).symm (x (),y))=
      zeC (zbi (zco v) E) y*
        zL (zdl (zbi (zco v) E))
          (zdB (zbi (zco v) E)) x y := by
  rw [← zfi (zco v) E ((Equiv.funSplitAt v (ZMod p)).symm (x (),y)),
    zoZ]
  apply zoS
  · exact zit (zco v) E hE
  · intro h
    exact hl v ((zoX (zco v) E _).mp h)
lemma zpb {J:Type*} [Fintype J] [DecidableEq J]
  {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (E:Finset (Unit×J)) (dir:Unit→J→Bool)
  (L:(J→ZMod p)→ℝ) (hL:∀y,L y≤1)
  (f:ZMod p→ℝ) (hf:(𝔼 x,f x)=0) :
  zB (fun x y=>L y*zL E dir (fun _=>x) y) f ≤
   ((2/(1/2:ℝ)^E.card+4/((1/2:ℝ)^E.card)^2)*
   ((32*E.card:ℝ)^((1:ℝ)/4))^2)*(p:ℝ)^(-(1:ℝ)/4)*(𝔼 x,f x^2):=by
 have hex (g:ZMod p→ℝ):(𝔼 x:Unit→ZMod p,g (x ()))=𝔼 x,g x :=
  Q2 (Equiv.funUnique Unit (ZMod p)) _ _ (fun _=>rfl)
 have hfun (x:Unit→ZMod p):(fun _:Unit=>x ())=x:=by ext i; cases i; rfl
 have hh:=zoO hp E dir L hL (fun x=>f (x ())) (by rw [hex,hf])
 have hpow:((p:ℝ)^(-(1:ℝ)/8))^2=(p:ℝ)^(-(1:ℝ)/4):=by
  rw [← Q3f,← Q49 (Q0 p)]
  congr 1; norm_num
 have hid:=zis (Equiv.funUnique Unit (ZMod p))
  (Equiv.refl (J→ZMod p)) (fun x y=>L y*zL E dir (fun _=>x) y) f
 simp only [Equiv.funUnique_apply,Equiv.refl_apply,hfun] at hid
 rw [← hid]
 have hx:(𝔼 x:Unit→ZMod p,f (x ())^2)=𝔼 x,f x^2:=hex (fun x=>f x^2)
 simpa only [hx,Q3c,hpow,Qd] using hh
lemma zpc {V:Type*} [Fintype V] [DecidableEq V]
  {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (E:Finset (V×V)) (hE:∀u∈E,(u.2,u.1)∉E)
  (hl:∀v,(v,v)∉E) (v:V) (f:ZMod p→ℝ) (hf:(𝔼 x,f x)=0) :
  zB (fun x y=>zaq E ((Equiv.funSplitAt v (ZMod p)).symm (x,y))) f ≤
   zdm E v*(p:ℝ)^(-(1:ℝ)/4)*(𝔼 x,f x^2):=by
 classical
 let E':=zbi (zco v) E
 have hd (x:ZMod p) (y:{w:V // w≠v}→ZMod p) :
   zaq E ((Equiv.funSplitAt v (ZMod p)).symm (x,y))=
    zeC E' y*zL (zdl E') (zdB E') (fun _=>x) y :=
  zpa E hE hl v (fun _=>x) y
 simp only [hd]
 exact zpb hp (zdl E') (zdB E')
  (zeC E') (zoY E') f hf
lemma zpd {p:ℕ} [Fact p.Prime] (hp:p≠2)
  (v:za) (f:ZMod p→ℝ) (hf:(𝔼 x,f x)=0) :
  zB (zH (zbC ∅) (Equiv.funSplitAt v (ZMod p))) f ≤
   zdm zbN v*(p:ℝ)^(-(1:ℝ)/4)*(𝔼 x,f x^2):=by
 have he x y:zH (zbC (p:=p) ∅) (Equiv.funSplitAt v (ZMod p)) x y=
   zaq zbN ((Equiv.funSplitAt v (ZMod p)).symm (x,y)) :=
  zoQ (zbC ∅) _ (zaq zbN)
   (zoW) x y
 rw [show zH (zbC (p:=p) ∅) (Equiv.funSplitAt v (ZMod p))=
   (fun x y=>zaq zbN ((Equiv.funSplitAt v (ZMod p)).symm (x,y)))
  from funext fun x=>funext fun y=>he x y]
 exact zpc hp zbN zoU
  zoV v f hf
lemma ziu {p:ℕ} [Fact p.Prime]
  (S:Finset (Fin zc)) (v:za) (f:ZMod p→ℝ) :
  zM S (fun z=>f (z v))=zM (p:=p) S (fun _=>1)*(𝔼 x,f x):=by
 apply zfY (zbC S) _ v f
 intro a F
 change zM S (fun z=>F (fun v=>z v+a))=zM S F
 simpa only [Q97,Q2c] using zfX S 1 a Q5d F
lemma zpe {p:ℕ} [Fact p.Prime]
  (S:Finset (Fin zc)) (v:za) (f:ZMod p→ℝ) :
  zB (zH (zbC S) (Equiv.funSplitAt v (ZMod p))) f ≤
   zM (p:=p) S (fun _=>1)*(𝔼 x,f x^2):=by
 apply zoH _ f
  (zeB (zbC S) _ (zdw S))
 intro x
 apply zir
 intro g
 exact ziu S v g
lemma ziv {Ω X Y:Type*} [Fintype Ω] [DecidableEq Ω]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (e:Ω≃X×Y) (c:ℝ) :
  zH (c•L) e=fun x y=>c*zH L e x y:=by
 funext x y
 simp only [zH,zy,Q4b,Q16]
 ring
lemma zpf {Ω X Y I:Type*} [Fintype Ω] [DecidableEq Ω]
  (L:I→(Ω→ℝ) →ₗ[ℝ] ℝ) (e:Ω≃X×Y) (s:Finset I) :
  zH (∑i∈s,L i) e=fun x y=>∑i∈s,zH (L i) e x y:=by
 funext x y
 simp only [zH,zy,LinearMap.sum_apply,mul_sum]
lemma zpg {X Y I:Type*} [Fintype X] [Fintype Y]
  (s:Finset I) (W:I→X→Y→ℝ) (f:X→ℝ)
  (hW:∀i∈s,∀x y,0≤W i x y) :
  zB (fun x y=>∑i∈s,W i x y) f ≤
   ∑i∈s,zB (W i) f:=by
 classical
 induction s using Qe with
 | empty=>simp [zB]
 | @insert i s hi ih =>
  simp only [sum_insert hi]
  exact (zoJ _ _ f (hW i (mem_insert_self _ _))
   (fun x y=>sum_nonneg fun j hj=>hW j (mem_insert_of_mem hj) x y)).trans
   (add_le_add_right (ih fun j hj=>hW j (mem_insert_of_mem hj)) _)
def zaX {p:ℕ} [Fact p.Prime]
  (D:Finset (Finset (Fin zc))):((za→ZMod p)→ℝ) →ₗ[ℝ] ℝ :=
 ∑S∈D,zaW p S•zbC S
lemma zdC {p:ℕ} [Fact p.Prime]
  (D:Finset (Finset (Fin zc))) (F:(za→ZMod p)→ℝ) :
  zaX D F=∑S∈D,zaW p S*zM S F:=by
 simp only [zaX,LinearMap.sum_apply,Q4b,Q16]
 rfl
lemma zgd {p:ℕ} [Fact p.Prime]
  (D:Finset (Finset (Fin zc))) (F:(za→ZMod p)→ℝ)
  (hF:∀z,0≤F z):0≤zaX D F:=by
 rw [zdC]
 exact sum_nonneg fun S _=>mul_nonneg (zdh p S)
  (zdw S F hF)
lemma zdR {p:ℕ} [Fact p.Prime]
  (hp:zG≤(p:ℝ)) (D:Finset (Finset (Fin zc))) (hD:∅∈D) :
  zdj≤zaX (p:=p) D (fun _=>1):=by
 refine (zib hp).trans ?_
 rw [zdC]
 have h:=single_le_sum (s:=D) (fun S _=>mul_nonneg (zdh p S)
  (zdw (p:=p) S (fun _=>1) (fun _=>by norm_num))) hD
 simpa [zaW] using h
lemma zph {p:ℕ} [Fact p.Prime]
  (D:Finset (Finset (Fin zc))) (v:za) (f:ZMod p→ℝ) :
  zaX D (fun z=>f (z v))=zaX (p:=p) D (fun _=>1)*(𝔼 x,f x):=by
 simp only [zdC,ziu,sum_mul,Qd]
def zcf {p:ℕ} [Fact p.Prime]
  (D:Finset (Finset (Fin zc))):((za→ZMod p)→ℝ) →ₗ[ℝ] ℝ :=
 (zaX (p:=p) D (fun _=>1))⁻¹•zaX D
lemma zpi {p:ℕ} [Fact p.Prime]
  (hp:zG≤(p:ℝ)) (D:Finset (Finset (Fin zc))) (hD:∅∈D) :
  zcf (p:=p) D (fun _=>1)=1:=by
 have hm:=Q64 zcn (zdR hp D hD)
 simp only [zcf,Q4b,Q16,inv_mul_cancel₀ hm.ne']
lemma zpj {p:ℕ} [Fact p.Prime]
  (D:Finset (Finset (Fin zc))) (F:(za→ZMod p)→ℝ)
  (hF:∀z,0≤F z):0≤zcf D F :=
 mul_nonneg (inv_nonneg.mpr (zgd D _ (fun _=>by norm_num)))
  (zgd D F hF)
lemma zpk {p:ℕ} [Fact p.Prime]
  (hp:zG≤(p:ℝ)) (D:Finset (Finset (Fin zc))) (hD:∅∈D)
  (v:za) (f:ZMod p→ℝ) :
  zcf D (fun z=>f (z v))=𝔼 x,f x:=by
 have hm:=Q64 zcn (zdR hp D hD)
 simp only [zcf,Q4b,Q16,zph,
  ← Qd,inv_mul_cancel₀ hm.ne',Q2c]
lemma zpl {p:ℕ} [Fact p.Prime]
  (S:Finset (Fin zc)) (hS:S≠∅) :
  zaW p S≤(p:ℝ)^(-(1:ℝ)/16):=by
 apply Q5 (by exact_mod_cast (Q8:p.Prime).one_lt.le)
 have hc:(1:ℝ)≤S.card:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS).card_ne_zero
 linarith
lemma zpm {I:Type*} [Fintype I] (f:I→ℝ)
  (hf:∀i,0≤f i) (i:I):f i≤∑j,f j :=
 single_le_sum (fun j _=>hf j) (mem_univ i)
def zdS:ℝ :=
 (∑v:za,zdm zbN v)+
  ((univ:Finset (Finset (Fin zc))).card:ℝ)*zaN
lemma ziw:0≤zdS:=by
 apply Q6c (sum_nonneg fun v _=>zfq _ _)
 exact mul_nonneg (Q0 _) zdL.le
lemma zpn (p:ℕ):zaW p ∅=1:=by
 simp only [zaW,card_empty,Q61,neg_zero,zero_div,Real.rpow_zero]
lemma zpo {p : ℕ} [Fact p.Prime] (hp : p≠2)
    (v : za) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zaW p ∅*zB (zH (zbC (p := p) ∅)
      (Equiv.funSplitAt v (ZMod p))) f ≤
      ((∑v : za, zdm zbN v)+zaN)*
        (p : ℝ)^(-(1:ℝ)/16)*(𝔼 x, f x^2) := by
  have hf2 : 0≤𝔼 x, f x^2 := expect_nonneg fun x _ => Q7 _
  rw [zpn, Q2c]
  refine (zpd hp v f hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ hf2
  apply mul_le_mul _ _ (Qb (Q0 p) _)
    (Q6c (sum_nonneg fun v _ => zfq _ _) zdL.le)
  · exact (zpm (zdm zbN)
      (zfq zbN) v).trans
      (Q43 zdL.le)
  · exact Q5
      (by exact_mod_cast (Q8 : p.Prime).one_lt.le) (by norm_num)
lemma zpp {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc)) (hs:S≠∅)
  (hS:S.card≤zx+1) (v:za) (f:ZMod p→ℝ) :
  zaW p S*zB (zH (zbC (p:=p) S)
   (Equiv.funSplitAt v (ZMod p))) f≤zaN*(p:ℝ)^(-(1:ℝ)/16)*(𝔼 x,f x^2):=by
 have hf2:0≤𝔼 x,f x^2:=expect_nonneg fun x _=>Q7 _
 have hR:0≤(p:ℝ)^(-(1:ℝ)/16):=Qb (Q0 _) _
 refine (mul_le_mul_of_nonneg_left (zpe S v f)
  (zdh p S)).trans ?_
 rw [← Qd]
 apply mul_le_mul_of_nonneg_right _ hf2
 rw [Q11 zaN]
 exact mul_le_mul (zpl S hs) (zhJ S hS)
  (zdw S _ (fun _=>by norm_num)) hR
lemma zpq {p : ℕ} [Fact p.Prime] (hp : p≠2)
    (D : Finset (Finset (Fin zc))) (hD : ∀S∈D, S.card≤zx+1)
    (v : za) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (zH (zaX D) (Equiv.funSplitAt v (ZMod p))) f ≤
      zdS*(p : ℝ)^(-(1:ℝ)/16)*(𝔼 x, f x^2) := by
  let R := (p : ℝ)^(-(1:ℝ)/16)
  let A := ∑v : za, zdm zbN v
  let W := fun S => zH (zbC (p := p) S) (Equiv.funSplitAt v (ZMod p))
  have hR : 0≤R := Qb (Q0 _) _
  have hA : 0≤A := sum_nonneg fun v _ => zfq _ _
  have hf2 : 0≤𝔼 x, f x^2 := expect_nonneg fun x _ => Q7 _
  have hterm (S) (hS : S∈D) : zaW p S*zB (W S) f≤
      ((if S=∅ then A else 0)+zaN)*R*(𝔼 x, f x^2) := by
    by_cases hs : S=∅
    · subst S
      rw [if_pos rfl]
      exact zpo hp v f hf
    · rw [if_neg hs, zero_add]
      exact zpp S hs (hD S hS) v f
  have hsum : (∑S∈D, ((if S=∅ then A else 0)+zaN))≤zdS := by
    rw [sum_add_distrib, sum_ite_eq', sum_const, Qc]
    apply Q21
    · by_cases hd : (∅ : Finset (Fin zc))∈D
      · rw [if_pos hd]
      · rw [if_neg hd]; exact hA
    · apply mul_le_mul_of_nonneg_right _ zdL.le
      exact_mod_cast card_le_card (subset_univ D)
  unfold zaX
  rw [zpf]
  simp only [ziv]
  refine (zpg D (fun S x y => zaW p S*W S x y) f
    (fun S _ x y => mul_nonneg (zdh p S)
      (zeB _ _ (zdw S) x y))).trans ?_
  simp only [zio]
  calc
    _ ≤ ∑S∈D, ((if S=∅ then A else 0)+zaN)*R*(𝔼 x, f x^2) := sum_le_sum hterm
    _ = (∑S∈D, ((if S=∅ then A else 0)+zaN))*R*(𝔼 x, f x^2) := by rw [sum_mul, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hR) hf2
def zge:ℝ:=zdS/zdj
def zaQ:ℝ :=
 max zG (max 3 (zge^32))
lemma zpr {C p:ℝ} (hC:0≤C) (hp:0<p) (h:C^32≤p) :
  C*p^(-(1:ℝ)/16)≤p^(-(1:ℝ)/32):=by
 have hh:=Q86 (Q32 hC 32) h (by norm_num:0≤(1:ℝ)/32)
 have he:(C^32)^((1:ℝ)/32)=C:=by
  rw [← Q3f,← Q49 hC]
  norm_num
 rw [he] at hh
 have hmul:=mul_le_mul_of_nonneg_right hh (Qb hp.le (-(1:ℝ)/16))
 rw [← Qf hp] at hmul
 norm_num only [show (1:ℝ)/32+-(1:ℝ)/16=-(1:ℝ)/32 by norm_num] at hmul
 simpa only [neg_div] using hmul
lemma zix {p:ℕ} [Fact p.Prime]
  (hp:zaQ≤(p:ℝ))
  (D:Finset (Finset (Fin zc))) (hD0:∅∈D)
  (hD:∀S∈D,S.card≤zx+1) (v:za) (f:ZMod p→ℝ) (hf:(𝔼 x,f x)=0) :
  zB (zH (zcf D) (Equiv.funSplitAt v (ZMod p))) f ≤
   (p:ℝ)^(-(1:ℝ)/32)*(𝔼 x,f x^2):=by
 have hm:=Q64 zcn
  (zdR ((Q4e _ _).trans hp) D hD0)
 have hp3:(3:ℝ)≤p:=(Q4e _ _).trans ((Q83 _ _).trans hp)
 have hp2:p≠2:=by intro h; subst p; norm_num at hp3
 have hf2:0≤𝔼 x,f x^2:=expect_nonneg fun x _=>Q7 _
 rw [zcf,ziv,zio]
 calc
  _≤(zaX D (fun _=>1))⁻¹*
    (zdS*(p:ℝ)^(-(1:ℝ)/16)*(𝔼 x,f x^2)) :=
   mul_le_mul_of_nonneg_left (zpq hp2 D hD v f hf) (inv_nonneg.mpr hm.le)
  _≤zdj⁻¹*
    (zdS*(p:ℝ)^(-(1:ℝ)/16)*(𝔼 x,f x^2)):=by
   apply mul_le_mul_of_nonneg_right
   · exact inv_anti₀ zcn (zdR ((Q4e _ _).trans hp) D hD0)
   · exact mul_nonneg (mul_nonneg ziw
     (Qb (Q0 _) _)) hf2
  _=(zge*(p:ℝ)^(-(1:ℝ)/16))*(𝔼 x,f x^2):=by unfold zge; ring
  _≤_:=mul_le_mul_of_nonneg_right (zpr
   (Q58 ziw zcn.le)
   (Nat.cast_pos.mpr (Q8:p.Prime).pos)
   ((Q83 _ _).trans ((Q83 _ _).trans hp))) hf2
lemma zgf {Ω I:Type*} [Fintype I]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (F:I→Ω→ℝ) :
  L (fun z=>𝔼 i,F i z)=𝔼 i,L (F i):=by
 rw [show (fun z=>𝔼 i,F i z)=(𝔼 i,F i) from (funext fun z =>
  (expect_apply univ F z).symm)]
 exact map_expect (L.restrictScalars ℚ≥0) F univ
def zcD {F:Type*} [Field F] [Fintype F] [DecidableEq F]
 (g:F→F→ℝ):ℝ:=𝔼 q:Fˣ,𝔼 x,g x (x+(q:F)^2)
lemma zps {F:Type*} [Field F] [Fintype F] [DecidableEq F]
  (g:F→F→ℝ) (x y:F) (hxy:y-x≠0∧IsSquare (y-x)) :
  (𝔼 q:Fˣ,𝔼 a:F,g ((q:F)^2*x+a) ((q:F)^2*y+a))=zcD g:=by
 classical
 obtain ⟨r,hr⟩:=hxy.2
 have hr0:r≠0:=by intro hz; simp [hz] at hr; exact hxy.1 hr
 have h1 (q:Fˣ):(𝔼 a:F,g ((q:F)^2*x+a) ((q:F)^2*y+a))=
   𝔼 a:F,g a (a+((q:F)*r)^2):=by
  apply Q2 (Equiv.addLeft ((q:F)^2*x))
  intro a
  congr 1
  have h:y=x+r*r:=by linear_combination hr
  rw [h]
  simp only [Equiv.coe_addLeft]
  ring
 simp only [h1]
 unfold zcD
 apply Q2 (Equiv.mulRight (Units.mk0 r hr0))
 intro q
 simp only [Equiv.coe_mulRight,Units.val_mul,Units.val_mk0]
lemma zpt {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (hS : S.card≤zx) (k : ℕ)
    (F G : ZMod p → ZMod p → ℝ)
    (hFG : ∀x y, y-x≠0 ∧ IsSquare (y-x) → F x y=G x y) :
    zM S (fun z => F (z (zf k)) (z (zf (k+1))))=
      zM S (fun z => G (z (zf k)) (z (zf (k+1)))) := by
  unfold zM
  apply expect_congr rfl; intro Y _
  apply expect_congr rfl; intro j _
  by_cases hY : zaz S Y=0
  · rw [hY]; ring
  · dsimp only
    rw [hFG _ _ (zmQ S hS Y hY j k)]
lemma zpu {p:ℕ} [Fact p.Prime]
  (S:Finset (Fin zc)) (hS:S.card≤zx) (k:ℕ)
  (F:ZMod p→ZMod p→ℝ) :
  zM S (fun z=>F (z (zf k)) (z (zf (k+1))))=
   zM (p:=p) S (fun _=>1)*zcD F:=by
 have havg:zM S (fun z=>𝔼 q:(ZMod p)ˣ,𝔼 a:ZMod p,
   F ((q:ZMod p)^2*z (zf k)+a) ((q:ZMod p)^2*z (zf (k+1))+a))=
   zM S (fun z=>F (z (zf k)) (z (zf (k+1)))):=by
  change zbC S (fun z=>𝔼 q:(ZMod p)ˣ,𝔼 a:ZMod p,
   F ((q:ZMod p)^2*z (zf k)+a) ((q:ZMod p)^2*z (zf (k+1))+a))=_
  rw [zgf]
  simp_rw [zgf]
  have hi (q:(ZMod p)ˣ) (a:ZMod p):zbC S
    (fun z=>F ((q:ZMod p)^2*z (zf k)+a) ((q:ZMod p)^2*z (zf (k+1))+a))=
    zM S (fun z=>F (z (zf k)) (z (zf (k+1)))) :=
   zfX S (q:ZMod p) a q.ne_zero
    (fun z=>F (z (zf k)) (z (zf (k+1))))
  simp only [hi,Q1]
 rw [← havg]
 have he:=zpt S hS k
  (fun x y=>𝔼 q:(ZMod p)ˣ,𝔼 a:ZMod p,F ((q:ZMod p)^2*x+a) ((q:ZMod p)^2*y+a))
  (fun _ _=>zcD F) (fun x y h=>zps F x y h)
 exact he.trans (by
  change zbC S (fun _=>zcD F)=_
  have hc:(fun _:za→ZMod p=>zcD F)=zcD F•(fun _=>(1:ℝ)):=by
   ext; simp
  rw [hc,Q9a,Q16]
  exact Q11 _ _)
lemma zpv {I X:Type*} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  (i:I) (f:X→ℝ):(𝔼 Y:I→X,f (Y i))=𝔼 x,f x:=by
 have h:=Q2 (Equiv.funSplitAt i X) (fun Y=>f (Y i))
  (fun z=>f z.1) (fun _=>rfl)
 rw [h,← univ_product_univ,expect_product]
 simp only [Q1]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zpw {I X:Type*} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  (i j:I) (hij:i≠j) (f:X→X→ℝ) :
  (𝔼 Y:I→X,f (Y i) (Y j))=𝔼 x,𝔼 y,f x y:=by
 let j':{k:I // k≠i}:=⟨j,hij.symm⟩
 have h:=Q2 (Equiv.funSplitAt i X) (fun Y=>f (Y i) (Y j))
  (fun z=>f z.1 (z.2 j')) (fun _=>rfl)
 rw [h,← univ_product_univ,expect_product]
 apply expect_congr rfl; intro x _
 exact zpv j' (f x)
def zbV (n:ℕ):Finset (Finset (Fin zc)) :=
 univ.filter (fun S=>S.card≤n)
lemma zfr {n:ℕ} {S:Finset (Fin zc)}:S∈zbV n↔S.card≤n:=by
 simp only [zbV,mem_filter,mem_univ,Q62]
lemma zdT (n:ℕ):∅∈zbV n :=
 zfr.mpr (by simp only [card_empty,Q7f])
def zac {p:ℕ} [Fact p.Prime] :
 ((za→ZMod p)→ℝ) →ₗ[ℝ] ℝ:=zcf (zbV zx)
lemma zpB {p:ℕ} [Fact p.Prime]
  (hp:zG≤(p:ℝ)) (k:ℕ) (F:ZMod p→ZMod p→ℝ) :
  zac (fun z=>F (z (zf k)) (z (zf (k+1))))=zcD F:=by
 have hs:zaX (zbV zx)
   (fun z=>F (z (zf k)) (z (zf (k+1))))=
   zaX (p:=p) (zbV zx) (fun _=>1)*zcD F:=by
  simp only [zdC,sum_mul]
  apply sum_congr rfl
  intro S hS
  rw [zpu S (zfr.mp hS),Qd]
 have hm:=Q64 zcn
  (zdR hp (zbV zx) (zdT _))
 simp only [zac,zcf,Q4b,Q16,hs,← Qd,
  inv_mul_cancel₀ hm.ne',Q2c]
lemma zpC {p:ℕ} [Fact p.Prime]
  (hp:zG≤(p:ℝ)):zac (p:=p) (fun _=>1)=1 :=
 zpi hp _ (zdT _)
lemma zeD {p:ℕ} [Fact p.Prime]
  (F:(za→ZMod p)→ℝ) (hF:∀z,0≤F z):0≤zac F :=
 zpj _ F hF
lemma zgh {p:ℕ} [Fact p.Prime]
  (hp:zG≤(p:ℝ)) (v:za) (f:ZMod p→ℝ) :
  zac (fun z=>f (z v))=𝔼 x,f x :=
 zpk hp _ (zdT _) v f
lemma zpD {p:ℕ} [Fact p.Prime]
  (hp:zaQ≤(p:ℝ)) (v:za) (f:ZMod p→ℝ) (hf:(𝔼 x,f x)=0) :
  zB (zH zac (Equiv.funSplitAt v (ZMod p))) f ≤
   (p:ℝ)^(-(1:ℝ)/32)*(𝔼 x,f x^2) :=
 zix hp _ (zdT _)
  (fun _S hS=>(zfr.mp hS).trans (Nat.le_succ _)) v f hf
end SquareDifference
namespace SquareDifference
open Finset
def zar {X:Type*} [Fintype X]
  (K:Matrix X X ℝ) (f g:X→ℝ):ℝ :=
 𝔼 x,𝔼 y,f x*K x y*g y
def zbD {X Y:Type*} [Fintype X] [Fintype Y]
  (W:X→Y→ℝ):Matrix X X ℝ :=
 fun x x'=>𝔼 y,W x y*W x' y/(𝔼 z,W z y)
lemma zeE {X Y:Type*} [Fintype X] [Fintype Y]
  (W:X→Y→ℝ) (f:X→ℝ) :
  zar (zbD W) f f=zB W f:=by
 unfold zar zbD zB
 simp only [mul_expect,expect_mul]
 have hc:(𝔼 x,𝔼 x',𝔼 y,f x*(W x y*W x' y/(𝔼 z,W z y))*f x') =
   (𝔼 x,𝔼 y,𝔼 x',f x*(W x y*W x' y/(𝔼 z,W z y))*f x'):=by
  apply expect_congr rfl
  intro x _
  rw [expect_comm]
 rw [hc,expect_comm]
 apply expect_congr rfl
 intro y _
 calc
  _=(𝔼 x,f x*W x y)*(𝔼 x',f x'*W x' y)/(𝔼 z,W z y):=by
   simp only [mul_expect,expect_mul,expect_div]
   apply expect_congr rfl
   intro x _
   apply expect_congr rfl
   intro x' _
   ring
  _=_:=by ring
lemma zfs {X Y:Type*} [Fintype X] [Fintype Y]
  (W:X→Y→ℝ) (x x':X):zbD W x x'=zbD W x' x:=by
 unfold zbD
 simp only [Q11 (W x _) (W x' _)]
lemma zpF {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hrow : ∀ x, (𝔼 y, W x y)=1) (x : X) :
    (𝔼 x', zbD W x x')=1 := by
  unfold zbD
  rw [expect_comm]
  have he (y : Y) : (𝔼 x', W x y*W x' y/(𝔼 z, W z y))=W x y := by
    by_cases ha : (𝔼 z, W z y)=0
    · have hz := (Finset.expect_eq_zero_iff_of_nonneg (fun z _ => hW z y)).mp ha x (mem_univ _)
      simp [hz]
    · simp only [← expect_div, ← mul_expect]
      field_simp
  simp only [he, hrow]
lemma zgj {X : Type*} [Fintype X] [Nonempty X]
    (K : Matrix X X ℝ) (hs : ∀ x y, K x y=K y x) :
    Matrix.PosSemidef K ↔ ∀ f, 0 ≤ zar K f f := by
  have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Q77
  have he (f : X → ℝ) : zar K f f =
      (dotProduct (star f) (Matrix.mulVec K f))/(Fintype.card X : ℝ)^2 := by
    unfold zar
    simp only [expect_eq_sum_div_card, card_univ, dotProduct, Matrix.mulVec,
      Pi.star_apply, star_trivial, mul_sum, Qd]
    rw [← sum_div]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h f
    rw [he]
    exact Q58 (h.2 f) (Q7 _)
  · intro h
    constructor
    · ext x y
      exact hs y x
    · intro f
      have hp := h f
      rw [he] at hp
      have hh := mul_nonneg hp (le_of_lt (Q89 hn))
      simpa only [div_mul_cancel₀ _ (ne_of_gt (Q89 hn))] using hh
lemma zpG {X Y:Type*} [Fintype X] [Nonempty X] [Fintype Y]
  (W:X→Y→ℝ) (hW:∀ x y,0≤W x y) :
  Matrix.PosSemidef (zbD W):=by
 apply (zgj _ (zfs W)).mpr
 intro f
 rw [zeE]
 exact zin W f hW
lemma zpH {X:Type*} [Fintype X] (K:Matrix X X ℝ)
  (hs:∀ x y,K x y=K y x) (f g:X→ℝ) :
  zar K f g=zar K g f:=by
 unfold zar
 rw [expect_comm]
 apply expect_congr rfl
 intro x _
 apply expect_congr rfl
 intro y _
 rw [hs y x]
 ring
lemma ziD {X:Type*} [Fintype X]
  (K:Matrix X X ℝ) (hrow:∀ x,(𝔼 y,K x y)=1)
  (f:X→ℝ) (c:ℝ):zar K f (fun _=>c)=c*(𝔼 x,f x):=by
 unfold zar
 simp only [← expect_mul,← mul_expect,hrow,Q10]
 ring
lemma zpI {X:Type*} [Fintype X] [Nonempty X]
  (K:Matrix X X ℝ) (hs:∀ x y,K x y=K y x)
  (hrow:∀ x,(𝔼 y,K x y)=1) (f:X→ℝ) :
  zar K (fun x=>f x-(𝔼 z,f z)) (fun x=>f x-(𝔼 z,f z)) =
   zar K f f-(𝔼 z,f z)^2:=by
 let c:=𝔼 z,f z
 have he:zar K (fun x=>f x-c) (fun x=>f x-c) =
   zar K f f-zar K f (fun _=>c)-
   zar K (fun _=>c) f+zar K (fun _=>c) (fun _=>c):=by
  unfold zar
  simp only [Q96,Q8c,expect_sub_distrib]
  ring
 rw [he,zpH K hs (fun _=>c) f,
  ziD K hrow,ziD K hrow,
  Q1]
 dsimp only [c]
 ring
def zbw {X:Type*} [Fintype X] [DecidableEq X]
  (δ:ℝ):Matrix X X ℝ :=
 fun x y=>1-δ^2+δ^2*(Fintype.card X:ℝ)*(if x=y then 1 else 0)
lemma zpJ {X:Type*} [Fintype X] [Nonempty X] [DecidableEq X]
  (δ:ℝ) (f:X→ℝ) :
  zar (zbw δ) f f=(𝔼 x,f x)^2+
   δ^2*((𝔼 x,f x^2)-(𝔼 x,f x)^2):=by
 have hn:(Fintype.card X:ℝ)≠0:=Nat.cast_ne_zero.mpr Q14
 have he (x:X):(𝔼 y,(if x=y then (1:ℝ) else 0)*f y)=
   f x/(Fintype.card X:ℝ):=by
  simp [expect_eq_sum_div_card]
 have he' (x:X):(𝔼 y,f x*zbw δ x y*f y) =
   (1-δ^2)*f x*(𝔼 y,f y)+δ^2*f x^2:=by
  unfold zbw
  simp only [Qa3,add_mul,expect_add_distrib,Qd,← mul_expect,he]
  field_simp
 unfold zar
 simp only [he',expect_add_distrib,← expect_mul,← mul_expect]
 ring
lemma zpK {X:Type*} [Fintype X] [Nonempty X] (f:X→ℝ) :
  (𝔼 x,(f x-(𝔼 y,f y))^2)=(𝔼 x,f x^2)-(𝔼 x,f x)^2:=by
 simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← mul_expect,
  ← expect_mul,Q1]
 ring
lemma zpL {X Y:Type*}
  [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
  (W:X→Y→ℝ) (hW:∀ x y,0≤W x y)
  (hrow:∀ x,(𝔼 y,W x y)=1) (δ:ℝ)
  (hmix:∀ f:X→ℝ,(𝔼 x,f x)=0 →
   zB W f≤δ^2*(𝔼 x,f x^2)) :
  Matrix.PosSemidef (fun x y=>zbw δ x y-zbD W x y):=by
 apply (zgj _ (by
  intro x y
  simp only [zbw,zfs W x y,eq_comm])).mpr
 intro f
 have hm:=hmix (fun x=>f x-(𝔼 z,f z)) (by
  simp only [expect_sub_distrib,Q1,Q87])
 rw [← zeE,zpI _ (zfs W)
  (zpF W hW hrow),zpK] at hm
 have he:zar (fun x y=>zbw δ x y-zbD W x y) f f =
   zar (zbw δ) f f-zar (zbD W) f f:=by
  unfold zar
  simp only [Q8c,Q96,expect_sub_distrib]
 rw [he,zpJ,zeE]
 rw [zeE] at hm
 linarith
lemma zpM {J I:Type*} [Fintype J] [Fintype I]
  (A B:J→Matrix I I ℝ) (hA:∀ j,(A j).PosSemidef)
  (hD:∀ j,(B j-A j).PosSemidef) :
  Matrix.PosSemidef (fun x y=>(∏ j,B j x y)-(∏ j,A j x y)):=by
 classical
 have hB j:(B j).PosSemidef:=by
  have hh:=(hD j).add (hA j)
  simpa only [sub_add_cancel] using hh
 have hprod (s:Finset J):Matrix.PosSemidef (fun x y=>∏ j∈s,A j x y):=by
  have hh:=zii (fun j:s=>A j) (fun j=>hA j)
  have he:(fun x y=>∏ j:s,A j x y)=(fun x y=>∏ j∈s,A j x y):=by
   funext x y
   exact prod_coe_sort s (fun j=>A j x y)
  rw [he] at hh
  exact hh
 have hd (s:Finset J) :
   Matrix.PosSemidef (fun x y=>(∏ j∈s,B j x y)-(∏ j∈s,A j x y)):=by
  induction s using Qe with
  | empty =>
   simp only [prod_empty,Q87]
   change (0:Matrix I I ℝ).PosSemidef
   exact Matrix.PosSemidef.zero
  | @insert j s hj ih =>
   have hh:=((hD j).hadamard (hprod s)).add ((hB j).hadamard ih)
   have he:((fun x y=>(∏ k∈insert j s,B k x y)-(∏ k∈insert j s,A k x y)):Matrix I I ℝ) =
     (B j-A j).hadamard (fun x y=>∏ k∈s,A k x y) +
     (B j).hadamard (fun x y=>(∏ k∈s,B k x y)-(∏ k∈s,A k x y)):=by
    ext x y
    simp only [prod_insert hj,Matrix.add_apply]
    change B j x y*(∏ k∈s,B k x y)-A j x y*(∏ k∈s,A k x y) =
     (B j x y-A j x y)*(∏ k∈s,A k x y)+
     B j x y*((∏ k∈s,B k x y)-(∏ k∈s,A k x y))
    ring
   rw [he]
   exact hh
 exact hd univ
lemma zpN {J : Type*} [Fintype J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (A B : ∀ j, Matrix (X j) (X j) ℝ) (hA : ∀ j, (A j).PosSemidef)
    (hD : ∀ j, (B j-A j).PosSemidef) :
    Matrix.PosSemidef (fun x y : ∀ j, X j =>
      (∏ j, B j (x j) (y j))-(∏ j, A j (x j) (y j))) := by
  classical
  apply zpM (fun j => (A j).submatrix (fun x : ∀ j, X j => x j) (fun x : ∀ j, X j => x j))
    (fun j => (B j).submatrix (fun x : ∀ j, X j => x j) (fun x : ∀ j, X j => x j))
  · intro j; exact (hA j).submatrix _
  · intro j
    exact (hD j).submatrix _
lemma zdU {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (j : J) (f : (∀ j, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, 𝔼 t : X j, f (Function.update x j t))=𝔼 x, f x := by
  let e : ((∀ j, X j) × X j) ≃ ((∀ j, X j) × X j) :=
    { toFun := fun a => (Function.update a.1 j a.2, a.1 j)
      invFun := fun a => (Function.update a.1 j a.2, a.1 j)
      left_inv := by rintro ⟨x,t⟩; simp
      right_inv := by rintro ⟨x,t⟩; simp }
  have he := Q2 e
    (fun a : (∀ j, X j) × X j => f (Function.update a.1 j a.2))
    (fun a : (∀ j, X j) × X j => f a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Q1] using he
def zdD {J:Type*} [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)]
  (K:∀ j,Matrix (X j) (X j) ℝ) (j:J)
  (f:(∀ j,X j)→ℝ) (x:∀ j,X j):ℝ :=
 𝔼 t:X j,K j (x j) t*f (Function.update x j t)
def patch {J:Type*} [DecidableEq J] {X:J→Type*}
 (s:Finset J) (x y:∀ j,X j) (j:J):X j:=if j∈s then y j else x j
lemma zgk {J:Type*} [DecidableEq J] {X:J→Type*} (x y:∀ j,X j) :
 patch ∅ x y=x:=by ext j; simp [patch]
lemma zgl {J:Type*} [Fintype J] [DecidableEq J]
 {X:J→Type*} (x y:∀ j,X j):patch univ x y=y:=by ext j; simp [patch]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
lemma zpO {J:Type*} [DecidableEq J] {X:J→Type*}
  (s:Finset J) (j:J) (_hj:j∉s) (x y:∀ j,X j) (t:X j) :
  patch (insert j s) x (Function.update y j t)=Function.update (patch s x y) j t:=by
 ext k
 by_cases hk:k=j
 · subst k; simp [patch]
 · simp [patch,hk]
def zcF {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)]
  (K:∀ j,Matrix (X j) (X j) ℝ) (s:Finset J)
  (f:(∀ j,X j)→ℝ) (x:∀ j,X j):ℝ :=
 𝔼 y:∀ j,X j,(∏ j∈s,K j (x j) (y j))*f (patch s x y)
lemma zpP {J:Type*} [Fintype J] [DecidableEq J]
 {X:J→Type*} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
 (K:∀ j,Matrix (X j) (X j) ℝ) (f:(∀ j,X j)→ℝ) (x:∀ j,X j) :
 zcF K ∅ f x=f x:=by simp [zcF,zgk]
lemma zpQ {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)]
  (K:∀ j,Matrix (X j) (X j) ℝ) (s:Finset J)
  (f:(∀ j,X j)→ℝ) (c:ℝ) (x:∀ j,X j) :
  zcF K s (fun y=>c*f y) x=c*zcF K s f x:=by
 simp only [zcF,Q41 _ c,← mul_expect]
lemma zpR {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
  (K:∀ j,Matrix (X j) (X j) ℝ) (s:Finset J) (j:J) (hj:j∉s)
  (f:(∀ j,X j)→ℝ) (x:∀ j,X j) :
  zcF K (insert j s) f x=zcF K s (zdD K j f) x:=by
 unfold zcF
 rw [← zdU j (fun y:∀ j,X j =>
  (∏ k∈insert j s,K k (x k) (y k))*f (patch (insert j s) x y))]
 apply expect_congr rfl
 intro y _
 unfold zdD
 rw [mul_expect]
 apply expect_congr rfl
 intro t _
 have hp:(∏ k∈s,K k (x k) (Function.update y j t k))=
   ∏ k∈s,K k (x k) (y k):=by
  apply prod_congr rfl
  intro k hk
  rw [Q2d (ne_of_mem_of_not_mem hk hj)]
 simp only [prod_insert hj,Q5c,hp,zpO s j hj,
  patch,if_neg hj]
 ring
lemma zpS {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
  (K:∀ j,Matrix (X j) (X j) ℝ) (lam:J→ℝ) (f:(∀ j,X j)→ℝ)
  (he:∀ j,zdD K j f=fun x=>lam j*f x) (s:Finset J) (x:∀ j,X j) :
  zcF K s f x=(∏ j∈s,lam j)*f x:=by
 induction s using Qe with
 | empty=>simp [zpP]
 | @insert j s hj ih =>
  rw [zpR K s j hj,he j,zpQ,ih,prod_insert hj,Qd]
lemma zpT {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
  (K:∀ j,Matrix (X j) (X j) ℝ) (lam:J→ℝ) (f:(∀ j,X j)→ℝ)
  (he:∀ j,zdD K j f=fun x=>lam j*f x) (x:∀ j,X j) :
  (𝔼 y,(∏ j,K j (x j) (y j))*f y)=(∏ j,lam j)*f x:=by
 simpa only [zcF,zgl] using zpS K lam f he univ x
def zak {J:Type*} [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] (U:Finset J)
  (f:(∀ j,X j)→ℝ):Prop :=
 (∀ j∈U,∀ x,(𝔼 t:X j,f (Function.update x j t))=0) ∧
 (∀ j∉U,∀ x t,f (Function.update x j t)=f x)
lemma zpU {J:Type*} [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
  [∀ j,DecidableEq (X j)] (d:J→ℝ) (j:J)
  (f:(∀ j,X j)→ℝ) (x:∀ j,X j) :
  zdD (fun j=>zbw (X:=X j) (d j)) j f x =
   (1-(d j)^2)*(𝔼 t,f (Function.update x j t))+(d j)^2*f x:=by
 have hn:(Fintype.card (X j):ℝ)≠0:=Nat.cast_ne_zero.mpr Q14
 have hh:(𝔼 t:X j,(if x j=t then (1:ℝ) else 0)*f (Function.update x j t))=
   f x/(Fintype.card (X j):ℝ):=by
  simp [expect_eq_sum_div_card]
 unfold zdD zbw
 simp only [add_mul,expect_add_distrib,← mul_expect,Qd,hh]
 field_simp
lemma zpV {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    [∀ j, DecidableEq (X j)] (d : J → ℝ) (U : Finset J)
    (f : (∀ j, X j) → ℝ) (hf : zak U f) (x : ∀ j, X j) :
    (𝔼 y, (∏ j, zbw (d j) (x j) (y j))*f y)=
      (∏ j∈U, (d j)^2)*f x := by
  have he j : zdD (fun j => zbw (X := X j) (d j)) j f =
      fun x => (if j∈U then (d j)^2 else 1)*f x := by
    funext x
    rw [zpU]
    by_cases hj : j∈U
    · rw [if_pos hj, hf.1 j hj x, mul_zero, zero_add]
    · simp only [if_neg hj, hf.2 j hj, Q1]
      ring
  have hh := zpT (fun j => zbw (X := X j) (d j))
    (fun j => if j∈U then (d j)^2 else 1) f he x
  simpa only [prod_ite_mem, univ_inter] using hh
lemma zpW {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    {U V : Finset J} (hUV : U≠V) (f g : (∀ j, X j) → ℝ)
    (hf : zak U f) (hg : zak V g) : (𝔼 x, f x*g x)=0 := by
  have hsep {U V : Finset J} (f g : (∀ j, X j) → ℝ)
      (hf : zak U f) (hg : zak V g) (j : J) (hju : j∈U) (hjv : j∉V) :
      (𝔼 x, f x*g x)=0 := by
    rw [← zdU j]
    simp only [hg.2 j hjv, ← expect_mul, hf.1 j hju, zero_mul, Q1]
  by_cases h : U⊆V
  · obtain ⟨j,hjv,hju⟩ := not_subset.mp (show ¬V⊆U from fun hh => hUV (Subset.antisymm h hh))
    simpa only [Q11] using hsep g f hg hf j hjv hju
  · obtain ⟨j,hju,hjv⟩ := not_subset.mp h
    exact hsep f g hf hg j hju hjv
lemma zpX {I X : Type*} [Fintype X] [DecidableEq I]
    (s : Finset I) (f : I → X → ℝ)
    (horth : ∀ i∈s, ∀ j∈s, i≠j → (𝔼 x, f i x*f j x)=0) :
    (𝔼 x, (∑ i∈s, f i x)^2)=∑ i∈s, (𝔼 x, f i x^2) := by
  simp only [Q7c, sum_mul, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · intro j hj hji
    exact horth j hj i hi hji
  · simp [hi]
lemma zpY {I X : Type*} [Fintype X] [DecidableEq I]
    (K : Matrix X X ℝ) (s : Finset I) (f : I → X → ℝ) (lam : I → ℝ)
    (heigen : ∀ i∈s, ∀ x, (𝔼 y, K x y*f i y)=lam i*f i x)
    (horth : ∀ i∈s, ∀ j∈s, i≠j → (𝔼 x, f i x*f j x)=0) :
    zar K (fun x => ∑ i∈s, f i x) (fun x => ∑ i∈s, f i x) =
      ∑ i∈s, lam i*(𝔼 x, f i x^2) := by
  have hm x : (𝔼 y, K x y*(∑ i∈s, f i y))=∑ i∈s, lam i*f i x := by
    rw [show (fun y => K x y*(∑ i∈s, f i y)) =
      (fun y => ∑ i∈s, K x y*f i y) from funext fun _ => mul_sum .., expect_sum_comm]
    exact sum_congr rfl fun i hi => heigen i hi x
  change (𝔼 x, 𝔼 y, (∑ i∈s, f i x)*K x y*(∑ i∈s, f i y))=_
  simp only [Qd, ← mul_expect, hm]
  simp only [sum_mul, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single j]
  · simp only [Q41 (f j _) (lam j), ← mul_expect, Q7c]
  · intro i hi hij
    simp only [Q41 (f i _) (lam j), ← mul_expect, horth i hi j hj hij, mul_zero]
  · simp [hj]
lemma zpZ {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
  [∀ j,DecidableEq (X j)] (d:J→ℝ) (s:Finset (Finset J))
  (f:Finset J→(∀ j,X j)→ℝ) (hf:∀ U∈s,zak U (f U))
  (a:ℝ) (ha:∀ U∈s,(∏ j∈U,(d j)^2)≤a) :
  zar (fun x y=>∏ j,zbw (d j) (x j) (y j))
   (fun x=>∑ U∈s,f U x) (fun x=>∑ U∈s,f U x) ≤
   a*(𝔼 x,(∑ U∈s,f U x)^2):=by
 have ho U hU V hV hUV:=zpW hUV (f U) (f V) (hf U hU) (hf V hV)
 rw [zpY _ s f (fun U=>∏ j∈U,(d j)^2)
  (fun U hU x=>zpV d U (f U) (hf U hU) x) ho,
  zpX s f ho,mul_sum]
 exact sum_le_sum fun U hU=>mul_le_mul_of_nonneg_right (ha U hU)
  (expect_nonneg fun _ _=>Q7 _)
lemma zdV {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] (f:∀ j,X j→ℝ) :
  (𝔼 x:∀ j,X j,∏ j,f j (x j))=∏ j,(𝔼 t:X j,f j t):=by
 simp only [expect_eq_sum_div_card,card_univ,prod_div_distrib,
  Q44,Q2e]
 rw [Q3a]
lemma zqa {J:Type*} [Fintype J] [DecidableEq J]
  {X Y:J→Type*} [∀ j,Fintype (X j)] [∀ j,Fintype (Y j)]
  (W:∀ j,X j→Y j→ℝ) :
  zbD (fun (x:∀ j,X j) (y:∀ j,Y j)=>∏ j,W j (x j) (y j)) =
   fun (x:∀ j,X j) (x':∀ j,X j)=>∏ j,zbD (W j) (x j) (x' j):=by
 funext x x'
 change (𝔼 y:∀ j,Y j,(∏ j,W j (x j) (y j))*(∏ j,W j (x' j) (y j))/
  (𝔼 z:∀ j,X j,∏ j,W j (z j) (y j))) =
  ∏ j,(𝔼 t:Y j,W j (x j) t*W j (x' j) t/(𝔼 z:X j,W j z t))
 have hd (y:∀ j,Y j):(𝔼 z:∀ j,X j,∏ j,W j (z j) (y j)) =
   ∏ j,(𝔼 z:X j,W j z (y j)):=zdV (fun j z=>W j z (y j))
 simp only [hd,← prod_mul_distrib,← prod_div_distrib]
 exact zdV (fun j t=>W j (x j) t*W j (x' j) t/(𝔼 z:X j,W j z t))
lemma zqb {J:Type*} [Fintype J] [DecidableEq J]
  {X Y:J→Type*} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
  [∀ j,DecidableEq (X j)] [∀ j,Fintype (Y j)]
  (W:∀ j,X j→Y j→ℝ) (hW:∀ j x y,0≤W j x y)
  (hrow:∀ j x,(𝔼 y,W j x y)=1) (d:J→ℝ)
  (hmix:∀ j,∀ f:X j→ℝ,(𝔼 x,f x)=0 →
   zB (W j) f≤(d j)^2*(𝔼 x,f x^2))
  (s:Finset (Finset J)) (f:Finset J→(∀ j,X j)→ℝ)
  (hf:∀ U∈s,zak U (f U)) (a:ℝ)
  (ha:∀ U∈s,(∏ j∈U,(d j)^2)≤a) :
  zB (fun (x:∀ j,X j) (y:∀ j,Y j)=>∏ j,W j (x j) (y j)) (fun x=>∑ U∈s,f U x) ≤
   a*(𝔼 x,(∑ U∈s,f U x)^2):=by
 have hd:=zpN
  (fun j=>zbD (W j)) (fun j=>zbw (X:=X j) (d j))
  (fun j=>zpG (W j) (hW j))
  (fun j=>zpL (W j) (hW j) (hrow j) (d j) (hmix j))
 let g:=fun x=>∑ U∈s,f U x
 have hd':0≤zar (fun x y =>
   (∏ j,zbw (d j) (x j) (y j))-
   (∏ j,zbD (W j) (x j) (y j))) g g:=by
  apply (zgj _ ?_).mp hd g
  intro x y
  simp only [zbw,eq_comm,zfs]
 have he:zar (fun x y =>
   (∏ j,zbw (d j) (x j) (y j))-
   (∏ j,zbD (W j) (x j) (y j))) g g =
   zar (fun x y=>∏ j,zbw (d j) (x j) (y j)) g g-
   zB (fun (x:∀ j,X j) (y:∀ j,Y j)=>∏ j,W j (x j) (y j)) g:=by
  rw [← zeE,zqa]
  unfold zar
  simp only [Q8c,Q96,expect_sub_distrib]
 rw [he] at hd'
 exact (sub_nonneg.mp hd').trans (zpZ d s f hf a ha)
end SquareDifference
namespace SquareDifference
open Finset
lemma zqc {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (hW : ∀x y,0≤W x y) (f : X → ℝ) (g : Y → ℝ) :
    (𝔼 x, 𝔼 y, W x y*f x*g y)^2≤
      zB W f*(𝔼 y, (𝔼 x, W x y)*g y^2) := by
  let A : Y → ℝ := fun y => 𝔼 x, W x y
  let B : Y → ℝ := fun y => 𝔼 x, f x*W x y
  have hA y : 0≤A y := expect_nonneg (fun x _ => hW x y)
  have hB y : A y=0 → B y=0 := by
    intro hz
    have hh := zeA f (fun x => W x y) (fun x => hW x y)
    change (B y)^2≤A y*(𝔼 x, f x^2*W x y) at hh
    rw [hz,zero_mul] at hh
    exact (sq_eq_zero_iff).mp (le_antisymm hh (Q7 _))
  have he y : (B y/Real.sqrt (A y))*(g y*Real.sqrt (A y))=B y*g y := by
    by_cases hz : A y=0
    · rw [hB y hz]; ring
    · have hs : Real.sqrt (A y)≠0 := (Real.sqrt_pos.mpr (Q42 (hA y) (Q7e hz))).ne'
      field_simp
  have hsq y : (B y/Real.sqrt (A y))^2=(B y)^2/A y := by
    rw [div_pow, Q30 (hA y)]
  have hsq' y : (g y*Real.sqrt (A y))^2=A y*g y^2 := by
    rw [Q3c, Q30 (hA y),Q11]
  have hh := expect_mul_sq_le_sq_mul_sq univ (fun y => B y/Real.sqrt (A y))
    (fun y => g y*Real.sqrt (A y))
  simp only [he,hsq,hsq'] at hh
  have hi : (𝔼 x, 𝔼 y, W x y*f x*g y)=𝔼 y, B y*g y := by
    rw [expect_comm]
    simp only [B,← expect_mul,Q11 (W _ _) (f _)]
  rw [hi]
  exact hh
lemma zqd {V:Type*} [Fintype V] [Nonempty V]
  (f:V→ℝ) (hf:∀v,0≤f v) :
  (∏v,f v)≤𝔼 v,(f v)^(Fintype.card V):=by
 have hc:(Fintype.card V:ℝ)≠0:=Nat.cast_ne_zero.mpr Q14
 have hi v:((f v)^(Fintype.card V))^((1:ℝ)/(Fintype.card V))=f v:=by
  rw [← Real.rpow_natCast_mul (hf v),mul_one_div_cancel hc,Q54]
 have h:=Real.geom_mean_le_arith_mean_weighted univ
  (fun _:V=>(1:ℝ)/(Fintype.card V)) (fun v=>(f v)^(Fintype.card V))
  (by intros; positivity) (by simp [hc]) (fun i _=>Q32 (hf i) _)
 simp only [hi] at h
 convert h using 1
 rw [expect_eq_sum_div_card,card_univ,Q31,sum_mul]
 apply sum_congr rfl
 intros
 ring
lemma zdW {Ω:Type*} (L:(Ω→ℝ) →ₗ[ℝ] ℝ)
  (hL:∀F,(∀z,0≤F z)→0≤L F) {f g:Ω→ℝ} (hfg:∀z,f z≤g z) :
  L f≤L g:=by
 have h:=hL (g-f) (fun z=>sub_nonneg.mpr (hfg z))
 rw [map_sub] at h
 exact sub_nonneg.mp h
lemma ziE {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀F,(∀z,0≤F z) → 0≤L F) (f : Ω → ℝ) : |L f|≤L (fun z => |f z|) := by
  rw [abs_le]
  constructor
  · have h := zdW L hL (f:=fun z => -|f z|) (g:=f) (fun z => neg_abs_le _)
    change L (-(fun z => |f z|))≤L f at h
    rwa [map_neg] at h
  · exact zdW L hL (fun z => le_abs_self _)
lemma zgm {Ω V:Type*} [Fintype V] [Nonempty V]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (hL:∀F,(∀z,0≤F z)→0≤L F)
  (f:V→Ω→ℝ) (M:ℝ)
  (hm:∀v,L (fun z=>|f v z|^(Fintype.card V))≤M) :
  |L (fun z=>∏v,f v z)|≤M:=by
 calc
  _≤L (fun z=>|∏v,f v z|):=ziE L hL _
  _≤L (fun z=>𝔼 v,|f v z|^(Fintype.card V)):=by
   apply zdW L hL
   intro z
   rw [abs_prod]
   exact zqd _ (fun v=>Q38 _)
  _=𝔼 v,L (fun z=>|f v z|^(Fintype.card V)):=by
   simp only [expect_eq_sum_div_card,card_univ]
   have he:(fun z=>(∑v,|f v z|^(Fintype.card V))/(Fintype.card V:ℝ))=
     (Fintype.card V:ℝ)⁻¹•∑v,(fun z=>|f v z|^(Fintype.card V)):=by
    funext z
    simp only [Q60,Q16,Q68]
    ring
   rw [he,Q9a,Q98]
   simp only [Q16]
   ring
  _≤M:=expect_le univ_nonempty (fun v _=>hm v)
end SquareDifference
namespace SquareDifference
open Finset
lemma ziF {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {X:J→Type*} [∀j,Fintype (X j)]
  [∀j,DecidableEq (X j)] (L:∀j,((V→X j)→ℝ) →ₗ[ℝ] ℝ)
  (z:V→∀j,X j):zy (zm L) z=∏j,zy (L j) (fun v=>z v j):=by
 unfold zy
 have he (w:V→∀j,X j):(if w=z then (1:ℝ) else 0)=
   ∏j,if (fun v=>w v j)=(fun v=>z v j) then 1 else 0:=by
  rw [zdP]
  congr 1
  apply propext
  constructor
  · intro h; subst w; simp
  · intro h; funext v j; exact congrFun (h j) v
 rw [show (fun w=>if w=z then (1:ℝ) else 0)=
   (fun w=>∏j,if (fun v=>w v j)=(fun v=>z v j) then 1 else 0) from funext he]
 exact zcS L (fun j w=>if w=(fun v=>z v j) then 1 else 0)
lemma zqe {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {X:J→Type*} [∀j,Fintype (X j)]
  [∀j,DecidableEq (X j)] (L:∀j,((V→X j)→ℝ) →ₗ[ℝ] ℝ)
  (v:V) (x:∀j,X j) (y:{w:V // w≠v}→∀j,X j) :
  zH (zm L) (Equiv.funSplitAt v _) x y=
   ∏j,zH (L j) (Equiv.funSplitAt v _) (x j) (fun w=>y w j):=by
 simp only [zH,ziF]
 have hc:(Fintype.card (V→∀j,X j):ℝ)=∏j,(Fintype.card (V→X j):ℝ):=by
  rw [Fintype.card_congr (Equiv.piComm (fun _ j=>X j)),Q44,Q2e]
 rw [hc,← prod_mul_distrib]
 apply prod_congr rfl
 intro j _
 congr 2
 funext w
 simp only [Equiv.funSplitAt_symm_apply]
 split_ifs <;> rfl
lemma zqf {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {X:J→Type*} [∀j,Fintype (X j)]
  [∀j,Nonempty (X j)] [∀j,DecidableEq (X j)]
  (L:∀j,((V→X j)→ℝ) →ₗ[ℝ] ℝ)
  (hL:∀j F,(∀z,0≤F z)→0≤L j F)
  (hmarg:∀j v (f:X j→ℝ),L j (fun z=>f (z v))=𝔼 x,f x)
  (v:V) (d:J→ℝ)
  (hmix:∀j (f:X j→ℝ),(𝔼 x,f x)=0 →
   zB (zH (L j) (Equiv.funSplitAt v _)) f≤
    (d j)^2*(𝔼 x,f x^2))
  (s:Finset (Finset J)) (f:Finset J→(∀j,X j)→ℝ)
  (hf:∀U∈s,zak U (f U)) (a:ℝ)
  (ha:∀U∈s,(∏j∈U,(d j)^2)≤a) :
  zB (zH (zm L) (Equiv.funSplitAt v _))
   (fun x=>∑U∈s,f U x)≤a*(𝔼 x,(∑U∈s,f U x)^2):=by
 let W:=fun j=>zH (L j) (Equiv.funSplitAt v (X j))
 have h:=zqb W (fun j=>zeB (L j) _ (hL j))
  (fun j x=>zir (L j) _ 1
   (fun g=>by simpa using hmarg j v g) x) d hmix s f hf a ha
 have he:=zis (Equiv.refl (∀j,X j))
  (Equiv.piComm (fun (_:{w:V // w≠v}) j=>X j))
  (fun x y=>∏j,W j (x j) (y j)) (fun x=>∑U∈s,f U x)
 simp only [Equiv.refl_apply] at he
 rw [← he] at h
 convert h using 1
 congr 1
 funext x y
 exact zqe L v x y
end SquareDifference
namespace SquareDifference
open Finset
lemma zqg {Ω X Y:Type*} [Fintype Ω] [Nonempty Ω]
  [DecidableEq Ω] [Fintype X] [Fintype Y]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (hL:∀F,(∀z,0≤F z)→0≤L F)
  (e:Ω≃X×Y) (f:X→ℝ) (g:Y→ℝ) :
  (L (fun z=>f (e z).1*g (e z).2))^2≤
   zB (zH L e) f*L (fun z=>g (e z).2^2):=by
 rw [zgb L e (fun x y=>f x*g y),zgb L e (fun _ y=>g y^2)]
 have he:(𝔼 x,𝔼 y,zH L e x y*g y^2)=
   𝔼 y,(𝔼 x,zH L e x y)*g y^2:=by
  rw [expect_comm]
  simp only [expect_mul]
 rw [he]
 simpa only [Qd] using zqc (zH L e)
  (zeB L e hL) f g
lemma zqh {V X:Type*} [Fintype V] [DecidableEq V]
  [Fintype X] [Nonempty X] [DecidableEq X] (v:V)
  [Nonempty {w:V // w≠v}]
  (L:((V→X)→ℝ) →ₗ[ℝ] ℝ)
  (hL:∀F,(∀z,0≤F z)→0≤L F) (f:X→ℝ) (F:V→X→ℝ) (M:ℝ)
  (hm:∀w:{w:V // w≠v},L (fun z=>|F w (z w)|^(2*Fintype.card {w:V // w≠v}))≤M) :
  (L (fun z=>f (z v)*∏w:{w:V // w≠v},F w (z w)))^2≤
   zB (zH L (Equiv.funSplitAt v X)) f*M:=by
 have hh:=zqg L hL (Equiv.funSplitAt v X) f
  (fun z=>∏w:{w:V // w≠v},F w (z w))
 change (L (fun z=>f (z v)*∏w:{w:V // w≠v},F w (z w)))^2≤
  zB (zH L (Equiv.funSplitAt v X)) f*
   L (fun z=>(∏w:{w:V // w≠v},F w (z w))^2) at hh
 apply hh.trans
 apply mul_le_mul_of_nonneg_left _ (zin _ f (zeB L _ hL))
 have hp:=zgm L hL
  (fun (w:{w:V // w≠v}) z=>(F w (z w))^2) M
  (fun w=>by simpa only [abs_pow,← Q52] using hm w)
 apply Q65 (le_abs_self _) _
 simpa only [prod_pow] using hp
end SquareDifference
namespace SquareDifference
open Finset
lemma ziG {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {X:J→Type*} [∀j,Fintype (X j)]
  [∀j,DecidableEq (X j)]
  (L:∀j,((V→X j)→ℝ) →ₗ[ℝ] ℝ) (v:V)
  (hm:∀j (g:X j→ℝ),L j (fun z=>g (z v))=𝔼 x,g x)
  (f:(∀j,X j)→ℝ):zm L (fun z=>f (z v))=𝔼 x,f x:=by
 have hd (a:∀j,X j):zm L (fun z=>if z v=a then 1 else 0)=
   (Fintype.card (∀j,X j):ℝ)⁻¹:=by
  have he (z:V→∀j,X j):(if z v=a then (1:ℝ) else 0)=
    ∏j,if z v j=a j then 1 else 0:=by
   rw [zdP]
   congr 1
   exact propext (funext_iff)
  simp_rw [he]
  rw [zcS L (fun j z=>if z v=a j then 1 else 0)]
  have hh (j:J):L j (fun z=>if z v=a j then (1:ℝ) else 0)=
    𝔼 x:X j,if x=a j then (1:ℝ) else 0:=hm j (fun x=>if x=a j then 1 else 0)
  simp_rw [hh]
  simp only [expect_eq_sum_div_card,card_univ,sum_ite_eq',mem_univ,Q25,
   one_div,← prod_inv_distrib,Q44,Q2e]
 have hf:(fun z:V→∀j,X j=>f (z v))=
   ∑a:∀j,X j,f a•(fun z=>if z v=a then (1:ℝ) else 0):=by
  funext z
  simp only [Q68,Q60,Q16,mul_ite,Q10,mul_zero]
  simp
 rw [hf,Q98]
 simp only [Q9a,Q16,hd,← sum_mul,expect_eq_sum_div_card,card_univ,Q31]
lemma ziH {J V:Type*} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] (p:J→ℕ) [∀j,Fact (p j).Prime]
  (L:∀j,((V→ZMod (p j))→ℝ) →ₗ[ℝ] ℝ)
  (hL:∀j F,(∀z,0≤F z)→0≤L j F)
  (hmarg:∀j v (f:ZMod (p j)→ℝ),L j (fun z=>f (z v))=𝔼 x,f x)
  (v:V)
  (hmix:∀j (f:ZMod (p j)→ℝ),(𝔼 x,f x)=0 →
   zB (zH (L j) (Equiv.funSplitAt v _)) f≤
    (p j:ℝ)^(-(1:ℝ)/32)*(𝔼 x,f x^2))
  (s:Finset (Finset J)) (f:Finset J→(∀j,ZMod (p j))→ℝ)
  (hf:∀U∈s,zak U (f U)) (T:ℝ) (hT:0<T)
  (hden:∀U∈s,T≤(∏j∈U,p j:ℝ)) :
  zB (zH (zm L) (Equiv.funSplitAt v _))
   (fun x=>∑U∈s,f U x)≤T^(-(1:ℝ)/32)*(𝔼 x,(∑U∈s,f U x)^2):=by
 have hm' (j:J) (g:ZMod (p j)→ℝ) (hg:(𝔼 x,g x)=0) :
   zB (zH (L j) (Equiv.funSplitAt v _)) g≤
    (Real.sqrt ((p j:ℝ)^(-(1:ℝ)/32)))^2*(𝔼 x,g x^2):=by
  simpa only [Q30 (Qb (Q0 _) _)] using hmix j g hg
 apply zqf L hL hmarg v
  (fun j=>Real.sqrt ((p j:ℝ)^(-(1:ℝ)/32))) hm' s f hf
 intro U hU
 simp only [Q30 (Qb (Q0 _) _)]
 rw [Q5b U (fun j=>(p j:ℝ)) (fun _ _=>Q0 _) _]
 exact Q3e hT (hden U hU) (by norm_num)
lemma zqi {J:Type*} [Fintype J] [DecidableEq J]
  (p:J→ℕ) [∀j,Fact (p j).Prime]
  (hp:∀j,max zG zaQ≤(p j:ℝ))
  (v:za) (s:Finset (Finset J))
  (f:Finset J→(∀j,ZMod (p j))→ℝ) (hf:∀U∈s,zak U (f U))
  (T:ℝ) (hT:0<T) (hden:∀U∈s,T≤(∏j∈U,p j:ℝ)) :
  zB (zH (zm (fun j=>zac (p:=p j)))
   (Equiv.funSplitAt v _)) (fun x=>∑U∈s,f U x)≤
   T^(-(1:ℝ)/32)*(𝔼 x,(∑U∈s,f U x)^2):=by
 apply ziH p (fun j=>zac (p:=p j))
  (fun _=>zeD)
  (fun j=>zgh ((Q4e _ _).trans (hp j))) v
  (fun j=>zpD ((Q83 _ _).trans (hp j)) v) s f hf T hT hden
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zqj (n:ℕ) (f:ℕ→ℝ) :
  (∑ k∈range (2*n),f k)=∑ k∈range n,(f (2*k)+f (2*k+1)):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,
   ih,sum_range_succ]
  ring
lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2^n := by
  by_cases h : k ≤ n
  · rw [← Nat.sum_range_choose]
    exact single_le_sum (fun _ _ => Q7f _) (mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Q7f _
lemma zqk (r:ℕ) (a b:ℝ) :
  ((a+b)^(2*r)+(a-b)^(2*r))/2 =
   ∑ k∈range (r+1),(↑((2*r).choose (2*k)):ℝ)*(a^2)^(r-k)*(b^2)^k:=by
 have he (x:ℝ):(a+x)^(2*r) =
   ∑ i∈range (2*(r+1)),a^(2*r-i)*x^i*↑((2*r).choose i):=by
  rw [show 2*(r+1)=(2*r+1)+1 by omega,sum_range_succ]
  simp only [Nat.choose_eq_zero_of_lt (by omega:2*r<2*r+1),Q61,
   mul_zero,add_zero]
  calc
   _=(x+a)^(2*r):=by rw [add_comm]
   _=_:=add_pow x a (2*r)
   _=_:=sum_congr rfl fun i _=>by ring
 rw [Q2b,he b,he (-b),← sum_add_distrib,zqj]
 rw [sum_div]
 apply sum_congr rfl
 intro k hk
 have hodd:(-b)^(2*k+1)=-(b^(2*k+1)):=by
  have hv:(-b)^(2*k)=b^(2*k):=by rw [Q52,Q52,neg_sq]
  rw [Q8a,Q8a,hv]
  ring
 have heven:(-b)^(2*k)=b^(2*k):=by rw [Q52,Q52,neg_sq]
 have hpow:a^(2*r-2*k)=(a^2)^(r-k):=by
  rw [← Q52,Nat.mul_sub_left_distrib]
 rw [heven,hodd,hpow,Q52 b 2 k]
 ring
lemma zql (r : ℕ) (_hr : 1 ≤ r) (a b : ℝ) :
    ((a+b)^(2*r)+(a-b)^(2*r))/2 ≤ (a^2+(2:ℝ)^(2*r)*b^2)^r := by
  rw [zqk]
  rw [add_comm (a^2), add_pow]
  apply sum_le_sum
  intro k hk
  have hkr : k ≤ r := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  have hcoef : (↑((2*r).choose (2*k)) : ℝ) ≤ (2:ℝ)^(2*r*k)*↑(r.choose k) := by
    by_cases hz : k=0
    · simp [hz]
    · have hk1 : 1 ≤ k := by omega
      have hb : (↑((2*r).choose (2*k)) : ℝ) ≤ (2:ℝ)^(2*r) := by
        exact_mod_cast choose_le_two_pow (2*r) (2*k)
      have hc : (1:ℝ) ≤ ↑(r.choose k) := by exact_mod_cast Nat.choose_pos hkr
      have hp : (2:ℝ)^(2*r) ≤ (2:ℝ)^(2*r*k) := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith
      exact hb.trans (hp.trans (le_mul_of_one_le_right (by positivity) hc))
  have ha2 := Q7 a
  have hb2 := Q7 b
  calc
    _ ≤ ((2:ℝ)^(2*r*k)*↑(r.choose k))*(a^2)^(r-k)*(b^2)^k := by gcongr
    _ = _ := by rw [Q3c, ← Q52]; ring
lemma ziI {X:Type*} [Fintype X] (f:X→ℝ)
  (hf:∀ x,0≤f x) (r:ℕ) (_hr:1≤r)
  (h:(𝔼 x,f x^r)≤0):∀ x,f x=0:=by
 have hz:(𝔼 x,f x^r)=0:=le_antisymm h (expect_nonneg (fun x _=>Q32 (hf x) _))
 have hh:=(expect_eq_zero_iff_of_nonneg (fun x _=>Q32 (hf x) r)).mp hz
 intro x
 by_contra hne
 exact Q91 r hne (hh x (mem_univ x))
lemma zqm {X : Type*} [Fintype X] [Nonempty X]
    (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (r : ℕ) (hr : 1 ≤ r) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : (𝔼 x, f x^r) ≤ A^r) (hb : (𝔼 x, g x^r) ≤ B^r) :
    (𝔼 x, (f x+g x)^r) ≤ (A+B)^r := by
  by_cases hAz : A=0
  · have hz : ∀ x, f x=0 := ziI f hf r hr (by rw [hAz, zero_pow (by omega : r≠0)] at ha; exact ha)
    simpa only [hz, hAz, zero_add] using hb
  by_cases hBz : B=0
  · have hz : ∀ x, g x=0 := ziI g hg r hr (by rw [hBz, zero_pow (by omega : r≠0)] at hb; exact hb)
    simpa only [hz, hBz, add_zero] using ha
  have hAp : 0 < A := Q42 hA (Q7e hAz)
  have hBp : 0 < B := Q42 hB (Q7e hBz)
  have hAB : 0 < A+B := add_pos hAp hBp
  have hpoint (x : X) : ((f x+g x)/(A+B))^r ≤
      (A/(A+B))*(f x/A)^r+(B/(A+B))*(g x/B)^r := by
    have hc := (convexOn_pow (𝕜 := ℝ) r).2
      (show f x/A∈Set.Ici 0 from Q58 (hf x) hA)
      (show g x/B∈Set.Ici 0 from Q58 (hg x) hB)
      (show 0 ≤ A/(A+B) from by positivity) (show 0 ≤ B/(A+B) from by positivity)
      (show A/(A+B)+B/(A+B)=1 from by field_simp)
    simp only [Q16] at hc
    have he : A/(A+B)*(f x/A)+B/(A+B)*(g x/B)=(f x+g x)/(A+B) := by field_simp
    rwa [he] at hc
  have hmean : (𝔼 x, ((f x+g x)/(A+B))^r) ≤ 1 := by
    calc
      _ ≤ (𝔼 x, (A/(A+B)*(f x/A)^r+B/(A+B)*(g x/B)^r)) :=
        expect_le_expect fun x _ => hpoint x
      _ = A/(A+B)*((𝔼 x, f x^r)/A^r)+B/(A+B)*((𝔼 x, g x^r)/B^r) := by
        simp only [expect_add_distrib, div_pow]
        simp only [Q31, ← mul_expect, ← expect_mul]
      _ ≤ A/(A+B)*(A^r/A^r)+B/(A+B)*(B^r/B^r) := by gcongr
      _ = 1 := by rw [div_self (Q91 _ hAz), div_self (Q91 _ hBz)]; field_simp
  have he : (𝔼 x, ((f x+g x)/(A+B))^r)=(𝔼 x, (f x+g x)^r)/(A+B)^r := by
    simp only [div_pow]
    simp only [Q31, ← expect_mul]
  rw [he] at hmean
  exact (div_le_one (pow_pos hAB _)).mp hmean
lemma zqn {J : Type*} [Fintype J] [DecidableEq J]
    (j : J) (f : (J → Bool) → ℝ) :
    (𝔼 x : J → Bool, 𝔼 t : Bool, f (Function.update x j t))=𝔼 x, f x := by
  let e : ((J → Bool) × Bool) ≃ ((J → Bool) × Bool) :=
    { toFun := fun a => (Function.update a.1 j a.2, a.1 j)
      invFun := fun a => (Function.update a.1 j a.2, a.1 j)
      left_inv := by rintro ⟨x,t⟩; simp
      right_inv := by rintro ⟨x,t⟩; simp }
  have he := Q2 e
    (fun a : (J → Bool) × Bool => f (Function.update a.1 j a.2))
    (fun a : (J → Bool) × Bool => f a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Q1] using he
lemma zqo (f:Bool→ℝ):(𝔼 b,f b)=(f true+f false)/2:=by
 simp [expect_eq_sum_div_card]
def zcq (b:Bool):ℝ:=if b then 1 else -1
def zbF {J:Type*} [DecidableEq J] (s:Finset J)
  (c:Finset J→ℝ) (x:J→Bool):ℝ :=
 ∑ U∈s.powerset,c U*∏ j∈U,zcq (x j)
def zcg {J:Type*} [DecidableEq J] (s:Finset J)
 (C:ℝ) (c:Finset J→ℝ):ℝ:=∑ U∈s.powerset,C^U.card*(c U)^2
lemma ziJ {J:Type*} [DecidableEq J] (s:Finset J) (c:Finset J→ℝ)
  (x:J→Bool) (j:J) (hj:j∉s) (t:Bool) :
  zbF s c (Function.update x j t)=zbF s c x:=by
 apply sum_congr rfl
 intro U hU
 congr 1
 apply prod_congr rfl
 intro k hk
 rw [Q2d]
 intro h
 subst k
 exact hj ((mem_powerset.mp hU) hk)
lemma zqp {J:Type*} [DecidableEq J] (s:Finset J) (c:Finset J→ℝ)
  (x:J→Bool) (j:J) (hj:j∉s) :
  zbF (insert j s) c x=zbF s c x+zcq (x j)*zbF s (fun U=>c (insert j U)) x:=by
 unfold zbF
 rw [sum_powerset_insert hj,mul_sum]
 congr 1
 apply sum_congr rfl
 intro U hU
 have hjU:j∉U:=fun h=>hj ((mem_powerset.mp hU) h)
 rw [prod_insert hjU]
 ring
lemma zqq {J:Type*} [DecidableEq J] (s:Finset J)
  (C:ℝ) (c:Finset J→ℝ) (j:J) (hj:j∉s) :
  zcg (insert j s) C c=zcg s C c+C*zcg s C (fun U=>c (insert j U)):=by
 unfold zcg
 rw [sum_powerset_insert hj,mul_sum]
 congr 1
 apply sum_congr rfl
 intro U hU
 have hjU:j∉U:=fun h=>hj ((mem_powerset.mp hU) h)
 rw [card_insert_of_notMem hjU,Q8a]
 ring
lemma zgn {J:Type*} [DecidableEq J] (s:Finset J)
  (C:ℝ) (hC:0≤C) (c:Finset J→ℝ):0≤zcg s C c :=
 sum_nonneg fun _ _=>mul_nonneg (Q32 hC _) (Q7 _)
lemma zqr {J:Type*} [Fintype J] [DecidableEq J]
  (s:Finset J) (c:Finset J→ℝ) (r:ℕ) (hr:1≤r) :
  (𝔼 x:J→Bool,(zbF s c x)^(2*r))≤(zcg s ((2:ℝ)^(2*r)) c)^r:=by
 induction s using Qe generalizing c with
 | empty=>simp [zbF,zcg,Q52]
 | @insert j s hj ih =>
  let C:ℝ:=(2:ℝ)^(2*r)
  let a:=zbF s c
  let b:=zbF s (fun U=>c (insert j U))
  let A:=zcg s C c
  let B:=zcg s C (fun U=>c (insert j U))
  have hC:0≤C:=by positivity
  have hA:0≤A:=zgn _ _ hC _
  have hB:0≤B:=zgn _ _ hC _
  have ha:(𝔼 x,(a x^2)^r)≤A^r:=by
   simpa only [a,A,C,← Q52] using ih c
  have hb:(𝔼 x,(C*b x^2)^r)≤(C*B)^r:=by
   simp only [Q3c,← mul_expect]
   exact mul_le_mul_of_nonneg_left (by simpa only [b,B,C,← Q52] using ih (fun U=>c (insert j U))) (by positivity)
  have hm:=zqm (fun x=>a x^2) (fun x=>C*b x^2)
   (fun x=>Q7 _) (fun x=>mul_nonneg hC (Q7 _)) r hr A (C*B)
   hA (mul_nonneg hC hB) ha hb
  rw [zqq s _ c j hj]
  change _≤(A+C*B)^r
  apply Q65 _ hm
  rw [← zqn j]
  apply expect_le_expect
  intro x _
  rw [zqo]
  simp only [zqp s c _ j hj,ziJ s c x j hj,
   ziJ s (fun U=>c (insert j U)) x j hj,Q5c]
  simp only [zcq,Bool.false_eq_true,Q1f,Q25,Q2c,neg_one_mul]
  simp only [← Q2b]
  exact zql r hr (a x) (b x)
lemma zdU {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (j : J) (f : (∀ j, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, 𝔼 t : X j, f (Function.update x j t))=𝔼 x, f x := by
  let e : ((∀ j, X j) × X j) ≃ ((∀ j, X j) × X j) :=
    { toFun := fun a => (Function.update a.1 j a.2, a.1 j)
      invFun := fun a => (Function.update a.1 j a.2, a.1 j)
      left_inv := by rintro ⟨x,t⟩; simp
      right_inv := by rintro ⟨x,t⟩; simp }
  have he := Q2 e
    (fun a : (∀ j, X j) × X j => f (Function.update a.1 j a.2))
    (fun a : (∀ j, X j) × X j => f a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Q1] using he
def patch {J:Type*} [DecidableEq J] {X:J→Type*}
 (s:Finset J) (x y:∀ j,X j) (j:J):X j:=if j∈s then y j else x j
lemma zgk {J:Type*} [DecidableEq J] {X:J→Type*} (x y:∀ j,X j) :
 patch ∅ x y=x:=by ext j; simp [patch]
lemma zgl {J:Type*} [Fintype J] [DecidableEq J]
 {X:J→Type*} (x y:∀ j,X j):patch univ x y=y:=by ext j; simp [patch]
def zak {J:Type*} [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] (U:Finset J)
  (f:(∀ j,X j)→ℝ):Prop :=
 (∀ j∈U,∀ x,(𝔼 t:X j,f (Function.update x j t))=0) ∧
 (∀ j∉U,∀ x t,f (Function.update x j t)=f x)
lemma ziK {X:Type*} [Fintype X] [Nonempty X]
  (f:X→ℝ) (hf:∀ x,0≤f x) (r:ℕ) :
  (𝔼 x,f x)^r≤𝔼 x,f x^r:=by
 have hn:(Fintype.card X:ℝ)≠0:=Nat.cast_ne_zero.mpr Q14
 have hh:=(convexOn_pow (𝕜:=ℝ) r).map_sum_le
  (t:=univ) (w:=fun _:X=>(Fintype.card X:ℝ)⁻¹)
  (p:=f) (fun _ _=>by positivity)
  (by simp [hn]) (fun x _=>hf x)
 simpa only [Q16,← mul_sum,expect_eq_sum_div_card,card_univ,
  div_eq_inv_mul] using hh
lemma zqs {X:Type*} [Fintype X] [Nonempty X]
  (f:X→ℝ) (r:ℕ):(𝔼 x,f x)^(2*r)≤𝔼 x,(f x)^(2*r):=by
 have hc:=expect_mul_sq_le_sq_mul_sq univ f (fun _=>(1:ℝ))
 simp only [Q10,Q97,Q1] at hc
 rw [Q52]
 apply (pow_le_pow_left₀ (Q7 _) hc r).trans
 simpa only [← Q52] using ziK (fun x=>f x^2) (fun x=>Q7 _) r
lemma ziL {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] (U : Finset J)
    (f : (∀ j, X j) → ℝ) (hf : zak U f)
    (x y : ∀ j, X j) (hxy : ∀ j∈U, x j=y j) : f x=f y := by
  have hh (s : Finset J) : f (patch s x y)=f x := by
    induction s using Qe with
    | empty => rw [zgk]
    | @insert j s hj ih =>
      have he : patch (insert j s) x y=Function.update (patch s x y) j (y j) := by
        ext a; by_cases ha : a=j
        · subst a; simp [patch]
        · simp [patch, ha]
      rw [he]
      by_cases hjU : j∈U
      · have hxj : (patch s x y) j = y j := by simp [patch, hj, hxy j hjU]
        rw [← hxj, Function.update_eq_self, ih]
      · rw [hf.2 j hjU, ih]
  simpa only [zgl] using (hh univ).symm
def zD {J:Type*} {X:J→Type*} (b:J→Bool) (x y:∀j,X j) (j:J):X j :=
 if b j then x j else y j
def zcr (a b:Bool):Bool:=if a then b else !b
lemma zgo (a b:Bool):zcr a (zcr a b)=b:=by cases a <;> cases b <;> rfl
lemma zqt (a b:Bool):zcq (zcr a b)=zcq a*zcq b:=by
 cases a <;> cases b <;> norm_num [zcr,zcq]
lemma zqu {J:Type*} {X:J→Type*} (b e:J→Bool) (x y:∀j,X j) :
  zD b (zD e x y) (zD e y x)=zD (fun j=>zcr (e j) (b j)) x y:=by
 ext j
 cases hb:b j <;> cases he:e j <;> simp [zD,zcr,hb,he]
def zqv {J:Type*} {X:J→Type*} (e:J→Bool) :
  ((∀j,X j)×(∀j,X j))≃((∀j,X j)×(∀j,X j)) where
 toFun a:=(zD e a.1 a.2,zD e a.2 a.1)
 invFun a:=(zD e a.1 a.2,zD e a.2 a.1)
 left_inv a:=by
  apply Prod.ext <;> funext j <;> cases he:e j <;> simp [zD,he]
 right_inv a:=by
  apply Prod.ext <;> funext j <;> cases he:e j <;> simp [zD,he]
lemma ziM {J:Type*} [Fintype J] [DecidableEq J] {X:J→Type*} [∀j,Fintype (X j)]
  (e:J→Bool) (F:(∀j,X j)→(∀j,X j)→ℝ) :
  (𝔼 x,𝔼 y,F (zD e x y) (zD e y x))=𝔼 x,𝔼 y,F x y:=by
 have hh:=Q2 (zqv (X:=X) e)
  (fun a=>F (zD e a.1 a.2) (zD e a.2 a.1))
  (fun a=>F a.1 a.2) (fun _=>rfl)
 simpa only [← univ_product_univ,expect_product] using hh
lemma ziN {J:Type*} [Fintype J] [DecidableEq J] {X:J→Type*}
  [∀j,Fintype (X j)] [∀j,Nonempty (X j)]
  (e:J→Bool) (F:(∀j,X j)→ℝ) :
  (𝔼 x,𝔼 y,F (zD e x y))=𝔼 x,F x:=by
 simpa only [Q1] using ziM e (fun x _=>F x)
def ziO {J:Type*} (e:J→Bool):(J→Bool)≃(J→Bool) where
 toFun b j:=zcr (e j) (b j)
 invFun b j:=zcr (e j) (b j)
 left_inv b:=by funext j; exact zgo _ _
 right_inv b:=by funext j; exact zgo _ _
def zbk {J:Type*} (U:Finset J) (b:J→Bool):ℝ :=
 ∏ j∈U,zcq (b j)
lemma zqw {J:Type*} (U:Finset J) (e b:J→Bool) :
  zbk U (fun j=>zcr (e j) (b j))=zbk U e*zbk U b:=by
 simp only [zbk,zqt,prod_mul_distrib]
lemma zqx {J:Type*} (U:Finset J) (b:J→Bool):zbk U b^2=1:=by
 have he j:zcq (b j)^2=1:=by cases hb:b j <;> norm_num [zcq,hb]
 simp only [zbk,← prod_pow,he,prod_const_one]
lemma zqy {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (U : Finset J) (f : (∀j, X j) → ℝ) (hf : zak U f)
    (x : ∀j, X j) (b : J → Bool) :
    (𝔼 y, f (zD b x y))=(if ∀ j∈U, b j=true then 1 else (0:ℝ))*f x := by
  classical
  by_cases hb : ∀j∈U, b j=true
  · rw [if_pos hb, Q2c]
    have he y : f (zD b x y)=f x := ziL U f hf _ _
      (fun j hj => by simp [zD, hb j hj])
    simp only [he, Q1]
  · rw [if_neg hb, zero_mul]
    push Not at hb
    obtain ⟨j,hj,hb⟩ := hb
    have hfalse : b j=false := by cases h : b j <;> simp_all
    rw [← zdU j]
    have he (y : ∀j, X j) (t : X j) :
        zD b x (Function.update y j t)=Function.update (zD b x y) j t := by
      ext a
      by_cases ha : a=j
      · subst a; simp [zD, hfalse]
      · simp [zD, Q2d ha]
    simp only [he, hf.1 j hj, Q1]
lemma zdV {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] (f:∀ j,X j→ℝ) :
  (𝔼 x:∀ j,X j,∏ j,f j (x j))=∏ j,(𝔼 t:X j,f j t):=by
 simp only [expect_eq_sum_div_card,card_univ,prod_div_distrib,
  Q44,Q2e]
 rw [Q3a]
lemma zqz {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀ j,Fintype (X j)] [∀j,Nonempty (X j)]
  (U:Finset J) (f:∀ j,X j→ℝ) :
  (𝔼 x:∀j,X j,∏ j∈U,f j (x j))=∏ j∈U,(𝔼 t:X j,f j t):=by
 have he:=zdV (fun j (t:X j)=>if j∈U then f j t else 1)
 simp only [prod_ite_mem,univ_inter] at he
 have hp j:(𝔼 t:X j,if j∈U then f j t else 1)=
   if j∈U then (𝔼 t:X j,f j t) else 1:=by
  by_cases hj:j∈U <;> simp [hj]
 simpa only [hp,prod_ite_mem,univ_inter] using he
lemma zqA {J : Type*} [Fintype J] [DecidableEq J]
    (U : Finset J) :
    (𝔼 b : J → Bool, (if ∀j∈U, b j=true then 1 else (0:ℝ))*zbk U b)=(1/2:ℝ)^U.card := by
  classical
  have he (b : J → Bool) :
      (if ∀j∈U, b j=true then 1 else (0:ℝ))*zbk U b=
        ∏j∈U, (if b j then (1:ℝ) else 0) := by
    by_cases hb : ∀j∈U, b j=true
    · simp only [if_pos hb, Q2c, zbk]
      apply prod_congr rfl
      intro j hj
      simp [hb j hj, zcq]
    · rw [if_neg hb, zero_mul]
      push Not at hb
      obtain ⟨j,hj,hb⟩ := hb
      symm
      apply prod_eq_zero hj
      cases h : b j <;> simp_all
  simp only [he]
  rw [zqz U (fun _ (b : Bool) => if b then (1:ℝ) else 0)]
  simp
def zcT {J:Type*} [Fintype J] [DecidableEq J] (U:Finset J)
  {X:J→Type*} (f:(∀j,X j)→ℝ) (x y:∀j,X j):ℝ :=
 (2:ℝ)^U.card*(𝔼 b:J→Bool,f (zD b x y)*zbk U b)
lemma zqB {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀j,Fintype (X j)] [∀j,Nonempty (X j)]
  (U:Finset J) (f:(∀j,X j)→ℝ) (hf:zak U f) (x:∀j,X j) :
  (𝔼 y,zcT U f x y)=f x:=by
 unfold zcT
 rw [← mul_expect,expect_comm]
 simp only [← expect_mul,zqy U f hf]
 have he b:(if ∀j∈U,b j=true then 1 else (0:ℝ))*f x*zbk U b=
   ((if ∀j∈U,b j=true then 1 else (0:ℝ))*zbk U b)*f x:=by ring
 simp only [he,← expect_mul,zqA]
 rw [← Qd,← Q3c]
 norm_num
lemma zqC {J:Type*} [Fintype J] [DecidableEq J] {X:J→Type*}
  (U:Finset J) (f:(∀j,X j)→ℝ) (x y:∀j,X j) (e:J→Bool) :
  zcT U f (zD e x y) (zD e y x)=zbk U e*zcT U f x y:=by
 unfold zcT
 simp only [zqu]
 have he:=Q2 (ziO e)
  (fun b=>f (zD (fun j=>zcr (e j) (b j)) x y)*zbk U b)
  (fun b=>f (zD b x y)*zbk U (fun j=>zcr (e j) (b j)))
  (fun b=>by simp only [ziO,Equiv.coe_fn_mk,zgo])
 rw [he]
 simp only [zqw,← Q41 (zbk U e),← mul_expect]
lemma zqD {J:Type*} [Fintype J] [DecidableEq J] {X:J→Type*}
  (U:Finset J) (f:(∀j,X j)→ℝ) (x y:∀j,X j) :
  (zcT U f x y)^2≤(4:ℝ)^U.card*(𝔼 b:J→Bool,f (zD b x y)^2):=by
 have hc:=expect_mul_sq_le_sq_mul_sq univ (fun b=>f (zD b x y)) (zbk U)
 simp only [zqx,Q1,Q10] at hc
 unfold zcT
 rw [Q3c,pow_right_comm,show (2:ℝ)^2=4 by norm_num]
 exact mul_le_mul_of_nonneg_left hc (by positivity)
lemma ziP {J:Type*} [Fintype J] [DecidableEq J]
  (F:Finset (Finset J)) (a:Finset J→ℝ) :
  (∑U∈(univ:Finset J).powerset,if U∈F then a U else 0)=∑U∈F,a U:=by
 classical
 symm
 calc
  _=∑U∈F,if U∈F then a U else 0:=by
   apply sum_congr rfl; intro U hU; rw [if_pos hU]
  _=_:=sum_subset (fun U _=>mem_powerset.mpr (subset_univ U))
   (fun U _ hU=>if_neg hU)
lemma zqE {J:Type*} [Fintype J] [DecidableEq J]
  (F:Finset (Finset J)) (a:Finset J→ℝ) (e:J→Bool) :
  zbF univ (fun U=>if U∈F then a U else 0) e=∑U∈F,a U*zbk U e:=by
 unfold zbF zbk
 simp only [Qa4,zero_mul]
 exact ziP _ _
lemma zqF {J:Type*} [Fintype J] [DecidableEq J]
  (F:Finset (Finset J)) (a:Finset J→ℝ) (C:ℝ) :
  zcg univ C (fun U=>if U∈F then a U else 0)=∑U∈F,C^U.card*(a U)^2:=by
 unfold zcg
 simp only [ite_pow,zero_pow (by omega:(2:ℕ)≠0),mul_ite,mul_zero]
 exact ziP _ _
lemma zqG {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} (F:Finset (Finset J)) (f:Finset J→(∀j,X j)→ℝ)
  (k:ℕ) (hk:∀U∈F,U.card≤k) (C:ℝ) (hC:1≤C) (x y:∀j,X j) :
  zcg univ C (fun U=>if U∈F then zcT U (f U) x y else 0) ≤
   (4*C)^k*(𝔼 e:J→Bool,∑U∈F,f U (zD e x y)^2):=by
 rw [zqF]
 calc
  _≤∑U∈F,(4*C)^k*(𝔼 e:J→Bool,f U (zD e x y)^2):=by
   apply sum_le_sum
   intro U hU
   calc
    _≤C^U.card*((4:ℝ)^U.card*(𝔼 e:J→Bool,f U (zD e x y)^2)) :=
     mul_le_mul_of_nonneg_left (zqD U (f U) x y) (by positivity)
    _=(4*C)^U.card*(𝔼 e:J→Bool,f U (zD e x y)^2):=by
     rw [Q3c]; ring
    _≤_:=mul_le_mul_of_nonneg_right
     (pow_le_pow_right₀ (by linarith:1≤4*C) (hk U hU))
     (expect_nonneg fun _ _=>Q7 _)
  _=_:=by rw [← mul_sum,expect_sum_comm]
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zqH {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀j,Fintype (X j)] [∀j,Nonempty (X j)]
  (F:Finset (Finset J)) (f:Finset J→(∀j,X j)→ℝ)
  (hf:∀U∈F,zak U (f U))
  (k:ℕ) (hk:∀U∈F,U.card≤k) (r:ℕ) (hr:1≤r) :
  (𝔼 x,(∑U∈F,f U x)^(2*r)) ≤
   (((4:ℝ)*(2:ℝ)^(2*r))^k)^r*(𝔼 x,(∑U∈F,f U x^2)^r):=by
 classical
 let D:=fun U x y=>zcT U (f U) x y
 let S:=fun x=>∑U∈F,f U x^2
 let C:ℝ:=(2:ℝ)^(2*r)
 let B:ℝ:=(4*C)^k
 have hC:1≤C:=Q92 (by norm_num)
 have hB:0≤B:=by positivity
 have hS:∀x,0≤S x:=fun x=>sum_nonneg fun U _=>Q7 (f U x)
 have hmean (x:∀j,X j):(𝔼 y,∑U∈F,D U x y)=∑U∈F,f U x:=by
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro U hU
  exact zqB U (f U) (hf U hU) x
 have hsign :
   (𝔼 x,𝔼 y,(∑U∈F,D U x y)^(2*r))=
    𝔼 x,𝔼 y,𝔼 e:J→Bool,
     (zbF univ (fun U=>if U∈F then D U x y else 0) e)^(2*r):=by
  have he (e:J→Bool) :
    (𝔼 x,𝔼 y,(zbF univ (fun U=>if U∈F then D U x y else 0) e)^(2*r))=
     𝔼 x,𝔼 y,(∑U∈F,D U x y)^(2*r):=by
   simp only [zqE]
   have hp x y U:D U x y*zbk U e=D U (zD e x y) (zD e y x):=by
    dsimp only [D]
    rw [zqC,Q11]
   simp only [hp]
   exact ziM e (fun x y=>(∑U∈F,D U x y)^(2*r))
  conv_rhs=>arg 2; ext x; rw [expect_comm]
  conv_rhs=>rw [expect_comm]
  simp only [he,Q1]
 have hpoint (x y:∀j,X j) :
   (𝔼 e:J→Bool,(zbF univ (fun U=>if U∈F then D U x y else 0) e)^(2*r)) ≤
    B^r*(𝔼 e:J→Bool,(S (zD e x y))^r):=by
  apply (zqr univ _ r hr).trans
  have he:=zqG F f k hk C hC x y
  calc
   _≤(B*(𝔼 e:J→Bool,S (zD e x y)))^r :=
    pow_le_pow_left₀ (zgn _ _ (by positivity) _) he r
   _=B^r*(𝔼 e:J→Bool,S (zD e x y))^r:=Q3c _ _ _
   _≤_:=mul_le_mul_of_nonneg_left
    (ziK (fun e=>S (zD e x y)) (fun e=>hS _) r) (Q32 hB _)
 change _≤B^r*(𝔼 x,S x^r)
 calc
  _≤(𝔼 x,𝔼 y,(∑U∈F,D U x y)^(2*r)):=by
   apply expect_le_expect
   intro x _
   rw [← hmean x]
   exact zqs (fun y=>∑U∈F,D U x y) r
  _=_:=hsign
  _≤(𝔼 x,𝔼 y,B^r*(𝔼 e:J→Bool,(S (zD e x y))^r)):=by
   apply expect_le_expect
   intro x _
   exact expect_le_expect fun y _=>hpoint x y
  _=B^r*(𝔼 x,S x^r):=by
   simp only [← mul_expect]
   congr 1
   conv_lhs=>arg 2; ext x; rw [expect_comm]
   rw [expect_comm]
   have he (e:J→Bool):(𝔼 x,𝔼 y,S (zD e x y)^r)=𝔼 x,S x^r :=
    ziN e (fun x=>S x^r)
   simp only [he,Q1]
lemma zqI {I:Type*} [Fintype I] (a:I→ℝ) (r:ℕ) :
  (∑i,a i)^r=∑t:Fin r→I,∏j,a (t j):=by
 have hh:=Q3a (fun (_:Fin r) (i:I)=>a i)
 simpa only [prod_const,card_univ,Q67] using hh
lemma zqJ {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀j,Fintype (X j)] [∀j,Nonempty (X j)]
  (W:Finset J) (h g:(∀j,X j)→ℝ)
  (hh:∀x y,(∀j∈W,x j=y j)→h x=h y) :
  (𝔼 x,h x*g x)=𝔼 x,h x*(𝔼 y,g (zD (fun j=>decide (j∈W)) x y)):=by
 have he x y:h (zD (fun j=>decide (j∈W)) x y)=h x:=by
  apply hh
  intro j hj
  simp [zD,hj]
 have hp:=ziN (fun j=>decide (j∈W)) (fun x=>h x*g x)
 simp only [he,← mul_expect] at hp
 exact hp.symm
lemma zqK {J I:Type*} [Fintype J] [DecidableEq J] [Fintype I]
  {X:J→Type*} [∀j,Fintype (X j)] [∀j,Nonempty (X j)]
  (U:I→Finset J) (f:I→(∀j,X j)→ℝ)
  (hf:∀i,∀x y,(∀j∈U i,x j=y j)→f i x=f i y)
  (k:ℕ) (hk:∀i,(U i).card≤k)
  (A D:ℝ) (hA:0≤A) (hD:1≤D)
  (hcond:∀ (W:Finset J) x,
   (𝔼 y,∑i,f i (zD (fun j=>decide (j∈W)) x y)^2)≤A*D^W.card)
  (r:ℕ) :
  (𝔼 x,(∑i,f i x^2)^(r+1))≤(A*D^(r*k))*(𝔼 x,(∑i,f i x^2)^r):=by
 classical
 let S:=fun x=>∑i,f i x^2
 let h:=fun (t:Fin r→I) x=>∏j,f (t j) x^2
 have hh t x:0≤h t x:=prod_nonneg fun j _=>Q7 _
 have hpow x:S x^r=∑t:Fin r→I,h t x:=zqI _ r
 have hbound (t:Fin r→I) :
   (𝔼 x,h t x*S x)≤(A*D^(r*k))*(𝔼 x,h t x):=by
  let W:Finset J:=univ.biUnion (fun j=>U (t j))
  have hw:W.card≤r*k:=by
   calc
    _≤∑j:Fin r,(U (t j)).card:=card_biUnion_le
    _≤∑_j:Fin r,k:=sum_le_sum fun j _=>hk (t j)
    _=_:=by simp
  have hdep x y (hxy:∀j∈W,x j=y j):h t x=h t y:=by
   apply prod_congr rfl
   intro j _
   rw [hf (t j) x y (fun a ha=>hxy a (mem_biUnion.mpr ⟨j,mem_univ j,ha⟩))]
  calc
   _=(𝔼 x,h t x*(𝔼 y,S (zD (fun j=>decide (j∈W)) x y))) :=
    zqJ W (h t) S hdep
   _≤(𝔼 x,h t x*(A*D^(r*k))):=by
    apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hh t x)
    exact (hcond W x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hw) hA)
   _=_:=by rw [← expect_mul]; ring
 change (𝔼 x,S x^(r+1))≤_*(𝔼 x,S x^r)
 calc
  _=∑t:Fin r→I,(𝔼 x,h t x*S x):=by
   simp only [Q8a,hpow,sum_mul,expect_sum_comm]
  _≤∑t:Fin r→I,(A*D^(r*k))*(𝔼 x,h t x) :=
   sum_le_sum fun t _=>hbound t
  _=(A*D^(r*k))*(𝔼 x,S x^r):=by
   rw [← mul_sum,← expect_sum_comm]
   simp only [← hpow]
lemma zqL {J I:Type*} [Fintype J] [DecidableEq J] [Fintype I]
  {X:J→Type*} [∀j,Fintype (X j)] [∀j,Nonempty (X j)]
  (U:I→Finset J) (f:I→(∀j,X j)→ℝ)
  (hf:∀i,∀x y,(∀j∈U i,x j=y j)→f i x=f i y)
  (k:ℕ) (hk:∀i,(U i).card≤k)
  (A D:ℝ) (hA:0≤A) (hD:1≤D)
  (hcond:∀ (W:Finset J) x,
   (𝔼 y,∑i,f i (zD (fun j=>decide (j∈W)) x y)^2)≤A*D^W.card)
  (r:ℕ) :
  (𝔼 x,(∑i,f i x^2)^r)≤(A*D^(r*k))^r:=by
 have hD0:0≤D:=by linarith
 have hbase:0≤A*D^(r*k):=mul_nonneg hA (Q32 hD0 _)
 have hind (t:ℕ) (ht:t≤r) :
   (𝔼 x,(∑i,f i x^2)^t)≤(A*D^(r*k))^t:=by
  induction t with
  | zero=>simp only [pow_zero,Q1,le_refl]
  | succ t ih =>
   have ht':t≤r:=by omega
   have hi:=ih ht'
   have he:=zqK U f hf k hk A D hA hD hcond t
   apply he.trans
   calc
    _≤(A*D^(r*k))*(A*D^(r*k))^t:=by
     apply mul_le_mul _ hi
      (expect_nonneg fun x _=>Q32 (sum_nonneg fun i _=>Q7 _) _) hbase
     exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.mul_le_mul_right k ht')) hA
    _=_:=by rw [Q8a]; ring
 exact hind r le_rfl
lemma zqM {I E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (v:I→E) (D δ:ℝ) (hδ:0≤δ)
  (hgram:∀ i j,‖inner ℂ (v i) (v j)‖≤(if i=j then D else 0)+δ)
  (a:I→ℂ) :
  ‖∑ i,a i•v i‖^2≤(D+Fintype.card I*δ)*∑ i,‖a i‖^2:=by
 classical
 have hcs:(∑ i,‖a i‖)^2≤(Fintype.card I:ℝ)*∑ i,‖a i‖^2:=by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset I)
   (fun _=>(1:ℝ)) (fun i=>‖a i‖)
 calc
  ‖∑ i,a i•v i‖^2 =
    (∑ i,∑ j,(starRingEnd ℂ) (a i)*a j*inner ℂ (v i) (v j)).re:=by
   rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
   change (inner ℂ _ _).re=_
   simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
   rw [sum_comm]
   congr 1
   apply sum_congr rfl; intro i _
   apply sum_congr rfl; intro j _
   ring
  _≤∑ i,∑ j,‖a i‖*‖a j‖*‖inner ℂ (v i) (v j)‖:=by
   simp only [Complex.re_sum]
   apply sum_le_sum; intro i _
   apply sum_le_sum; intro j _
   simpa only [Q36,Complex.norm_conj] using
    Qaf ((starRingEnd ℂ) (a i)*a j*inner ℂ (v i) (v j))
  _≤∑ i,∑ j,‖a i‖*‖a j‖*((if i=j then D else 0)+δ):=by
   apply sum_le_sum; intro i _
   apply sum_le_sum; intro j _
   exact mul_le_mul_of_nonneg_left (hgram i j) (mul_nonneg (Qa _) (Qa _))
  _=D*(∑ i,‖a i‖^2)+δ*(∑ i,‖a i‖)^2:=by
   simp_rw [Qa3,sum_add_distrib]
   simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,Q25]
   simp only [← sum_mul,← mul_sum]
   simp only [← sq]
   ring
  _≤(D+Fintype.card I*δ)*∑ i,‖a i‖^2:=by
   nlinarith [mul_le_mul_of_nonneg_left hcs hδ]
lemma zqN {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ a : I → ℂ, ‖∑ i, a i • v i‖ ^ 2 ≤ C * ∑ i, ‖a i‖ ^ 2)
    (f : E) : ∑ i, ‖inner ℂ (v i) f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  classical
  let a : I → ℂ := fun i => inner ℂ (v i) f
  let S : E := ∑ i, a i • v i
  let t : ℝ := ∑ i, ‖a i‖ ^ 2
  have ht : 0 ≤ t := sum_nonneg fun _ _ => Q7 _
  have heq : (inner ℂ S f).re = t := by
    simp only [S, sum_inner, inner_smul_left, Complex.re_sum, t]
    change (∑ i, ((starRingEnd ℂ) (a i) * a i).re) = _
    apply sum_congr rfl; intro i _
    rw [Complex.conj_mul', ← Q80, Complex.ofReal_re]
  have htf : t ≤ ‖S‖ * ‖f‖ := by
    rw [← heq]
    exact (Qaf _).trans (norm_inner_le_norm _ _)
  have hs : ‖S‖ ^ 2 ≤ C * t := h a
  have hc : t ^ 2 ≤ C * t * ‖f‖ ^ 2 := by
    calc
      t ^ 2 ≤ (‖S‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ ht htf 2
      _ = ‖S‖ ^ 2 * ‖f‖ ^ 2 := Q3c _ _ _
      _ ≤ C * t * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hs (Q7 _)
  change t ≤ C * ‖f‖ ^ 2
  by_cases ht0 : t = 0
  · rw [ht0]
    exact mul_nonneg hC (Q7 _)
  · exact le_of_mul_le_mul_left (by nlinarith [hc]) (Q42 ht (Q7e ht0))
def zd (t:ℝ):ℂ:=Real.fourierChar t
def zE (t:ℝ):ℝ:=|t - round t|
@[simp] lemma zqO:zd 0=1:=by simp [zd]
@[simp] lemma zbW (t:ℝ):‖zd t‖=1:=Circle.norm_coe _
lemma zbA (s t:ℝ):zd (s+t)=zd s*zd t:=by
 simp [zd,Q4]
lemma zcU (t:ℝ):zd (-t)=conj (zd t):=by
 simp only [zd,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
lemma zdE (s t:ℝ):zd (s-t)=zd s*conj (zd t):=by
 rw [Q2b,zbA,zcU]
lemma zdn (t:ℝ) (n:ℕ):zd (n*t)=zd t^n:=by
 simpa only [zd,Qc,Circle.coe_pow] using congrArg (fun z:Circle=>(z:ℂ))
  (Q39 Real.fourierChar n t)
lemma zdo (n:ℤ):zd n=1:=by
 change Complex.exp (↑(2*Real.pi*(n:ℝ))*Complex.I)=1
 rw [show (↑(2*Real.pi*(n:ℝ)):ℂ)*Complex.I =
  (n:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
 exact Qb1 n
lemma zgp (t:ℝ) (n:ℤ):zd (t-n)=zd t:=by
 rw [zdE,zdo,map_one,Q10]
lemma zeF (t:ℝ):4*zE t≤‖zd t-1‖:=by
 let u:=t-(round t:ℝ)
 have hu:|u|≤1/2:=abs_sub_round t
 have hp:=Real.pi_pos
 have hs:=Real.mul_abs_le_abs_sin (x:=Real.pi*u)
  (by rw [Q5f,abs_of_pos hp]; nlinarith)
 rw [Q5f,abs_of_pos hp] at hs
 have hmul:2/Real.pi*(Real.pi*|u|)=2*|u|:=by field_simp
 rw [hmul] at hs
 rw [← zgp t (round t)]
 change 4*|u|≤‖Complex.exp (↑(2*Real.pi*u)*Complex.I)-1‖
 rw [Q11 _ Complex.I,Q99]
 rw [show 2*Real.pi*u/2=Real.pi*u by ring,Q17,
  Q5f,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma zft (t:ℝ) (L:ℕ) (ht:0<zE t) :
  ‖∑ m∈range L,zd (m*t)‖≤1/(2*zE t):=by
 have hz:zd t≠1:=by
  intro he
  have:=zeF t
  rw [he,Q87,Qa1] at this
  linarith
 simp_rw [zdn]
 rw [geom_sum_eq hz,Q8b]
 have hn:‖zd t^L - 1‖≤2:=by
  calc
   _≤‖zd t^L‖+‖(1:ℂ)‖:=Q7d _ _
   _=2:=by simp; norm_num
 calc
  _≤2/(4*zE t) :=
   div_le_div₀ (by positivity) hn (by positivity) (zeF t)
  _=1/(2*zE t):=by ring
lemma zqP {I : Type*} [Fintype I] [DecidableEq I]
    (θ : I → ℝ) (L : ℕ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ i j, i ≠ j → d ≤ zE (θ j-θ i))
    (f : Fin L → ℂ) :
    (∑ i, ‖∑ n : Fin L, f n * zd (-(n : ℝ)*θ i)‖ ^ 2) ≤
      ((L : ℝ) + Fintype.card I / (2*d)) * ∑ n, ‖f n‖ ^ 2 := by
  let v : I → EuclideanSpace ℂ (Fin L) := fun i => WithLp.toLp 2
    (fun n : Fin L => zd ((n : ℝ)*θ i))
  let f' : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 f
  have hinner (i j : I) : inner ℂ (v i) (v j) =
      ∑ n ∈ range L, zd ((n : ℝ)*(θ j-θ i)) := by
    rw [PiLp.inner_apply]
    simp only [v, RCLike.inner_apply]
    simp_rw [← zdE, ← Q8c]
    exact Q35 (fun n : ℕ => zd ((n : ℝ)*(θ j-θ i))) L
  have hg (i j : I) : ‖inner ℂ (v i) (v j)‖ ≤
      (if i=j then (L : ℝ) else 0) + 1/(2*d) := by
    rw [hinner]
    by_cases hij : i=j
    · subst j
      simp only [Q87, mul_zero, zqO, sum_const, card_range,
        Qc, Q10, Q3b, Q25]
      exact Q43 (by positivity)
    · rw [if_neg hij, zero_add]
      exact (zft _ L (hd.trans_le (hsep i j hij))).trans
        (Q63 (by positivity) (by linarith [hsep i j hij]))
  have hs : ∀ a : I → ℂ, ‖∑ i, a i • v i‖ ^ 2 ≤
      ((L : ℝ)+Fintype.card I*(1/(2*d))) * ∑ i, ‖a i‖ ^ 2 :=
    zqM v L (1/(2*d)) (by positivity) hg
  have h := zqN v _ (by positivity) hs f'
  have he (i : I) : inner ℂ (v i) f' =
      ∑ n : Fin L, f n * zd (-(n : ℝ)*θ i) := by
    simp only [PiLp.inner_apply, f', v, RCLike.inner_apply]
    simp_rw [← zcU, neg_mul]
  rw [Q95] at h
  simp only [he, f'] at h
  simpa only [Q31, Q2c] using h
lemma zeG {p:ℕ} [NeZero p] (a:ZMod p) :
  ZMod.stdAddChar a=zd ((a.val:ℝ)/p):=by
 rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
 change Complex.exp _=Complex.exp _
 congr 1
 push_cast
 ring
lemma zqQ {I:Type*} (s:Finset I) (f:I→ℝ) :
  zd (∑ i∈s,f i)=∏ i∈s,zd (f i):=by
 classical
 induction s using Qe with
 | empty=>simp
 | @insert i s hi ih=>rw [sum_insert hi,prod_insert hi,zbA,ih]
variable {J:Type*} [Fintype J]
variable (p:J→ℕ) [∀ j,NeZero (p j)]
abbrev zb:=∀ j,ZMod (p j)
def zq (a z:zb p):ℂ :=
 ∏ j,ZMod.stdAddChar (a j*z j)
def zad (a:zb p):ℝ :=
 ∑ j,(a j).val/(p j:ℝ)
def zT (a:zb p):Finset J :=
 univ.filter fun j=>a j≠0
def zk (a:zb p):ℕ :=
 ∏ j∈zT p a,p j
@[simp] lemma zqR (z:zb p):zq p 0 z=1:=by
 simp [zq,Q12]
lemma ziQ (a b z:zb p) :
  zq p (a+b) z=zq p a z*zq p b z:=by
 simp only [zq,Q75,add_mul,Q4,prod_mul_distrib]
lemma ziR (a z w:zb p) :
  zq p a (z+w)=zq p a z*zq p a w:=by
 simp only [zq,Q75,Qa3,Q4,prod_mul_distrib]
lemma zgq (a z:zb p):zq p (-a) z=conj (zq p a z):=by
 simp only [zq,Pi.neg_apply,neg_mul,Q1a,map_prod]
lemma ziS (a b z:zb p) :
  zq p (a-b) z=zq p a z*conj (zq p b z):=by
 rw [Q2b,ziQ,zgq]
lemma zgr (a z:zb p):zq p a z=zq p z a:=by
 simp only [zq,Q11]
lemma zfu (a:zb p) (n:ℕ) :
  zq p a (fun j=>(n:ZMod (p j)))=zd (n*zad p a):=by
 simp only [zq,zad,mul_sum,zqQ]
 apply prod_congr rfl; intro j _
 rw [zdn,← zeG]
 simpa only [Qc,Nat.cast_comm,Q11] using
  Q39 (ZMod.stdAddChar (N:=p j)) n (a j)
lemma zgs (a:zb p) :
  zq p a (fun _=>1)=zd (zad p a):=by
 simpa using zfu p a 1
lemma zqS (a : zb p) :
    (∀ z, zq p a z=1) ↔ a=0 := by
  classical
  constructor
  · intro h
    funext j
    have hj := h (Pi.single j 1)
    have he : zq p a (Pi.single j 1)=ZMod.stdAddChar (a j) := by
      unfold zq
      rw [prod_eq_single j]
      · simp only [Pi.single_eq_same, Q10]
      · intro i _ hij
        simp only [Qac hij, mul_zero, Q12]
      · simp
    rw [he, ← Q12 (ZMod.stdAddChar (N := p j))] at hj
    exact Qbb hj
  · rintro rfl z
    exact zqR p z
lemma ziU
  (hp:Pairwise fun i j=>(p i).Coprime (p j)) (a b:zb p)
  (he:zd (zad p a-zad p b)=1):a=b:=by
 classical
 let:NeZero (∏ j,p j):=⟨prod_ne_zero_iff.mpr (fun j _=>Q19 (p j))⟩
 have h1:zq p (a-b) (fun j=>(1:ZMod (p j)))=1:=by
  rw [ziS,zgs,zgs]
  simpa only [← zdE] using he
 apply sub_eq_zero.mp
 apply (zqS p (a-b)).mp
 intro z
 let e:=ZMod.prodEquivPi p hp
 let n:ℕ:=(e.symm z).val
 have hn:(fun j=>(n:ZMod (p j)))=z:=by
  have hz:=e.apply_symm_apply z
  convert hz using 1
  funext j
  simp only [e,Q6d]
  rw [← Q3 (e.symm z),Q1c]
 rw [← hn,zfu]
 rw [zgs] at h1
 rw [zdn,h1,Q97]
lemma zqT [DecidableEq J] {X:J→Type*} [∀ j,Fintype (X j)]
  (f:∀ j,X j→ℂ) :
  (𝔼 x:∀ j,X j,∏ j,f j (x j))=∏ j,(𝔼 t:X j,f j t):=by
 classical
 simp only [expect_eq_sum_div_card,card_univ,prod_div_distrib,
  Q44,Q2e]
 rw [Q3a]
omit [Fintype J] in
lemma zqU (j:J) (a:ZMod (p j)) :
  (𝔼 z:ZMod (p j),ZMod.stdAddChar (a*z))=if a=0 then 1 else 0:=by
 rw [expect_eq_sum_div_card]
 simp_rw [Q11 a]
 rw [Q28 _ (Q13 (p j))]
 simp only [card_univ,Q1b]
 split_ifs <;> simp_all
lemma zgt [DecidableEq J] (a : zb p) :
    (𝔼 z, zq p a z)=if a=0 then 1 else 0 := by
  classical
  unfold zq
  rw [zqT (fun j (z : ZMod (p j)) => ZMod.stdAddChar (a j*z))]
  simp_rw [zqU]
  by_cases ha : a=0
  · simp [ha]
  · rw [if_neg ha]
    have hex : ∃ j, a j ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨j, hj⟩ := hex
    exact prod_eq_zero (mem_univ j) (if_neg hj)
lemma ziV [DecidableEq J] (a b:zb p) :
  (𝔼 z,zq p a z*conj (zq p b z))=if a=b then 1 else 0:=by
 simp_rw [← ziS]
 rw [zgt]
 simp only [Q71]
def zbx (a:zb p):ℕ:=by
 classical
 exact ∑ j∈zT p a,(a j).val*∏ i∈(zT p a).erase j,p i
lemma zbX (a:zb p):0<zk p a:=by
 unfold zk
 exact prod_pos fun j _=>Q29 (Q19 (p j))
lemma zgu (a:zb p) :
  zad p a=(zbx p a:ℝ)/zk p a:=by
 classical
 have hp0 (j:J):(p j:ℝ)≠0:=Nat.cast_ne_zero.mpr (Q19 (p j))
 have hq:(zk p a:ℝ)≠0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zbX p a))
 apply (eq_div_iff hq).mpr
 have hs:zad p a=∑ j∈zT p a,(a j).val/(p j:ℝ):=by
  unfold zad zT
  symm
  apply sum_filter_of_ne
  intro j _ hj
  contrapose! hj
  simp [hj]
 rw [hs,sum_mul]
 unfold zbx
 push_cast
 apply sum_congr rfl; intro j hj
 have he:zk p a=p j*∏ i∈(zT p a).erase j,p i :=
  (mul_prod_erase _ _ hj).symm
 rw [he]
 push_cast
 field_simp [hp0 j]
lemma ziW (a b:zb p) :
  zad p a-zad p b =
   ((zbx p a:ℤ)*zk p b-
    zbx p b*zk p a:ℤ)/
    ((zk p a*zk p b:ℕ):ℝ):=by
 rw [zgu,zgu]
 have ha:(zk p a:ℝ)≠0:=by positivity [zbX p a]
 have hb:(zk p b:ℝ)≠0:=by positivity [zbX p b]
 push_cast
 field_simp [ha,hb]
lemma zqV
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (a b:zb p) (hab:a≠b) :
  ¬ ((zk p a*zk p b:ℕ):ℤ) ∣
   ((zbx p a:ℤ)*zk p b-
    zbx p b*zk p a):=by
 rintro ⟨k,hk⟩
 apply hab
 apply ziU p hp
 rw [ziW,hk]
 have hq:((zk p a*zk p b:ℕ):ℝ)≠0:=by
  positivity [zbX p a,zbX p b]
 push_cast at hq ⊢
 rw [mul_div_cancel_left₀ _ hq]
 exact zdo k
lemma ziX (a:zb p) :
  zd (zad p a) =
   zd ((zbx p a % zk p a:ℕ)/
    (zk p a:ℝ)):=by
 rw [zgu]
 have hq:(zk p a:ℝ)≠0:=by
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zbX p a))
 have he:(zbx p a:ℝ)/zk p a =
   (zbx p a % zk p a:ℕ)/(zk p a:ℝ)+
    (zbx p a/zk p a:ℕ):=by
  apply (div_eq_iff hq).mpr
  rw [add_mul,div_mul_cancel₀ _ hq]
  norm_cast
  simpa only [Q11] using (Q7b (zbx p a) (zk p a)).symm
 rw [he,zbA]
 have hi:zd ((zbx p a/zk p a:ℕ):ℝ)=1:=by
  exact_mod_cast zdo (zbx p a/zk p a:ℕ)
 rw [hi,Q10]
lemma ziY
  (hp:Pairwise fun i j=>(p i).Coprime (p j)) (Q:ℕ)
  (F:Finset (zb p))
  (hF:∀ a∈F,zk p a≤Q):F.card≤Q^2:=by
 classical
 let e:F→Fin Q×Fin Q:=fun a =>
  (⟨zk p a-1,by
    have:=zbX p a
    have:=hF a a.property
    omega⟩,
   ⟨zbx p a % zk p a,
    (Nat.mod_lt _ (zbX p a)).trans_le (hF a a.property)⟩)
 have he:Function.Injective e:=by
  intro a b hab
  have hq:zk p a=zk p b:=by
    have h:=congrArg (fun t:Fin Q×Fin Q=>t.1.val) hab
    have:=zbX p a
    have:=zbX p b
    change zk p a-1=zk p b-1 at h
    omega
  have hn:zbx p a % zk p a=
     zbx p b % zk p b :=
    congrArg (fun t:Fin Q×Fin Q=>t.2.val) hab
  apply Subtype.ext
  apply ziU p hp
  rw [zdE,ziX,ziX,hn,hq]
  rw [Q4c,zbW]
  norm_num
 have hcard:=Qb7 e he
 simpa only [Q8e,Fintype.card_prod,Q67,sq] using hcard
lemma zfv (k:ℤ) (q:ℕ) (hq:0<q)
  (hnd:¬ (q:ℤ)∣k):1/(q:ℝ)≤zE ((k:ℝ)/q):=by
 have hqR:0<(q:ℝ):=Nat.cast_pos.mpr hq
 let n:=round ((k:ℝ)/q)
 have hn:k-(q:ℤ)*n≠0:=by
  intro he
  apply hnd
  exact ⟨n,by linarith⟩
 have hI:(1:ℤ)≤|k-(q:ℤ)*n|:=by
  have:=abs_pos.mpr hn
  omega
 have hR:(1:ℝ)≤|(k:ℝ)-(q:ℝ)*(n:ℝ)|:=by exact_mod_cast hI
 have he:|(k:ℝ)-(q:ℝ)*(n:ℝ)|=(q:ℝ)*zE ((k:ℝ)/q):=by
  calc
   _=|(q:ℝ)*((k:ℝ)/q-(n:ℝ))|:=by congr 1; field_simp
   _=_:=by rw [Q5f,abs_of_pos hqR]; rfl
 rw [he] at hR
 exact (Q46 hqR).mpr (by simpa only [Q11] using hR)
lemma zqW (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (a b:zb p) (hab:a≠b) (Q:ℕ)
  (ha:zk p a≤Q) (hb:zk p b≤Q)
  (m:ℕ) (hma:m.Coprime (zk p a))
  (hmb:m.Coprime (zk p b)) :
  1/(Q:ℝ)^2≤zE (m*zad p a-m*zad p b):=by
 have hQ:0<Q:=(zbX p a).trans_le ha
 let q:=zk p a*zk p b
 let k:ℤ:=(zbx p a:ℤ)*zk p b-
  zbx p b*zk p a
 have hq:0<q:=Nat.mul_pos (zbX p a) (zbX p b)
 have hmk:¬ (q:ℤ)∣(m:ℤ)*k:=by
  intro h
  have hc:IsCoprime (q:ℤ) (m:ℤ):=(hma.mul_right hmb).symm.cast
  exact zqV p hp a b hab (hc.dvd_of_dvd_mul_left h)
 have hr:=zfv ((m:ℤ)*k) q hq hmk
 have he:m*zad p a-m*zad p b=((m:ℤ)*k:ℤ)/(q:ℝ):=by
  rw [← Q8c,ziW]
  dsimp only [k,q]
  push_cast
  ring
 rw [he]
 apply Q65 _ hr
 apply Q63 (Nat.cast_pos.mpr hq)
 have hqq:=Nat.mul_le_mul ha hb
 simpa only [q,sq,Q26] using (show (zk p a:ℝ)*(zk p b:ℝ)≤(Q:ℝ)*(Q:ℝ) by exact_mod_cast hqq)
lemma zqX {I:Type*} [Fintype I] [DecidableEq I]
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (a:I→zb p) (hinj:Function.Injective a) (Q:ℕ) (hQ:0<Q)
  (ha:∀ i,zk p (a i)≤Q)
  (m:ℕ) (hm:∀ i,m.Coprime (zk p (a i)))
  (L:ℕ) (f:Fin L→ℂ) :
  (∑ i,‖∑ n:Fin L,f n*zd (-(n:ℝ)*(m*zad p (a i)))‖^2) ≤
   (L+(Q:ℝ)^4/2)*∑n,‖f n‖^2:=by
 have hc:Fintype.card I≤Q^2:=by
  have hh:=ziY p hp Q (univ.image a) (by
   intro b hb
   obtain ⟨i,_,rfl⟩:=mem_image.mp hb
   exact ha i)
  simpa only [card_image_of_injective _ hinj,card_univ] using hh
 have hs (i j:I) (hij:i≠j) :
   1/(Q:ℝ)^2≤zE (m*zad p (a j)-m*zad p (a i)) :=
  zqW p hp (a j) (a i) (fun h=>hij (hinj h).symm) Q (ha j) (ha i) m (hm j) (hm i)
 have hh:=zqP (fun i=>m*zad p (a i)) L (1/(Q:ℝ)^2)
  (by positivity) hs f
 apply hh.trans
 apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _=>Q7 _)
 apply add_le_add_right
 have hQR:(0:ℝ)<Q:=Nat.cast_pos.mpr hQ
 calc
  (Fintype.card I:ℝ)/(2*(1/(Q:ℝ)^2))≤(Q:ℝ)^2/(2*(1/(Q:ℝ)^2)):=by
   exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  _=(Q:ℝ)^4/2:=by field_simp
def zbc (q:ℕ) (x:ZMod q):ℝ :=
 (if x=0 then (q:ℝ) else 0)-1
lemma zqY {q:ℕ} [NeZero q] (x:ZMod q) :
  (∑ a:ZMod q,if a≠0 then ZMod.stdAddChar (a*x) else 0)=
   (zbc q x:ℂ):=by
 classical
 have hs:=Q28 x (Q13 q)
 have he:(∑ a:ZMod q,ZMod.stdAddChar (a*x))=
   (∑ a:ZMod q,if a≠0 then ZMod.stdAddChar (a*x) else 0)+1:=by
  calc
   _=∑ a:ZMod q,((if a≠0 then ZMod.stdAddChar (a*x) else 0)+if a=0 then 1 else 0):=by
    apply sum_congr rfl; intro a _
    by_cases ha:a=0 <;> simp [ha,Q12]
   _=_:=by simp only [sum_add_distrib,sum_ite_eq',mem_univ,Q25]
 have hs':(∑ a:ZMod q,ZMod.stdAddChar (a*x))=if x=0 then (q:ℂ) else 0:=by
  simpa only [Q1b,apply_ite,Q61] using hs
 unfold zbc
 push_cast
 rw [hs'] at he
 split_ifs at*<;> push_cast <;> linear_combination -he
omit [∀ j,NeZero (p j)] in
lemma ziZ [DecidableEq J] (U:Finset J) (a:zb p) :
  zT p a=U↔∀j,(a j≠0↔j∈U):=by
 simp only [Finset.ext_iff,zT,mem_filter,mem_univ,Q62]
lemma zqZ [DecidableEq J] (U : Finset J) (z : zb p) :
    (∑ a : zb p, if zT p a=U then zq p a z else 0)=
      ∏ j∈U, (zbc (p j) (z j) : ℂ) := by
  classical
  let w := fun j (a : ZMod (p j)) =>
    if (if j∈U then a≠0 else a=0) then ZMod.stdAddChar (a*z j) else 0
  have he (a : zb p) : (if zT p a=U then zq p a z else 0)=∏j, w j (a j) := by
    by_cases ha : zT p a=U
    · rw [if_pos ha]
      apply prod_congr rfl; intro j _
      have hj := (ziZ p U a).mp ha j
      by_cases hU : j∈U <;> simp_all [w]
    · rw [if_neg ha]
      have hn : ∃j, ¬ (a j≠0 ↔ j∈U) := by
        simpa only [ziZ, not_forall] using ha
      obtain ⟨j,hj⟩ := hn
      symm
      apply prod_eq_zero (mem_univ j)
      by_cases hU : j∈U <;> simp_all [w]
  simp only [he]
  rw [← Q3a]
  have hj (j : J) : (∑ a : ZMod (p j), w j a)=if j∈U then (zbc (p j) (z j) : ℂ) else 1 := by
    by_cases hU : j∈U
    · simp only [w, hU, Q25]
      exact zqY (z j)
    · simp only [w, hU, Q1f, sum_ite_eq', mem_univ, Q25, zero_mul, Q12]
  simp_rw [hj]
  rw [prod_ite_mem]
  simp
def zz [DecidableEq J] (U:Finset J) (z:zb p):ℝ :=
 ∏j∈U,zbc (p j) (z j)
lemma zra [DecidableEq J] (U:Finset J) (z:zb p) :
  (zz p U z:ℂ)=∑a∈univ.filter (fun a=>zT p a=U),zq p a z:=by
 rw [sum_filter,zqZ]
 simp only [zz,Complex.ofReal_prod]
lemma zrb (a z:zb p):zq p a (-z)=conj (zq p a z):=by
 rw [zgr,zgq,zgr]
lemma zja (a z w:zb p) :
  zq p a (z-w)=zq p a z*conj (zq p a w):=by
 rw [Q2b,ziR,zrb]
def zaR [DecidableEq J] (c:zb p→ℂ) (z:zb p):ℂ :=
 ∑a,c a*zq p a z
lemma zjb [DecidableEq J] (c:zb p→ℂ) :
  (𝔼 z,‖zaR p c z‖^2)=∑a,‖c a‖^2:=by
 have he:(𝔼 z,zaR p c z*conj (zaR p c z))=
   ∑a,c a*conj (c a):=by
  simp only [zaR,Q98,sum_mul,mul_sum,map_mul]
  rw [expect_sum_comm]
  apply sum_congr rfl; intro a _
  rw [expect_sum_comm]
  have he a b z:c a*zq p a z*(conj (c b)*conj (zq p b z))=
    c a*conj (c b)*(zq p a z*conj (zq p b z)):=by ring
  simp only [he,← mul_expect,ziV]
  simp
 apply Complex.ofReal_injective
 simpa only [Q4c,← Q80,← Q57,
  ← Complex.ofReal_expect] using he
lemma zrc [DecidableEq J] (f:zb p→ℂ) (z:zb p) :
  zaR p (fun a=>𝔼 x,f x*conj (zq p a x)) z=f z:=by
 classical
 unfold zaR
 simp_rw [Finset.expect_mul]
 rw [← expect_sum_comm]
 have he x:(∑a,f x*conj (zq p a x)*zq p a z)=
   f x*(Fintype.card (zb p))*(if z=x then 1 else 0):=by
  simp_rw [Qd,Q11 (conj _),← zja]
  rw [← mul_sum]
  have hs:=zgt p (z-x)
  simp_rw [zgr p _ (z-x)]
  rw [expect_eq_sum_div_card] at hs
  have hc:(Fintype.card (zb p):ℂ)≠0:=by
   exact Nat.cast_ne_zero.mpr Q14
  have hs':=(div_eq_iff hc).mp hs
  rw [hs']
  simp only [Q71]
  ring
 simp only [he,expect_eq_sum_div_card,mul_ite,Q10,mul_zero,
  sum_ite_eq,mem_univ,Q25,card_univ]
 exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Q14)
omit [Fintype J] in
lemma zjc [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j)) (B : Finset J) (z : zb p) :
    ∃ a : ℕ, a < ∏j∈B, p j ∧ ∀n : ℕ,
      (∀j∈B, (n : ZMod (p j))=z j) ↔ n % (∏j∈B, p j)=a := by
  classical
  let q := ∏j : B, p j
  have hq : 0 < q := prod_pos fun j _ => Q29 (Q19 (p j))
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hpB : Pairwise fun i j : B => (p i).Coprime (p j) := fun i j hij =>
    hp (Subtype.val_injective.ne hij)
  let e := ZMod.prodEquivPi (fun j : B => p j) hpB
  let w := e.symm (fun j : B => z j)
  have hval := ZMod.val_lt w
  have hqe : q=∏j∈B, p j := prod_coe_sort B p
  refine ⟨w.val, by simpa only [← hqe] using hval, ?_⟩
  intro n
  have he : (∀j∈B, (n : ZMod (p j))=z j) ↔ (n : ZMod q)=w := by
    constructor
    · intro h
      apply e.injective
      rw [e.apply_symm_apply]
      funext j
      simp only [e, Q6d, Q1c]
      exact h j j.property
    · intro h j hj
      have hh := congrArg (fun u => e u ⟨j,hj⟩) h
      have hw : e w=(fun j : B => z j) := e.apply_symm_apply _
      rw [hw] at hh
      simpa only [e, Q6d, Q1c] using hh
  rw [he, ← hqe]
  constructor
  · intro h
    simpa only [Q72] using congrArg ZMod.val h
  · intro h
    apply Qaa
    simpa only [Q72] using h
omit [∀j,NeZero (p j)] in
lemma zrd [DecidableEq J]
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (B:Finset J) (a:zb p) (hB:Disjoint B (zT p a)) :
  (∏j∈B,p j).Coprime (zk p a):=by
 apply Nat.coprime_prod_left_iff.mpr
 intro i hi
 apply Nat.coprime_prod_right_iff.mpr
 intro j hj
 exact hp (fun he=>(disjoint_left.mp hB hi) (he ▸ hj))
omit [∀j,NeZero (p j)] in
lemma zre [DecidableEq J] (B : Finset J) (z : zb p) (n : ℕ) :
    (∏j∈B, (if (n : ZMod (p j))=z j then (p j : ℂ) else 0))=
      (∏j∈B, p j : ℕ)*(if ∀j∈B, (n : ZMod (p j))=z j then 1 else 0) := by
  classical
  by_cases h : ∀j∈B, (n : ZMod (p j))=z j
  · rw [if_pos h, Q10]
    push_cast
    apply prod_congr rfl; intro j hj
    rw [if_pos (h j hj)]
  · rw [if_neg h, mul_zero]
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    exact prod_eq_zero hj (if_neg he)
omit [∀j,NeZero (p j)] in
lemma zrf [DecidableEq J] (B : Finset J) (z : zb p) (n : ℕ) :
    (zz p B (z-fun j => (n : ZMod (p j))) : ℂ)=
      ∑S∈B.powerset, (-1 : ℂ)^(B\S).card*(∏j∈S, p j : ℕ)*
        (if ∀j∈S, (n : ZMod (p j))=z j then 1 else 0) := by
  classical
  simp only [zz, Complex.ofReal_prod]
  have he j : (zbc (p j) ((z-fun j => (n : ZMod (p j))) j) : ℂ)=
      (if (n : ZMod (p j))=z j then (p j : ℂ) else 0)+(-1) := by
    dsimp only [zbc, Q74]
    by_cases hn : (n : ZMod (p j))=z j
    · simp [hn, Q2b]
    · have hz : z j-(n : ZMod (p j))≠0 := fun h => hn (sub_eq_zero.mp h).symm
      simp [hn, hz]
  simp only [he]
  rw [prod_add]
  apply sum_congr rfl; intro S _
  rw [zre]
  simp only [prod_const]
  ring
lemma zrg {I T:Type*} [Fintype I] [DecidableEq I]
  (S:Finset T) (v:T→I→ℂ) (sgn:T→ℂ) (C:ℝ) (hC:0≤C)
  (hsgn:∀t∈S,‖sgn t‖≤1) (hv:∀t∈S,(∑i,‖v t i‖^2)≤C^2) :
  (∑i,‖∑t∈S,sgn t*v t i‖^2)≤(S.card*C)^2:=by
 let w:T→EuclideanSpace ℂ I:=fun t=>sgn t•WithLp.toLp 2 (v t)
 have hw t (ht:t∈S):‖w t‖≤C:=by
  have hh:‖(WithLp.toLp 2 (v t):EuclideanSpace ℂ I)‖≤C:=by
   apply (Qa0 (Qa _) hC).mp
   rw [Q95]
   exact hv t ht
  exact (norm_smul_le _ _).trans (by nlinarith [hsgn t ht,Qa (sgn t)])
 have hh:‖∑t∈S,w t‖≤S.card*C:=by
  calc
   _≤∑t∈S,‖w t‖:=Q1e _ _
   _≤∑_t∈S,C:=sum_le_sum fun t ht=>hw t ht
   _=_:=by simp
 have he:(∑t∈S,w t)=(WithLp.toLp 2 (fun i=>∑t∈S,sgn t*v t i):EuclideanSpace ℂ I):=by
  ext i
  simp only [w,WithLp.ofLp_sum,Q68,WithLp.ofLp_smul,
   Q60,Q16]
 rw [he,← Qa0 (Qa _) (mul_nonneg (Q0 _) hC),Q95] at hh
 exact hh
lemma zrh {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (L q a : ℕ) (hq : 0 < q) (ha : a < q) :
    (∑ n ∈ range L, if n%q=a then f n else 0)=
      ∑ t ∈ range (L/q+1), if a+q*t<L then f (a+q*t) else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  symm
  apply sum_bij (fun t _ => a+q*t)
  · intro t ht
    obtain ⟨_, ht⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr ht, by rw [Qbc, Q33 ha]⟩
  · intro t ht u hu he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨hn, hnq⟩ := mem_filter.mp hn
    have hnL := mem_range.mp hn
    have he : a+q*(n/q)=n := by rw [← hnq]; exact Q7b n q
    refine ⟨n/q, mem_filter.mpr ⟨mem_range.mpr ?_, by rwa [he]⟩, he⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hnL))
  · intro t _
    rfl
lemma zri {I : Type*} [Fintype I] [DecidableEq I]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (b : I → zb p) (hinj : Function.Injective b) (Q : ℕ) (hQ : 0 < Q)
    (hb : ∀ i, zk p (b i) ≤ Q)
    (q : ℕ) (hq : 0 < q) (hcop : ∀ i, q.Coprime (zk p (b i)))
    (L a : ℕ) (ha : a < q) (f : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ n<L, ‖f n‖ ≤ M) :
    (∑ i, ‖∑ n∈range L, if n%q=a then f n*zd (-(n : ℝ)*zad p (b i)) else 0‖^2) ≤
      ((L/q+1 : ℕ)+(Q : ℝ)^4/2)*(L/q+1 : ℕ)*M^2 := by
  let K := L/q+1
  let g : Fin K → ℂ := fun t => if a+q*t.val<L then f (a+q*t.val) else 0
  have hg t : ‖g t‖ ≤ M := by
    dsimp only [g]
    split_ifs with ht
    · exact hf _ ht
    · simpa using hM
  have hsum : ∑t, ‖g t‖^2 ≤ (K : ℝ)*M^2 := by
    calc
      _ ≤ ∑_t : Fin K, M^2 := sum_le_sum fun t _ => pow_le_pow_left₀ (Qa _) (hg t) 2
      _ = _ := by simp
  have hh := zqX p hp b hinj Q hQ hb q hcop K g
  have he i : (∑ n∈range L, if n%q=a then f n*zd (-(n : ℝ)*zad p (b i)) else 0)=
      zd (-(a : ℝ)*zad p (b i))*
        ∑t : Fin K, g t*zd (-(t : ℝ)*(q*zad p (b i))) := by
    rw [zrh _ L q a hq ha, mul_sum]
    dsimp only [g]
    rw [Q35 (fun t : ℕ => zd (-(a : ℝ)*zad p (b i))*
      ((if a+q*t<L then f (a+q*t) else 0)*zd (-(t : ℝ)*(q*zad p (b i))))) K]
    apply sum_congr rfl; intro t _
    by_cases hn : a+q*t<L
    · simp only [hn, Q25]
      push_cast
      rw [show -(a+q*t)*zad p (b i) =
        -(a : ℝ)*zad p (b i)+(-(t : ℝ)*(q*zad p (b i))) by ring,
        zbA]
      ring
    · simp only [hn, Q1f, zero_mul, mul_zero]
  simp only [he, Q36, zbW, Q2c]
  exact hh.trans (by
    have hK : (0 : ℝ) ≤ K := Q0 K
    calc
      _ ≤ ((K : ℝ)+(Q : ℝ)^4/2)*((K : ℝ)*M^2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring)
lemma zrj {I:Type*} [Fintype I] [DecidableEq I]
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (b:I→zb p) (hinj:Function.Injective b) (Q:ℕ) (hQ:0<Q)
  (hb:∀i,zk p (b i)≤Q)
  (q:ℕ) (hq:0<q) (hcop:∀i,q.Coprime (zk p (b i)))
  (L:ℕ) (hL:0<L) (hsmall:2*(q:ℝ)≤L)
  (hsmall':(q:ℝ)*Q^4≤L) (a:ℕ) (ha:a<q)
  (f:ℕ→ℂ) (M:ℝ) (hM:0≤M) (hf:∀n<L,‖f n‖≤M) :
  (∑i,‖((q:ℂ)/L)*∑n∈range L,
   if n%q=a then f n*zd (-(n:ℝ)*zad p (b i)) else 0‖^2)≤4*M^2:=by
 have h:=zri p hp b hinj Q hQ hb q hq hcop L a ha f M hM hf
 have hqR:(0:ℝ)<q:=Nat.cast_pos.mpr hq
 have hLR:(0:ℝ)<L:=Nat.cast_pos.mpr hL
 have hK:(q:ℝ)*(L/q+1:ℕ)≤(3/2:ℝ)*L:=by
  push_cast
  have hd:((L/q:ℕ):ℝ)≤(L:ℝ)/q:=Nat.cast_div_le
  have hh:=mul_le_mul_of_nonneg_left hd (le_of_lt hqR)
  rw [mul_div_cancel₀ _ (ne_of_gt hqR)] at hh
  nlinarith
 have hQB:(q:ℝ)*((L/q+1:ℕ)+(Q:ℝ)^4/2)≤2*L:=by nlinarith
 have hprod:(q:ℝ)^2*((L/q+1:ℕ)+(Q:ℝ)^4/2)*(L/q+1:ℕ)≤4*(L:ℝ)^2:=by
  have hh:=mul_le_mul hQB hK (by positivity:(0:ℝ)≤(q:ℝ)*(L/q+1:ℕ)) (by positivity:(0:ℝ)≤2*L)
  nlinarith
 have hconst:((q:ℝ)/L)^2*((L/q+1:ℕ)+(Q:ℝ)^4/2)*(L/q+1:ℕ)≤4:=by
  rw [show ((q:ℝ)/L)^2*((L/q+1:ℕ)+(Q:ℝ)^4/2)*(L/q+1:ℕ) =
   ((q:ℝ)^2*((L/q+1:ℕ)+(Q:ℝ)^4/2)*(L/q+1:ℕ))/(L:ℝ)^2 by ring]
  exact (Q46 (Q89 hLR)).mpr hprod
 simp only [Q36,Q8b,Q3b,Q3c,← mul_sum]
 calc
  _≤((q:ℝ)/L)^2*(((L/q+1:ℕ)+(Q:ℝ)^4/2)*(L/q+1:ℕ)*M^2) :=
   mul_le_mul_of_nonneg_left h (Q7 _)
  _≤4*M^2:=by nlinarith [mul_le_mul_of_nonneg_right hconst (Q7 M)]
def zbG [DecidableEq J] (L:ℕ) (f:ℕ→ℂ)
  (B:Finset J) (z a:zb p):ℂ :=
 (L:ℂ)⁻¹*∑n∈range L,f n*zd (-(n:ℝ)*zad p a)*
  (zz p B (z-fun j=>(n:ZMod (p j))):ℂ)
omit [∀j,NeZero (p j)] in
lemma zrk [DecidableEq J] (L:ℕ) (f:ℕ→ℂ)
  (B:Finset J) (z a:zb p) :
  zbG p L f B z a=
   ∑S∈B.powerset,(-1:ℂ)^(B\S).card*
    (((∏j∈S,p j:ℕ):ℂ)/L)*
     (∑n∈range L,if ∀j∈S,(n:ZMod (p j))=z j then
      f n*zd (-(n:ℝ)*zad p a) else 0):=by
 classical
 unfold zbG
 simp_rw [zrf,mul_sum]
 rw [sum_comm]
 apply sum_congr rfl; intro S _
 apply sum_congr rfl; intro n _
 split_ifs
 · simp only [Q10]; ring
 · simp only [mul_zero]
lemma zrl [DecidableEq J] {I:Type*} [Fintype I] [DecidableEq I]
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (a:I→zb p) (hinj:Function.Injective a) (Q:ℕ) (hQ:0<Q)
  (ha:∀i,zk p (a i)≤Q)
  (B:Finset J) (hB:∏j∈B,p j≤Q)
  (hdis:∀i,Disjoint B (zT p (a i))) (z:zb p)
  (L:ℕ) (hL:0<L) (hsmall:2*(Q:ℝ)≤L)
  (hsmall':(Q:ℝ)^5≤L) (f:ℕ→ℂ) (M:ℝ) (hM:0≤M)
  (hf:∀n<L,‖f n‖≤M) :
  (∑i,‖zbG p L f B z (a i)‖^2)≤4*M^2*4^B.card:=by
 classical
 let v:=fun (S:Finset J) (i:I)=>(((∏j∈S,p j:ℕ):ℂ)/L)*
  ∑n∈range L,if ∀j∈S,(n:ZMod (p j))=z j then
   f n*zd (-(n:ℝ)*zad p (a i)) else 0
 let sgn:=fun S:Finset J=>(-1:ℂ)^(B\S).card
 have hv S (hS:S∈B.powerset):(∑i,‖v S i‖^2)≤(2*M)^2:=by
  have hSB:=mem_powerset.mp hS
  have hq:0<∏j∈S,p j:=prod_pos fun j _=>Q29 (Q19 (p j))
  have hqB:0<∏j∈B,p j:=prod_pos fun j _=>Q29 (Q19 (p j))
  have hqQ:∏j∈S,p j≤Q:=(Q8d hqB (prod_dvd_prod_of_subset S B p hSB)).trans hB
  have hqR:((∏j∈S,p j:ℕ):ℝ)≤Q:=Nat.cast_le.mpr hqQ
  obtain ⟨b,hb,he⟩:=zjc p hp S z
  have hcp i:(∏j∈S,p j).Coprime (zk p (a i)) :=
   zrd p hp S (a i) ((hdis i).mono_left hSB)
  have h:=zrj p hp a hinj Q hQ ha (∏j∈S,p j) hq hcp L hL
   (by linarith) (by nlinarith [mul_le_mul_of_nonneg_right hqR (Q32 (Q0 Q) 4)])
   b hb f M hM hf
  dsimp only [v]
  simp only [he]
  exact h.trans_eq (by ring)
 have hsgn S (_hS:S∈B.powerset):‖sgn S‖≤1:=by simp [sgn]
 have hh:=zrg B.powerset v sgn (2*M) (by positivity) hsgn hv
 have he i:zbG p L f B z (a i)=∑S∈B.powerset,sgn S*v S i:=by
  rw [zrk]
  apply sum_congr rfl; intro S _
  dsimp only [sgn,v]
  ring
 simp only [he]
 apply hh.trans_eq
 rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
 rw [Q3c,Q3c,← Q52,Nat.mul_comm B.card 2,Q52]
 ring
def zaO [DecidableEq J] (W:Finset J)
 (z x:zb p):zb p:=fun j=>if j∈W then z j else x j
omit [Fintype J] [∀j,NeZero (p j)] in
lemma zrm [DecidableEq J] (U W : Finset J) (z x : zb p) :
    zz p U (zaO p W z x)=
      zz p (U∩W) z*zz p (U\W) x := by
  classical
  have he : U=(U∩W)∪(U\W) := by rw [union_comm, sdiff_union_inter]
  conv_lhs => rw [he]
  rw [zz, prod_union (disjoint_sdiff_inter U W).symm]
  congr 1
  · apply prod_congr rfl; intro j hj
    simp only [zaO, (mem_inter.mp hj).2, Q25]
  · apply prod_congr rfl; intro j hj
    simp only [zaO, (mem_sdiff.mp hj).2, Q1f]
omit [Fintype J] [∀j,NeZero (p j)] in
lemma zjd [DecidableEq J] (W:Finset J) (z x t:zb p) :
  zaO p W z x-t=zaO p W (z-t) (x-t):=by
 ext j
 by_cases hj:j∈W <;> simp [zaO,hj]
def zah [DecidableEq J] (L:ℕ) (f:ℕ→ℝ)
  (U:Finset J) (z:zb p):ℝ :=
 (L:ℝ)⁻¹*∑n∈range L,f n*zz p U (z-fun j=>(n:ZMod (p j)))
lemma zgv [DecidableEq J] (L:ℕ) (f:ℕ→ℝ)
  (U W:Finset J) (z x:zb p) :
  (zah p L f U (zaO p W z x):ℂ)=
   zaR p (fun a=>if zT p a=U\W then
    zbG p L (fun n=>(f n:ℂ)) (U∩W) z a else 0) x:=by
 classical
 have he (n:ℕ):(zz p U (zaO p W z x-fun j=>(n:ZMod (p j))):ℂ)=
   (zz p (U∩W) (z-fun j=>(n:ZMod (p j))):ℂ)*
    ∑a∈univ.filter (fun a=>zT p a=U\W),
     zq p a x*conj (zd ((n:ℝ)*zad p a)):=by
  rw [zjd,zrm,Q48,
   zra p (U\W)]
  simp only [zja,zfu]
 simp only [zah,Q48,Complex.ofReal_inv,Q18,
  Q57,he]
 simp only [zaR,zbG,Qa4,zero_mul]
 rw [← sum_filter]
 simp_rw [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl; intro a _
 rw [sum_mul]
 apply sum_congr rfl; intro n _
 rw [show zd (-(n:ℝ)*zad p a)=
   conj (zd ((n:ℝ)*zad p a)) by rw [neg_mul,zcU]]
 ring
lemma zrn [DecidableEq J] (L:ℕ) (f:ℕ→ℝ)
  (U W:Finset J) (z:zb p) :
  (𝔼 x,zah p L f U (zaO p W z x)^2)=
   ∑a∈univ.filter (fun a=>zT p a=U\W),
    ‖zbG p L (fun n=>(f n:ℂ)) (U∩W) z a‖^2:=by
 classical
 have hh:=zjb p (fun a=>if zT p a=U\W then
  zbG p L (fun n=>(f n:ℂ)) (U∩W) z a else 0)
 simp_rw [← zgv p L f U W z,Q1d,Q17,
  sq_abs] at hh
 rw [sum_filter]
 convert hh using 1
 apply sum_congr rfl
 intro a _
 split_ifs <;> simp
lemma zro [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (F : Finset (Finset J)) (W B : Finset J)
    (hF : ∀U∈F, U∩W=B) (Q : ℕ) (hQ : 0 < Q)
    (hden : ∀U∈F, ∏j∈U, p j ≤ Q) (z : zb p)
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(Q : ℝ) ≤ L)
    (hsmall' : (Q : ℝ)^5 ≤ L) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀n<L, |f n| ≤ M) :
    (∑U∈F, 𝔼 x, zah p L f U (zaO p W z x)^2) ≤
      4*M^2*4^B.card := by
  classical
  by_cases hne : F.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity
  obtain ⟨U₀,hU₀⟩ := hne
  have hBU : B⊆U₀ := (hF U₀ hU₀) ▸ inter_subset_left
  have hB : ∏j∈B, p j ≤ Q :=
    (prod_le_prod_of_subset_of_one_le hBU (fun _ _ => Q7f _)
      (fun j _ _ => Q29 (Q19 (p j)))).trans (hden U₀ hU₀)
  let T := fun U : Finset J => univ.filter (fun a : zb p => zT p a=U\W)
  let Ω := F.biUnion T
  have memO (a : Ω) : ∃U∈F, zT p a.val=U\W := by
    obtain ⟨U,hU,ha⟩ := mem_biUnion.mp a.property
    exact ⟨U,hU,(mem_filter.mp ha).2⟩
  have ha (a : Ω) : zk p a.val ≤ Q := by
    obtain ⟨U,hU,he⟩ := memO a
    unfold zk
    rw [he]
    exact (prod_le_prod_of_subset_of_one_le sdiff_subset (fun _ _ => Q7f _)
      (fun j _ _ => Q29 (Q19 (p j)))).trans (hden U hU)
  have hdis (a : Ω) : Disjoint B (zT p a.val) := by
    obtain ⟨U,hU,he⟩ := memO a
    rw [← hF U hU, he]
    exact (disjoint_sdiff_inter U W).symm
  have hpair : (↑F : Set (Finset J)).PairwiseDisjoint T := by
    intro U hU V hV hUV
    apply disjoint_left.mpr
    intro a ha hb
    have hUV' : U\W=V\W := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
    apply hUV
    calc
      U = (U\W)∪(U∩W) := (sdiff_union_inter U W).symm
      _ = (V\W)∪(V∩W) := by rw [hUV', hF U hU, hF V hV]
      _ = V := sdiff_union_inter V W
  have hh := zrl p hp (fun a : Ω => a.val) Subtype.val_injective Q hQ ha
    B hB hdis z L hL hsmall hsmall' (fun n => (f n : ℂ)) M hM
    (fun n hn => by simpa only [Q1d, Q17] using hf n hn)
  rw [sum_coe_sort Ω (fun a => ‖zbG p L (fun n => (f n : ℂ)) B z a‖^2)] at hh
  calc
    _ = ∑U∈F, ∑a∈T U, ‖zbG p L (fun n => (f n : ℂ)) B z a‖^2 := by
      apply sum_congr rfl; intro U hU
      rw [zrn, hF U hU]
    _ = ∑a∈Ω, ‖zbG p L (fun n => (f n : ℂ)) B z a‖^2 := (sum_biUnion hpair).symm
    _ ≤ _ := hh
lemma zrp [DecidableEq J]
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (F:Finset (Finset J)) (Q:ℕ) (hQ:0<Q)
  (hden:∀U∈F,∏j∈U,p j≤Q)
  (L:ℕ) (hL:0<L) (hsmall:2*(Q:ℝ)≤L)
  (hsmall':(Q:ℝ)^5≤L) (f:ℕ→ℝ) (M:ℝ) (hM:0≤M)
  (hf:∀n<L,|f n|≤M) (W:Finset J) (z:zb p) :
  (𝔼 x,∑U∈F,zah p L f U (zaO p W z x)^2) ≤
   4*M^2*5^W.card:=by
 classical
 rw [expect_sum_comm]
 have hmap:∀U∈F,U∩W∈W.powerset:=fun U _=>mem_powerset.mpr inter_subset_right
 rw [← sum_fiberwise_of_maps_to hmap]
 calc
  _≤∑B∈W.powerset,4*M^2*4^B.card:=by
   apply sum_le_sum; intro B _
   exact zro p hp (F.filter (fun U=>U∩W=B)) W B
    (fun _ hU=>(mem_filter.mp hU).2) Q hQ
    (fun U hU=>hden U (mem_filter.mp hU).1) z L hL hsmall hsmall' f M hM hf
  _=_:=by
   rw [← mul_sum]
   congr 1
   simpa only [Q97,Q10,show (4:ℝ)+1=5 by norm_num] using
    sum_pow_mul_eq_add_pow (4:ℝ) 1 W
omit [Fintype J] in
lemma zrq (j:J) (c:ZMod (p j)) :
  (𝔼 t:ZMod (p j),zbc (p j) (t-c))=0:=by
 classical
 have he (t:ZMod (p j)):zbc (p j) (t-c)=
   (if t=c then (p j:ℝ) else 0)-1:=by simp [zbc,Q71]
 simp only [he,expect_eq_sum_div_card]
 simp [Q1b]
omit [Fintype J] in
lemma zje [DecidableEq J] (U:Finset J) (j:J) (hj:j∈U)
  (x c:zb p) :
  (𝔼 t:ZMod (p j),zz p U (Function.update x j t-c))=0:=by
 classical
 have he (t:ZMod (p j)):zz p U (Function.update x j t-c)=
   zbc (p j) (t-c j)*zz p (U.erase j) (x-c):=by
  rw [zz,← mul_prod_erase U (fun a=>zbc (p a) ((Function.update x j t-c) a)) hj]
  simp only [Q74,Q5c]
  congr 1
  apply prod_congr rfl
  intro a ha
  rw [Q2d (mem_erase.mp ha).1]
  rfl
 simp only [he,← expect_mul,zrq,zero_mul]
omit [Fintype J] [∀j,NeZero (p j)] in
lemma zjf [DecidableEq J] (U:Finset J) (j:J) (hj:j∉U)
  (x c:zb p) (t:ZMod (p j)) :
  zz p U (Function.update x j t-c)=zz p U (x-c):=by
 apply prod_congr rfl
 intro a ha
 have haj:a≠j:=fun h=>hj (h ▸ ha)
 simp only [Q74,Q2d haj]
omit [Fintype J] in
lemma zgw [DecidableEq J] (L : ℕ) (f : ℕ → ℝ) (U : Finset J) :
    zak U (zah p L f U) := by
  constructor
  · intro j hj x
    simp only [zah, ← mul_expect, expect_sum_comm, zje p U j hj,
      mul_zero, sum_const_zero]
  · intro j hj x t
    simp only [zah, zjf p U j hj]
lemma zrr [DecidableEq J]
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (F:Finset (Finset J)) (Q:ℕ) (hQ:0<Q)
  (hden:∀U∈F,∏j∈U,p j≤Q)
  (L:ℕ) (hL:0<L) (hsmall:2*(Q:ℝ)≤L)
  (hsmall':(Q:ℝ)^5≤L) (f:ℕ→ℝ) (M:ℝ) (hM:0≤M)
  (hf:∀n<L,|f n|≤M) (k:ℕ) (hk:∀U∈F,U.card≤k)
  (r:ℕ) (hr:1≤r) :
  (𝔼 x,(∑U∈F,zah p L f U x)^(2*r)) ≤
   (((4:ℝ)*(2:ℝ)^(2*r))^k)^r*(4*M^2*5^(r*k))^r:=by
 classical
 apply (zqH F (zah p L f) (fun U _=>zgw p L f U)
  k hk r hr).trans
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have he x:(∑U∈F,zah p L f U x^2)=∑U:F,zah p L f U.val x^2 :=
  (sum_coe_sort F _).symm
 simp only [he]
 apply zqL (fun U:F=>U.val) (fun U=>zah p L f U.val)
  (fun U x y hxy=>ziL U.val _ (zgw p L f U.val) x y hxy)
  k (fun U=>hk U.val U.property) (4*M^2) 5 (by positivity) (by norm_num)
 intro W x
 have h:=zrp p hp F Q hQ hden L hL hsmall hsmall' f M hM hf W x
 have hh (y:zb p):zaO p W x y =
   zD (fun j=>decide (j∈W)) x y:=by
  ext j
  simp [zaO,zD]
 simp_rw [hh] at h
 have hsum (y:zb p) :
   (∑U∈F,zah p L f U (zD (fun j=>decide (j∈W)) x y)^2)=
   ∑U:F,zah p L f U.val (zD (fun j=>decide (j∈W)) x y)^2 :=
  (sum_coe_sort F _).symm
 simp_rw [hsum] at h
 exact h
lemma zrs {I : Type*} [DecidableEq I]
    (U : Finset I) (p : I → ℕ) (hinj : Set.InjOn p (↑U : Set I))
    (hp : ∀i∈U, 1≤p i) (A : ℝ) (hA : 1≤A) (ε : ℝ) (hε : 0≤ε)
    (T : ℕ) (hT : ∀n : ℕ, T≤n → A≤(n : ℝ)^ε) :
    A^U.card ≤ A^T * (∏i∈U, (p i : ℝ))^ε := by
  classical
  let B := U.filter (fun i => p i<T)
  have hB : Set.InjOn p (↑B : Set I) := hinj.mono (filter_subset _ _)
  have hb : B.card≤T := by
    rw [← card_image_of_injOn hB]
    apply (card_le_card (show B.image p⊆range T from ?_)).trans_eq (card_range T)
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_filter.mp hi).2
  have hpart : U.card=B.card+(U\B).card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    exact (Nat.add_sub_of_le (card_le_card (filter_subset _ _))).symm
  calc
    A^U.card = A^B.card * A^(U\B).card := by rw [hpart,pow_add]
    _ ≤ A^T * ∏i∈U\B, (p i : ℝ)^ε := by
      apply mul_le_mul (pow_le_pow_right₀ hA hb) _ (by positivity) (by positivity)
      rw [← prod_const]
      apply prod_le_prod
      · intro i _; linarith
      · intro i hi
        apply hT
        have hni := (mem_sdiff.mp hi).2
        have hui := (mem_sdiff.mp hi).1
        have hn : ¬p i<T := by simpa only [B,mem_filter,hui,Q62] using hni
        omega
    _ ≤ A^T * ∏i∈U, (p i : ℝ)^ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply prod_le_prod_of_subset_of_one_le sdiff_subset
      · intro i hi; positivity
      · intro i hi _
        exact Q66 (by exact_mod_cast hp i hi) hε
    _ = _ := by rw [Q5b]; intro i _; positivity
lemma zrt (A ε:ℝ) (hε:0<ε) :
  ∃ T:ℕ,∀n:ℕ,T≤n→A≤(n:ℝ)^ε:=by
 have ht:=(Q6a hε).comp Q3d
 exact Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop A))
lemma zru [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j)) (hinj : Function.Injective p)
    (F : Finset (Finset J)) (Q : ℕ) (hQ : 0 < Q)
    (hden : ∀U∈F, ∏j∈U, p j ≤ Q)
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(Q : ℝ) ≤ L)
    (hsmall' : (Q : ℝ)^5 ≤ L) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀n<L, |f n| ≤ M) (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 ≤ ε)
    (T : ℕ) (hT : ∀n : ℕ, T≤n → (4:ℝ)*2^(2*r)*5^r≤(n : ℝ)^(2*ε)) :
    (𝔼 x, (∑U∈F, zah p L f U x)^(2*r)) ≤
      (2*M*((4:ℝ)*2^(2*r)*5^r)^T*(Q : ℝ)^ε)^(2*r) := by
  classical
  let A : ℝ := 4*2^(2*r)*5^r
  have hA : 1≤A := by
    dsimp [A]
    have htwo : (1 : ℝ)≤2^(2*r) := Q92 (by norm_num)
    have hfive : (1 : ℝ)≤5^r := Q92 (by norm_num)
    nlinarith
  by_cases hF : F.Nonempty
  · obtain ⟨U,hU,hk⟩ := exists_mem_eq_sup F hF Finset.card
    let k := F.sup Finset.card
    have hcard : ∀U∈F, U.card ≤ k := fun U hU => le_sup hU
    have hb : A^k ≤ A^T*(Q : ℝ)^(2*ε) := by
      rw [show k=U.card from hk]
      apply (zrs U p hinj.injOn (fun i _ => Nat.one_le_iff_ne_zero.mpr (Q19 (p i)))
        A hA (2*ε) (by positivity) T hT).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Q86 (by positivity) _ (by positivity)
      exact_mod_cast hden U hU
    have hh := zrr p hp F Q hQ hden L hL hsmall hsmall' f M hM hf k hcard r hr
    have hc : A^T ≤ (A^T)^2 := by nlinarith [Q92 hA (n:=T)]
    calc
      _ ≤ (((4:ℝ)*2^(2*r))^k)^r*(4*M^2*5^(r*k))^r := hh
      _ = (2*M)^(2*r)*(A^k)^r := by
        dsimp [A]
        rw [show (4:ℝ)=2^2 by norm_num]
        simp only [Q3c, ← Q52, Nat.mul_assoc]
        ring
      _ ≤ (2*M)^(2*r)*((A^T)^2*(Q : ℝ)^(2*ε))^r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))
      _ = _ := by
        change _=(2*M*A^T*(Q : ℝ)^ε)^(2*r)
        have hqr : (Q : ℝ)^(2*ε)=((Q : ℝ)^ε)^2 := by
          rw [←Q3f ((Q : ℝ)^ε) 2,
            ←Q49 (by positivity : 0≤(Q : ℝ))]
          congr 1
          norm_num
          ring
        rw [hqr]
        simp only [Q3c, ←Q52]
        ring
  · simp only [not_nonempty_iff_eq_empty.mp hF,sum_empty,zero_pow (by omega : 2*r≠0),
      Q1]
    positivity
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zdX {E : Type*} [AddCommMonoid E] (f : ℕ → E) (D L : ℕ) (hD : 0<D) :
    (∑n∈range (D*L), f n)=∑j∈range D, ∑t∈range L, f (j+D*t) := by
  classical
  rw [← sum_product' (range D) (range L) (fun j t => f (j+D*t))]
  symm
  apply sum_bij (fun x _ => x.1+D*x.2)
  · intro x hx
    obtain ⟨hj,ht⟩ := mem_product.mp hx
    simp only [mem_range] at hj ht ⊢
    nlinarith
  · intro x hx y hy he
    obtain ⟨hxj,hxt⟩ := mem_product.mp hx
    obtain ⟨hyj,hyt⟩ := mem_product.mp hy
    have hj : x.1=y.1 := by
      have hh := congrArg (fun n => n%D) he
      simpa only [Qbc,Q33 (mem_range.mp hxj),
        Q33 (mem_range.mp hyj)] using hh
    have ht : x.2=y.2 := by rw [hj] at he; exact (Nat.mul_left_cancel hD (Nat.add_left_cancel he))
    exact Prod.ext hj ht
  · intro n hn
    refine ⟨(n%D,n/D), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n hD),mem_range.mpr ?_⟩,
      Q7b n D⟩
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    simpa only [Q11] using mem_range.mp hn
  · intro x _; rfl
end SquareDifference
namespace SquareDifference
open Finset
section Fiber
variable {J:Type*} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J]
 (p:J→ℕ) [instNeZeropj:∀j,NeZero (p j)]
omit [Fintype J] [DecidableEq J] [∀j,NeZero (p j)] in
lemma zrw (j:J) (x:ZMod (p j)) :
  zbc (p j) x+1=if x=0 then (p j:ℝ) else 0:=by
 unfold zbc
 split_ifs <;> ring
omit [∀j,NeZero (p j)] in
lemma zrx (B : Finset J) (z : zb p) :
    (∑W∈B.powerset,zz p W z)=
      if ∀j∈B,z j=0 then (∏j∈B,p j : ℝ) else 0 := by
  classical
  have he : (∑W∈B.powerset,zz p W z)=∏j∈B,(zbc (p j) (z j)+1) := by
    simpa only [zz,prod_const_one,Q10] using
      (prod_add (fun j => zbc (p j) (z j)) (fun _ => (1:ℝ)) B).symm
  rw [he]
  simp only [zrw]
  by_cases h : ∀j∈B,z j=0
  · rw [if_pos h]
    exact prod_congr rfl (fun j hj => if_pos (h j hj))
  · rw [if_neg h]
    push Not at h
    obtain ⟨j,hj,hz⟩ := h
    exact prod_eq_zero hj (if_neg hz)
omit [Fintype J] [∀j,NeZero (p j)] in
lemma zry (U W:Finset J) (hUW:Disjoint U W) (z:zb p) :
  zz p (U∪W) z=zz p U z*zz p W z:=by
 exact prod_union hUW
lemma zrz {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (U B : Finset J) (hUB : Disjoint U B) (z x : zb p) :
    (∑W∈B.powerset,zz p (U∪W) (zaO p B z x))=
      zz p U x*(if ∀j∈B,z j=0 then (∏j∈B,p j : ℝ) else 0) := by
  have he (W : Finset J) (hW : W∈B.powerset) :
      zz p (U∪W) (zaO p B z x)=zz p U x*zz p W z := by
    have hWB := mem_powerset.mp hW
    rw [zry p U W (hUB.mono_right hWB)]
    congr 1
    · apply prod_congr rfl
      intro j hj
      simp only [zaO,if_neg (disjoint_left.mp hUB hj)]
    · apply prod_congr rfl
      intro j hj
      simp only [zaO,if_pos (hWB hj)]
  rw [sum_congr rfl he,← mul_sum,zrx]
lemma zrA (L:ℕ) (f:ℕ→ℝ) (U B:Finset J)
  (hUB:Disjoint U B) (z x:zb p) :
  (∑W∈B.powerset,zah p L f (U∪W) (zaO p B z x))=
   ((∏j∈B,p j:ℝ)/(L:ℝ))*∑n∈range L,
    if ∀j∈B,(n:ZMod (p j))=z j then
     f n*zz p U (x-fun j=>(n:ZMod (p j))) else 0:=by
 simp only [zah,← mul_sum]
 rw [sum_comm]
 have he (n:ℕ):(∑W∈B.powerset,f n*zz p (U∪W)
   (zaO p B z x-fun j=>(n:ZMod (p j))))=
   (∏j∈B,p j:ℝ)*(if ∀j∈B,(n:ZMod (p j))=z j then
    f n*zz p U (x-fun j=>(n:ZMod (p j))) else 0):=by
  rw [← mul_sum,zjd,zrz p U B hUB]
  simp only [Q74,Q71,eq_comm (a:=z _) ]
  split_ifs <;> ring
 simp_rw [he]
 rw [← mul_sum]
 ring
end Fiber
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
section FrozenAnalysis
variable {J:Type*} [instFintypeJ:Fintype J] [DecidableEq J]
 {X:J→Type*} [instFintypeXj:∀j,Fintype (X j)] [instNonemptyXj:∀j,Nonempty (X j)] [instDecidableEqXj:∀j,DecidableEq (X j)]
def zs (B:Finset J) (z x:∀j,X j):∀j,X j :=
 fun j=>if j∈B then z j else x j
lemma zrF {J:Type*}
  [Fintype J]
  [DecidableEq J]
  {X:J→Type*}
  [(j:J)→Fintype (X j)]
  [∀ (j:J),Nonempty (X j)]
  [(j:J)→DecidableEq (X j)] (F:(∀j,X j)→ℝ) (hF:∀x,0≤F x) (j:J) (t:X j) :
  (𝔼 x,F (Function.update x j t))≤(Fintype.card (X j):ℝ)*(𝔼 x,F x):=by
 have hc:(Fintype.card (X j):ℝ)≠0:=Nat.cast_ne_zero.mpr Q14
 calc
  _≤𝔼 x,(Fintype.card (X j):ℝ)*(𝔼 u:X j,F (Function.update x j u)):=by
   apply expect_le_expect
   intro x _
   rw [expect_eq_sum_div_card,card_univ,mul_div_cancel₀ _ hc]
   exact single_le_sum (fun u _=>hF _) (mem_univ t)
  _=_:=by rw [← mul_expect,zdU]
lemma zjh (F:(∀j,X j)→ℝ) (hF:∀x,0≤F x) (B:Finset J) (z:∀j,X j) :
  (𝔼 x,F (zs B z x))≤(∏j∈B,(Fintype.card (X j):ℝ))*(𝔼 x,F x):=by
 induction B using Qe with
 | empty =>
  have he (x:∀j,X j):zs ∅ z x=x:=by ext j; simp [zs]
  simp only [he,prod_empty,Q2c,le_refl]
 | @insert j B hj ih =>
  have he (x:∀j,X j):zs (insert j B) z x=
    zs B z (Function.update x j (z j)):=by
   ext i
   by_cases hi:i=j
   · subst i; simp [zs,hj]
   · simp [zs,hi]
  simp_rw [he]
  apply (zrF (fun x=>F (zs B z x)) (fun x=>hF _) j (z j)).trans
  rw [prod_insert hj,Qd]
  exact mul_le_mul_of_nonneg_left ih (Q0 _)
end FrozenAnalysis
end SquareDifference
namespace SquareDifference
open Finset
lemma zji {V X:Type*} [Fintype V] [DecidableEq V]
  (L:((V→X)→ℝ) →ₗ[ℝ] ℝ) (v:V) (F:V→X→ℝ) :
  zj L F=L (fun z=>F v (z v)*∏w:{w:V // w≠v},F w (z w)):=by
 unfold zj
 congr 1; funext z
 rw [prod_eq_mul_prod_sdiff_singleton v _ (by simp)]
 congr 1
 exact prod_subtype (univ\{v}) (by intro w; simp) _
lemma zrH {V X:Type*} [Fintype V] [DecidableEq V]
  (L:((V→X)→ℝ) →ₗ[ℝ] ℝ) (v:V) (F:V→X→ℝ) (f g:X→ℝ) :
  zj L (Function.update F v f)-zj L (Function.update F v g)=
   L (fun z=>(f (z v)-g (z v))*∏w:{w:V // w≠v},F w (z w)):=by
 rw [zji L v,zji L v,←map_sub]
 congr 1; funext z
 have hf (w:{w:V // w≠v}):Function.update F v f (w:V)=F w:=Q2d w.property _ _
 have hg (w:{w:V // w≠v}):Function.update F v g (w:V)=F w:=Q2d w.property _ _
 simp only [Q5c,hf,hg,Q74,Q96]
lemma zrI {V X:Type*} [Fintype V] [DecidableEq V]
  (L:((V→X)→ℝ) →ₗ[ℝ] ℝ) (F G:V→X→ℝ) (E:V→ℝ)
  (hslot:∀v (A:V→X→ℝ),(∀w,A w=F w∨A w=G w) →
   |L (fun z=>(F v (z v)-G v (z v))*∏w:{w:V // w≠v},A w (z w))|≤E v) :
  |zj L F-zj L G|≤∑v,E v:=by
 have hb (S:Finset V) :
   |zj L (fun v=>if v∈S then F v else G v)-zj L G|≤∑v∈S,E v:=by
  induction S using Qe with
  | empty=>simp
  | @insert v S hv ih =>
   let A:V→X→ℝ:=fun w=>if w∈S then F w else G w
   have hA:∀w,A w=F w∨A w=G w:=by
    intro w
    dsimp [A]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
   have hins:(fun w=>if w∈insert v S then F w else G w)=Function.update A v (F v):=by
    funext w; by_cases hw:w=v
    · subst w; simp
    · simp [hw,A]
   have hbase:A=Function.update A v (G v):=by
    funext w; by_cases hw:w=v
    · subst w; simp [A,hv]
    · simp [hw]
   have hd:|zj L (fun w=>if w∈insert v S then F w else G w)-
     zj L A|≤E v:=by
    rw [hins]
    calc
     _=|zj L (Function.update A v (F v))-
       zj L (Function.update A v (G v))| :=
      congrArg (fun t=>|zj L (Function.update A v (F v))-t|)
       (congrArg (zj L) hbase)
     _≤E v:=by rw [zrH]; exact hslot v A hA
   rw [sum_insert hv]
   exact (abs_sub_le _ (zj L A) _).trans (Q21 hd ih)
 simpa using hb univ
end SquareDifference
namespace SquareDifference
open Finset
lemma zjk {V X:Type*} [Fintype V] [DecidableEq V]
  [Nontrivial V] [Fintype X] [Nonempty X] [DecidableEq X]
  (L:((V→X)→ℝ) →ₗ[ℝ] ℝ) (hL:∀F,(∀z,0≤F z)→0≤L F)
  (F G:V→X→ℝ) (H q M:ℝ) (hH:0<H) (hq:0≤q) (hM:0≤M)
  (henergy:∀v,zB (zH L (Equiv.funSplitAt v X)) (F v-G v)≤
   H^(-(1:ℝ)/32)*(q*M^2))
  (hm:∀v w,L (fun z=>|F w (z w)|^(2*Fintype.card {w:V // w≠v}))≤
    q*M^(2*Fintype.card {w:V // w≠v}) ∧
   L (fun z=>|G w (z w)|^(2*Fintype.card {w:V // w≠v}))≤
    q*M^(2*Fintype.card {w:V // w≠v})) :
  |zj L F-zj L G|≤
   (Fintype.card V:ℝ)*H^(-(1:ℝ)/64)*q*M^(Fintype.card V):=by
 have hs (v:V) (A:V→X→ℝ) (hA:∀w,A w=F w∨A w=G w) :
   |L (fun z=>(F v (z v)-G v (z v))*∏w:{w:V // w≠v},A w (z w))|≤
    H^(-(1:ℝ)/64)*q*M^(Fintype.card V):=by
  obtain ⟨w,hw⟩:=exists_ne v
  let:Nonempty {w:V // w≠v}:=⟨⟨w,hw⟩⟩
  have hr:Fintype.card {w:V // w≠v}+1=Fintype.card V:=by
   simp only [Qb9,Fintype.card_unique]
   exact Q56 (Q40 Q77)
  have hb:=zqh v L hL (F v-G v) A
   (q*M^(2*Fintype.card {w:V // w≠v})) (fun w=>by
    rcases hA w with h | h <;> rw [h]
    · exact (hm v w).1
    · exact (hm v w).2)
  have hc:(L (fun z=>(F v (z v)-G v (z v))*∏w:{w:V // w≠v},A w (z w)))^2≤
    H^(-(1:ℝ)/32)*(q*M^2)*(q*M^(2*Fintype.card {w:V // w≠v})) :=
   hb.trans (mul_le_mul_of_nonneg_right (henergy v) (by positivity))
  have he:H^(-(1:ℝ)/32)*(q*M^2)*(q*M^(2*Fintype.card {w:V // w≠v}))=
    (H^(-(1:ℝ)/64)*q*M^(Fintype.card V))^2:=by
   rw [Q3c,Q3c,←Q15 hH.le]
   have hpow:M^2*M^(2*Fintype.card {w:V // w≠v})=(M^(Fintype.card V))^2:=by
    rw [←pow_add,←Q52]
    congr 1
    omega
   rw [show (-(1:ℝ)/64)*(2:ℕ)=-(1:ℝ)/32 by norm_num]
   calc
    _=H^(-(1:ℝ)/32)*q^2*(M^2*M^(2*Fintype.card {w:V // w≠v})):=by ring
    _=_:=by rw [hpow]
  rw [he] at hc
  exact (Qa0 (Q38 _) (by positivity)).mp (by simpa only [sq_abs] using hc)
 have ht:=zrI L F G (fun _=>H^(-(1:ℝ)/64)*q*M^(Fintype.card V)) hs
 simpa only [sum_const,card_univ,Qc,Qd] using ht
end SquareDifference
namespace LiftAnalysis
namespace SquareDifference
open Finset
lemma zjl (r:ℕ) (hr:1≤r) (ε:ℝ) (hε:0<ε) :
  ∃C:ℝ,0<C∧∀{J:Type} [Fintype J] [DecidableEq J] (p:J→ℕ)
   [∀j,NeZero (p j)],(Pairwise fun i j=>(p i).Coprime (p j))→Function.Injective p →
   ∀(F:Finset (Finset J)) (Q:ℕ),0<Q→(∀U∈F,∏j∈U,p j≤Q) →
   ∀L:ℕ,0<L→2*(Q:ℝ)≤L→(Q:ℝ)^5≤L →
   ∀(f:ℕ→ℝ) (M:ℝ),0≤M→(∀n<L,|f n|≤M) →
   (𝔼 x,(∑U∈F,zah p L f U x)^(2*r))≤(C*M*(Q:ℝ)^ε)^(2*r):=by
 obtain ⟨T,hT⟩:=zrt ((4:ℝ)*2^(2*r)*5^r) (2*ε) (by positivity)
 refine ⟨2*((4:ℝ)*2^(2*r)*5^r)^T,by positivity,?_⟩
 intro J _ _ p _ hp hinj F Q hQ hden L hL hs hs' f M hM hf
 convert zru p hp hinj F Q hQ hden L hL hs hs' f M hM hf r hr ε hε.le T hT using 1
 congr 1; ring
section ActualLift
variable {J:Type*} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J→ℕ) [instNeZeropj:∀j,NeZero (p j)]
def zcV (Q:ℕ):Finset (Finset J) :=
 univ.filter (fun U=>∏j∈U,p j≤Q)
def zjm (L Q:ℕ) (f:ℕ→ℝ) (x:zb p):ℝ :=
 ∑U∈zcV p Q,zah p L f U x
def zdp (B:Finset J) (H:ℕ):Finset (Finset J) :=
 univ.filter (fun U=>Disjoint U B∧∏j∈U,p j≤H)
lemma zjn {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (U:Finset J):0<∏j∈U,p j :=
 prod_pos (fun _ _=>Q29 (Q19 _))
lemma zrM {U W:Finset J} (h:U⊆W):(∏j∈U,p j)≤∏j∈W,p j :=
 Q8d (zjn p W) (prod_dvd_prod_of_subset U W p h)
lemma zrN {E : Type*} [AddCommMonoid E] (B : Finset J) (Q H : ℕ)
    (hHQ : H*(∏j∈B,p j)≤Q) (f : Finset J → E) :
    (∑T∈(zcV p Q).filter (fun T => ∏j∈T\B,p j≤H),f T)=
      ∑U∈zdp p B H,∑W∈B.powerset,f (U∪W) := by
  rw [←sum_product' (zdp p B H) B.powerset (fun U W => f (U∪W))]
  apply sum_bij (fun T _ => (T\B,T∩B))
  · intro T hT
    obtain ⟨_,hTH⟩ := mem_filter.mp hT
    apply mem_product.mpr
    refine ⟨?_,mem_powerset.mpr inter_subset_right⟩
    simp only [zdp,mem_filter,mem_univ,Q62]
    exact ⟨sdiff_disjoint,hTH⟩
  · intro T hT U hU he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only at h1 h2
    have et : (T\B)∪(T∩B)=T := sdiff_union_inter T B
    have eu : (U\B)∪(U∩B)=U := sdiff_union_inter U B
    rw [←et,←eu,h1,h2]
  · rintro ⟨U,W⟩ hUW
    obtain ⟨hU,hW⟩ := mem_product.mp hUW
    obtain ⟨hUB,hUH⟩ : Disjoint U B ∧ ∏j∈U,p j≤H := by
      simpa only [zdp,mem_filter,mem_univ,Q62] using hU
    have hWB := mem_powerset.mp hW
    have hdiff : (U∪W)\B=U := by
      ext j; simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h,hB⟩; exact h.resolve_right (fun hW => hB (hWB hW))
      · intro hU; exact ⟨Or.inl hU,disjoint_left.mp hUB hU⟩
    have hinter : (U∪W)∩B=W := by
      ext j; simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h,hB⟩; exact h.resolve_left (fun hU => disjoint_left.mp hUB hU hB)
      · intro hW; exact ⟨Or.inr hW,hWB hW⟩
    refine ⟨U∪W,?_,Prod.ext hdiff hinter⟩
    simp only [mem_filter,zcV,mem_univ,Q62,hdiff]
    refine ⟨?_,hUH⟩
    rw [prod_union (hUB.mono_right hWB)]
    exact (Nat.mul_le_mul hUH (zrM p hWB)).trans hHQ
  · intro T _
    congr 1
    exact (sdiff_union_inter T B).symm
lemma zjo (L Q H:ℕ) (f:ℕ→ℝ) (B:Finset J)
  (hHQ:H*(∏j∈B,p j)≤Q) (z x:zb p) :
  (∑T∈(zcV p Q).filter (fun T=>∏j∈T\B,p j≤H),
   zah p L f T (zaO p B z x))=
   ((∏j∈B,p j:ℝ)/(L:ℝ))*∑U∈zdp p B H,∑n∈range L,
    if ∀j∈B,(n:ZMod (p j))=z j then
     f n*zz p U (x-fun j=>(n:ZMod (p j))) else 0:=by
 rw [zrN p B Q H hHQ]
 simp only [mul_sum]
 apply sum_congr rfl
 intro U hU
 have hUB:Disjoint U B:=(mem_filter.mp hU).2.1
 simpa only [mul_sum] using zrA p L f U B hUB z x
end ActualLift
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
abbrev zU {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ):=LiftAnalysis.SquareDifference.zcV p
abbrev zQ {J:Type*} [DecidableEq J] (p:J→ℕ):=LiftAnalysis.SquareDifference.zah p
abbrev zN {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ):=LiftAnalysis.SquareDifference.zjm p
abbrev zbO {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ):=LiftAnalysis.SquareDifference.zdp p
lemma zrW {V : Type} [Fintype V] [Nontrivial V]
    (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,NeZero (p j)], (Pairwise fun i j => (p i).Coprime (p j)) → Function.Injective p →
      ∀(s : Finset (Finset J)) (Q : ℕ),0<Q → (∀U∈s,∏j∈U,p j≤Q) →
      ∀L : ℕ,0<L → 2*(Q : ℝ)≤L → (Q : ℝ)^5≤L →
      ∀(f : ℕ → ℝ) (M : ℝ),0≤M → (∀n<L,|f n|≤M) →
      ∀r,r=1 ∨ r+1=Fintype.card V →
      (𝔼 x,(∑U∈s,zQ p L f U x)^(2*r))≤(C*M*(Q : ℝ)^ε)^(2*r) := by
  have hd : 1<Fintype.card V := Fintype.one_lt_card
  obtain ⟨C₁,hC₁,h₁⟩ := LiftAnalysis.SquareDifference.zjl 1 (by omega) ε hε
  obtain ⟨C₂,hC₂,h₂⟩ := LiftAnalysis.SquareDifference.zjl
    (Fintype.card V-1) (by omega) ε hε
  refine ⟨max C₁ C₂,lt_max_of_lt_left hC₁,?_⟩
  intro J _ _ p _ hp hinj s Q hQ hden L hL hs hs' f M hM hf r hr
  rcases hr with rfl | hr
  · apply (h₁ p hp hinj s Q hQ hden L hL hs hs' f M hM hf).trans
    gcongr
    exact Q4e _ _
  · have he : r=Fintype.card V-1 := by omega
    subst r
    apply (h₂ p hp hinj s Q hQ hden L hL hs hs' f M hM hf).trans
    gcongr
    exact Q83 _ _
end SquareDifference
namespace SquareDifference
open Finset
instance zAI:Nontrivial za:=by
 refine ⟨⟨zf 0,zf 1,?_⟩⟩
 intro h
 apply zfR
 have he:=congrFun h (⟨0,by decide⟩:Fin zc)
 simpa only [zf,pow_zero,pow_one] using he.symm
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zjr {G H:Type*} [AddGroup G] [AddGroup H]
  [Fintype G] [Fintype H] (φ:G →+ H) (hφ:Function.Surjective φ) (f:H→ℂ) :
  (𝔼 x:G,f (φ x))=𝔼 y:H,f y:=by
 have he (x:G):(𝔼 y:H,f (φ x+y))=𝔼 y:H,f y :=
  Q2 (Equiv.addLeft (φ x)) _ _ (fun _=>rfl)
 have he' (y:H):(𝔼 x:G,f (φ x+y))=𝔼 x:G,f (φ x):=by
  obtain ⟨z,rfl⟩:=hφ y
  simpa only [map_add] using
   Q2 (Equiv.addRight z) (fun x=>f (φ x+φ z))
    (fun x=>f (φ x)) (fun _=>by simp)
 calc
  _=𝔼 y:H,𝔼 x:G,f (φ x+y):=by simp only [he',Q1]
  _=𝔼 x:G,𝔼 y:H,f (φ x+y):=expect_comm _ _ _
  _=_:=by simp only [he,Q1]
lemma zeH (m k:ℕ) (hk:k≠0) (b:ℤ) :
  (b:ZMod (m*k))*(k:ZMod (m*k))=0↔(b:ZMod m)=0:=by
 rw [← Q9 k,← Q9e,
  Q45,Q45]
 push_cast
 exact mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hk)
lemma zjs (m k:ℕ) [NeZero (m*k)] (x:ZMod (m*k))
  (hx:ZMod.castHom (Q6 m k) (ZMod m) x=0) :
  x*(k:ZMod (m*k))=0:=by
 have hk:k≠0:=by intro he; subst k; simpa using (Q19 (m*0))
 have he:((x.val:ℤ):ZMod m)=0:=by
  have hh:=congrArg (ZMod.castHom (Q6 m k) (ZMod m)) (Q3 x)
  simp only [Q1c] at hh
  simpa only [Q9] using hh.trans hx
 have hh:=(zeH m k hk x.val).mpr he
 simpa only [Q9,Q3] using hh
lemma zsg {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (a c : R) (w : R → ℂ) (ζ : ℂ) (hζ : ζ ≠ 1)
    (hw : ∀ x, w (x+c)=w x)
    (hphase : ∀ x, w x ≠ 0 → ψ (a*((x+c)^2-x^2))=ζ) :
    ∑ x : R, w x*ψ (a*x^2)=0 := by
  have hs : ∑ x : R, w x*ψ (a*x^2) = ζ*(∑ x : R, w x*ψ (a*x^2)) := by
    calc
      _ = ∑ x : R, w (x+c)*ψ (a*(x+c)^2) :=
        (Q22 (Equiv.addRight c) _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        rw [hw]
        by_cases hx : w x=0
        · simp [hx]
        · have he : a*(x+c)^2=a*((x+c)^2-x^2)+a*x^2 := by ring
          rw [he, Q4, hphase x hx]
          ring
  have hz : (1-ζ)*(∑ x : R, w x*ψ (a*x^2))=0 := by linear_combination hs
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Q7e hζ))
lemma zsh (m k:ℕ) [NeZero (m*k)]
  (c:ZMod m) (t:ZMod (m*k))
  (ht:ZMod.castHom (Q6 m k) (ZMod m) t=0) :
  ∀ x:ZMod (m*k),
   (if ZMod.castHom (Q6 m k) (ZMod m) (x+t)=c then (1:ℂ) else 0)=
   if ZMod.castHom (Q6 m k) (ZMod m) x=c then 1 else 0:=by
 intro x
 rw [map_add,ht,add_zero]
lemma zsi {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  (φ:X→Y) (w:Y→ℂ) (f:X→ℂ) :
  ∑ x,w (φ x)*f x=∑ c,w c*∑ x,(if φ x=c then (1:ℂ) else 0)*f x:=by
 simp only [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro x _
 simp only [mul_ite,mul_zero,Qa4,zero_mul]
 simp
lemma zsj {a c:ZMod 4} (ha:IsUnit a) (hc:IsUnit c) :
  2*a*c≠0:=by
 rcases ha with ⟨a,rfl⟩
 rcases hc with ⟨c,rfl⟩
 intro hz
 have h:=congrArg (fun x:ZMod 4=>x*(↑c⁻¹)*(↑a⁻¹)) hz
 have h2:(2:ZMod 4)≠0:=by decide
 apply h2
 simpa only [Qd,Units.mul_inv_cancel_left,Units.mul_inv,Q10,zero_mul] using h
lemma zgz {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b : R) (ha : IsUnit (2*a)) :
    ‖∑ m : R, ψ (a*m^2+b*m)‖^2 = Fintype.card R := by
  have hz (h : R) : 2*a*h=0 ↔ h=0 := by
    rcases ha with ⟨u, hu⟩
    rw [← hu]
    constructor
    · intro he
      have := congrArg (fun x : R => ↑u⁻¹*x) he
      simpa only [← Qd, Units.inv_mul, Q2c, mul_zero] using this
    · rintro rfl; exact mul_zero _
  have he : (∑ m : R, ψ (a*m^2+b*m))*conj (∑ n : R, ψ (a*n^2+b*n)) = Fintype.card R := by
    calc
      _ = ∑ n : R, ∑ m : R, ψ ((a*m^2+b*m)-(a*n^2+b*n)) := by
        simp only [Q98, sum_mul, mul_sum, Q2b, Q4, Q1a]
      _ = ∑ n : R, ∑ h : R, ψ ((a*(h+n)^2+b*(h+n))-(a*n^2+b*n)) := by
        apply sum_congr rfl
        intro n _
        exact Q22 (Equiv.subRight n) _ _ (by intro m; simp)
      _ = ∑ h : R, ψ (a*h^2+b*h)*(∑ n : R, ψ ((2*a*h)*n)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro h _
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [← Q4]
        congr 1
        ring
      _ = _ := by
        simp_rw [Q11 (2*a*_) _, Q28 _ hψ, hz]
        simp
  rw [Q4c] at he
  exact_mod_cast he
lemma zgA {R:Type*} [CommRing R] [Fintype R] [DecidableEq R]
  (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a b:R) (ha:IsUnit (2*a)) :
  ‖𝔼 m:R,ψ (a*m^2+b*m)‖= (Fintype.card R:ℝ)^(-(1:ℝ)/2):=by
 have hc:(0:ℝ)<Fintype.card R:=Nat.cast_pos.mpr Q77
 have he:=congrArg Real.sqrt (zgz ψ hψ a b ha)
 rw [Real.sqrt_sq (Qa _)] at he
 rw [expect_eq_sum_div_card,Q8b,card_univ,Q3b,he,
  Q85,Q31,← Qb4,← Qf hc]
 congr 1
 norm_num
lemma zgB {R I:Type*} [CommRing R] [Fintype R] [DecidableEq R] [Fintype I]
  (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a))
  (b:I→R) (c:I→ℂ) :
  ‖𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2)‖ ≤
   (∑ i,‖c i‖)*(Fintype.card R:ℝ)^(-(1:ℝ)/2):=by
 have he:(𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2))=
   ∑ i,c i*(𝔼 m:R,ψ (a*m^2+b i*m)):=by
  simp only [sum_mul,expect_sum_comm,Q4]
  simp only [Qd,← mul_expect]
  apply sum_congr rfl
  intro i _
  apply congrArg (fun z=>c i*z)
  apply expect_congr rfl
  intro m _
  exact Q11 _ _
 rw [he]
 calc
  _≤∑ i,‖c i*(𝔼 m:R,ψ (a*m^2+b i*m))‖:=Q1e _ _
  _=_:=by simp only [Q36,zgA ψ hψ a _ ha,← sum_mul]
def zV (p:ℕ) (x:ZMod p):ℝ :=
 ((p:ℝ)*(if x=0 then 1 else 0)-1)/(p-1)
lemma zsk {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |zV p x|≤1 := by
  have hp : (1:ℝ)<p := by exact_mod_cast (Q8 : p.Prime).one_lt
  by_cases hx : x=0
  · simp only [zV, if_pos hx, Q10, div_self (by linarith : (p:ℝ)-1≠0), abs_one, le_refl]
  · simp only [zV, if_neg hx, mul_zero, zero_sub, neg_div, abs_neg,
      abs_of_pos (div_pos (by norm_num) (by linarith))]
    rw [Q20 (Q58 Q90 (by linarith))]
    apply (div_le_one (by linarith)).mpr
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (Q8 : p.Prime).two_le
    linarith
lemma zsl {p:ℕ} [Fact p.Prime] :
  (𝔼 x:ZMod p,zV p x)=0:=by
 classical
 have hp0:(p:ℝ)≠0:=by exact_mod_cast (Q8:p.Prime).ne_zero
 simp only [zV,← expect_div,expect_sub_distrib,← mul_expect,Q1]
 rw [expect_eq_sum_div_card]
 simp [Q1b,hp0]
lemma zfw {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    1-zV p x=(p : ℝ)/(p-1)*(if x≠0 then 1 else 0) := by
  have hp : (p : ℝ)-1≠0 := by
    have h : (1:ℝ)<p := by exact_mod_cast (Q8 : p.Prime).one_lt
    linarith
  unfold zV
  by_cases hx : x=0
  · simp only [hx, Q25, ne_eq, not_true_eq_false, Q1f, Q10, mul_zero, div_self hp, Q87]
  · simp only [if_neg hx, if_pos hx, mul_zero, zero_sub, Q10]
    field_simp
    ring
def zbd (p k : ℕ) : ZMod p →+ ZMod (p*k) :=
  ZMod.lift p ⟨{ toFun := fun z : ℤ => (k : ZMod (p*k))*(z : ZMod (p*k))
                 map_zero' := by simp
                 map_add' := by intros; simp only [Int.cast_add, Qa3] }, by
    change (k : ZMod (p*k))*((p : ℤ) : ZMod (p*k))=0
    rw [Q9]
    rw [← Q26, Q11 k p, Q6e]⟩
lemma zdF (p k:ℕ) (z:ℤ) :
  zbd p k (z:ZMod p)=(k:ZMod (p*k))*(z:ZMod (p*k)) :=
 ZMod.lift_coe p _ z
lemma zgC (p k z:ℕ) :
  zbd p k (z:ZMod p)=(k:ZMod (p*k))*(z:ZMod (p*k)):=by
 simpa only [Q9] using zdF p k (z:ℤ)
lemma zfx (p k:ℕ) [NeZero p] (hk:k≠0):Function.Injective (zbd p k):=by
 apply (Qba _).mpr
 intro x hx
 have he:((x.val:ℤ):ZMod p)=0:=(zeH p k hk (x.val:ℤ)).mp (by
  rw [Q11 ((x.val:ℤ):ZMod (p*k)) (k:ZMod (p*k)),← zdF,Q9,Q3]
  exact hx)
 simpa only [Q9,Q3] using he
lemma zfy {p k:ℕ} [NeZero p] [NeZero k] (t:ZMod p) (x:ZMod (p*k)) :
  zbd p k (t*(ZMod.castHom (Q6 p k) (ZMod p) x))=
   zbd p k t*x:=by
 have ht:=Q3 t
 have hx:=Q3 x
 conv_lhs=>rw [← ht,← hx]
 simp only [Q1c,← Q26]
 rw [← Q9,zdF]
 simp only [Q9e,Q9,Q26]
 rw [Q3,← Qd,← zgC p k t.val,
  Q3]
lemma zgD {p k:ℕ} [Fact p.Prime] (hk:k≠0)
  (ψ:AddChar (ZMod (p*k)) ℂ) (hψ:ψ.IsPrimitive) :
  (ψ.compAddMonoidHom (zbd p k)).IsPrimitive:=by
 have:NeZero k:=⟨hk⟩
 apply Q51
 intro he
 have hh:=congrArg (fun χ:AddChar (ZMod p) ℂ=>χ 1) he
 simp only [Q24,Q4d] at hh
 have hz:=(hψ.zmod_char_eq_one_iff (p*k) _).mp hh
 have h1:(1:ZMod p)=0:=zfx p k hk (by simpa using hz)
 exact Q5d h1
lemma zgE {p : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (x : ZMod p) :
    (zV p x : ℂ)=(p-1 : ℂ)⁻¹*∑ a∈univ.erase 0, ψ (a*x) := by
  classical
  have he : ∑ a : ZMod p, ψ (a*x)=if x=0 then (p : ℂ) else 0 := by
    simpa only [Q1b, Nat.cast_ite, Q61] using Q28 x hψ
  have hs := sum_erase_add (univ : Finset (ZMod p)) (fun a => ψ (a*x)) (mem_univ 0)
  rw [zero_mul, Q12, he] at hs
  unfold zV
  push_cast
  rw [div_eq_inv_mul]
  congr 1
  by_cases hx : x=0
  · rw [if_pos hx] at hs ⊢
    push_cast
    linear_combination -hs
  · rw [if_neg hx] at hs ⊢
    push_cast
    linear_combination -hs
def zae {R:Type*} [CommRing R] [Fintype R]
  (ψ:AddChar R ℂ) (w:R→ℂ) (C:ℝ):Prop :=
 ∃ c:R→ℂ,(∀x,w x=∑a,c a*ψ (a*x))∧(∑a,‖c a‖)≤C
lemma zdG {R I : Type*} [CommRing R] [Fintype R] [Fintype I]
    (ψ : AddChar R ℂ) (w : R → ℂ) (b : I → R) (c : I → ℂ) (C : ℝ)
    (hw : ∀x, w x=∑i, c i*ψ (b i*x)) (hc : (∑i, ‖c i‖)≤C) :
    zae ψ w C := by
  classical
  refine ⟨fun a => ∑i, if b i=a then c i else 0, ?_, ?_⟩
  · intro x
    rw [hw]
    simp only [sum_mul, Qa4, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  · calc
      _ ≤ ∑a : R, ∑i : I, ‖if b i=a then c i else 0‖ := sum_le_sum fun _ _ => Q1e _ _
      _ = ∑i, ‖c i‖ := by
        simp only [apply_ite norm, Qa1]
        rw [sum_comm]
        simp
      _ ≤ C := hc
lemma zeI {R:Type*} [CommRing R] [Fintype R]
  (ψ:AddChar R ℂ):zae ψ (fun _=>1) 1:=by
 apply zdG ψ (fun _=>1) (fun _:Unit=>0) (fun _=>1)
 · intro x; simp
 · simp
lemma zae.mul {R : Type*} [CommRing R] [Fintype R]
    {ψ : AddChar R ℂ} {w v : R → ℂ} {C D : ℝ}
    (hw : zae ψ w C) (hv : zae ψ v D) :
    zae ψ (fun x => w x*v x) (C*D) := by
  rcases hw with ⟨c,hc,hC⟩
  rcases hv with ⟨d,hd,hD⟩
  have h0 : 0≤C := (sum_nonneg fun _ _ => Qa _).trans hC
  apply zdG ψ _ (fun a : R×R => a.1+a.2)
    (fun a => c a.1*d a.2)
  · intro x
    rw [hc, hd, ← univ_product_univ, sum_product, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [add_mul, Q4]
    ring
  · rw [← univ_product_univ, sum_product]
    simp only [Q36, ← mul_sum, ← sum_mul]
    exact mul_le_mul hC hD (sum_nonneg fun _ _ => Qa _) h0
lemma zsm {R I:Type*} [CommRing R] [Fintype R] [DecidableEq I]
  (ψ:AddChar R ℂ) (S:Finset I) (w:I→R→ℂ)
  (hw:∀i∈S,zae ψ (w i) 1) :
  zae ψ (fun x=>∏i∈S,w i x) 1:=by
 induction S using Qe with
 | empty=>simpa only [prod_empty] using zeI ψ
 | @insert a S ha ih =>
  have h1:=hw a (mem_insert_self _ _)
  have h2:=ih (fun i hi=>hw i (mem_insert_of_mem hi))
  simpa only [Q2c,prod_insert ha] using h1.mul h2
lemma zgF {p k : ℕ} [Fact p.Prime] [NeZero k]
    (ψ : AddChar (ZMod (p*k)) ℂ) (hψ : ψ.IsPrimitive) :
    zae ψ (fun x => (zV p (ZMod.castHom (Q6 p k) (ZMod p) x) : ℂ)) 1 := by
  classical
  apply zdG ψ _ (fun a : ZMod p => zbd p k a)
    (fun a : ZMod p => if a=0 then 0 else (p-1 : ℂ)⁻¹)
  · intro x
    rw [zgE _ (zgD (Q19 k) ψ hψ)]
    simp only [Q24, zfy, mul_sum, Qa4, zero_mul]
    rw [← sum_erase (univ : Finset (ZMod p)) (a := 0) (f := fun a => if a=0 then 0 else (p-1 : ℂ)⁻¹*ψ (zbd p k a*x)) (by simp)]
    apply sum_congr rfl
    intro a ha
    rw [if_neg (mem_erase.mp ha).1]
  · have hp : (0:ℝ)<p-1 := by
      have h : (1:ℝ)<p := by exact_mod_cast (Q8 : p.Prime).one_lt
      linarith
    have hn : ‖(p-1 : ℂ)‖=(p : ℝ)-1 := by
      rw [← Q18, ← Q47, ← Qb0, Q1d,
        Q17, abs_of_pos hp]
    rw [← sum_erase (univ : Finset (ZMod p)) (a := 0) (f := fun a => ‖if a=0 then (0 : ℂ) else (p-1 : ℂ)⁻¹‖) (by simp)]
    have he : (∑a∈(univ : Finset (ZMod p)).erase 0, ‖if a=0 then (0 : ℂ) else (p-1 : ℂ)⁻¹‖)=
        ((p : ℝ)-1)*((p : ℝ)-1)⁻¹ := by
      calc
        _ = ∑_a∈(univ : Finset (ZMod p)).erase 0, ((p : ℝ)-1)⁻¹ := by
          apply sum_congr rfl
          intro a ha
          rw [if_neg (mem_erase.mp ha).1, norm_inv, hn]
        _ = _ := by
          rw [sum_const, Qc, card_erase_of_mem (mem_univ 0), card_univ, Q1b,
            Q76 (Q8 : p.Prime).one_lt.le, Q37]
    rw [he, mul_inv_cancel₀ hp.ne']
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zae.zeJ {R:Type*} [CommRing R] [Fintype R] [DecidableEq R]
  {ψ:AddChar R ℂ} {w:R→ℂ} {C:ℝ} (hw:zae ψ w C)
  (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a)) :
  ‖𝔼 x,w x*ψ (a*x^2)‖≤C*(Fintype.card R:ℝ)^(-(1:ℝ)/2):=by
 rcases hw with ⟨c,hc,hC⟩
 simp_rw [hc]
 exact (zgB ψ hψ a ha id c).trans
  (mul_le_mul_of_nonneg_right hC (Qb (Q0 _) _))
lemma zsn {R:Type*} [CommRing R] (ψ:AddChar R ℂ)
  (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit a):(ψ.mulShift a).IsPrimitive:=by
 intro b hb he
 apply hψ (show a*b≠0 by exact fun h=>hb ((ha.mul_right_eq_zero).mp h))
 ext x
 have h:=congrArg (fun φ:AddChar R ℂ=>φ x) he
 simpa only [Q55,Q4d,Qd] using h
def zbp {I:Type*} [DecidableEq I] {R:I→Type*}
  [∀i,CommRing (R i)] (ψ:AddChar (∀i,R i) ℂ) (i:I):AddChar (R i) ℂ :=
 ψ.compAddMonoidHom (AddMonoidHom.single R i)
lemma zso {I A:Type*} [AddCommMonoid A] (ψ:AddChar A ℂ)
  (S:Finset I) (f:I→A):ψ (∑i∈S,f i)=∏i∈S,ψ (f i):=by
 classical
 induction S using Qe with
 | empty=>simp
 | @insert a S ha ih=>rw [sum_insert ha,prod_insert ha,Q4,ih]
lemma zjt {I:Type*} [Fintype I] [DecidableEq I]
  {R:I→Type*} [∀i,CommRing (R i)] (ψ:AddChar (∀i,R i) ℂ) (x:∀i,R i) :
  ψ x=∏i,zbp ψ i (x i):=by
 have h:x=∑i,Pi.single i (x i):=by
  ext j
  simp only [Q68]
  rw [sum_eq_single j]
  · simp
  · intro i _ hij; exact Qac (Q7e hij) _
  · simp
 conv_lhs=>rw [h]
 rw [zso]
 rfl
lemma zsp {I:Type*} [Fintype I] [DecidableEq I]
  {X:I→Type*} [∀i,Fintype (X i)] (f:∀i,X i→ℂ) :
  (𝔼 x:∀i,X i,∏i,f i (x i))=∏i,𝔼 t:X i,f i t:=by
 simp only [expect_eq_sum_div_card,card_univ,Q44,Q2e,
  Finset.prod_div_distrib]
 rw [Q3a]
lemma zju {I:Type*} [Fintype I] [DecidableEq I]
  {R:I→Type*} [∀i,CommRing (R i)] [∀i,Fintype (R i)]
  (ψ:AddChar (∀i,R i) ℂ) (w:∀i,R i→ℂ) :
  (𝔼 x:∀i,R i,(∏i,w i (x i))*ψ (x^2))=
   ∏i,𝔼 t:R i,w i t*zbp ψ i (t^2):=by
 have h (x:∀i,R i):(∏i,w i (x i))*ψ (x^2)=
   ∏i,w i (x i)*zbp ψ i ((x i)^2):=by
  rw [zjt ψ (x^2),← prod_mul_distrib]
  rfl
 calc
  _=𝔼 x:∀i,R i,∏i,w i (x i)*zbp ψ i ((x i)^2) :=
   expect_congr rfl (fun x _=>h x)
  _=_:=zsp (I:=I) (X:=R)
   (fun i t=>w i t*zbp ψ i (t^2))
lemma zfz {p q:ℕ} [Fact p.Prime] [NeZero q]
  (hpq:p∣q) (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) :
  zae ψ (fun x=>(zV p (ZMod.castHom hpq (ZMod p) x):ℂ)) 1:=by
 obtain ⟨k,rfl⟩:=hpq
 have hk:k≠0:=by
  intro h; have hh:=Q19 (p*k); simp [h] at hh
 let:NeZero k:=⟨hk⟩
 exact zgF ψ hψ
lemma zsq {p k : ℕ} [NeZero p] [NeZero k]
    (hpk : p∣k) (ψ : AddChar (ZMod (p*k)) ℂ) (hψ : ψ.IsPrimitive) (c : ZMod p)
    (hc : (2 : ZMod p)*c≠0) :
    (∑x : ZMod (p*k),
      (if ZMod.castHom (Q6 p k) (ZMod p) x=c then (1 : ℂ) else 0)*ψ (x^2))=0 := by
  classical
  let φ := ZMod.castHom (Q6 p k) (ZMod p)
  let R := ZMod (p*k)
  have ht : φ (k : R)=0 := by
    dsimp only [φ]
    rw [Q1c]
    exact (Q4a k p).mpr hpk
  have ht2 : (k : R)^2=0 := by
    rw [Q7c]
    exact zjs p k (k : R) ht
  let ζ := ψ ((2*(c.val : R))*(k : R))
  have hζ : ζ≠1 := by
    intro he
    have he0 : (2*(c.val : R))*(k : R)=0 :=
      (hψ.zmod_char_eq_one_iff (p*k) _).mp he
    have hz : ((2*(c.val : ℤ) : ℤ) : ZMod p)=0 :=
      (zeH p k (Q19 k) (2*c.val)).mp (by simpa using he0)
    exact hc (by simpa using hz)
  have h := zsg ψ (1 : R) (k : R)
    (fun x => if φ x=c then (1 : ℂ) else 0) ζ hζ
  simp only [Q2c] at h
  apply h
  · exact zsh p k c (k : R) ht
  · intro x hx
    have hxc : φ x=c := by
      by_contra hh
      exact hx (if_neg hh)
    have hkern : (x-(c.val : R))*(k : R)=0 := by
      apply zjs p k
      change φ (x-(c.val : R))=0
      rw [map_sub, Q1c, Q3, hxc, Q87]
    have hxk : x*(k : R)=(c.val : R)*(k : R) := by linear_combination hkern
    apply congrArg ψ
    calc
      _ = 2*(x*(k : R))+(k : R)^2 := by ring
      _ = _ := by rw [hxk, ht2]; ring
lemma zjv {R S:Type*} [CommRing R] [CommRing S]
  [Fintype R] [Fintype S] (e:R ≃+* S) (ψ:AddChar R ℂ) (w:S→ℂ) :
  (𝔼 x:R,w (e x)*ψ (x^2))=
   𝔼 x:S,w x*(ψ.compAddMonoidHom e.symm.toAddMonoidHom) (x^2):=by
 classical
 apply Q2 e.toEquiv
 intro x
 change w (e x)*ψ (x^2)=w (e x)*ψ (e.symm ((e x)^2))
 rw [← map_pow,RingEquiv.symm_apply_apply]
lemma zgG {p k:ℕ} [NeZero p] [NeZero k]
  (hpk:p∣k) (ψ:AddChar (ZMod (p*k)) ℂ) (hψ:ψ.IsPrimitive) (w:ZMod p→ℂ)
  (hw:∀c,w c≠0→(2:ZMod p)*c≠0) :
  (𝔼 x:ZMod (p*k),w (ZMod.castHom (Q6 p k) (ZMod p) x)*ψ (x^2))=0:=by
 classical
 rw [expect_eq_sum_div_card,zsi]
 suffices (∑c:ZMod p,w c*∑x:ZMod (p*k),
   (if ZMod.castHom (Q6 p k) (ZMod p) x=c then (1:ℂ) else 0)*ψ (x^2))=0 by
  rw [this,zero_div]
 apply sum_eq_zero
 intro c _
 by_cases hc:w c=0
 · rw [hc,zero_mul]
 · rw [zsq hpk ψ hψ c (hw c hc),mul_zero]
lemma zsr {p k:ℕ} [Fact p.Prime] [NeZero k]
  (hp:p≠2) (hpk:p∣k) (ψ:AddChar (ZMod (p*k)) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod (p*k),
   (if ZMod.castHom (Q6 p k) (ZMod p) x≠0 then (1:ℂ) else 0)*ψ (x^2))=0:=by
 apply zgG hpk ψ hψ (fun c=>if c≠0 then 1 else 0)
 intro c hc
 have hc0:c≠0:=by intro h; simp [h] at hc
 have h2:(2:ZMod p)≠0:=Ring.two_ne_zero (by simpa only [Q9b] using hp)
 exact mul_ne_zero h2 hc0
lemma zss {k:ℕ} [NeZero k]
  (hk:4∣k) (ψ:AddChar (ZMod (4*k)) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod (4*k),
   (if IsUnit (ZMod.castHom (Q6 4 k) (ZMod 4) x) then (1:ℂ) else 0)*ψ (x^2))=0:=by
 classical
 apply zgG hk ψ hψ (fun c=>if IsUnit c then 1 else 0)
 intro c hc
 have hc0:IsUnit c:=by by_contra h; simp [h] at hc
 simpa only [Q10] using zsj isUnit_one hc0
lemma zst {I:Type*} [DecidableEq I] (S:Finset I) (w:I→ℂ) :
  (∑T∈S.powerset,(-1:ℂ)^T.card*∏i∈T,w i)=∏i∈S,(1-w i):=by
 have h:=Finset.prod_add (fun i=>-w i) (fun _=>(1:ℂ)) S
 simp only [Finset.prod_const_one,Q10,Finset.prod_neg] at h
 simpa only [add_comm (-w _) 1,Q2b] using h.symm
lemma zsu {m k:ℕ} [NeZero m] [NeZero k]
  (ψ:AddChar (ZMod (m*k)) ℂ) (hψ:ψ.IsPrimitive) :
  (ψ.compAddMonoidHom (zbd m k)).IsPrimitive:=by
 intro a ha he
 have h:=congrArg (fun χ:AddChar (ZMod m) ℂ=>χ 1) he
 simp only [Q55,Q10,Q24,Q4d] at h
 have hz:=(hψ.zmod_char_eq_one_iff (m*k) _).mp h
 apply ha
 exact zfx m k (Q19 k) (by simpa only [map_zero] using hz)
def zY {m q:ℕ} (hmq:m∣q) (c:ZMod m) (x:ZMod q):ℝ :=
 if ZMod.castHom hmq (ZMod m) x=c then m else 0
lemma zsv {m k : ℕ} [NeZero m] [NeZero k]
    (ψ : AddChar (ZMod (m*k)) ℂ) (hψ : ψ.IsPrimitive) (c : ZMod m) :
    zae ψ (fun x => (zY (Q6 m k) c x : ℂ)) m := by
  classical
  let φ := ZMod.castHom (Q6 m k) (ZMod m)
  let χ := ψ.compAddMonoidHom (zbd m k)
  have hχ : χ.IsPrimitive := zsu ψ hψ
  apply zdG ψ _ (fun a : ZMod m => zbd m k a)
    (fun a => χ (-a*c)) m
  · intro x
    have h := Q28 (φ x-c) hχ
    simp only [Q1b, Q71, Nat.cast_ite, Q61] at h
    have he (a : ZMod m) : χ (-a*c)*ψ (zbd m k a*x)=χ (a*(φ x-c)) := by
      rw [← zfy]
      change χ (-a*c)*χ (a*φ x)=χ (a*(φ x-c))
      rw [← Q4]
      congr 1
      ring
    simp_rw [he]
    rw [h]
    simp only [zY,φ]
    split_ifs <;> simp
  · simp only [AddChar.norm_apply, sum_const, card_univ, Q1b, Qc, Q10, le_refl]
lemma zsw {m q:ℕ} [NeZero m] [NeZero q]
  (hmq:m∣q) (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) (c:ZMod m) :
  zae ψ (fun x=>(zY hmq c x:ℂ)) m:=by
 obtain ⟨k,rfl⟩:=hmq
 have hk:k≠0:=by intro hk; have hh:=Q19 (m*k); simp [hk] at hh
 let:NeZero k:=⟨hk⟩
 exact zsv ψ hψ c
lemma zgH {m q:ℕ} [NeZero m] [NeZero q]
  (hmq:m∣q) (c:ZMod m):(𝔼 x:ZMod q,(zY hmq c x:ℂ))=1:=by
 classical
 have hsur:Function.Surjective (ZMod.castHom hmq (ZMod m)) :=
  Q69 _
 have h:=zjr (ZMod.castHom hmq (ZMod m)).toAddMonoidHom hsur
  (fun x=>if x=c then (m:ℂ) else 0)
 have he (x:ZMod q):(zY hmq c x:ℂ) =
   if ZMod.castHom hmq (ZMod m) x=c then (m:ℂ) else 0:=by
  unfold zY
  split_ifs <;> simp
 simp_rw [he]
 change (𝔼 x:ZMod q,if ZMod.castHom hmq (ZMod m) x=c then (m:ℂ) else 0)=
  (𝔼 x:ZMod m,if x=c then (m:ℂ) else 0) at h
 have hm:(m:ℂ)≠0:=by exact_mod_cast Q19 m
 simpa only [expect_eq_sum_div_card,sum_ite_eq',mem_univ,Q25,card_univ,
  Q1b,div_self hm] using h
lemma zsx (m:ℕ) [NeZero m] (c x:ZMod m) :
  zY (dvd_refl m) c x=if x=c then (m:ℝ) else 0:=by
 have he:ZMod.castHom (dvd_refl m) (ZMod m)=RingHom.id (ZMod m):=Q59 _ _
 simp only [zY,he,Q53]
lemma zsy (m:ℕ) [NeZero m] (c:ZMod m)
  (ψ:AddChar (ZMod m) ℂ) :
  (𝔼 x:ZMod m,(zY (dvd_refl m) c x:ℂ)*ψ (x^2))=ψ (c^2):=by
 classical
 have he (x:ZMod m):(zY (dvd_refl m) c x:ℂ)*ψ (x^2)=
   if x=c then (m:ℂ)*ψ (c^2) else 0:=by
  rw [zsx]
  split_ifs with hx
  · rw [hx]; simp
  · simp
 simp_rw [he]
 simp only [expect_eq_sum_div_card,sum_ite_eq',mem_univ,Q25,card_univ,Q1b]
 have hm:(m:ℂ)≠0:=by exact_mod_cast Q19 m
 field_simp
lemma zsz {p k:ℕ} [NeZero p] [NeZero k]
  (hpk:p∣k) (ψ:AddChar (ZMod (p*k)) ℂ) (hψ:ψ.IsPrimitive)
  (c:ZMod p) (hc:(2:ZMod p)*c≠0) :
  (𝔼 x:ZMod (p*k),(zY (Q6 p k) c x:ℂ)*ψ (x^2))=0:=by
 classical
 simp only [zY,apply_ite Complex.ofReal,Q18,Q50]
 apply zgG hpk ψ hψ (fun t=>(if t=c then (p:ℂ) else 0))
 intro t ht
 by_cases h:t=c
 · simpa [h] using hc
 · simp [h] at ht
lemma zgI {a b c:ℕ} (hab:a∣b) (hbc:b∣c) :
 (ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b)) =
  ZMod.castHom (hab.trans hbc) (ZMod a):=Q59 _ _
lemma zsA (x:ZMod 8)
  (hx:ZMod.castHom (by norm_num:2∣8) (ZMod 2) x=1):x^2=1:=by
 revert x
 decide
lemma zsB {q:ℕ} [NeZero q] (h2:2∣q) (h8:q∣8)
  (x:ZMod q) (hx:ZMod.castHom h2 (ZMod 2) x=1):x^2=1:=by
 obtain ⟨z,rfl⟩:=Q69 (ZMod.castHom h8 (ZMod q)) x
 have hz:ZMod.castHom (h2.trans h8) (ZMod 2) z=1:=by
  rw [← zgI h2 h8]
  exact hx
 have h:=congrArg (ZMod.castHom h8 (ZMod q)) (zsA z hz)
 simpa only [map_pow,map_one] using h
lemma zsC {q:ℕ} [NeZero q] (h2:2∣q) (h8:q∣8)
  (ψ:AddChar (ZMod q) ℂ) :
  (𝔼 x:ZMod q,(zY h2 1 x:ℂ)*ψ (x^2))=ψ 1:=by
 have he (x:ZMod q):(zY h2 1 x:ℂ)*ψ (x^2)=
   (zY h2 1 x:ℂ)*ψ 1:=by
  by_cases hx:ZMod.castHom h2 (ZMod 2) x=1
  · rw [zsB h2 h8 x hx]
  · simp only [zY,if_neg hx,Q50,zero_mul]
 simp_rw [he]
 rw [← expect_mul,zgH,Q2c]
lemma zsD (x:ZMod 4) :
  IsUnit x↔ZMod.castHom (by norm_num:2∣4) (ZMod 2) x=1:=by
 revert x
 decide
lemma zsE {k:ℕ} [NeZero k] (hk:4∣k)
  (ψ:AddChar (ZMod (4*k)) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod (4*k),
   (zY ((by norm_num:2∣4).trans (Q6 4 k)) 1 x:ℂ)*ψ (x^2))=0:=by
 classical
 have he (x:ZMod (4*k)) :
   (zY ((by norm_num:2∣4).trans (Q6 4 k)) 1 x:ℂ)=
   2*(if IsUnit (ZMod.castHom (Q6 4 k) (ZMod 4) x) then (1:ℂ) else 0):=by
  simp only [zsD]
  have hc:=DFunLike.congr_fun (zgI (by norm_num:2∣4) (Q6 4 k)) x
  change ZMod.castHom (by norm_num:2∣4) (ZMod 2)
   (ZMod.castHom (Q6 4 k) (ZMod 4) x)=_ at hc
  rw [hc]
  unfold zY
  split_ifs <;> norm_num
 simp_rw [he,Qd]
 rw [← mul_expect,zss hk ψ hψ,mul_zero]
def zbP {I:Type*} [DecidableEq I]
  (S:Finset I) (a b:I→ℂ) (T:Finset I):ℂ :=
 (-1)^T.card*(∏i∈S\T,a i)*∏i∈T,b i
def zaA {I:Type*} [DecidableEq I]
  (S:Finset I) (p:I→ℕ) (H:ℝ) (a b:I→ℂ):ℂ :=
 ∑T∈S.powerset,if ((∏i∈T,p i:ℕ):ℝ)≤H then zbP S a b T else 0
lemma zsF {I:Type*} [DecidableEq I]
  (S T:Finset I) (hTS:T⊆S) (a b:I→ℂ) (k:I→ℝ)
  (ha:∀i∈S,‖a i‖≤k i) (hb:∀i∈S,‖b i‖≤k i) :
  ‖zbP S a b T‖≤∏i∈S,k i:=by
 have hk (i:I) (hi:i∈S):0≤k i:=(Qa _).trans (ha i hi)
 simp only [zbP,Q36,norm_pow,norm_neg,norm_one,Q97,Q2c,Qa2]
 calc
  _≤(∏i∈S\T,k i)*(∏i∈T,k i):=by
   apply mul_le_mul
   · exact Q4f (fun _ _=>Qa _) (fun i hi=>ha i (mem_sdiff.mp hi).1)
   · exact Q4f (fun _ _=>Qa _) (fun i hi=>hb i (hTS hi))
   · exact prod_nonneg (fun _ _=>Qa _)
   · exact prod_nonneg (fun i hi=>hk i (mem_sdiff.mp hi).1)
  _=_:=prod_sdiff hTS
lemma zsG {I : Type*} [DecidableEq I]
    (S : Finset I) (p : I → ℕ) (H : ℝ) (a b : I → ℂ) (k : I → ℝ)
    (ha : ∀i∈S, ‖a i‖≤k i) (hb : ∀i∈S, ‖b i‖≤k i) :
    ‖zaA S p H a b‖≤(2 : ℝ)^S.card*∏i∈S, k i := by
  unfold zaA
  calc
    _ ≤ ∑T∈S.powerset, ∏i∈S, k i := by
      apply (Q1e _ _).trans
      apply sum_le_sum
      intro T hT
      split_ifs
      · exact zsF S T (mem_powerset.mp hT) a b k ha hb
      · rw [Qa1]
        exact prod_nonneg (fun i hi => (Qa _).trans (ha i hi))
    _ = _ := by simp only [sum_const,Qc,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
lemma zsH {I:Type*} [DecidableEq I]
  (S:Finset I) (p:I→ℕ) (H:ℝ) (a b:I→ℂ)
  (hp:∀i∈S,1≤p i) (hH:((∏i∈S,p i:ℕ):ℝ)≤H) :
  zaA S p H a b=∏i∈S,(a i-b i):=by
 unfold zaA
 calc
  _=∑T∈S.powerset,zbP S a b T:=by
   apply sum_congr rfl
   intro T hT
   rw [if_pos]
   apply Q65 _ hH
   exact_mod_cast prod_le_prod_of_subset_of_one_le (mem_powerset.mp hT)
    (fun _ _=>Q7f _) (fun i hi _=>hp i hi)
  _=_:=(prod_sub a b S).symm
lemma zsI {I:Type*} [DecidableEq I]
  (S T:Finset I) (hTS:T⊆S) (a b:I→ℂ) :
  zbP S a b T=(-1:ℂ)^T.card*∏i∈S,if i∈T then b i else a i:=by
 dsimp only [zbP]
 rw [prod_ite]
 have h1:S.filter (fun i=>i∈T)=T:=by ext i; simp only [mem_filter]; exact ⟨And.right,fun h=>⟨hTS h,h⟩⟩
 have h2:S.filter (fun i=>i∉T)=S\T:=by ext i; simp
 rw [h1,h2]
 ring
lemma zfA {p q:ℕ} [Fact p.Prime] [NeZero q]
  (hpq:p∣q) (hq:IsUnit (2:ZMod q))
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) :
  ‖𝔼 x:ZMod q,ψ (x^2)‖≤(q:ℝ)^(-(1:ℝ)/2) ∧
  ‖𝔼 x:ZMod q,
   (zV p (ZMod.castHom hpq (ZMod p) x):ℂ)*ψ (x^2)‖≤
   (q:ℝ)^(-(1:ℝ)/2):=by
 constructor
 · simpa only [Q10,Q2c,Q1b] using
   (zeI ψ).zeJ hψ 1 (by simpa only [Q10] using hq)
 · simpa only [Q10,Q2c,Q1b] using
   (zfz hpq ψ hψ).zeJ hψ 1 (by simpa only [Q10] using hq)
lemma zsJ {p q:ℕ} [Fact p.Prime] [NeZero q] (hpq:p∣q) :
  (𝔼 x:ZMod q,(zV p (ZMod.castHom hpq (ZMod p) x):ℂ))=0:=by
 have h:=zjr (ZMod.castHom hpq (ZMod p)).toAddMonoidHom
  (Q69 _) (fun x=>(zV p x:ℂ))
 change (𝔼 x:ZMod q,(zV p (ZMod.castHom hpq (ZMod p) x):ℂ))=
  (𝔼 x:ZMod p,(zV p x:ℂ)) at h
 rw [h]
 have hz:=zsl (p:=p)
 exact_mod_cast hz
def zbl {R:Type*} [CommRing R] [Fintype R]
 [DecidableEq R] (ψ:AddChar R ℂ):ℂ:=𝔼 x:Rˣ,ψ ((x:R)^2)
lemma zgJ {p:ℕ} [Fact p.Prime] (ψ:AddChar (ZMod p) ℂ) :
  (𝔼 x:ZMod p,ψ (x^2))-
   (𝔼 x:ZMod p,(zV p x:ℂ)*ψ (x^2))=zbl ψ:=by
 classical
 have he (x:ZMod p):ψ (x^2)-(zV p x:ℂ)*ψ (x^2)=
   ((p:ℂ)/(p-1))*(if x≠0 then ψ (x^2) else 0):=by
  have hh:=congrArg (fun z:ℝ=>(z:ℂ)) (zfw x)
  push_cast at hh
  calc
   _=(1-(zV p x:ℂ))*ψ (x^2):=by ring
   _=_:=by rw [hh]; split_ifs <;> simp only [Q47,Q50] <;> ring
 rw [← expect_sub_distrib]
 simp_rw [he]
 rw [← mul_expect]
 have hs:(∑x:ZMod p,if x≠0 then ψ (x^2) else 0)=
   ∑x:(ZMod p)ˣ,ψ ((x:ZMod p)^2):=by
  rw [← sum_filter]
  rw [sum_subtype (p:=fun x:ZMod p=>x≠0) _ (by intro x; simp only [mem_filter,mem_univ,Q62])]
  symm
  exact Q22 unitsEquivNeZero _ _ (fun _=>rfl)
 rw [expect_eq_sum_div_card,hs,zbl,expect_eq_sum_div_card]
 simp only [Finset.card_univ,Fintype.card_units,Q1b]
 have hp:(p:ℂ)≠0:=by exact_mod_cast (Q8:p.Prime).ne_zero
 have hp1:(1:ℕ)≤p:=(Q8:p.Prime).one_lt.le
 rw [Q76 hp1,Q37]
 field_simp
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zsK {p k:ℕ} [Fact p.Prime] [NeZero k]
  (hp:p≠2) (hpk:p∣k) (ψ:AddChar (ZMod (p*k)) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod (p*k),ψ (x^2))-
   (𝔼 x:ZMod (p*k),
    (zV p (ZMod.castHom (Q6 p k) (ZMod p) x):ℂ)*ψ (x^2))=0:=by
 classical
 have he (x:ZMod (p*k)) :
   ψ (x^2)-(zV p (ZMod.castHom (Q6 p k) (ZMod p) x):ℂ)*ψ (x^2)=
   ((p:ℂ)/(p-1))*
   ((if ZMod.castHom (Q6 p k) (ZMod p) x≠0 then (1:ℂ) else 0)*ψ (x^2)):=by
  have hh:=congrArg (fun z:ℝ=>(z:ℂ))
   (zfw (ZMod.castHom (Q6 p k) (ZMod p) x))
  push_cast at hh
  calc
   _=(1-(zV p (ZMod.castHom (Q6 p k) (ZMod p) x):ℂ))*ψ (x^2):=by ring
   _=_:=by rw [hh]; split_ifs <;> simp only [Q47,Q50] <;> ring
 rw [← expect_sub_distrib]
 simp_rw [he]
 rw [← mul_expect,zsr hp hpk ψ hψ,mul_zero]
lemma zgK {x:ℝ} (hx:64≤x):2≤x^((1:ℝ)/6):=by
 have h:(2:ℝ)≤x^(6:ℝ)⁻¹:=by
  apply (Qb8 (by norm_num) (by linarith:0≤x) (by norm_num)).mpr
  norm_num
  exact hx
 simpa only [one_div] using h
lemma zsL {I : Type*} [DecidableEq I]
    (S U : Finset I) (hUS : U⊆S) (p : I → ℕ) (H : ℝ) (a b : I → ℂ)
    (ha : ∀i∈S, i∉U → a i=1) (hb : ∀i∈S, i∉U → b i=0) :
    zaA S p H a b=zaA U p H a b := by
  unfold zaA
  symm
  calc
    _ = ∑T∈U.powerset, if ((∏i∈T, p i : ℕ) : ℝ)≤H then zbP S a b T else 0 := by
      apply sum_congr rfl
      intro T hTU
      have hT := mem_powerset.mp hTU
      split_ifs
      · unfold zbP
        congr 2
        apply prod_subset
        · exact sdiff_subset_sdiff_left T hUS
        · intro i hi hni
          exact ha i (mem_sdiff.mp hi).1 (by intro hiu; exact hni (mem_sdiff.mpr ⟨hiu,(mem_sdiff.mp hi).2⟩))
      · rfl
    _ = _ := by
      apply sum_subset (powerset_mono.mpr hUS)
      intro T hTS hTU
      have hsub := mem_powerset.mp hTS
      have hnsub : ¬T⊆U := fun h => hTU (mem_powerset.mpr h)
      obtain ⟨i,hiT,hiU⟩ := not_subset.mp hnsub
      split_ifs
      · unfold zbP
        rw [prod_eq_zero hiT (hb i (hsub hiT) hiU),mul_zero]
      · rfl
lemma zsM {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀i, CommRing (R i)] [∀i, Fintype (R i)]
    (ψ : AddChar (∀i, R i) ℂ) (root w : ∀i, R i → ℂ)
    (p : I → ℕ) (H : ℝ) :
    (∑T∈(univ : Finset I).powerset, if ((∏i∈T, p i : ℕ) : ℝ)≤H then
      (-1)^T.card*(𝔼 x : ∀i, R i, (∏i, root i (x i))*(∏i∈T, w i (x i))*ψ (x^2)) else 0)=
    zaA univ p H
      (fun i => 𝔼 t : R i, root i t*zbp ψ i (t^2))
      (fun i => 𝔼 t : R i, (root i t*w i t)*zbp ψ i (t^2)) := by
  unfold zaA
  apply sum_congr rfl
  intro T hT
  split_ifs
  · rw [zsI _ _ (subset_univ _)]
    congr 1
    have he (x : ∀i, R i) : (∏i, root i (x i))*(∏i∈T, w i (x i))=
        ∏i, root i (x i)*(if i∈T then w i (x i) else 1) := by
      rw [prod_mul_distrib]
      congr 1
      rw [prod_ite]
      simp
    simp_rw [he]
    rw [zju ψ (fun i t => root i t*(if i∈T then w i t else 1))]
    apply prod_congr rfl
    intro i _
    by_cases hi : i∈T
    · simp only [if_pos hi]
    · simp only [if_neg hi,Q10]
  · rfl
lemma zsN {I : Type*} [DecidableEq I]
    (S U T : Finset I) (hUS : U⊆S) (hTU : T⊆U) (a b : I → ℂ) :
    zbP S a b T=(∏i∈S\U, a i)*zbP U a b T := by
  have hd : Disjoint (S\U) (U\T) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have he : S\T=(S\U)∪(U\T) := by
    ext i
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hiS,hiT⟩
      by_cases hiU : i∈U
      · exact Or.inr ⟨hiU,hiT⟩
      · exact Or.inl ⟨hiS,hiU⟩
    · rintro (⟨hiS,hiU⟩|⟨hiU,hiT⟩)
      · exact ⟨hiS,fun hiT => hiU (hTU hiT)⟩
      · exact ⟨hUS hiU,hiT⟩
  unfold zbP
  rw [he,prod_union hd]
  ring
lemma zsO {I : Type*} [DecidableEq I]
    (S U : Finset I) (hUS : U⊆S) (p : I → ℕ) (H : ℝ) (a b : I → ℂ)
    (hb : ∀i∈S, i∉U → b i=0) :
    zaA S p H a b=(∏i∈S\U, a i)*zaA U p H a b := by
  unfold zaA
  rw [mul_sum]
  symm
  calc
    _ = ∑T∈U.powerset, if ((∏i∈T, p i : ℕ) : ℝ)≤H then zbP S a b T else 0 := by
      apply sum_congr rfl
      intro T hTU
      split_ifs
      · exact (zsN S U T hUS (mem_powerset.mp hTU) a b).symm
      · exact mul_zero _
    _ = _ := by
      apply sum_subset (powerset_mono.mpr hUS)
      intro T hTS hTU
      have hsub := mem_powerset.mp hTS
      obtain ⟨i,hiT,hiU⟩ := not_subset.mp (show ¬T⊆U from fun h => hTU (mem_powerset.mpr h))
      split_ifs
      · unfold zbP
        rw [prod_eq_zero hiT (hb i (hsub hiT) hiU),mul_zero]
      · rfl
lemma zsP {m q:ℕ} (hmq:m∣q) (c:ZMod m) (x:ZMod q) :
 0≤zY hmq c x:=by unfold zY; split_ifs <;> positivity
lemma zjw {m q:ℕ} [NeZero m] [NeZero q]
  (hmq:m∣q) (c:ZMod m) (ψ:AddChar (ZMod q) ℂ) :
  ‖𝔼 x:ZMod q,(zY hmq c x:ℂ)*ψ (x^2)‖≤1:=by
 apply (RCLike.norm_expect_le (K:=ℂ)).trans
 have he (x:ZMod q):‖(zY hmq c x:ℂ)*ψ (x^2)‖=zY hmq c x:=by
  rw [Q36,ψ.norm_apply,Q10,Q1d,Q17,Q20 (zsP hmq c x)]
 simp_rw [he]
 have h:=zgH hmq c
 have hr:(𝔼 x:ZMod q,zY hmq c x)=(1:ℝ):=by exact_mod_cast h
 exact hr.le
lemma zsQ {I : Type*} [DecidableEq I]
    (S : Finset I) (p a : I → ℕ) (hi : Set.InjOn p S)
    (ha : ∀i∈S, p i≤a i) (hp : ∀i∈S, 1≤p i) :
    (2 : ℝ)^S.card≤2^64*((∏i∈S, (a i : ℝ))^((1 : ℝ)/6)) := by
  let K := S.filter (fun i => p i<64)
  have hK : K.image p⊆range 64 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mem_filter.mp hi).2
  have hki : Set.InjOn p K := hi.mono (filter_subset _ _)
  have hcard : K.card≤64 := by
    rw [← card_image_of_injOn hki]
    exact Q65 (card_le_card hK) (by simp)
  have hk0 : ∀i∈S, 0≤(a i : ℝ) := fun _ _ => Q0 _
  have hle (i : I) (his : i∈S) : (2 : ℝ)≤
      (if p i<64 then (2 : ℝ) else 1)*(a i : ℝ)^((1 : ℝ)/6) := by
    split_ifs with h
    · have h1 : (1 : ℝ)≤(a i : ℝ)^((1 : ℝ)/6) :=
        Q66 (by exact_mod_cast (hp i his).trans (ha i his)) (by norm_num)
      linarith
    · rw [Q2c]
      apply zgK
      exact_mod_cast (Q65 (Nat.le_of_not_gt h) (ha i his))
  calc
    _ = ∏i∈S, (2 : ℝ) := (prod_const 2).symm
    _ ≤ ∏i∈S, (if p i<64 then (2 : ℝ) else 1)*(a i : ℝ)^((1 : ℝ)/6) :=
      Q4f (by intros; norm_num) hle
    _ = (2 : ℝ)^K.card*(∏i∈S, (a i : ℝ))^((1 : ℝ)/6) := by
      rw [prod_mul_distrib,prod_ite]
      simp only [prod_const,Q97,Q10]
      rw [Q5b _ _ hk0]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard)
      (Qb (prod_nonneg hk0) _)
lemma zsR {I:Type*} [DecidableEq I]
  (S:Finset I) (p a:I→ℕ) (hi:Set.InjOn p S) (H:ℝ) (A B:I→ℂ)
  (ha:∀i∈S,p i≤a i) (hp:∀i∈S,1≤p i)
  (hA:∀i∈S,‖A i‖≤(a i:ℝ)^(-(1:ℝ)/2))
  (hB:∀i∈S,‖B i‖≤(a i:ℝ)^(-(1:ℝ)/2)) :
  ‖zaA S p H A B‖≤2^64*(∏i∈S,(a i:ℝ))^(-(1:ℝ)/3):=by
 have hpos (i:I) (his:i∈S):(0:ℝ)<a i:=by exact_mod_cast (hp i his).trans (ha i his)
 have hprod:0<∏i∈S,(a i:ℝ):=prod_pos hpos
 apply (zsG S p H A B _ hA hB).trans
 rw [Q5b _ _ (fun i hi=>(hpos i hi).le)]
 calc
  _≤(2^64*(∏i∈S,(a i:ℝ))^((1:ℝ)/6))*(∏i∈S,(a i:ℝ))^(-(1:ℝ)/2) :=
   mul_le_mul_of_nonneg_right (zsQ S p a hi ha hp) (Qb hprod.le _)
  _=_:=by rw [Qd,← Qf hprod]; norm_num
section RootSieve
variable {I:Type*} [DecidableEq I]
 (p m:I→ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
 (hm:∀i,p i∣m i) (R:Finset I) (c:∀i,ZMod (p i))
 (ψ:∀i,AddChar (ZMod (m i)) ℂ)
def zai (i:I):ℂ :=
 if i∈R then 𝔼 x:ZMod (m i),(zY (hm i) (c i) x:ℂ)*ψ i (x^2)
 else 𝔼 x:ZMod (m i),ψ i (x^2)
def zaL (i:I):ℂ :=
 if i∈R then 0 else 𝔼 x:ZMod (m i),
  (zV (p i) (ZMod.castHom (hm i) (ZMod (p i)) x):ℂ)*ψ i (x^2)
lemma zsS (i:I) (hi:ψ i=1):zai p m hm R c ψ i=1:=by
 unfold zai
 rw [hi]
 split_ifs
 · simpa only [Q4d,Q10] using zgH (hm i) (c i)
 · simp only [Q4d,Q1]
lemma zsT (i:I) (hi:ψ i=1):zaL p m hm R ψ i=0:=by
 unfold zaL
 rw [hi]
 split_ifs
 · rfl
 · simpa only [Q4d,Q10] using zsJ (hm i)
lemma zsU (i:I) (hi:i∈R):‖zai p m hm R c ψ i‖≤1:=by
 rw [zai,if_pos hi]
 exact zjw (hm i) (c i) (ψ i)
lemma zsV (i:I) (hi:i∈R):zaL p m hm R ψ i=0:=by
 rw [zaL,if_pos hi]
lemma zgL (S T:Finset I) (hTS:T⊆S) (H:ℝ)
  (hψ:∀i∈S,i∉T→ψ i=1) :
  zaA S p H (zai p m hm R c ψ) (zaL p m hm R ψ)=
  (∏i∈T∩R,zai p m hm R c ψ i)*
   zaA (T\R) p H (zai p m hm R c ψ) (zaL p m hm R ψ):=by
 rw [zsL S T hTS p H _ _
  (fun i hi hn=>zsS p m hm R c ψ i (hψ i hi hn))
  (fun i hi hn=>zsT p m hm R ψ i (hψ i hi hn))]
 rw [zsO T (T\R) sdiff_subset p H _ _ (by
  intro i hi hn
  apply zsV p m hm R ψ i
  by_contra hir
  exact hn (mem_sdiff.mpr ⟨hi,hir⟩))]
 congr 2
 ext i
 simp
lemma zsW (S T : Finset I) (hTS : T⊆S) (H : ℝ)
    (hinj : Set.InjOn p (↑(T\R) : Set I)) (hle : ∀i∈T, p i ≤ m i)
    (hψ0 : ∀i∈S, i∉T → ψ i=1)
    (hψ : ∀i∈T\R, (ψ i).IsPrimitive)
    (hodd : ∀i∈T\R, IsUnit (2 : ZMod (m i))) :
    ‖zaA S p H (zai p m hm R c ψ) (zaL p m hm R ψ)‖≤
      2^64*(∏i∈T\R, (m i : ℝ))^(-(1 : ℝ)/3) := by
  rw [zgL p m hm R c ψ S T hTS H hψ0,Q36]
  have hr : ‖∏i∈T∩R, zai p m hm R c ψ i‖≤1 := by
    rw [Qa2]
    exact Q2a (fun _ _ => Qa _) (fun i hi => zsU p m hm R c ψ i (mem_inter.mp hi).2)
  apply (mul_le_mul_of_nonneg_right hr (Qa _)).trans
  rw [Q2c]
  apply zsR (T\R) p m hinj H _ _
    (fun i hi => hle i (mem_sdiff.mp hi).1) (fun i _ => (Q8 : (p i).Prime).one_lt.le)
  · intro i hi
    rw [zai,if_neg (mem_sdiff.mp hi).2]
    exact (zfA (hm i) (hodd i hi) (ψ i) (hψ i hi)).1
  · intro i hi
    rw [zaL,if_neg (mem_sdiff.mp hi).2]
    exact (zfA (hm i) (hodd i hi) (ψ i) (hψ i hi)).2
end RootSieve
lemma zsX {p q:ℕ} [NeZero p] [NeZero q]
  (h:p*p∣q) (c:ZMod p) (hc:(2:ZMod p)*c≠0)
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod q,(zY ((Q6 p p).trans h) c x:ℂ)*ψ (x^2))=0:=by
 obtain ⟨k,hk⟩:=h
 have he:q=p*(p*k):=by rw [hk]; ring
 subst he
 have hk0:k≠0:=by intro hz; subst k; simpa using (Q19 (p*(p*0)))
 let:NeZero k:=⟨hk0⟩
 exact zsz (Q6 p k) ψ hψ c hc
lemma zsY {q:ℕ} [NeZero q] (h:16∣q)
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod q,(zY ((by norm_num:2∣16).trans h) 1 x:ℂ)*ψ (x^2))=0:=by
 obtain ⟨k,hk⟩:=h
 have he:q=4*(4*k):=by omega
 subst he
 have hk0:k≠0:=by
  have hh:=Q19 (4*(4*k))
  intro hz
  rw [hz] at hh
  norm_num at hh
 let:NeZero k:=⟨hk0⟩
 exact zsE (Q6 4 k) ψ hψ
lemma zsZ {p q:ℕ} [Fact p.Prime] [NeZero q]
  (hp:p≠2) (h:p*p∣q) (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod q,ψ (x^2))-
   (𝔼 x:ZMod q,(zV p (ZMod.castHom ((Q6 p p).trans h) (ZMod p) x):ℂ)*ψ (x^2))=0:=by
 obtain ⟨k,hk⟩:=h
 have he:q=p*(p*k):=by rw [hk]; ring
 subst he
 have hk0:k≠0:=by intro hz; subst k; simpa using (Q19 (p*(p*0)))
 let:NeZero k:=⟨hk0⟩
 exact zsK hp (Q6 p k) ψ hψ
lemma zjx {p m:ℕ} [Fact p.Prime] [NeZero m]
  (hpm:p∣m) (he:m=p) (ψ:AddChar (ZMod m) ℂ) :
  (𝔼 x:ZMod m,ψ (x^2))-
   (𝔼 x:ZMod m,(zV p (ZMod.castHom hpm (ZMod p) x):ℂ)*ψ (x^2))=
    zbl ψ:=by
 subst m
 have hh:ZMod.castHom hpm (ZMod p)=RingHom.id (ZMod p):=Q59 _ _
 simp only [hh,Q53]
 exact zgJ ψ
section RootSieveComplete
variable {I:Type*} [DecidableEq I]
 (p m:I→ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
 (hm:∀i,p i∣m i) (R:Finset I) (c:∀i,ZMod (p i))
 (ψ:∀i,AddChar (ZMod (m i)) ℂ)
lemma zjy (S T:Finset I) (hTS:T⊆S) (H:ℝ)
  (hψ0:∀i∈S,i∉T→ψ i=1) (hH:((∏i∈T\R,p i:ℕ):ℝ)≤H) :
  zaA S p H (zai p m hm R c ψ) (zaL p m hm R ψ)=
  (∏i∈T∩R,zai p m hm R c ψ i)*
   ∏i∈T\R,(zai p m hm R c ψ i-zaL p m hm R ψ i):=by
 rw [zgL p m hm R c ψ S T hTS H hψ0]
 congr 1
 exact zsH _ _ _ _ _
  (fun i _=>(Q8:(p i).Prime).one_lt.le) hH
lemma zjz (S T:Finset I) (hTS:T⊆S) (H:ℝ)
  (hψ0:∀i∈S,i∉T→ψ i=1) (i:I) (hi:i∈T∩R)
  (hz:(𝔼 x:ZMod (m i),(zY (hm i) (c i) x:ℂ)*ψ i (x^2))=0) :
  zaA S p H (zai p m hm R c ψ) (zaL p m hm R ψ)=0:=by
 rw [zgL p m hm R c ψ S T hTS H hψ0]
 have he:zai p m hm R c ψ i=0:=by rw [zai,if_pos (mem_inter.mp hi).2,hz]
 rw [prod_eq_zero hi he,zero_mul]
lemma zta (S T:Finset I) (hTS:T⊆S) (H:ℝ)
  (hψ0:∀i∈S,i∉T→ψ i=1) (hH:((∏i∈T\R,p i:ℕ):ℝ)≤H)
  (i:I) (hi:i∈T\R) (hp:p i≠2) (h2:p i*p i∣m i) (hψ:(ψ i).IsPrimitive) :
  zaA S p H (zai p m hm R c ψ) (zaL p m hm R ψ)=0:=by
 rw [zjy p m hm R c ψ S T hTS H hψ0 hH]
 have he:zai p m hm R c ψ i-zaL p m hm R ψ i=0:=by
  simp only [zai,zaL,if_neg (mem_sdiff.mp hi).2]
  exact zsZ hp h2 (ψ i) hψ
 rw [prod_eq_zero hi he,mul_zero]
end RootSieveComplete
lemma ztb {I:Type*} [DecidableEq I] (m:I→ℕ) {L:ℕ}
  (e:ZMod L ≃+* ∀i,ZMod (m i)) (i:I) (hi:m i∣L) (x:ZMod L) :
  e x i=ZMod.castHom hi (ZMod (m i)) x:=by
 exact DFunLike.congr_fun (Q59
  ((Pi.evalRingHom (fun i=>ZMod (m i)) i).comp e.toRingHom)
  (ZMod.castHom hi (ZMod (m i)))) x
lemma zjA {I:Type*} [DecidableEq I]
  (m:I→ℕ) {q L:ℕ} (hqL:q∣L)
  (e:ZMod L ≃+* ∀i,ZMod (m i))
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) (i:I) (hiq:m i∣q) :
  (zbp ((ψ.compAddMonoidHom (ZMod.castHom hqL (ZMod q)).toAddMonoidHom).compAddMonoidHom
   e.symm.toAddMonoidHom) i).IsPrimitive:=by
 intro a ha he
 let xL:=e.symm (Pi.single i a)
 let x:=ZMod.castHom hqL (ZMod q) xL
 have hx:x≠0:=by
  intro hx
  have hh:=congrArg (ZMod.castHom hiq (ZMod (m i))) hx
  have hc:ZMod.castHom hiq (ZMod (m i)) x=a:=by
   change ((ZMod.castHom hiq (ZMod (m i))).comp (ZMod.castHom hqL (ZMod q))) xL=a
   rw [zgI]
   rw [← ztb m e i (hiq.trans hqL)]
   simp only [xL,Q7a,Pi.single_eq_same]
  rw [hc,map_zero] at hh
  exact ha hh
 apply hψ hx
 ext z
 obtain ⟨y,rfl⟩:=Q69 (ZMod.castHom hqL (ZMod q)) z
 have hh:=congrArg (fun φ:AddChar (ZMod (m i)) ℂ=>φ (e y i)) he
 change ψ (ZMod.castHom hqL (ZMod q) (e.symm (Pi.single i (a*e y i))))=1 at hh
 have hm:e.symm (Pi.single i (a*e y i))=xL*y:=by
  apply e.injective
  simp only [Q7a,map_mul,xL]
  ext j
  by_cases hj:j=i
  · subst j; simp
  · simp [Qac hj]
 change ψ (x*ZMod.castHom hqL (ZMod q) y)=1
 rw [hm,map_mul] at hh
 exact hh
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zjB {I:Type*} [DecidableEq I]
  (m:I→ℕ) {q L:ℕ} (hqL:q∣L)
  (e:ZMod L ≃+* ∀i,ZMod (m i))
  (ψ:AddChar (ZMod q) ℂ) (i:I) (hiq:(m i).Coprime q) :
  zbp ((ψ.compAddMonoidHom (ZMod.castHom hqL (ZMod q)).toAddMonoidHom).compAddMonoidHom
   e.symm.toAddMonoidHom) i=1:=by
 let f:ZMod (m i) →+ ZMod q :=
  ((ZMod.castHom hqL (ZMod q)).toAddMonoidHom.comp e.symm.toAddMonoidHom).comp
   (AddMonoidHom.single (fun j=>ZMod (m j)) i)
 have hf (a:ZMod (m i)):f a=0:=by
  have hzero:m i•a=0:=by simp only [Qc,Q6e,zero_mul]
  have h:=congrArg f hzero
  rw [map_nsmul,map_zero,Qc] at h
  exact (ZMod.isUnit_iff_coprime (m i) q).mpr hiq |>.mul_left_cancel (h.trans (mul_zero _).symm)
 ext a
 change ψ (f a)=1
 rw [hf,Q12]
def zi (q p:ℕ):ℕ:=p^(max 1 (q.factorization p))
lemma zjC {q p:ℕ} (hq:q≠0) (hp:p.Prime) (h:p∣q) :
  zi q p=p^(q.factorization p):=by
 have he:1≤q.factorization p:=(hp.pow_dvd_iff_le_factorization hq).mp (by simpa using h)
 simp only [zi,max_eq_right he]
lemma ztc {q p:ℕ} (h:¬p∣q):zi q p=p:=by
 simp only [zi,Nat.factorization_eq_zero_of_not_dvd h,Nat.max_eq_left (by omega:0≤1),pow_one]
lemma zea {q p:ℕ} (hp:p.Prime):0<zi q p:=pow_pos hp.pos _
lemma zjD {q p:ℕ} (hp:p.Prime):p≤zi q p:=by
 change p≤p^max 1 (q.factorization p)
 simpa only [pow_one] using (pow_le_pow_right₀ hp.one_lt.le (Q4e 1 (q.factorization p)))
lemma zjE {q p:ℕ} (hq:q≠0) (hp:p.Prime) (h:p∣q) :
 zi q p∣q:=by rw [zjC hq hp h]; exact Nat.ordProj_dvd q p
lemma zjF {q p:ℕ} (hp:p.Prime) (h:¬p∣q) :
  (zi q p).Coprime q:=by
 rw [ztc h]
 exact hp.coprime_iff_not_dvd.mpr h
lemma zjG (q:ℕ) (hq:q≠0) (S:Finset ℕ)
  (hS:q.primeFactors⊆S) :
  q∣∏p∈S,zi q p:=by
 have he:q=∏p∈q.primeFactors,zi q p:=by
  conv_lhs=>rw [Nat.prod_primeFactors_pow_factorization hq]
  apply prod_congr rfl
  intro p hp
  exact (zjC hq (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1).symm
 calc
  q=∏p∈q.primeFactors,zi q p:=he
  _∣∏p∈S,zi q p:=prod_dvd_prod_of_subset _ _ _ hS
lemma zas (q p:ℕ):p∣zi q p:=by
 exact dvd_pow_self p (by have:=Q4e 1 (q.factorization p); omega)
lemma zjH (q p : ℕ) :
    zi q p=p ∨ p*p∣zi q p := by
  by_cases he : max 1 (q.factorization p)=1
  · left; simp only [zi,he,pow_one]
  · right
    have h2 : 2 ≤ max 1 (q.factorization p) := by have := Q4e 1 (q.factorization p); omega
    simpa only [zi,Q7c] using pow_dvd_pow p h2
lemma ztd (q : ℕ) :
    zi q 2∣8 ∨ 16∣zi q 2 := by
  by_cases he : max 1 (q.factorization 2)≤3
  · left
    change 2^max 1 (q.factorization 2)∣2^3
    exact pow_dvd_pow 2 he
  · right
    change 2^4∣2^max 1 (q.factorization 2)
    exact pow_dvd_pow 2 (by omega)
lemma zte {q p:ℕ} (hp:p.Prime) (h2:p≠2) :
  IsUnit (2:ZMod (zi q p)):=by
 apply (ZMod.isUnit_iff_coprime 2 _).mpr
 apply Nat.Coprime.pow_right
 exact (Qad Nat.prime_two hp).mpr h2.symm
instance zAJ (q p:ℕ) [Fact p.Prime]:NeZero (zi q p) :=
 ⟨(zea (Q8:p.Prime)).ne'⟩
lemma ztf {q p:ℕ} [Fact p.Prime]
  (hp:p≠2) (c:ZMod p) (hc:c≠0) (hm:zi q p≠p)
  (ψ:AddChar (ZMod (zi q p)) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod (zi q p),
   (zY (zas q p) c x:ℂ)*ψ (x^2))=0:=by
 let:NeZero (zi q p):=⟨(zea (Q8:p.Prime)).ne'⟩
 have hs:=(zjH q p).resolve_left hm
 apply zsX hs c _ ψ hψ
 have h2:(2:ZMod p)≠0:=Ring.two_ne_zero (by simpa only [Q9b] using hp)
 exact mul_ne_zero h2 hc
lemma ztg (q:ℕ) (hm:¬zi q 2∣8)
  (ψ:AddChar (ZMod (zi q 2)) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod (zi q 2),
   (zY (zas q 2) 1 x:ℂ)*ψ (x^2))=0:=by
 let:NeZero (zi q 2):=⟨(zea Nat.prime_two).ne'⟩
 exact zsY ((ztd q).resolve_left hm) ψ hψ
def zd (t:ℝ):ℂ:=Real.fourierChar t
def zC (a:ℕ→ℂ) (T:ℕ):ℂ:=(T:ℂ)⁻¹*∑m∈range T,a m
lemma zth (b:ℚ):IsUnit (b.num:ZMod b.den):=by
 have h:=b.isCoprime_num_den.map (Int.castRingHom (ZMod b.den))
 change IsCoprime (b.num:ZMod b.den) ((b.den:ℤ):ZMod b.den) at h
 rw [Q9,Q6e] at h
 exact isCoprime_zero_right.mp h
def zaD (b:ℚ):AddChar (ZMod b.den) ℂ :=
 (@ZMod.stdAddChar b.den ⟨b.pos.ne'⟩).mulShift b.num
lemma zeK (b:ℚ):(zaD b).IsPrimitive:=by
 let:NeZero b.den:=⟨b.pos.ne'⟩
 exact zsn _ (Q13 b.den) _ (zth b)
lemma zgM (b:ℚ) (z:ℤ):zaD b (z:ZMod b.den)=zd ((b:ℝ)*(z:ℝ)):=by
 let:NeZero b.den:=⟨b.pos.ne'⟩
 rw [zaD,Q55,← Q9e,ZMod.stdAddChar_coe]
 change Complex.exp _=Complex.exp (↑(2*Real.pi*((b:ℝ)*z))*Complex.I)
 congr 1
 have hb:(b:ℝ)=(b.num:ℝ)/(b.den:ℝ):=by exact_mod_cast b.num_div_den.symm
 rw [hb]
 push_cast
 ring
lemma zti (b:ℚ) (m:ℕ) :
  zaD b ((m:ZMod b.den)^2)=zd ((b:ℝ)*(m:ℝ)^2):=by
 have h₁:(((m:ℤ)^2:ℤ):ZMod b.den)=(m:ZMod b.den)^2:=by
  rw [Int.cast_pow,Q9]
 have h₂:(((m:ℤ)^2:ℤ):ℝ)=(m:ℝ)^2:=by
  rw [Int.cast_pow,Q9]
 rw [← h₁,← h₂]
 exact zgM b ((m:ℤ)^2)
open Fin.NatCast in
lemma ztj {q:ℕ} [NeZero q] (x:Fin q) :
  ZMod.finEquiv q x=(x.val:ZMod q):=by
 cases q with
 | zero=>exact (Q19 0 rfl).elim
 | succ q =>
  change x=(Nat.cast x.val:Fin (q+1))
  exact (Fin.natCast_eq_mk x.isLt).symm
lemma ztk {q:ℕ} [NeZero q] (f:ZMod q→ℂ) :
  (𝔼 x:ZMod q,f x)=zC (fun m=>f (m:ZMod q)) q:=by
 rw [← Q2 (ZMod.finEquiv q).toEquiv (fun x=>f (ZMod.finEquiv q x)) f (fun _=>rfl)]
 simp_rw [ztj]
 rw [expect_eq_sum_div_card,card_univ,Q67,Q35 (fun m=>f (m:ZMod q)) q]
 simp only [zC,Q31,Q11]
lemma ztl (a:ℕ→ℂ) (q:ℕ) (h:Function.Periodic a q) :
  zC (fun m=>a (m+1)) q=zC a q:=by
 have hs:=(sum_range_succ' a q).symm.trans (sum_range_succ a q)
 have h0:a q=a 0:=by simpa using h 0
 rw [h0] at hs
 exact congrArg (fun z:ℂ=>(q:ℂ)⁻¹*z) (add_right_cancel hs)
lemma ztm (q:ℕ) (f:ZMod q→ℂ) :
  Function.Periodic (fun m:ℕ=>f (m:ZMod q)) q:=by
 intro m
 simp only [Q27,Q6e,add_zero]
lemma zjI {q:ℕ} [NeZero q] (b:ℚ) (hbq:b.den∣q)
  (v:ZMod q→ℂ) :
  zC (fun m=>v ((m+1:ℕ):ZMod q)*zd ((b:ℝ)*(m+1)^2)) q=
   𝔼 x:ZMod q,v x*zaD b (ZMod.castHom hbq (ZMod b.den) (x^2)):=by
 have he (m:ℕ):v (m:ZMod q)*zd ((b:ℝ)*(m:ℝ)^2)=
   v (m:ZMod q)*zaD b (ZMod.castHom hbq (ZMod b.den) ((m:ZMod q)^2)):=by
  rw [map_pow,Q1c,zti]
 have hs:=ztl
  (fun m:ℕ=>v (m:ZMod q)*zaD b (ZMod.castHom hbq (ZMod b.den) ((m:ZMod q)^2))) q
  (ztm q (fun x=>v x*zaD b (ZMod.castHom hbq (ZMod b.den) (x^2))))
 have he' (m:ℕ):v ((m+1:ℕ):ZMod q)*zd ((b:ℝ)*(m+1)^2)=
   v ((m+1:ℕ):ZMod q)*zaD b (ZMod.castHom hbq (ZMod b.den) (((m+1:ℕ):ZMod q)^2)):=by
  simpa only [Q27,Q37] using he (m+1)
 simp_rw [he']
 rw [hs]
 exact (ztk (fun x:ZMod q=>v x*zaD b (ZMod.castHom hbq (ZMod b.den) (x^2)))).symm
section CRTRootSieve
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p m:I→ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
 (hm:∀i,p i∣m i) (R:Finset I) (c:∀i,ZMod (p i))
def zbq (i:I) (x:ZMod (m i)):ℂ :=
 if i∈R then (zY (hm i) (c i) x:ℂ) else 1
def zby (i:I) (x:ZMod (m i)):ℂ :=
 if i∈R then 0 else (zV (p i) (ZMod.castHom (hm i) (ZMod (p i)) x):ℂ)
omit [Fintype I] [∀i,NeZero (m i)] in
lemma zjJ (i:I) (n:ℕ) :
  zbq p m hm R c i (n:ZMod (m i))=
   if i∈R then (if (n:ZMod (p i))=c i then (p i:ℂ) else 0) else 1:=by
 unfold zbq zY
 simp only [Q1c]
 split_ifs <;> simp
omit [Fintype I] [∀i,NeZero (m i)] in
lemma zjK (i:I) (n:ℕ) :
  zby p m hm R i (n:ZMod (m i))=
   if i∈R then 0 else (zV (p i) (n:ZMod (p i)):ℂ):=by
 unfold zby
 simp only [Q1c]
lemma ztn {L : ℕ} [NeZero L]
    (e : ZMod L ≃+* ∀i, ZMod (m i)) (ψ : AddChar (ZMod L) ℂ) (H : ℝ) :
    (∑T∈(univ : Finset I).powerset, if ((∏i∈T, p i : ℕ) : ℝ)≤H then
      (-1)^T.card*(𝔼 x : ZMod L,
        (∏i, zbq p m hm R c i (e x i))*
        (∏i∈T, zby p m hm R i (e x i))*ψ (x^2)) else 0)=
      zaA univ p H
        (zai p m hm R c (fun i => zbp (ψ.compAddMonoidHom e.symm.toAddMonoidHom) i))
        (zaL p m hm R (fun i => zbp (ψ.compAddMonoidHom e.symm.toAddMonoidHom) i)) := by
  have he (T : Finset I) := zjv e ψ
    (fun x => (∏i, zbq p m hm R c i (x i))*(∏i∈T, zby p m hm R i (x i)))
  simp_rw [he]
  rw [zsM]
  congr 1 <;> funext i
  · unfold zai zbq
    split_ifs <;> simp only [Q2c]
  · unfold zaL zbq zby
    split_ifs <;> simp only [mul_zero,zero_mul,expect_const_zero,Q2c]
lemma zto {L : ℕ} [NeZero L]
    (e : ZMod L ≃+* ∀i, ZMod (m i)) (b : ℚ) (hbL : b.den∣L) (H : ℝ) :
    (∑T∈(univ : Finset I).powerset, if ((∏i∈T, p i : ℕ) : ℝ)≤H then
      (-1)^T.card*zC (fun n : ℕ =>
        (∏i, zbq p m hm R c i ((n+1 : ℕ) : ZMod (m i)))*
        (∏i∈T, zby p m hm R i ((n+1 : ℕ) : ZMod (m i)))*
        zd ((b : ℝ)*(n+1)^2)) L else 0)=
      zaA univ p H
        (zai p m hm R c (fun i => zbp
          (((zaD b).compAddMonoidHom (ZMod.castHom hbL (ZMod b.den)).toAddMonoidHom).compAddMonoidHom e.symm.toAddMonoidHom) i))
        (zaL p m hm R (fun i => zbp
          (((zaD b).compAddMonoidHom (ZMod.castHom hbL (ZMod b.den)).toAddMonoidHom).compAddMonoidHom e.symm.toAddMonoidHom) i)) := by
  rw [← ztn p m hm R c e
    ((zaD b).compAddMonoidHom (ZMod.castHom hbL (ZMod b.den)).toAddMonoidHom) H]
  apply sum_congr rfl
  intro T _
  split_ifs
  · congr 1
    have hn (n : ℕ) : e (n : ZMod L)=(fun i => (n : ZMod (m i))) := by
      rw [Q1c]
      rfl
    have h := zjI b hbL
      (fun x => (∏i, zbq p m hm R c i (e x i))*
        (∏i∈T, zby p m hm R i (e x i)))
    simp only [hn] at h
    exact h
  · rfl
end CRTRootSieve
lemma zgN {I:Type*} (p:I→ℕ) [∀i,Fact (p i).Prime]
  (hinj:Function.Injective p) (q:ℕ) :
  Pairwise (fun i j=>(zi q (p i)).Coprime (zi q (p j))):=by
 intro i j hij
 apply Nat.Coprime.pow
 exact (Qad (Q8:(p i).Prime) (Q8:(p j).Prime)).mpr
  (fun h=>hij (hinj h))
lemma ztp {q p:ℕ} [Fact p.Prime]
  (hp:p=2) (c:ZMod p) (hc:c=1) (hm:¬zi q p∣8)
  (ψ:AddChar (ZMod (zi q p)) ℂ) (hψ:ψ.IsPrimitive) :
  (𝔼 x:ZMod (zi q p),
   (zY (zas q p) c x:ℂ)*ψ (x^2))=0:=by
 subst p
 rw [hc]
 exact ztg q hm ψ hψ
section PrimaryCoefficient
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
 (q:ℕ) [NeZero q]
 (hq:q∣∏i,zi q (p i))
def zaM (ψ:AddChar (ZMod q) ℂ)
  (i:I):AddChar (ZMod (zi q (p i))) ℂ :=
 zbp ((ψ.compAddMonoidHom (ZMod.castHom hq (ZMod q)).toAddMonoidHom).compAddMonoidHom
  (ZMod.prodEquivPi (fun i=>zi q (p i)) (zgN p hinj q)).symm.toAddMonoidHom) i
lemma zfB (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive)
  (i:I) (hi:p i∣q):(zaM p hinj q hq ψ i).IsPrimitive:=by
 exact zjA _ hq _ ψ hψ i
  (zjE (Q19 q) (Q8:(p i).Prime) hi)
omit [NeZero q] in
lemma zeL (ψ:AddChar (ZMod q) ℂ)
  (i:I) (hi:¬p i∣q):zaM p hinj q hq ψ i=1:=by
 exact zjB _ hq _ ψ i
  (zjF (Q8:(p i).Prime) hi)
def zO:Finset I:=univ.filter (fun i=>p i∣q)
omit [DecidableEq I] [∀i,Fact (p i).Prime] [NeZero q] in
@[simp] lemma zbQ (i:I):i∈zO p q↔p i∣q:=by
 simp only [zO,mem_filter,mem_univ,Q62]
lemma ztq (R : Finset I) (c : ∀i, ZMod (p i))
    (htwo : ∀i, p i=2 → i∈R) (ψ : AddChar (ZMod q) ℂ) (hψ : ψ.IsPrimitive) (H : ℝ) :
    ‖zaA univ p H
      (zai p (fun i => zi q (p i)) (fun i => zas q (p i)) R c
        (zaM p hinj q hq ψ))
      (zaL p (fun i => zi q (p i)) (fun i => zas q (p i)) R
        (zaM p hinj q hq ψ))‖≤
      2^64*(∏i∈zO p q\R, (zi q (p i) : ℝ))^(-(1 : ℝ)/3) := by
  apply zsW p (fun i => zi q (p i))
    (fun i => zas q (p i)) R c (zaM p hinj q hq ψ)
    univ (zO p q) (subset_univ _) H (hinj.injOn)
  · intro i _; exact zjD (Q8 : (p i).Prime)
  · intro i _ hi
    exact zeL p hinj q hq ψ i (by simpa only [zbQ] using hi)
  · intro i hi
    exact zfB p hinj q hq ψ hψ i (zbQ p q i |>.mp (mem_sdiff.mp hi).1)
  · intro i hi
    exact zte (Q8 : (p i).Prime)
      (fun he => (mem_sdiff.mp hi).2 (htwo i he))
lemma ztr (R:Finset I) (c:∀i,ZMod (p i))
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) (H:ℝ)
  (i:I) (hi:i∈R) (hqi:p i∣q) (hpi:p i≠2) (hci:c i≠0)
  (hei:zi q (p i)≠p i) :
  zaA univ p H
   (zai p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R c
    (zaM p hinj q hq ψ))
   (zaL p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R
    (zaM p hinj q hq ψ))=0:=by
 apply zjz p (fun i=>zi q (p i))
  (fun i=>zas q (p i)) R c (zaM p hinj q hq ψ)
  univ (zO p q) (subset_univ _) H
  (fun j _ hj=>zeL p hinj q hq ψ j (by simpa only [zbQ] using hj)) i
  (mem_inter.mpr ⟨(zbQ p q i).mpr hqi,hi⟩)
 exact ztf hpi (c i) hci hei _
  (zfB p hinj q hq ψ hψ i hqi)
lemma zts (R:Finset I) (c:∀i,ZMod (p i))
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) (H:ℝ)
  (hH:((∏i∈zO p q\R,p i:ℕ):ℝ)≤H)
  (i:I) (hi:i∉R) (hqi:p i∣q) (hpi:p i≠2)
  (hei:zi q (p i)≠p i) :
  zaA univ p H
   (zai p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R c
    (zaM p hinj q hq ψ))
   (zaL p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R
    (zaM p hinj q hq ψ))=0:=by
 exact zta p (fun i=>zi q (p i))
  (fun i=>zas q (p i)) R c (zaM p hinj q hq ψ)
  univ (zO p q) (subset_univ _) H
  (fun j _ hj=>zeL p hinj q hq ψ j (by simpa only [zbQ] using hj)) hH i
  (mem_sdiff.mpr ⟨(zbQ p q i).mpr hqi,hi⟩) hpi
  ((zjH q (p i)).resolve_left hei)
  (zfB p hinj q hq ψ hψ i hqi)
omit [NeZero q] in
lemma ztt (R:Finset I) (c:∀i,ZMod (p i))
  (ψ:AddChar (ZMod q) ℂ) (H:ℝ)
  (hH:((∏i∈zO p q\R,p i:ℕ):ℝ)≤H)
  (he:∀i∈zO p q\R,zi q (p i)=p i) :
  zaA univ p H
   (zai p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R c
    (zaM p hinj q hq ψ))
   (zaL p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R
    (zaM p hinj q hq ψ))=
   (∏i∈zO p q∩R,
    zai p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R c
     (zaM p hinj q hq ψ) i)*
   ∏i∈zO p q\R,zbl (zaM p hinj q hq ψ i):=by
 rw [zjy p (fun i=>zi q (p i))
  (fun i=>zas q (p i)) R c (zaM p hinj q hq ψ)
  univ (zO p q) (subset_univ _) H
  (fun j _ hj=>zeL p hinj q hq ψ j (by simpa only [zbQ] using hj)) hH]
 congr 1
 apply prod_congr rfl
 intro i hi
 simp only [zai,zaL,if_neg (mem_sdiff.mp hi).2]
 exact zjx (zas q (p i)) (he i hi) _
lemma ztu (R:Finset I) (c:∀i,ZMod (p i))
  (htwo:∀i,p i=2→i∈R) (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive)
  (H:ℝ) (hH:0<H) (htail:H≤∏i∈zO p q\R,(p i:ℝ)) :
  ‖zaA univ p H
   (zai p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R c
    (zaM p hinj q hq ψ))
   (zaL p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R
    (zaM p hinj q hq ψ))‖≤2^64*H^(-(1:ℝ)/3):=by
 apply (ztq p hinj q hq R c htwo ψ hψ H).trans
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 apply Q3e hH
 · exact htail.trans (Q4f (fun _ _=>Q0 _) (fun i _=>by
   exact_mod_cast zjD (q:=q) (Q8:(p i).Prime)))
 · norm_num
lemma ztv (R:Finset I) (c:∀i,ZMod (p i))
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) (H:ℝ)
  (i:I) (hi:i∈R) (hqi:p i∣q) (hpi:p i=2) (hci:c i=1)
  (hei:¬zi q (p i)∣8) :
  zaA univ p H
   (zai p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R c
    (zaM p hinj q hq ψ))
   (zaL p (fun i=>zi q (p i)) (fun i=>zas q (p i)) R
    (zaM p hinj q hq ψ))=0:=by
 apply zjz p (fun i=>zi q (p i))
  (fun i=>zas q (p i)) R c (zaM p hinj q hq ψ)
  univ (zO p q) (subset_univ _) H
  (fun j _ hj=>zeL p hinj q hq ψ j (by simpa only [zbQ] using hj)) i
  (mem_inter.mpr ⟨(zbQ p q i).mpr hqi,hi⟩)
 exact ztp hpi (c i) hci hei _
  (zfB p hinj q hq ψ hψ i hqi)
end PrimaryCoefficient
lemma ztw {I : Type*} [DecidableEq I]
    (S : Finset I) (m : I → ℕ) (q : ℕ)
    (hc : (↑S : Set I).Pairwise (fun i j => (m i).Coprime (m j)))
    (hm : ∀i∈S, m i∣q) : (∏i∈S, m i)∣q := by
  induction S using Qe with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro i hi
      exact hc (mem_insert_self _ _) (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm
    · exact hm a (mem_insert_self _ _)
    · apply ih
      · exact hc.mono (by intro i hi; exact mem_insert_of_mem hi)
      · intro i hi; exact hm i (mem_insert_of_mem hi)
lemma ztx {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀i, Fact (p i).Prime] (hinj : Function.Injective p)
    (q : ℕ) [NeZero q] (hq : q∣∏i, zi q (p i)) :
    q=∏i∈zO p q, zi q (p i) := by
  apply Nat.dvd_antisymm
  · have hc : q.Coprime (∏i∈(zO p q)ᶜ, zi q (p i)) := by
      apply Nat.Coprime.prod_right
      intro i hi
      apply Nat.Coprime.symm
      exact zjF (Q8 : (p i).Prime)
        (by simpa only [mem_compl,zbQ] using hi)
    apply hc.dvd_of_dvd_mul_right
    rwa [prod_mul_prod_compl]
  · apply ztw
    · intro i _ j _ hij; exact zgN p hinj q hij
    · intro i hi
      exact zjE (Q19 q) (Q8 : (p i).Prime) ((zbQ p q i).mp hi)
lemma zty {I:Type*} [Fintype I] [DecidableEq I]
  (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
  (q:ℕ) [NeZero q] (hq:q∣∏i,zi q (p i)) (R:Finset I) :
  q=(∏i∈zO p q∩R,zi q (p i))*
   (∏i∈zO p q\R,zi q (p i)):=by
 rw [prod_inter_mul_prod_sdiff,← ztx p hinj q hq]
section KernelCoefficient
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀ i,Fact (p i).Prime] (hinj:Function.Injective p)
 (b:ℚ) (hb:b.den∣∏ i,zi b.den (p i))
 (R:Finset I) (c:∀ i,ZMod (p i))
def zeM (H:ℝ):ℂ :=
 zaA univ p H
  (zai p (fun i=>zi b.den (p i))
   (fun i=>zas b.den (p i)) R c
   (zaM p hinj b.den hb (zaD b)))
  (zaL p (fun i=>zi b.den (p i))
   (fun i=>zas b.den (p i)) R
   (zaM p hinj b.den hb (zaD b)))
def zbY (H:ℝ):ℂ :=
 if ((∏ i∈zO p b.den \ R,p i:ℕ):ℝ)≤H ∧
    (∀ i∈zO p b.den \ R,zi b.den (p i)=p i) then
  (∏ i∈zO p b.den ∩ R,
   zai p (fun i=>zi b.den (p i))
     (fun i=>zas b.den (p i)) R c
     (zaM p hinj b.den hb (zaD b)) i) *
  ∏ i∈zO p b.den \ R,
   zbl (zaM p hinj b.den hb (zaD b) i)
 else 0
lemma zgO (H : ℝ)
    (htwo : ∀ i, p i = 2 → i ∈ R)
    (hH : ((∏ i ∈ zO p b.den \ R, p i : ℕ) : ℝ) ≤ H) :
    zeM p hinj b hb R c H =
      zbY p hinj b hb R c H := by
  classical
  let : NeZero b.den := ⟨b.pos.ne'⟩
  unfold zbY
  by_cases he : ∀ i ∈ zO p b.den \ R, zi b.den (p i) = p i
  · rw [if_pos ⟨hH, he⟩]
    exact ztt p hinj b.den hb R c (zaD b) H hH he
  · rw [if_neg (fun h => he h.2)]
    push Not at he
    obtain ⟨i,hi,hei⟩ := he
    apply zts p hinj b.den hb R c (zaD b)
      (zeK b) H hH i (mem_sdiff.mp hi).2
      ((zbQ p b.den i).mp (mem_sdiff.mp hi).1) _ hei
    exact fun h2 => (mem_sdiff.mp hi).2 (htwo i h2)
lemma ztz (H : ℝ) (hH : 0 < H)
    (htwo : ∀ i, p i = 2 → i ∈ R) :
    ‖zeM p hinj b hb R c H -
      zbY p hinj b hb R c H‖ ≤ 2^64 * H^(-(1 : ℝ)/3) := by
  classical
  let : NeZero b.den := ⟨b.pos.ne'⟩
  by_cases h : ((∏ i ∈ zO p b.den \ R, p i : ℕ) : ℝ) ≤ H
  · rw [zgO p hinj b hb R c H htwo h, Q87, Qa1]
    positivity
  · rw [zbY,if_neg (fun hh => h hh.1),sub_zero]
    exact ztu p hinj b.den hb R c htwo (zaD b)
      (zeK b) H hH (by
        simpa only [Q2e] using (le_of_lt (Q82 h)))
def zbZ (n:ℕ):ℂ :=
 ∏ i∈R,if (n:ZMod (p i))=c i then (p i:ℂ) else 0
def zch (T:Finset I) (n:ℕ):ℂ :=
 ∏ i∈T,if i∈R then 0 else (zV (p i) (n:ZMod (p i)):ℂ)
def zca (H:ℝ) (n:ℕ):ℂ :=
 zbZ p R c n *
  ∑ T∈(univ:Finset I).powerset,
   if ((∏ i∈T,p i:ℕ):ℝ)≤H then
    (-1)^T.card*zch p R T n else 0
lemma ztA (n:ℕ) :
  (∏ i,zbq p (fun i=>zi b.den (p i))
   (fun i=>zas b.den (p i)) R c i
   (n:ZMod (zi b.den (p i))))=zbZ p R c n:=by
 simp only [zjJ,zbZ]
 rw [← prod_filter]
 simp only [filter_mem_eq_inter,univ_inter]
omit [Fintype I] in
lemma ztB (T:Finset I) (n:ℕ) :
  (∏ i∈T,zby p (fun i=>zi b.den (p i))
   (fun i=>zas b.den (p i)) R i
   (n:ZMod (zi b.den (p i))))=zch p R T n:=by
 simp only [zjK,zch]
lemma zjL (H : ℝ) :
    zC (fun n => zca p R c H (n+1) *
      zd ((b : ℝ)*(n+1)^2)) (∏ i, zi b.den (p i)) =
      zeM p hinj b hb R c H := by
  classical
  let : NeZero (∏ i, zi b.den (p i)) :=
    ⟨(Finset.prod_pos (fun i _ => zea (Q8 : (p i).Prime))).ne'⟩
  have h := zto p (fun i => zi b.den (p i))
    (fun i => zas b.den (p i)) R c
    (ZMod.prodEquivPi (fun i => zi b.den (p i))
      (zgN p hinj b.den)) b hb H
  change _ = zeM p hinj b hb R c H at h
  rw [← h]
  unfold zC zca
  simp only [ztA,ztB]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  by_cases hT : ((∏ i ∈ T, p i : ℕ) : ℝ) ≤ H
  · simp only [if_pos hT]
    apply sum_congr rfl
    intro n _
    ring
  · simp only [if_neg hT,mul_zero,zero_mul,sum_const_zero]
lemma ztC (H:ℝ) (hH:0<H)
  (htwo:∀ i,p i=2→i∈R) :
  ‖zC (fun n=>zca p R c H (n+1) *
    zd ((b:ℝ)*(n+1)^2)) (∏ i,zi b.den (p i)) -
   zbY p hinj b hb R c H‖≤2^64*H^(-(1:ℝ)/3):=by
 rw [zjL p hinj b hb R c]
 exact ztz p hinj b hb R c H hH htwo
def zat:ℕ:=∏ i∈R,if p i=2 then 8 else p i
omit [Fintype I] [DecidableEq I] in
lemma zgP:0<zat p R:=by
 apply prod_pos
 intro i _
 split_ifs
 · norm_num
 · exact (Q8:(p i).Prime).pos
lemma ztD {S:Type*} [CommRing S] [Fintype S] [DecidableEq S]
  (ψ:AddChar S ℂ):‖zbl ψ‖≤1:=by
 unfold zbl
 apply (RCLike.norm_expect_le (K:=ℂ)).trans
 simp only [ψ.norm_apply,Q1]
 exact le_rfl
lemma ztE (H : ℝ) :
    ‖zbY p hinj b hb R c H‖ ≤ 1 := by
  classical
  unfold zbY
  split_ifs
  · rw [Q36, Qa2, Qa2]
    apply Q65 (mul_le_of_le_one_left (by positivity) ?_) ?_
    · apply Q2a (fun _ _ => Qa _)
      intro index membership
      rw [zai, if_pos (mem_inter.mp membership).2]
      exact zjw _ _ _
    · apply Q2a (fun _ _ => Qa _)
      intro index _
      exact ztD _
  · simp
lemma zjM (H : ℝ)
    (htwo : ∀ i, p i = 2 → i ∈ R)
    (hc : ∀ i ∈ R, if p i = 2 then c i = 1 else c i ≠ 0)
    (hne : zbY p hinj b hb R c H ≠ 0) :
    b.den ∣ zat p R * ∏ i ∈ zO p b.den \ R, p i := by
  classical
  let : NeZero b.den := ⟨b.pos.ne'⟩
  have hd : ((∏ i ∈ zO p b.den \ R, p i : ℕ) : ℝ) ≤ H ∧
      (∀ i ∈ zO p b.den \ R, zi b.den (p i) = p i) := by
    by_contra hd
    exact hne (if_neg hd)
  have hs : zeM p hinj b hb R c H ≠ 0 := by
    rwa [zgO p hinj b hb R c H htwo hd.1]
  have hr (i : I) (hi : i ∈ zO p b.den ∩ R) :
      zi b.den (p i) ∣ (if p i = 2 then 8 else p i) := by
    have hqi : p i ∣ b.den := (zbQ p b.den i).mp (mem_inter.mp hi).1
    have hiR := (mem_inter.mp hi).2
    by_cases h2 : p i = 2
    · rw [if_pos h2]
      by_contra hlarge
      apply hs
      exact ztv p hinj b.den hb R c (zaD b)
        (zeK b) H i hiR hqi h2 (by simpa [h2] using hc i hiR) hlarge
    · rw [if_neg h2]
      have hm : zi b.den (p i) = p i := by
        by_contra hlarge
        apply hs
        exact ztr p hinj b.den hb R c (zaD b)
          (zeK b) H i hiR hqi h2 (by simpa [h2] using hc i hiR) hlarge
      rw [hm]
  have hrprod : (∏ i ∈ zO p b.den ∩ R, zi b.den (p i)) ∣
      zat p R := by
    apply (prod_dvd_prod_of_dvd _ _ hr).trans
    exact prod_dvd_prod_of_subset (zO p b.den ∩ R) R
      (fun i => if p i = 2 then 8 else p i) inter_subset_right
  nth_rw 1 [zty p hinj b.den hb R]
  have he : (∏ i ∈ zO p b.den \ R, zi b.den (p i)) =
      ∏ i ∈ zO p b.den \ R, p i := prod_congr rfl hd.2
  rw [he]
  exact mul_dvd_mul_right hrprod _
lemma zjN (H:ℝ)
  (htwo:∀ i,p i=2→i∈R)
  (hc:∀ i∈R,if p i=2 then c i=1 else c i≠0)
  (hne:zbY p hinj b hb R c H≠0) :
  (b.den:ℝ)≤zat p R*H:=by
 have hd:((∏ i∈zO p b.den \ R,p i:ℕ):ℝ)≤H:=by
  by_contra hd
  exact hne (if_neg (fun h=>hd h.1))
 have hp:0<zat p R*∏ i∈zO p b.den \ R,p i :=
  mul_pos (zgP p R) (prod_pos (fun i _=>(Q8:(p i).Prime).pos))
 calc
  _≤((zat p R*∏ i∈zO p b.den \ R,p i:ℕ):ℝ):=by
   exact_mod_cast Q8d hp (zjM p hinj b hb R c H htwo hc hne)
  _=(zat p R:ℝ)*((∏ i∈zO p b.den \ R,p i:ℕ):ℝ):=by push_cast; rfl
  _≤_:=mul_le_mul_of_nonneg_left hd (Q0 _)
lemma ztF (H:ℝ)
  (htwo:∀ i,p i=2→i∈R)
  (hc:∀ i∈R,if p i=2 then c i=1 else c i≠0)
  (hden:zat p R*H<(b.den:ℝ)) :
  zbY p hinj b hb R c H=0:=by
 by_contra hne
 exact (not_le_of_gt hden) (zjN p hinj b hb R c H htwo hc hne)
end KernelCoefficient
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma ztG (a:ℕ→ℂ) (q k:ℕ) (ha:Function.Periodic a q) :
  ∑ m∈range (q*k),a m=(k:ℂ)*∑ m∈range q,a m:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [Nat.mul_succ,sum_range_add,ih]
  have h (i:ℕ):a (q*k+i)=a i:=by
   simpa only [Qc,Nat.cast_id,Nat.mul_comm k q,Q9d] using (ha.nsmul k) i
  simp_rw [h]
  push_cast
  ring
lemma zjO (a:ℕ→ℂ) (q k:ℕ) (hk:k≠0)
  (ha:Function.Periodic a q):zC a (q*k)=zC a q:=by
 rw [zC,ztG a q k ha,zC,Q26,mul_inv_rev]
 have hk':(k:ℂ)≠0:=Nat.cast_ne_zero.mpr hk
 field_simp
lemma zjP (a:ℕ→ℂ) (q t:ℕ) (hq:q≠0) (ht:t≠0)
  (haq:Function.Periodic a q) (hat:Function.Periodic a t) :
  zC a q=zC a t:=by
 calc
  _=zC a (q*t):=(zjO a q t ht haq).symm
  _=zC a (t*q):=by rw [Nat.mul_comm]
  _=_:=zjO a t q hq hat
lemma ztH {I:Type*} (S:Finset I) (f:I→ℕ→ℂ) (t:ℕ) :
  zC (fun n=>∑ i∈S,f i n) t=∑ i∈S,zC (f i) t:=by
 simp only [zC,mul_sum]
 rw [sum_comm]
lemma ztI (a:ℕ→ℂ) (z:ℂ) (t:ℕ) :
  zC (fun n=>z*a n) t=z*zC a t:=by
 simp only [zC,← mul_sum]
 ring
lemma zjQ {I:Type*} (p:I→ℕ) (S:Finset I)
  (q:ℕ) (hq:q.Prime):q∣∏ i∈S,p i↔∃ i∈S,q∣p i:=by
 classical
 induction S using Qe with
 | empty=>simp [hq.not_dvd_one]
 | @insert i S hi ih =>
  simp only [prod_insert hi,hq.dvd_mul,ih,mem_insert]
  aesop
lemma zjR {I : Type*} (p : I → ℕ)
    (hp : ∀i, (p i).Prime) (hinj : Function.Injective p) (S : Finset I) (i : I) :
    i ∈ S ↔ p i ∣ ∏ j ∈ S, p j := by
  rw [zjQ p S (p i) (hp i)]
  constructor
  · intro hi; exact ⟨i,hi,dvd_rfl⟩
  · rintro ⟨j,hj,hij⟩
    have he : p i=p j := (Nat.dvd_prime (hp j)).mp hij |>.resolve_left (hp i).ne_one
    simpa only [hinj he] using hj
lemma ztJ {I:Type*} (p:I→ℕ)
  (hp:∀i,(p i).Prime) (hinj:Function.Injective p) :
  Function.Injective (fun S:Finset I=>∏ i∈S,p i):=by
 intro S T h
 change (∏ i∈S,p i)=(∏ i∈T,p i) at h
 ext i
 rw [zjR p hp hinj,zjR p hp hinj,h]
lemma zjS {I:Type*} (p:I→ℕ)
  (hp:∀i,(p i).Prime) (hinj:Function.Injective p)
  (S:Finset (Finset I)) (H:ℕ) (hS:∀T∈S,∏i∈T,p i≤H):S.card≤H:=by
 classical
 let f:S→Fin H:=fun T=>⟨(∏i∈T.val,p i)-1,by
  have hpos:0<∏i∈T.val,p i:=prod_pos (fun i _=>(hp i).pos)
  have hle:=hS T.val T.property
  omega⟩
 have hf:Function.Injective f:=by
  intro T U h
  have hh:=congrArg Fin.val h
  have hT:0<∏i∈T.val,p i:=prod_pos (fun i _=>(hp i).pos)
  have hU:0<∏i∈U.val,p i:=prod_pos (fun i _=>(hp i).pos)
  apply Subtype.ext
  apply ztJ p hp hinj
  change (∏i∈T.val,p i)-1=(∏i∈U.val,p i)-1 at hh
  change (∏i∈T.val,p i)=(∏i∈U.val,p i)
  omega
 simpa only [Q8e,Q67] using Qb7 f hf
lemma ztK {R:Type*} [CommRing R] [Fintype R]
  (ψ:AddChar R ℂ):zae ψ (fun _=>0) 0:=by
 refine ⟨fun _=>0,?_,?_⟩ <;> simp
lemma zae.mono {R:Type*} [CommRing R] [Fintype R]
  {ψ:AddChar R ℂ} {w:R→ℂ} {C D:ℝ}
  (h:zae ψ w C) (hCD:C≤D):zae ψ w D:=by
 rcases h with ⟨a,ha,hb⟩
 exact ⟨a,ha,hb.trans hCD⟩
lemma zae.mul_left {R : Type*} [CommRing R] [Fintype R]
    {ψ : AddChar R ℂ} {w : R → ℂ} {C : ℝ}
    (h : zae ψ w C) (z : ℂ) : zae ψ (fun x => z*w x) (‖z‖*C) := by
  rcases h with ⟨a,ha,hb⟩
  refine ⟨fun i => z*a i, ?_, ?_⟩
  · intro x
    dsimp only
    rw [ha,mul_sum]
    simp only [Qd]
  · simpa only [Q36,← mul_sum] using mul_le_mul_of_nonneg_left hb (Qa z)
lemma ztL {R I : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (S : Finset I) (w : I → R → ℂ) (C : I → ℝ)
    (h : ∀i∈S, zae ψ (w i) (C i)) :
    zae ψ (fun x => ∑i∈S,w i x) (∑i∈S,C i) := by
  classical
  choose a ha hb using h
  refine ⟨fun j => ∑i:S, a i i.property j, ?_, ?_⟩
  · intro x
    dsimp only
    calc
      _ = ∑i:S,w i x := (sum_coe_sort S _).symm
      _ = ∑i:S,∑j:R,a i i.property j*ψ (j*x) := by
        apply sum_congr rfl
        intro i _
        exact ha i i.property x
      _ = _ := by rw [sum_comm]; simp only [sum_mul]
  · calc
      _ ≤ ∑j:R, ∑i:S, ‖a i i.property j‖ := sum_le_sum fun _ _ => Q1e _ _
      _ = ∑i:S, ∑j:R, ‖a i i.property j‖ := sum_comm
      _ ≤ ∑i:S,C i := sum_le_sum fun i _ => hb i i.property
      _ = _ := sum_coe_sort S _
lemma ztM {R I:Type*} [CommRing R] [Fintype R] [DecidableEq I]
  (ψ:AddChar R ℂ) (S:Finset I) (w:I→R→ℂ) (C:I→ℝ)
  (hw:∀i∈S,zae ψ (w i) (C i)) :
  zae ψ (fun x=>∏i∈S,w i x) (∏i∈S,C i):=by
 induction S using Qe with
 | empty=>simpa only [prod_empty] using zeI ψ
 | @insert i S hi ih =>
  simpa only [prod_insert hi] using
   (hw i (mem_insert_self i S)).mul (ih (fun j hj=>hw j (mem_insert_of_mem hj)))
section ActualWeight
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime]
 (R:Finset I) (c:∀i,ZMod (p i))
omit [Fintype I] [DecidableEq I] in
lemma ztN (n:ℕ):‖zbZ p R c n‖≤(∏i∈R,p i:ℕ):=by
 unfold zbZ
 rw [Qa2,Q2e]
 apply Q4f (fun _ _=>Qa _)
 intro i _
 split_ifs <;> simp
omit [Fintype I] in
lemma ztO (T:Finset I) (n:ℕ):‖zch p R T n‖≤1:=by
 unfold zch
 rw [Qa2]
 apply Q2a (fun _ _=>Qa _)
 intro i _
 split_ifs
 · simp
 · simpa only [Q1d,Q17] using zsk (n:ZMod (p i))
omit [Fintype I] [DecidableEq I] in
lemma zgQ (t:ℕ) (ht:∀i∈R,p i∣t) :
  Function.Periodic (zbZ p R c) t:=by
 intro n
 unfold zbZ
 apply prod_congr rfl
 intro i hi
 rw [Q27,(Q4a t (p i)).mpr (ht i hi),add_zero]
omit [Fintype I] in
lemma zjT (T:Finset I) (t:ℕ) (ht:∀i∈T,p i∣t) :
  Function.Periodic (zch p R T) t:=by
 intro n
 unfold zch
 apply prod_congr rfl
 intro i hi
 rw [Q27,(Q4a t (p i)).mpr (ht i hi),add_zero]
omit [Fintype I] in
lemma ztP (T : Finset I) :
    Function.Periodic (fun n => zbZ p R c n*zch p R T n)
      ((∏i∈R,p i)*(∏i∈T,p i)) := by
  apply Q6f
  · apply zgQ
    intro i hi
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem p hi) _
  · apply zjT
    intro i hi
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem p hi) _
variable (q:ℕ) [NeZero q] (hpq:∀i,p i∣q)
def zeN (x:ZMod q):ℂ :=
 ∏i∈R,(zY (hpq i) (c i) x:ℂ)
def zeb (T:Finset I) (x:ZMod q):ℂ :=
 ∏i∈T,if i∈R then 0 else (zV (p i) (ZMod.castHom (hpq i) (ZMod (p i)) x):ℂ)
def zeO (H:ℝ) (x:ZMod q):ℂ :=
 zeN p R c q hpq x*∑T∈(univ:Finset I).powerset,
  if ((∏i∈T,p i:ℕ):ℝ)≤H then (-1)^T.card*zeb p R q hpq T x else 0
omit [Fintype I] [DecidableEq I] [NeZero q] in
lemma ztQ (n:ℕ) :
  zeN p R c q hpq (n:ZMod q)=zbZ p R c n:=by
 simp only [zeN,zY,Q1c,zbZ]
 simp only [apply_ite (fun x:ℝ=>(x:ℂ)),Q18,Q50]
omit [Fintype I] [NeZero q] in
lemma ztR (T:Finset I) (n:ℕ) :
  zeb p R q hpq T (n:ZMod q)=zch p R T n:=by
 simp only [zeb,Q1c,zch]
omit [NeZero q] in
lemma ztS (H:ℝ) (n:ℕ) :
  zeO p R c q hpq H (n:ZMod q)=zca p R c H n:=by
 simp only [zeO,ztQ,ztR,zca]
omit [Fintype I] in
lemma ztT :
  zae (ZMod.stdAddChar (N:=q)) (zeN p R c q hpq) (∏i∈R,p i:ℕ):=by
 rw [Q2e]
 exact ztM _ R _ _ (fun i _ =>
  zsw (hpq i) _ (Q13 q) (c i))
omit [Fintype I] in
lemma ztU (T : Finset I) :
    zae (ZMod.stdAddChar (N:=q)) (zeb p R q hpq T) 1 := by
  apply zsm
  intro i _
  by_cases hi : i∈R
  · simp only [if_pos hi]
    exact (ztK _).mono Q90
  · simp only [if_neg hi]
    exact zfz (hpq i) _ (Q13 q)
lemma ztV (hinj:Function.Injective p) (H:ℝ) (hH:0≤H) :
  zae (ZMod.stdAddChar (N:=q)) (zeO p R c q hpq H)
   ((∏i∈R,p i:ℕ)*H):=by
 classical
 let S:=(univ:Finset I).powerset.filter (fun T=>((∏i∈T,p i:ℕ):ℝ)≤H)
 have he (x:ZMod q):zeO p R c q hpq H x=
   zeN p R c q hpq x*∑T∈S,(-1)^T.card*zeb p R q hpq T x:=by
  simp [zeO,S,sum_filter]
 have hf:=ztL (ZMod.stdAddChar (N:=q)) S
  (fun T x=>(-1)^T.card*zeb p R q hpq T x) (fun _=>1) (by
   intro T _
   simpa only [norm_pow,norm_neg,norm_one,Q97,Q2c] using
    (ztU p R q hpq T).mul_left ((-1)^T.card))
 have hcard:(S.card:ℝ)≤H:=by
  have h:=zjS p (fun i=>Q8) hinj S ⌊H⌋₊ (by
   intro T hT
   exact Nat.le_floor (mem_filter.mp hT).2)
  have hnat:(S.card:ℝ)≤⌊H⌋₊:=by exact_mod_cast h
  exact hnat.trans (Q9c hH)
 have hmul:=(ztT p R c q hpq).mul hf
 simp only [sum_const,Qc,Q10] at hmul
 simpa only [← he] using hmul.mono (mul_le_mul_of_nonneg_left hcard (by positivity))
end ActualWeight
section CompleteWeight
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c:∀i,ZMod (p i))
def zbR (n:ℕ):ℂ :=
 zbZ p R c n*∏i,(1 - if i∈R then 0 else
  (zV (p i) (n:ZMod (p i)):ℂ))
omit [DecidableEq I] in
lemma zjU (T:Finset I):(∏i∈T,p i)≤∏i,p i:=by
 exact prod_le_prod_of_subset_of_one_le' (subset_univ T)
  (fun i _ _=>(Q8:(p i).Prime).one_le)
lemma ztW (n:ℕ) :
  zca p R c ((∏i,p i:ℕ):ℝ) n=zbR p R c n:=by
 unfold zca zbR
 congr 1
 have h (T:Finset I):((∏i∈T,p i:ℕ):ℝ)≤((∏i,p i:ℕ):ℝ):=by
  exact_mod_cast zjU p T
 simp only [if_pos (h _),zch]
 exact zst univ _
lemma ztX (t:ℕ) (ht:∀i,p i∣t) :
  Function.Periodic (zbR p R c) t:=by
 intro n
 unfold zbR
 rw [zgQ p R c t (fun i _=>ht i) n]
 congr 1
 apply prod_congr rfl
 intro i _
 rw [Q27,(Q4a t (p i)).mpr (ht i),add_zero]
variable (hinj:Function.Injective p) (b:ℚ)
 (hb:b.den∣∏i,zi b.den (p i))
lemma ztY (H:ℝ) (htwo:∀i,p i=2→i∈R) :
  zbY p hinj b hb R c H =
   if ((∏i∈zO p b.den\R,p i:ℕ):ℝ)≤H then
    zC (fun n=>zbR p R c (n+1)*
     zd ((b:ℝ)*(n+1)^2)) (∏i,zi b.den (p i)) else 0:=by
 have hfull:((∏i∈zO p b.den\R,p i:ℕ):ℝ)≤((∏i,p i:ℕ):ℝ):=by
  exact_mod_cast zjU p (zO p b.den\R)
 have hmean:=zjL p hinj b hb R c ((∏i,p i:ℕ):ℝ)
 simp_rw [ztW] at hmean
 rw [hmean,zgO p hinj b hb R c _ htwo hfull]
 unfold zbY
 split_ifs <;> simp_all
 exfalso
 linarith
end CompleteWeight
def ze (p:ℕ):ℕ:=if p=2 then 8 else p
lemma zeP {p:ℕ} (hp:p.Prime):0<ze p:=by
 unfold ze
 split_ifs
 · norm_num
 · exact hp.pos
instance {p:ℕ} [Fact p.Prime]:NeZero (ze p) :=
 ⟨(zeP (Q8:p.Prime)).ne'⟩
lemma zcG (p:ℕ):p∣ze p:=by
 unfold ze
 split_ifs with h
 · subst p; norm_num
 · exact dvd_rfl
lemma zec {I:Type*} (p:I→ℕ)
  (hp:∀i,(p i).Prime) (hinj:Function.Injective p) :
  Pairwise (fun i j=>(ze (p i)).Coprime (ze (p j))):=by
 intro i j hij
 have hc:(p i).Coprime (p j):=(Qad (hp i) (hp j)).mpr (hinj.ne hij)
 unfold ze
 split_ifs with hi hj hj
 · exact False.elim (hij (hinj (hi.trans hj.symm)))
 · simpa only [hi,show 2^3=8 by norm_num] using hc.pow_left 3
 · simpa only [hj,show 2^3=8 by norm_num] using hc.pow_right 3
 · exact hc
def zbm (p:ℕ) (c:ZMod p):ZMod (ze p) :=
 if p=2 then 1 else (c.val:ZMod (ze p))^2
lemma ztZ {p : ℕ} [Fact p.Prime] (c : ZMod p)
    (hc : p=2 → c=1) (ψ : AddChar (ZMod (ze p)) ℂ) :
    (𝔼 x : ZMod (ze p),
      (zY (zcG p) c x : ℂ)*ψ (x^2))=
        ψ (zbm p c) := by
  by_cases h2 : p=2
  · subst p
    rw [hc rfl]
    exact zsC (by norm_num [ze])
      (by simp [ze]) ψ
  · have hm : ze p=p := if_neg h2
    have he (m : ℕ) [NeZero m] (hpm : p∣m) (hm : m=p) (φ : AddChar (ZMod m) ℂ) :
        (𝔼 x : ZMod m, (zY hpm c x : ℂ)*φ (x^2))=φ ((c.val : ZMod m)^2) := by
      subst m
      simpa only [Q3] using zsy p c φ
    unfold zbm
    rw [if_neg h2]
    exact he _ (zcG p) hm ψ
section CompleteCRT
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p m:I→ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
 (hm:∀i,p i∣m i) (R:Finset I) (c:∀i,ZMod (p i))
lemma zua {L:ℕ} [NeZero L]
  (e:ZMod L ≃+* ∀i,ZMod (m i)) (ψ:AddChar (ZMod L) ℂ) :
  (𝔼 x:ZMod L,(∏i,zbq p m hm R c i (e x i))*
   (∏i,(1-zby p m hm R i (e x i)))*ψ (x^2))=
   ∏i,(𝔼 x:ZMod (m i),zbq p m hm R c i x*
    (1-zby p m hm R i x)*
    zbp (ψ.compAddMonoidHom e.symm.toAddMonoidHom) i (x^2)):=by
 rw [zjv e ψ (fun x=>(∏i,zbq p m hm R c i (x i))*
  (∏i,(1-zby p m hm R i (x i))))]
 simp_rw [← prod_mul_distrib]
 exact zju (I:=I) (R:=fun i=>ZMod (m i))
  (ψ.compAddMonoidHom e.symm.toAddMonoidHom)
  (fun i x=>zbq p m hm R c i x*(1-zby p m hm R i x))
lemma zub {L:ℕ} [NeZero L]
  (e:ZMod L ≃+* ∀i,ZMod (m i)) (b:ℚ) (hbL:b.den∣L) :
  zC (fun n=>zbR p R c (n+1)*zd ((b:ℝ)*(n+1)^2)) L=
   ∏i,(𝔼 x:ZMod (m i),zbq p m hm R c i x*
    (1-zby p m hm R i x)*
    zbp ((zaD b |>.compAddMonoidHom
     (ZMod.castHom hbL (ZMod b.den)).toAddMonoidHom).compAddMonoidHom e.symm.toAddMonoidHom) i (x^2)):=by
 let w:ZMod L→ℂ:=fun x=>(∏i,zbq p m hm R c i (e x i))*
  ∏i,(1-zby p m hm R i (e x i))
 have hw (n:ℕ):w (n:ZMod L)=zbR p R c n:=by
  simp only [w,Q1c,Pi.natCast_apply,zjJ,zjK]
  unfold zbR zbZ
  congr 1
  rw [← prod_filter]
  simp only [filter_mem_eq_inter,univ_inter]
 rw [show (fun n:ℕ=>zbR p R c (n+1)*zd ((b:ℝ)*(n+1)^2))=
   (fun n:ℕ=>w ((n+1:ℕ):ZMod L)*zd ((b:ℝ)*(n+1)^2)) by
  funext n; rw [hw]]
 rw [zjI b hbL w]
 exact zua p m hm R c e
  ((zaD b).compAddMonoidHom (ZMod.castHom hbL (ZMod b.den)).toAddMonoidHom)
end CompleteCRT
def zE (t:ℝ):ℝ:=|t - round t|
@[simp] lemma zbW (t:ℝ):‖zd t‖=1:=Circle.norm_coe _
lemma zbA (s t:ℝ):zd (s+t)=zd s*zd t:=by
 simp [zd,Q4]
lemma zcU (t:ℝ):zd (-t)=conj (zd t):=by
 simp only [zd,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
lemma zdE (s t:ℝ):zd (s-t)=zd s*conj (zd t):=by
 rw [Q2b,zbA,zcU]
lemma zdn (t:ℝ) (n:ℕ):zd (n*t)=zd t^n:=by
 simpa only [zd,Qc,Circle.coe_pow] using congrArg (fun z:Circle=>(z:ℂ))
  (Q39 Real.fourierChar n t)
lemma zdo (n:ℤ):zd n=1:=by
 change Complex.exp (↑(2*Real.pi*(n:ℝ))*Complex.I)=1
 rw [show (↑(2*Real.pi*(n:ℝ)):ℂ)*Complex.I =
  (n:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
 exact Qb1 n
lemma zgp (t:ℝ) (n:ℤ):zd (t-n)=zd t:=by
 rw [zdE,zdo,map_one,Q10]
lemma zeQ (t:ℝ):0≤zE t:=Q38 _
lemma zuc (t:ℝ):zE t≤1/2:=abs_sub_round t
lemma zjV (t:ℝ) (n:ℤ):zE t≤|t-n| :=
 round_le t n
lemma zud (s t:ℝ):zE (s-t) ≤
  |(s-round s)-(t-round t)|:=by
 convert zjV (s-t) (round s-round t) using 1
 push_cast
 congr 1
 ring
lemma zeF (t:ℝ):4*zE t≤‖zd t-1‖:=by
 let u:=t-(round t:ℝ)
 have hu:|u|≤1/2:=abs_sub_round t
 have hp:=Real.pi_pos
 have hs:=Real.mul_abs_le_abs_sin (x:=Real.pi*u)
  (by rw [Q5f,abs_of_pos hp]; nlinarith)
 rw [Q5f,abs_of_pos hp] at hs
 have hmul:2/Real.pi*(Real.pi*|u|)=2*|u|:=by field_simp
 rw [hmul] at hs
 rw [← zgp t (round t)]
 change 4*|u|≤‖Complex.exp (↑(2*Real.pi*u)*Complex.I)-1‖
 rw [Q11 _ Complex.I,Q99]
 rw [show 2*Real.pi*u/2=Real.pi*u by ring,Q17,
  Q5f,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma zjW (t:ℝ) (L:ℕ) :
  ‖∑ m∈range L,zd (m*t)‖≤L:=by
 calc
  _≤∑ m∈range L,‖zd (m*t)‖:=Q1e _ _
  _=L:=by simp
lemma zft (t:ℝ) (L:ℕ) (ht:0<zE t) :
  ‖∑ m∈range L,zd (m*t)‖≤1/(2*zE t):=by
 have hz:zd t≠1:=by
  intro he
  have:=zeF t
  rw [he,Q87,Qa1] at this
  linarith
 simp_rw [zdn]
 rw [geom_sum_eq hz,Q8b]
 have hn:‖zd t^L - 1‖≤2:=by
  calc
   _≤‖zd t^L‖+‖(1:ℂ)‖:=Q7d _ _
   _=2:=by simp; norm_num
 calc
  _≤2/(4*zE t) :=
   div_le_div₀ (by positivity) hn (by positivity) (zeF t)
  _=1/(2*zE t):=by ring
def zbe (M t:ℝ):ℝ :=
 if zE t=0 then M else min M (zE t)⁻¹
lemma zgR {M:ℝ} (hM:0≤M) (t:ℝ):0≤zbe M t:=by
 unfold zbe
 split_ifs
 · exact hM
 · exact le_min hM (inv_nonneg.mpr (zeQ t))
lemma zue (M t:ℝ):zbe M t≤M:=by
 unfold zbe
 split_ifs
 · rfl
 · exact min_le_left _ _
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zuf (t : ℝ) (L : ℕ) :
    ‖∑ m ∈ range L, zd (m*t)‖ ≤ zbe L t := by
  unfold zbe
  split_ifs with ht
  · exact zjW t L
  · refine le_min (zjW t L) ?_
    have htp : 0 < zE t := Q42 (zeQ t) (Q7e ht)
    refine (zft t L htp).trans ?_
    rw [one_div]
    exact inv_anti₀ htp (by linarith)
def zcs (q:ℕ) (t:ℝ):ℕ :=
 ⌊2*(q:ℝ)*zE t⌋₊
lemma zug (q:ℕ) (t:ℝ):zcs q t≤q:=by
 apply Nat.floor_le_of_le
 have:=zuc t
 nlinarith [Q0 (α:=ℝ) q]
lemma zuh {q : ℕ} (hq : 0 < q) {s t : ℝ}
    (h : zcs q s = zcs q t)
    (hsign : (0 ≤ s-round s) ↔ (0 ≤ t-round t)) :
    zE (s-t) < 1/(2*(q : ℝ)) := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hl (x : ℝ) : (zcs q x : ℝ) ≤ 2*q*zE x :=
    Q9c (mul_nonneg (by positivity) (zeQ x))
  have hu (x : ℝ) : 2*q*zE x < (zcs q x : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hab : |zE s-zE t| < 1/(2*(q : ℝ)) := by
    rw [abs_lt]
    constructor
    · have hc : zE t-zE s < 1/(2*(q : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have := hl s
        have := hu t
        rw [← h] at this
        nlinarith
      linarith
    · rw [lt_div_iff₀ (by positivity)]
      have := hl t
      have := hu s
      rw [h] at this
      nlinarith
  apply (zud s t).trans_lt
  have he : |(s-round s)-(t-round t)| = |zE s-zE t| := by
    unfold zE
    by_cases hs : 0 ≤ s-round s
    · rw [Q20 hs, Q20 (hsign.mp hs)]
    · have ht : t-round t < 0 := Q82 (fun ht => hs (hsign.mpr ht))
      rw [abs_of_neg (Q82 hs), abs_of_neg ht]
      rw [← abs_neg]
      congr 1
      ring
  rwa [he]
def zdH (q:ℕ) (M:ℝ) (k:ℕ):ℝ :=
 if k=0 then M else 2*q/(k:ℝ)
lemma zui (q : ℕ) (M t : ℝ) :
    zbe M t ≤ zdH q M (zcs q t) := by
  unfold zdH
  split_ifs with hk
  · exact zue M t
  · have hkpos : 0 < (zcs q t : ℝ) := Nat.cast_pos.mpr (Q29 hk)
    have hl : (zcs q t : ℝ) ≤ 2*q*zE t :=
      Q9c (mul_nonneg (by positivity) (zeQ t))
    have ht : 0 < zE t := by
      by_contra hn
      have hz : zE t = 0 := le_antisymm (le_of_not_gt hn) (zeQ t)
      rw [hz, mul_zero] at hl
      linarith
    unfold zbe
    rw [if_neg (ne_of_gt ht)]
    apply (min_le_right _ _).trans
    apply (le_div_iff₀ hkpos).mpr
    rw [inv_mul_eq_div, Q46 ht]
    exact hl
lemma zuj {I:Type*} [Fintype I]
  (q:ℕ) (hq:0<q) (M:ℝ) (hM:0≤M) (t:I→ℝ)
  (hsep:∀ i j,i≠j→1/(2*(q:ℝ))≤zE (t i-t j)) :
  ∑ i,zbe M (t i)≤2*M+4*q*(harmonic q:ℝ):=by
 classical
 let e:I→Fin (q+1)×Bool:=fun i =>
  (⟨zcs q (t i),Nat.lt_succ_of_le (zug q (t i))⟩,
   decide (0≤t i-round (t i)))
 have hinj:Function.Injective e:=by
  intro i j hij
  by_contra hne
  have hb:zcs q (t i)=zcs q (t j) :=
   congrArg (fun x:Fin (q+1)×Bool=>x.1.val) hij
  have hs:(0≤t i-round (t i))↔(0≤t j-round (t j)):=by
   have hh:=congrArg Prod.snd hij
   exact decide_eq_decide.mp hh
  exact (not_lt_of_ge (hsep i j hne)) (zuh hq hb hs)
 calc
  _≤∑ i,zdH q M (e i).1.val :=
   sum_le_sum fun i _=>zui q M (t i)
  _=∑ j∈univ.image e,zdH q M j.1.val:=by
   rw [sum_image]
   exact Set.injOn_of_injective hinj
  _≤∑ j:Fin (q+1)×Bool,zdH q M j.1.val:=by
   apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
   intro j _ _
   unfold zdH
   split_ifs
   · exact hM
   · positivity
  _=2*M+4*q*(harmonic q:ℝ):=by
   rw [Fintype.sum_prod_type]
   simp only [Fintype.sum_bool,← two_mul]
   rw [← mul_sum]
   rw [Q35]
   rw [sum_range_succ']
   simp only [zdH,Nat.add_eq_zero_iff,Q5d,and_false,
    ↓reduceIte,Q27,Q37,Q31]
   rw [← mul_sum]
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv]
   push_cast
   ring
lemma zjX (s t:ℝ):zE s≤zE t+|s-t|:=by
 calc
  _≤|s-round t|:=zjV s (round t)
  _=|(t-round t)+(s-t)|:=by congr 1; ring
  _≤|t-round t|+|s-t|:=abs_add_le _ _
lemma zfv (k:ℤ) (q:ℕ) (hq:0<q)
  (hnd:¬ (q:ℤ)∣k):1/(q:ℝ)≤zE ((k:ℝ)/q):=by
 have hqR:0<(q:ℝ):=Nat.cast_pos.mpr hq
 let n:=round ((k:ℝ)/q)
 have hn:k-(q:ℤ)*n≠0:=by
  intro he
  apply hnd
  exact ⟨n,by linarith⟩
 have hI:(1:ℤ)≤|k-(q:ℤ)*n|:=by
  have:=abs_pos.mpr hn
  omega
 have hR:(1:ℝ)≤|(k:ℝ)-(q:ℝ)*(n:ℝ)|:=by exact_mod_cast hI
 have he:|(k:ℝ)-(q:ℝ)*(n:ℝ)|=(q:ℝ)*zE ((k:ℝ)/q):=by
  calc
   _=|(q:ℝ)*((k:ℝ)/q-(n:ℝ))|:=by congr 1; field_simp
   _=_:=by rw [Q5f,abs_of_pos hqR]; rfl
 rw [he] at hR
 exact (Q46 hqR).mpr (by simpa only [Q11] using hR)
lemma zuk (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
  (hc : IsCoprime a (q : ℤ)) (ha : |α-(a : ℝ)/q| ≤ 1/(q : ℝ)^2)
  (h : ℤ) (h0 : h ≠ 0) (hh : 4*|h| < (q : ℤ)) :
  1/(2*(q : ℝ)) ≤ zE (2*α*h) := by
 have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
 have hnd : ¬ (q : ℤ) ∣ 2*a*h := by
  intro hd
  have hd' : (q : ℤ) ∣ 2*h := hc.symm.dvd_of_dvd_mul_left (by rwa [show a*(2*h)=2*a*h by ring])
  have hab : |2*h| < (q : ℤ) := by rw [Q5f]; norm_num at *; omega
  have hpos : 0 < |2*h| := abs_pos.mpr (mul_ne_zero (by norm_num) h0)
  exact (not_le_of_gt hab) (Int.le_of_dvd hpos ((dvd_abs _ _).mpr hd'))
 have hr := zfv (2*a*h) q hq hnd
 push_cast at hr
 have hdiff : |((2 : ℝ)*a*h)/q-2*α*h| ≤ 1/(2*(q : ℝ)) := by
  have he : (2 : ℝ)*a*h/q-2*α*h = -(2*h*(α-(a : ℝ)/q)) := by ring
  rw [he, abs_neg, Q5f]
  have hmul := mul_le_mul_of_nonneg_left ha (Q38 (2*(h : ℝ)))
  apply hmul.trans
  rw [Q5f, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have hhr : 4*|(h : ℝ)| < (q : ℝ) := by exact_mod_cast hh
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp
  nlinarith
 have hl := zjX (((2 : ℝ)*a*h)/q) (2*α*h)
 have hqeq : 1/(q : ℝ)=2*(1/(2*(q : ℝ))) := by ring
 rw [hqeq] at hr
 linarith
lemma zdX {A:Type*} [AddCommMonoid A] (f:ℕ→A) (b k:ℕ) :
  ∑ n∈range (b*k),f n=∑ i∈range k,∑ j∈range b,f (b*i+j):=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
lemma zul (α:ℝ) (a:ℤ) (q:ℕ) (hq:4≤q)
  (hc:IsCoprime a (q:ℤ)) (ha:|α-(a:ℝ)/q|≤1/(q:ℝ)^2)
  (M:ℕ) (x:ℝ) :
  ∑ j∈range (q/4),zbe M (2*α*(x+j)) ≤
   2*M+4*q*(harmonic q:ℝ):=by
 have hqpos:0<q:=by omega
 have hbq:4*(q/4)≤q:=by omega
 let b:=q/4
 have hs:=zuj q hqpos (M:ℝ) (Q0 M)
  (fun j:Fin b=>2*α*(x+j))
 rw [← Q35]
 apply hs
 intro j k hjk
 have hh0:(j:ℤ)-(k:ℤ)≠0:=by
  intro he
  apply hjk
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp he)
 have hj:(j:ℤ)<(b:ℤ):=by exact_mod_cast j.isLt
 have hk:(k:ℤ)<(b:ℤ):=by exact_mod_cast k.isLt
 have hj0:(0:ℤ)≤j:=by positivity
 have hk0:(0:ℤ)≤k:=by positivity
 have hab:|(j:ℤ)-(k:ℤ)|≤(b:ℤ)-1:=abs_le.mpr ⟨by omega,by omega⟩
 have hbqI:4*(b:ℤ)≤(q:ℤ):=by exact_mod_cast hbq
 have hsmall:4*|(j:ℤ)-(k:ℤ)|<(q:ℤ):=by omega
 have hr:=zuk α a q hqpos hc ha _ hh0 hsmall
 convert hr using 1
 push_cast
 congr 1
 ring
lemma zum (α : ℝ) (a : ℤ) (q : ℕ) (hq : 8 ≤ q)
    (hc : IsCoprime a (q : ℤ)) (ha : |α-(a : ℝ)/q| ≤ 1/(q : ℝ)^2)
    (M : ℕ) :
    ∑ j ∈ range M, zbe M (2*α*j) ≤
      (8*(M : ℝ)/q+1)*(2*M+4*q*(1+Real.log q)) := by
  let b := q/4
  have hb : 0 < b := by dsimp [b]; omega
  have hcover : M ≤ b*(M/b+1) := by
    have := Nat.mod_lt M hb
    have := Q7b M b
    nlinarith
  have hsum : ∑ j ∈ range M, zbe M (2*α*j) ≤
      ((M/b+1 : ℕ) : ℝ)*(2*M+4*q*(harmonic q : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ range (b*(M/b+1)), zbe M (2*α*j) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hcover) (fun _ _ _ =>
          zgR (Q0 _) _)
      _ = ∑ i ∈ range (M/b+1), ∑ j ∈ range b, zbe M (2*α*(b*i+j)) := by
        rw [zdX]
        simp only [Q27, Q26]
      _ ≤ ∑ _i ∈ range (M/b+1), (2*M+4*q*(harmonic q : ℝ)) := by
        apply sum_le_sum
        intro i _
        exact zul α a q (by omega) hc ha M ((b : ℝ)*i)
      _ = _ := by simp; ring
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0<q by omega)
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hqb : (q : ℝ) ≤ 8*b := by
    have hi : q ≤ 8*b := by dsimp [b]; omega
    exact_mod_cast hi
  have hnum : ((M/b+1 : ℕ) : ℝ) ≤ 8*(M : ℝ)/q+1 := by
    simp only [Q27, Q37]
    apply Q21 _ le_rfl
    apply Nat.cast_div_le.trans
    apply (div_le_div_iff₀ hbR hqR).mpr
    nlinarith [Q0 (α := ℝ) M]
  have hlog : 0 ≤ 1+Real.log (q : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (show 1≤q by omega))
    linarith
  apply hsum.trans
  apply mul_le_mul hnum _ _ _
  · apply Q21 le_rfl
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (by positivity)
  · have hharm : 0 ≤ (harmonic q : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv]
      positivity
    positivity
  · positivity
lemma zun {A : Type*} [AddCommMonoid A]
    (f : ℕ → ℕ → A) (L : ℕ) :
    (∑ n ∈ range L, ∑ m ∈ range n, f m n) =
      ∑ j ∈ Ico 1 L, ∑ m ∈ range (L-j), f m (m+j) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x : Σ _ : ℕ, ℕ => ⟨x.1-x.2,x.2⟩)
    (fun x : Σ _ : ℕ, ℕ => ⟨x.2+x.1,x.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_range, mem_Ico] at hx ⊢
    omega
  · intro x hx
    simp only [mem_sigma, mem_range, mem_Ico] at hx ⊢
    omega
  · rintro ⟨n,m⟩ hx
    simp only [mem_sigma, mem_range] at hx
    apply Sigma.ext (by dsimp; omega)
    rfl
  · rintro ⟨j,m⟩ _
    apply Sigma.ext (by dsimp; omega)
    rfl
  · rintro ⟨n,m⟩ hx
    simp only [mem_sigma, mem_range] at hx
    change f m n = f m (m+(n-m))
    congr 1
    omega
lemma zuo (z:ℕ→ℂ) (L:ℕ)
  (hz:∀ n<L,‖z n‖=1) :
  (∑ n∈range L,z n)*conj (∑ n∈range L,z n) =
   (L:ℂ)+(∑ n∈range L,∑ m∈range n,z n*conj (z m)) +
    conj (∑ n∈range L,∑ m∈range n,z n*conj (z m)):=by
 induction L with
 | zero=>simp
 | succ L ih =>
  have hi:=ih (fun n hn=>hz n (Nat.lt_succ_of_lt hn))
  have hn:z L*conj (z L)=1:=by simp only [Q4c,hz L (Nat.lt_succ_self _),Q47,Q97]
  simp only [sum_range_succ,Q27,Q37,map_add]
  rw [add_mul,Qa3,Qa3,hi,hn]
  simp only [Q98,map_mul,Q88]
  simp only [← mul_sum]
  ring
lemma zup (z:ℕ→ℂ) (L:ℕ)
  (hz:∀ n<L,‖z n‖=1) :
  ‖∑ n∈range L,z n‖^2≤(L:ℝ) +
   2*∑ j∈Ico 1 L,‖∑ m∈range (L-j),z (m+j)*conj (z m)‖:=by
 have hid:=congrArg Complex.re (zuo z L hz)
 rw [Q4c] at hid
 simp only [← Q80,Complex.ofReal_re,Complex.add_re,Complex.natCast_re,Complex.conj_re] at hid
 rw [zun (fun m n=>z n*conj (z m)) L] at hid
 have hle:(∑ j∈Ico 1 L,∑ m∈range (L-j),z (m+j)*conj (z m)).re ≤
   ∑ j∈Ico 1 L,‖∑ m∈range (L-j),z (m+j)*conj (z m)‖:=by
  rw [Complex.re_sum]
  exact sum_le_sum fun j _=>Qaf _
 linarith
lemma zuq (α θ:ℝ) (j L:ℕ) :
  ‖∑ m∈range L,zd (α*(m+j)^2+θ*(m+j)) *
   conj (zd (α*m^2+θ*m))‖ =
   ‖∑ m∈range L,zd (m*(2*α*j))‖:=by
 simp_rw [← zdE]
 have he (m:ℕ):α*((m:ℝ)+j)^2+θ*((m:ℝ)+j)-(α*m^2+θ*m) =
   (α*j^2+θ*j)+m*(2*α*j):=by ring
 simp_rw [he,zbA,← mul_sum,Q36,zbW,Q2c]
lemma zur {M N:ℝ} (hMN:M≤N) (t:ℝ) :
  zbe M t≤zbe N t:=by
 unfold zbe
 split_ifs
 · exact hMN
 · exact min_le_min_right _ hMN
lemma zus (α θ:ℝ) (L M:ℕ) (hLM:L≤M) :
  ‖∑ m∈range L,zd (α*m^2+θ*m)‖^2≤(M:ℝ) +
   2*∑ j∈Ico 1 M,zbe M (2*α*j):=by
 apply (zup (fun m=>zd (α*m^2+θ*m)) L
  (fun _ _=>zbW _)).trans
 apply Q21 (Nat.cast_le.mpr hLM)
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 calc
  _=∑ j∈Ico 1 L,‖∑ m∈range (L-j),zd (m*(2*α*j))‖:=by
   apply sum_congr rfl
   intro j _
   simp only [Q27]
   exact zuq α θ j (L-j)
  _≤∑ j∈Ico 1 L,zbe M (2*α*j):=by
   apply sum_le_sum
   intro j _
   exact (zuf (2*α*j) (L-j)).trans
    (zur (Nat.cast_le.mpr ((Nat.sub_le L j).trans hLM)) _)
  _≤∑ j∈Ico 1 M,zbe M (2*α*j):=by
   apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hLM)
   intro i _ _
   exact zgR (Q0 _) _
lemma zjY (s t:ℝ):‖zd s-zd t‖≤2*Real.pi*|s-t|:=by
 have he:zd s-zd t=(zd (s-t)-1)*zd t:=by
  rw [Q96,Q2c,← zbA,sub_add_cancel]
 rw [he,Q36,zbW,Q10]
 change ‖Complex.exp (↑(2*Real.pi*(s-t))*Complex.I)-1‖≤_
 rw [Q11 _ Complex.I]
 convert Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(s-t)) using 1
 rw [Q17,Q5f,abs_of_pos (by positivity:0<2*Real.pi)]
lemma zut (a:ℕ→ℂ) (T:ℕ) (hT:0<T)
  (hp:Function.Periodic a T) (hz:∑ m∈range T,a m=0)
  (B:ℝ) (hB:0≤B) (ha:∀ m,‖a m‖≤B) (L:ℕ) :
  ‖∑ m∈range L,a m‖≤T*B:=by
 have hperiod (k j:ℕ):a (T*k+j)=a j:=by
  simpa [Q11,add_comm] using hp.nat_mul k j
 rw [← Q7b L T,add_comm,sum_range_add,zdX]
 simp_rw [hperiod,hz,sum_const_zero,zero_add]
 calc
  _≤∑ _m∈range (L%T),B:=(Q1e _ _).trans (sum_le_sum (fun m _=>ha m))
  _≤(T:ℝ)*B:=by
   simp only [sum_const,card_range,Qc]
   exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt L hT).le) hB
lemma zjZ (a:ℕ→ℂ) (T:ℕ) (hT:0<T)
  (B:ℝ) (ha:∀ m,‖a m‖≤B):‖zC a T‖≤B:=by
 have hTR:(0:ℝ)<T:=Nat.cast_pos.mpr hT
 unfold zC
 rw [Q36,norm_inv,Q3b]
 calc
  _≤(T:ℝ)⁻¹*∑ _m∈range T,B :=
   mul_le_mul_of_nonneg_left ((Q1e _ _).trans (sum_le_sum (fun m _=>ha m)))
    (inv_nonneg.mpr hTR.le)
  _=B:=by simp [ne_of_gt hTR]
lemma zuu (a:ℕ→ℂ) (T:ℕ) (hT:0<T)
  (hp:Function.Periodic a T) (B:ℝ) (hB:0≤B)
  (ha:∀ m,‖a m‖≤B) (L:ℕ) :
  ‖∑ m∈range L,a m-(L:ℂ)*zC a T‖≤2*T*B:=by
 have hTC:(T:ℂ)≠0:=by exact_mod_cast (ne_of_gt hT)
 have hμ:=zjZ a T hT B ha
 have hz:∑ m∈range T,(a m-zC a T)=0:=by
  simp [sum_sub_distrib,zC,mul_inv_cancel_left₀ hTC]
 have hc:Function.Periodic (fun m=>a m-zC a T) T:=by
  intro m; dsimp; rw [hp m]
 have hh:=zut (fun m=>a m-zC a T) T hT hc hz
  (2*B) (by positivity) (fun m=>by linarith [Q7d (a m) (zC a T),ha m]) L
 convert hh using 1
 · simp only [sum_sub_distrib,sum_const,card_range,Qc]
 · ring
lemma zuv (a f:ℕ→ℂ) (L:ℕ) (B:ℝ)
  (_hB:0≤B) (ha:∀ K≤L,‖∑ m∈range K,a m‖≤B) :
  ‖∑ m∈range L,f m*a m‖ ≤
   B*(‖f (L-1)‖+∑ m∈range (L-1),‖f (m+1)-f m‖):=by
 change ‖∑ m∈range L,f m•a m‖≤_
 rw [sum_range_by_parts]
 calc
  _≤‖f (L-1)‖*‖∑ m∈range L,a m‖+
    ∑ m∈range (L-1),‖f (m+1)-f m‖*‖∑ j∈range (m+1),a j‖:=by
   apply (Q7d _ _).trans
   rw [Q93]
   exact Q21 le_rfl ((Q1e _ _).trans (le_of_eq (by simp)))
  _≤‖f (L-1)‖*B+∑ m∈range (L-1),‖f (m+1)-f m‖*B:=by
   apply Q21 (mul_le_mul_of_nonneg_left (ha L le_rfl) (Qa _))
   apply sum_le_sum
   intro m hm
   apply mul_le_mul_of_nonneg_left _ (Qa _)
   exact ha (m+1) (by have:=mem_range.mp hm; omega)
  _=_:=by rw [← sum_mul]; ring
def zX (N:ℕ) (y:ℝ) (m:ℕ):ℂ :=
 (2*((m:ℝ)+1)/(N:ℝ))•zd (y*(m+1)^2)
lemma zuw (N:ℕ) (y:ℝ) (m:ℕ) :
  ‖zX N y m‖=2*((m:ℝ)+1)/N:=by
 unfold zX
 rw [Q93,zbW,Q10,Q34 (by positivity)]
lemma zux (N:ℕ) (y:ℝ) (m:ℕ) :
  ‖zX N y (m+1)-zX N y m‖ ≤
   2/(N:ℝ)+(2*((m:ℝ)+1)/N)*(2*Real.pi*|y| *(2*m+3)):=by
 have he:zX N y (m+1)-zX N y m =
   (2/(N:ℝ))•zd (y*(m+2)^2)+
   (2*((m:ℝ)+1)/N)•(zd (y*(m+2)^2)-zd (y*(m+1)^2)):=by
  unfold zX
  simp only [Q27,Q37,smul_sub]
  rw [show (m:ℝ)+1+1=m+2 by ring]
  module
 rw [he]
 apply (norm_add_le _ _).trans
 simp only [Q93,zbW,Q10]
 rw [Q34 (by positivity:0≤2/(N:ℝ)),
  Q34 (by positivity:0≤2*((m:ℝ)+1)/N)]
 apply Q21 le_rfl (mul_le_mul_of_nonneg_left _ (by positivity))
 apply (zjY _ _).trans
 rw [show y*((m:ℝ)+2)^2-y*((m:ℝ)+1)^2=y*(2*m+3) by ring,
  Q5f,Q20 (by positivity:0≤2*(m:ℝ)+3)]
 apply le_of_eq
 ring
lemma zuy (N M:ℕ) (hM:1≤M) (y:ℝ) :
  ‖zX N y (M-1)‖+
   ∑ m∈range (M-1),‖zX N y (m+1)-zX N y m‖ ≤
   (4+8*Real.pi*|y| *(M:ℝ)^2)*M/N:=by
 have hlast:((M-1:ℕ):ℝ)+1=M:=by exact_mod_cast Q56 hM
 rw [zuw,hlast]
 calc
  _≤2*(M:ℝ)/N+∑ _m∈range (M-1),
    (2/(N:ℝ)+8*Real.pi*|y| *(M:ℝ)^2/N):=by
   apply Q21 le_rfl (sum_le_sum _)
   intro m hm
   apply (zux N y m).trans
   apply Q21 le_rfl
   have hmR:(m:ℝ)+2≤M:=by exact_mod_cast (show m+2≤M by
    have:=mem_range.mp hm; omega)
   calc
    _≤(2*(M:ℝ)/N)*(2*Real.pi*|y| *(2*M)):=by
     gcongr <;> linarith
    _=_:=by ring
  _≤2*(M:ℝ)/N+(M:ℝ)*(2/(N:ℝ)+8*Real.pi*|y| *(M:ℝ)^2/N):=by
   simp only [sum_const,card_range,Qc]
   apply Q21 le_rfl
   exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M 1)) (by positivity)
  _=_:=by ring
lemma zuz (a:ℕ→ℂ) (T:ℕ) (hT:0<T)
  (hp:Function.Periodic a T) (B:ℝ) (hB:0≤B)
  (ha:∀ m,‖a m‖≤B) (M N:ℕ) (hM:1≤M) (y:ℝ) :
  ‖(∑ m∈range M,zX N y m*a m)-
   zC a T*(∑ m∈range M,zX N y m)‖ ≤
   (2*T*B)*((4+8*Real.pi*|y| *(M:ℝ)^2)*M/N):=by
 have hb:∀ K≤M,‖∑ m∈range K,(a m-zC a T)‖≤2*T*B:=by
  intro K _
  simpa only [sum_sub_distrib,sum_const,card_range,Qc] using
   zuu a T hT hp B hB ha K
 have hh:=zuv (fun m=>a m-zC a T)
  (zX N y) M (2*T*B) (by positivity) hb
 have he:(∑ m∈range M,zX N y m*a m)-
   zC a T*(∑ m∈range M,zX N y m) =
   ∑ m∈range M,zX N y m*(a m-zC a T):=by
  simp only [Q8c,sum_sub_distrib,← sum_mul,Q11 (zC a T)]
 rw [he]
 exact hh.trans (mul_le_mul_of_nonneg_left (zuy N M hM y) (by positivity))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zuA {E:Type*} [AddCommGroup E] (f:ℕ→E) (M:ℕ) :
  ∑ m∈range M,∑ n∈Ico (m^2) ((m+1)^2),f n=∑ n∈range (M^2),f n:=by
 have hstep (m:ℕ):∑ n∈Ico (m^2) ((m+1)^2),f n =
   (∑ n∈range ((m+1)^2),f n)-(∑ n∈range (m^2),f n) :=
  sum_Ico_eq_sub f (by gcongr; omega)
 simp_rw [hstep]
 rw [sum_range_sub (fun m=>∑ n∈range (m^2),f n)]
 simp
lemma zka (m:ℕ):(Ico (m^2) ((m+1)^2)).card=2*m+1:=by
 have he:(m+1)^2=m^2+(2*m+1):=by ring
 simp [he]
lemma zuB (y:ℝ) (m M:ℕ) (hm:m<M) :
  ‖(2*((m:ℝ)+1))•zd (y*(m+1)^2)-
   ∑ n∈Ico (m^2) ((m+1)^2),zd (y*(n+1))‖ ≤
   1+8*Real.pi*|y| *(M:ℝ)^2:=by
 have he:(2*((m:ℝ)+1))•zd (y*(m+1)^2)-
   ∑ n∈Ico (m^2) ((m+1)^2),zd (y*(n+1)) =
   zd (y*(m+1)^2)+∑ n∈Ico (m^2) ((m+1)^2),
    (zd (y*(m+1)^2)-zd (y*(n+1))):=by
  simp only [sum_sub_distrib,sum_const,zka,Qc,Qb6]
  push_cast
  ring
 rw [he]
 have hmR:(m:ℝ)+1≤M:=by exact_mod_cast (Q40 hm)
 have hb (n:ℕ) (hn:n∈Ico (m^2) ((m+1)^2)) :
   ‖zd (y*(m+1)^2)-zd (y*(n+1))‖≤4*Real.pi*|y| *(M:ℝ):=by
  have hn0:(m:ℝ)^2≤n:=by exact_mod_cast (mem_Ico.mp hn).1
  have hn1:(n:ℝ)+1≤((m:ℝ)+1)^2:=by
   exact_mod_cast Q40 (mem_Ico.mp hn).2
  apply (zjY _ _).trans
  rw [← Q8c,Q5f,Q20 (by linarith:0≤((m:ℝ)+1)^2-((n:ℝ)+1))]
  have ht:((m:ℝ)+1)^2-((n:ℝ)+1)≤2*M:=by nlinarith
  calc
   _≤2*Real.pi*(|y| *(2*M)):=by gcongr
   _=_:=by ring
 calc
  _≤1+∑ _n∈Ico (m^2) ((m+1)^2),4*Real.pi*|y| *(M:ℝ):=by
   apply (norm_add_le _ _).trans
   rw [zbW]
   exact Q21 le_rfl ((Q1e _ _).trans (sum_le_sum hb))
  _≤_:=by
   simp only [sum_const,zka,Qc,Q27,Q26,Nat.cast_ofNat,Q37]
   have hh:2*(m:ℝ)+1≤2*M:=by linarith
   calc
    _≤1+(2*(M:ℝ))*(4*Real.pi*|y| *M):=by gcongr
    _=_:=by ring
lemma zuC (y:ℝ) (M:ℕ) :
  ‖(∑ m∈range M,(2*((m:ℝ)+1))•zd (y*(m+1)^2))-
   ∑ n∈range (M^2),zd (y*(n+1))‖ ≤
   (M:ℝ)*(1+8*Real.pi*|y| *(M:ℝ)^2):=by
 rw [← zuA (fun n=>zd (y*(n+1))) M,← sum_sub_distrib]
 calc
  _≤∑ _m∈range M,(1+8*Real.pi*|y| *(M:ℝ)^2):=by
   exact (Q1e _ _).trans (sum_le_sum (fun m hm=>zuB y m M (mem_range.mp hm)))
  _=_:=by simp; ring
def zZ (N:ℕ) (y:ℝ):ℂ :=
 (N:ℝ)⁻¹•∑ n∈range N,zd (y*(n+1))
lemma zuD (N M:ℕ) (hlo:M^2≤N) (hhi:N<(M+1)^2) (y:ℝ) :
  ‖(∑ m∈range M,zX N y m)-zZ N y‖ ≤
   (3+8*Real.pi*|y| *(M:ℝ)^2)*M/N:=by
 have hn:N-M^2≤2*M:=by nlinarith [Q56 hlo]
 have hs:‖(∑ n∈range N,zd (y*(n+1)))-
   ∑ n∈range (M^2),zd (y*(n+1))‖≤2*(M:ℝ):=by
  rw [← sum_Ico_eq_sub _ hlo]
  calc
   _≤∑ _n∈Ico (M^2) N,(1:ℝ):=by
    simpa only [zbW] using
     (Q1e (Ico (M^2) N) (fun n=>zd (y*(n+1))))
   _≤_:=by simpa using (show ((N-M^2:ℕ):ℝ)≤2*(M:ℝ) by exact_mod_cast hn)
 have ht:‖(∑ m∈range M,(2*((m:ℝ)+1))•zd (y*(m+1)^2))-
   ∑ n∈range N,zd (y*(n+1))‖ ≤
   (3+8*Real.pi*|y| *(M:ℝ)^2)*M:=by
  have:=Q2f
   (∑ m∈range M,(2*((m:ℝ)+1))•zd (y*(m+1)^2))
   (∑ n∈range (M^2),zd (y*(n+1)))
   (∑ n∈range N,zd (y*(n+1)))
  rw [norm_sub_rev (∑ n∈range (M^2),_) (∑ n∈range N,_)] at this
  nlinarith [zuC y M]
 have he:(∑ m∈range M,zX N y m)-zZ N y =
   (N:ℝ)⁻¹•((∑ m∈range M,(2*((m:ℝ)+1))•zd (y*(m+1)^2))-
    ∑ n∈range N,zd (y*(n+1))):=by
  simp only [zX,zZ,smul_sub,smul_sum,smul_smul]
  congr 1
  apply sum_congr rfl
  intro m _
  congr 1
  ring
 rw [he,Q93,Q34 (by positivity:0≤(N:ℝ)⁻¹)]
 calc
  _≤(N:ℝ)⁻¹*((3+8*Real.pi*|y| *(M:ℝ)^2)*M) :=
   mul_le_mul_of_nonneg_left ht (by positivity)
  _=_:=by ring
lemma zuE (α θ:ℝ) (a:ℤ) (q:ℕ) (hq:8≤q)
  (hc:IsCoprime a (q:ℤ)) (ha:|α-(a:ℝ)/q|≤1/(q:ℝ)^2)
  (L M:ℕ) (hLM:L≤M) :
  ‖∑ m∈range L,zd (α*m^2+θ*m)‖ ≤
   Real.sqrt (M+2*(8*(M:ℝ)/q+1)*(2*M+4*q*(1+Real.log q))):=by
 apply Real.le_sqrt_of_sq_le
 apply (zus α θ L M hLM).trans
 have hs:∑ j∈Ico 1 M,zbe M (2*α*j) ≤
   (8*(M:ℝ)/q+1)*(2*M+4*q*(1+Real.log q)):=by
  apply Q65 _ (zum α a q hq hc ha M)
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj; exact mem_range.mpr (mem_Ico.mp hj).2
  · intro j _ _; exact zgR (Q0 _) _
 nlinarith
lemma zuF (α θ:ℝ) (L:ℕ) :
  ‖∑ m∈range L,zd (α*(m+1)^2+θ*(m+1))‖ =
   ‖∑ m∈range L,zd (α*m^2+(θ+2*α)*m)‖:=by
 have he (m:ℕ):α*((m:ℝ)+1)^2+θ*((m:ℝ)+1) =
   (α+θ)+(α*m^2+(θ+2*α)*m):=by ring
 simp_rw [he,zbA,← mul_sum,Q36,zbW,Q2c]
lemma zuG (z:ℕ→ℂ) (M:ℕ) (B:ℝ) (hB:0≤B)
  (hb:∀ L≤M,‖∑ m∈range L,z m‖≤B) :
  ‖∑ m∈range M,((m:ℝ)+1)•z m‖≤2*M*B:=by
 rw [sum_range_by_parts]
 calc
  _≤‖((M-1:ℕ):ℝ)+1‖*‖∑ m∈range M,z m‖ +
    ∑ m∈range (M-1),‖(((m+1:ℕ):ℝ)+1) - ((m:ℝ)+1)‖ *
     ‖∑ j∈range (m+1),z j‖:=by
   apply (Q7d _ _).trans
   rw [Q93]
   exact Q21 le_rfl ((Q1e _ _).trans (le_of_eq (by simp)))
  _≤(M:ℝ)*B+(M:ℝ)*B:=by
   by_cases hM:M=0
   · simp [hM]
   have hlast:((M-1:ℕ):ℝ)+1=M:=by
    exact_mod_cast (Q56 (show 1≤M by omega))
   rw [hlast,Q34 (Q0 _)]
   apply Q21 (mul_le_mul_of_nonneg_left (hb M le_rfl) (Q0 _))
   calc
    _≤∑ _m∈range (M-1),B:=by
     apply sum_le_sum
     intro m hm
     simp only [Q27,Q37]
     rw [show (m:ℝ)+1+1-((m:ℝ)+1)=1 by ring,norm_one,Q2c]
     exact hb (m+1) (by have:=mem_range.mp hm; omega)
    _≤(M:ℝ)*B:=by
     simp only [sum_const,card_range,Qc]
     exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M 1)) hB
  _=_:=by ring
lemma zuH (α θ:ℝ) (a:ℤ) (q:ℕ) (hq:8≤q)
  (hc:IsCoprime a (q:ℤ)) (ha:|α-(a:ℝ)/q|≤1/(q:ℝ)^2)
  (M N:ℕ) :
  ‖∑ m∈range M,(2*((m:ℝ)+1)/(N:ℝ)) •
   zd (α*(m+1)^2+θ*(m+1))‖ ≤
   (4*(M:ℝ)/N)*Real.sqrt
    (M+2*(8*(M:ℝ)/q+1)*(2*M+4*q*(1+Real.log q))):=by
 let B:=Real.sqrt (M+2*(8*(M:ℝ)/q+1)*(2*M+4*q*(1+Real.log q)))
 have hb:∀ L≤M,‖∑ m∈range L,
   zd (α*(m+1)^2+θ*(m+1))‖≤B:=by
  intro L hLM
  rw [zuF]
  exact zuE α (θ+2*α) a q hq hc ha L M hLM
 have hm:=zuG
  (fun m=>zd (α*(m+1)^2+θ*(m+1))) M B (Q73 _) hb
 simp_rw [show ∀ m:ℕ,2*((m:ℝ)+1)/(N:ℝ)=(2/(N:ℝ))*((m:ℝ)+1) by
  intro m; ring,mul_smul,← smul_sum]
 rw [Q93,Q34 (by positivity:0≤2/(N:ℝ))]
 calc
  _≤(2/(N:ℝ))*(2*M*B) :=
   mul_le_mul_of_nonneg_left hm (by positivity)
  _=_:=by dsimp only [B]; ring
lemma zuI (a:ℕ→ℂ) (T:ℕ) (hT:0<T)
  (hp:Function.Periodic a T) (B:ℝ) (hB:0≤B)
  (ha:∀ m,‖a m‖≤B) (M N:ℕ) (hM:1≤M)
  (hlo:M^2≤N) (hhi:N<(M+1)^2) (y:ℝ) :
  ‖(∑ m∈range M,zX N y m*a m)-
   zC a T*zZ N y‖ ≤
   (2*T+1)*B*((4+8*Real.pi*|y| *(M:ℝ)^2)*M/N):=by
 have h1:=zuz a T hT hp B hB ha M N hM y
 have h2:=zuD N M hlo hhi y
 have h3:=zjZ a T hT B ha
 calc
  _≤‖(∑ m∈range M,zX N y m*a m)-
    zC a T*(∑ m∈range M,zX N y m)‖ +
    ‖zC a T*((∑ m∈range M,zX N y m)-zZ N y)‖:=by
   convert Q2f
    (∑ m∈range M,zX N y m*a m)
    (zC a T*(∑ m∈range M,zX N y m))
    (zC a T*zZ N y) using 1; rw [Q8c]
  _≤(2*T*B)*((4+8*Real.pi*|y| *(M:ℝ)^2)*M/N) +
    B*((3+8*Real.pi*|y| *(M:ℝ)^2)*M/N):=by
   rw [Q36]
   exact Q21 h1 (mul_le_mul h3 h2 (Qa _) hB)
  _≤_:=by
   calc
    _≤(2*T*B)*((4+8*Real.pi*|y| *(M:ℝ)^2)*M/N) +
     B*((4+8*Real.pi*|y| *(M:ℝ)^2)*M/N):=by gcongr; norm_num
    _=_:=by ring
lemma zuJ (α:ℝ) (T:ℕ) (hT:0<T) :
  ∃b:ℚ,b.den≤T∧|α-(b:ℝ)|≤1/(((T:ℝ)+1)*b.den) ∧
   |α-(b.num:ℝ)/b.den|≤1/(b.den:ℝ)^2:=by
 obtain ⟨b,hb,hd⟩:=Real.exists_rat_abs_sub_le_and_den_le α hT
 refine ⟨b,hd,hb,?_⟩
 rw [← Q84]
 apply hb.trans
 have hp:(0:ℝ)<b.den:=Nat.cast_pos.mpr b.pos
 apply Q63 (by positivity)
 rw [Q7c]
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hd) hp.le
lemma zuK (α θ : ℝ) (b : ℚ) (T : ℕ) (R : ℝ)
    (hR : 0<R) (hb8 : 8≤b.den) (hRT : R≤b.den) (hbT : b.den≤T)
    (ha : |α-(b : ℝ)|≤1/(b.den : ℝ)^2) (M N : ℕ) :
    ‖∑m∈range M, (2*((m : ℝ)+1)/(N : ℝ)) •
      zd (α*(m+1)^2+θ*(m+1))‖ ≤
      (4*(M : ℝ)/N)*Real.sqrt
        (5*M+32*(M : ℝ)^2/R+(64*M+8*T)*(1+Real.log T)) := by
  have h := zuH α θ b.num b.den hb8
    b.isCoprime_num_den (by simpa only [Q84] using ha) M N
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have hb0 : (0 : ℝ)<b.den := Nat.cast_pos.mpr b.pos
  have hT0 : (0 : ℝ)<T := Q64 hb0 (Nat.cast_le.mpr hbT)
  have hlog : Real.log b.den≤Real.log T := Real.log_le_log hb0 (Nat.cast_le.mpr hbT)
  have hL : 0≤1+Real.log T := by
    have : (1 : ℝ)≤T := by exact_mod_cast (b.pos.trans_le hbT)
    positivity
  have hedge : (M : ℝ)+2*(8*M/b.den+1)*(2*M+4*b.den*(1+Real.log b.den)) =
      5*M+32*(M : ℝ)^2/b.den+(64*M+8*b.den)*(1+Real.log b.den) := by
    field_simp
    ring
  rw [hedge]
  apply Q21
  · exact Q21 le_rfl (Q5e (by positivity) hR hRT)
  · exact mul_le_mul (by exact_mod_cast (show 64*M+8*b.den≤64*M+8*T by omega))
      (by linarith) (by positivity) (by positivity)
lemma zuL (b c:ℚ)
  (hnot:¬ ∃k:ℤ,b-c=(k:ℚ)) :
  1/((b.den:ℝ)*c.den)≤zE ((b:ℝ)-c):=by
 let k:ℤ:=b.num*c.den-c.num*b.den
 let q:ℕ:=b.den*c.den
 have hq:0<q:=Nat.mul_pos b.pos c.pos
 have hfrac:(b:ℝ)-(c:ℝ)=(k:ℝ)/q:=by
  dsimp only [k,q]
  rw [Q84 b,Q84 c]
  push_cast
  field_simp
 have hnd:¬ (q:ℤ)∣k:=by
  rintro ⟨n,hn⟩
  apply hnot
  refine ⟨n,?_⟩
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_sub,Rat.cast_intCast,hfrac]
  have hh:(k:ℝ)=(q:ℝ)*(n:ℝ):=by exact_mod_cast hn
  rw [hh]
  field_simp
 rw [hfrac]
 simpa only [q,Q26] using zfv k q hq hnd
lemma zuM (N:ℕ) (y:ℝ):‖zZ N y‖≤1:=by
 rw [zZ,Q93,Q34 (by positivity:0≤(N:ℝ)⁻¹)]
 calc
  _≤(N:ℝ)⁻¹*(N:ℝ):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact (Q1e _ _).trans (by simp)
  _≤1:=inv_mul_le_one_of_le₀ le_rfl (by positivity)
lemma zuN (N:ℕ) (y:ℝ) (hy:0<zE y) :
  ‖zZ N y‖≤1/(2*(N:ℝ)*zE y):=by
 have he (n:ℕ):y*((n:ℝ)+1)=y+(n:ℝ)*y:=by ring
 simp only [zZ,he,zbA,← mul_sum,Q93,Q36,
  zbW,Q2c,Q34 (by positivity:0≤(N:ℝ)⁻¹)]
 calc
  _≤(N:ℝ)⁻¹*(1/(2*zE y)) :=
   mul_le_mul_of_nonneg_left (zft y N hy) (by positivity)
  _=_:=by ring
lemma zuO (N:ℕ) (y:ℝ) (k:ℤ) :
  zZ N (y+k)=zZ N y:=by
 have he (n:ℕ):zd ((y+k)*((n:ℝ)+1))=zd (y*(n+1)):=by
  rw [add_mul,zbA]
  have hk:zd ((k:ℝ)*((n:ℝ)+1))=1:=by
   convert zdo (k*((n:ℤ)+1)) using 1
   push_cast
   rfl
  rw [hk,Q10]
 simp only [zZ,he]
lemma zuP (α:ℝ) (b c:ℚ) (T:ℕ)
  (he:|α-(b:ℝ)|≤1/(((T:ℝ)+1)*b.den)) (hT:2*c.den≤T+1)
  (hnot:¬ ∃k:ℤ,b-c=(k:ℚ)) :
  1/(2*(b.den:ℝ)*c.den)≤zE (α-c):=by
 have hb:(0:ℝ)<b.den:=Nat.cast_pos.mpr b.pos
 have hc:(0:ℝ)<c.den:=Nat.cast_pos.mpr c.pos
 have hsmall:|α-(b:ℝ)|≤1/(2*(b.den:ℝ)*c.den):=by
  apply he.trans
  apply Q63 (by positivity)
  have hT':2*(c.den:ℝ)≤(T:ℝ)+1:=by exact_mod_cast hT
  nlinarith
 have hsep:=zuL b c hnot
 have hdist:=zjX ((b:ℝ)-c) (α-c)
 rw [show ((b:ℝ)-c)-(α-c)=(b:ℝ)-α by ring,abs_sub_comm (b:ℝ) α] at hdist
 have hhalf:1/((b.den:ℝ)*c.den)=2*(1/(2*(b.den:ℝ)*c.den)):=by ring
 linarith
lemma zuQ (N:ℕ) (α:ℝ) (b c:ℚ) (T:ℕ)
  (he:|α-(b:ℝ)|≤1/(((T:ℝ)+1)*b.den)) (hT:2*c.den≤T+1)
  (hnot:¬ ∃k:ℤ,b-c=(k:ℚ)) :
  ‖zZ N (α-c)‖≤((b.den:ℝ)*c.den)/N:=by
 have hb:(0:ℝ)<b.den:=Nat.cast_pos.mpr b.pos
 have hc:(0:ℝ)<c.den:=Nat.cast_pos.mpr c.pos
 have hs:=zuP α b c T he hT hnot
 have hd:0<zE (α-c):=Q64 (by positivity) hs
 apply (zuN N (α-c) hd).trans
 by_cases hn:N=0
 · simp [hn]
 have hN:(0:ℝ)<N:=Nat.cast_pos.mpr (Q29 hn)
 apply (div_le_div_iff₀ (by positivity:0<2*(N:ℝ)*zE (α-c)) hN).mpr
 have hs':1≤(2*(b.den:ℝ)*c.den)*zE (α-c) :=
  by simpa only [Q11] using
   (Q46 (by positivity:0<2*(b.den:ℝ)*c.den)).mp hs
 nlinarith
def zct {I:Type*} [Fintype I]
  (c:I→ℚ) (z:I→ℂ) (b:ℚ):ℂ:=by
 classical
 exact ∑i,if ∃k:ℤ,b-c i=(k:ℚ) then z i else 0
lemma zuR {I : Type*} [Fintype I]
    (c : I → ℚ) (z : I → ℂ) (N : ℕ) (α : ℝ) (b : ℚ) (T L : ℕ)
    (hc : ∀i, (c i).den≤L) (hT : 2*L≤T+1)
    (he : |α-(b : ℝ)|≤1/(((T : ℝ)+1)*b.den)) :
    ‖(∑i, z i*zZ N (α-c i))-
      zct c z b*zZ N (α-b)‖≤
      (∑i, ‖z i‖)*((b.den : ℝ)*L/N) := by
  classical
  unfold zct
  rw [sum_mul, ← sum_sub_distrib, sum_mul]
  apply (Q1e _ _).trans
  apply sum_le_sum
  intro i _
  by_cases hi : ∃k : ℤ, b-c i=(k : ℚ)
  · rw [if_pos hi]
    obtain ⟨k,hk⟩ := hi
    have hk' : (b : ℝ)-(c i : ℝ)=(k : ℝ) := by exact_mod_cast hk
    have hv : zZ N (α-c i)=zZ N (α-b) := by
      rw [show α-c i=(α-b)+(k : ℝ) by linarith, zuO]
    rw [hv, Q87, Qa1]
    positivity
  · rw [if_neg hi,zero_mul,sub_zero,Q36]
    apply mul_le_mul_of_nonneg_left _ (Qa _)
    apply (zuQ N α b (c i) T he
      (by have := hc i; omega) hi).trans
    gcongr
    exact_mod_cast hc i
lemma zuS {I:Type*} [Fintype I]
  (c:I→ℚ) (z:I→ℂ) (b:ℚ) (L:ℕ)
  (hc:∀i,(c i).den≤L) (hb:L<b.den):zct c z b=0:=by
 classical
 apply sum_eq_zero
 intro i _
 rw [if_neg]
 rintro ⟨k,hk⟩
 have hbc:b=c i+k:=by linarith
 have hd:b.den=(c i).den:=by rw [hbc,Qa5]
 have:=hc i
 omega
lemma zgS (b:ℚ) (t:ℕ) (ht:b.den∣t) :
  Function.Periodic (fun m:ℕ=>zd ((b:ℝ)*(m+1)^2)) t:=by
 obtain ⟨k,rfl⟩:=ht
 intro m
 dsimp only
 rw [show (b:ℝ)*((m+(b.den*k):ℕ)+1)^2 =
   (b:ℝ)*((m:ℝ)+1)^2 +
   ((b.num*(2*((m:ℤ)+1)*k+(b.den:ℤ)*k^2):ℤ):ℝ) by
  rw [Q84]
  push_cast
  field_simp
  ring]
 rw [zbA,zdo,Q10]
lemma zkb (v : ℕ → ℂ) (t : ℕ)
    (hv : Function.Periodic v t) (b : ℚ) :
    Function.Periodic (fun m : ℕ => v (m+1)*zd ((b : ℝ)*(m+1)^2)) (b.den*t) := by
  apply Q6f
  · have h := hv.nsmul b.den
    intro m
    simpa only [Qc,Nat.cast_id,Nat.add_assoc,Q9d,Qb5] using h (m+1)
  · exact zgS b (b.den*t) (Q6 _ _)
lemma zuT (v:ℕ→ℂ) (t:ℕ) (ht:0<t)
  (hv:Function.Periodic v t) (B:ℝ) (hB:0≤B) (hb:∀m,‖v m‖≤B)
  (b:ℚ) (α:ℝ) (M N:ℕ) (hM:1≤M) (hlo:M^2≤N) (hhi:N<(M+1)^2) :
  ‖(∑m∈range M,zX N α m*v (m+1))-
   zC (fun m=>v (m+1)*zd ((b:ℝ)*(m+1)^2)) (b.den*t)*
    zZ N (α-b)‖≤
   (2*((b.den*t:ℕ):ℝ)+1)*B*
    ((4+8*Real.pi*|α-(b:ℝ)| *(M:ℝ)^2)*M/N):=by
 have he (m:ℕ):zX N α m*v (m+1)=
   zX N (α-b) m*(v (m+1)*zd ((b:ℝ)*(m+1)^2)):=by
  unfold zX
  have hx:zd (α*((m:ℝ)+1)^2)=
    zd ((α-b)*((m:ℝ)+1)^2)*zd ((b:ℝ)*(m+1)^2):=by
   rw [← zbA]
   congr 1
   ring
  simp only [smul_mul_assoc]
  congr 1
  rw [hx]
  ring
 simp_rw [he]
 apply zuI _ (b.den*t) (Nat.mul_pos b.pos ht)
  (zkb v t hv b) B hB _ M N hM hlo hhi (α-b)
 intro m
 simpa only [Q36,zbW,Q10] using hb (m+1)
lemma zuU (v:ℕ→ℂ) (t:ℕ) (ht:0<t)
  (hv:Function.Periodic v t) (B:ℝ) (hB:0≤B) (hb:∀m,‖v m‖≤B)
  (b:ℚ) (α:ℝ) (T:ℕ) (R:ℝ) (hq:(b.den:ℝ)≤R)
  (ha:|α-(b:ℝ)|≤1/(((T:ℝ)+1)*b.den))
  (M N:ℕ) (hM:1≤M) (hlo:M^2≤N) (hhi:N<(M+1)^2) :
  ‖(∑m∈range M,zX N α m*v (m+1))-
   zC (fun m=>v (m+1)*zd ((b:ℝ)*(m+1)^2)) (b.den*t)*
    zZ N (α-b)‖≤
   (2*(t:ℝ)+1)*B*(4*R+8*Real.pi*N/((T:ℝ)+1))*M/N:=by
 apply (zuT v t ht hv B hB hb b α M N hM hlo hhi).trans
 have hq0:(0:ℝ)<b.den:=Nat.cast_pos.mpr b.pos
 have hq1:(1:ℝ)≤b.den:=by exact_mod_cast b.pos
 have hT0:(0:ℝ)<(T:ℝ)+1:=by positivity
 have hN0:(0:ℝ)<N:=by exact_mod_cast (show 0<N by nlinarith)
 have hscale:|α-(b:ℝ)| *(M:ℝ)^2≤(N:ℝ)/(((T:ℝ)+1)*b.den):=by
  calc
   _≤(1/(((T:ℝ)+1)*b.den))*(N:ℝ):=by
    gcongr
    exact_mod_cast hlo
   _=_:=by ring
 have hedge:2*(b.den:ℝ)*t+1≤(2*(t:ℝ)+1)*b.den:=by nlinarith
 have hmid:(b.den:ℝ)*(4+8*Real.pi*(|α-(b:ℝ)| *(M:ℝ)^2))≤
   4*R+8*Real.pi*N/((T:ℝ)+1):=by
  calc
   _≤(b.den:ℝ)*(4+8*Real.pi*((N:ℝ)/(((T:ℝ)+1)*b.den))):=by gcongr
   _=4*(b.den:ℝ)+8*Real.pi*N/((T:ℝ)+1):=by field_simp
   _≤_:=by gcongr
 push_cast
 calc
  _=(2*(b.den:ℝ)*t+1)*B*(4+8*Real.pi*(|α-(b:ℝ)| *(M:ℝ)^2))*M/N:=by ring
  _≤((2*(t:ℝ)+1)*b.den)*B*(4+8*Real.pi*(|α-(b:ℝ)| *(M:ℝ)^2))*M/N:=by gcongr
  _=(2*(t:ℝ)+1)*B*((b.den:ℝ)*(4+8*Real.pi*(|α-(b:ℝ)| *(M:ℝ)^2)))*M/N:=by ring
  _≤_:=by gcongr
lemma zuV {I:Type*} [Fintype I]
  (w:I→ℂ) (θ:I→ℝ) (α:ℝ) (b:ℚ) (T:ℕ) (R:ℝ)
  (hR:0<R) (hb8:8≤b.den) (hRT:R≤b.den) (hbT:b.den≤T)
  (ha:|α-(b:ℝ)|≤1/(b.den:ℝ)^2) (M N:ℕ) :
  ‖∑m∈range M,zX N α m*∑i,w i*zd (θ i*(m+1))‖≤
   (∑i,‖w i‖)*(4*(M:ℝ)/N)*Real.sqrt
    (5*M+32*(M:ℝ)^2/R+(64*M+8*T)*(1+Real.log T)):=by
 have he:(∑m∈range M,zX N α m*∑i,w i*zd (θ i*(m+1))) =
   ∑i,w i*∑m∈range M,(2*((m:ℝ)+1)/(N:ℝ)) •
    zd (α*(m+1)^2+θ i*(m+1)):=by
  simp_rw [mul_sum,zX,zbA,smul_mul_assoc,mul_smul_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro m _
  congr 1
  ring
 rw [he]
 calc
  _≤∑i,‖w i‖*((4*(M:ℝ)/N)*Real.sqrt
    (5*M+32*(M:ℝ)^2/R+(64*M+8*T)*(1+Real.log T))):=by
   apply (Q1e _ _).trans
   apply sum_le_sum
   intro i _
   rw [Q36]
   exact mul_le_mul_of_nonneg_left
    (zuK α (θ i) b T R hR hb8 hRT hbT ha M N) (Qa _)
  _=_:=by rw [← sum_mul]; ring
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
def zcH {K:Type*} [Fintype K]
  (ε:K→ℂ) (v:K→ℕ→ℂ) (M N:ℕ) (α:ℝ):ℂ :=
 ∑k,ε k*∑m∈range M,zX N α m*v k (m+1)
def zdq {K:Type*} [Fintype K]
  (ε:K→ℂ) (v:K→ℕ→ℂ) (t:K→ℕ) (b:ℚ):ℂ :=
 ∑k,ε k*zC (fun m=>v k (m+1)*zd ((b:ℝ)*(m+1)^2)) (b.den*t k)
lemma zuW {K:Type*} [Fintype K]
  (ε:K→ℂ) (v:K→ℕ→ℂ) (t:K→ℕ)
  (ht:∀k,0<t k) (hv:∀k,Function.Periodic (v k) (t k))
  (B:K→ℝ) (hB:∀k,0≤B k) (hb:∀k m,‖v k m‖≤B k)
  (b:ℚ) (α:ℝ) (T:ℕ) (R:ℝ) (hq:(b.den:ℝ)≤R)
  (ha:|α-(b:ℝ)|≤1/(((T:ℝ)+1)*b.den))
  (M N:ℕ) (hM:1≤M) (hlo:M^2≤N) (hhi:N<(M+1)^2) :
  ‖zcH ε v M N α-zdq ε v t b*zZ N (α-b)‖≤
   (∑k,‖ε k‖*(2*(t k:ℝ)+1)*B k)*(4*R+8*Real.pi*N/((T:ℝ)+1))*M/N:=by
 unfold zcH zdq
 rw [sum_mul,←sum_sub_distrib]
 calc
  _≤∑k,‖ε k‖*((2*(t k:ℝ)+1)*B k*(4*R+8*Real.pi*N/((T:ℝ)+1))*M/N):=by
   apply (Q1e _ _).trans
   apply sum_le_sum
   intro k _
   rw [Qd,←Q8c,Q36]
   exact mul_le_mul_of_nonneg_left
    (zuU (v k) (t k) (ht k) (hv k) (B k) (hB k) (hb k)
     b α T R hq ha M N hM hlo hhi) (Qa _)
  _=_:=by simp_rw [mul_div_assoc,←Qd]; rw [←sum_mul,←sum_mul]
lemma zuX {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    (ε : K → ℂ) (v : K → ℕ → ℂ) (t : K → ℕ)
    (ht : ∀k, 0<t k) (hv : ∀k, Function.Periodic (v k) (t k))
    (B : K → ℝ) (hB : ∀k, 0≤B k) (hb : ∀k m, ‖v k m‖≤B k)
    (c : I → ℚ) (z : I → ℂ) (L T : ℕ) (R E : ℝ)
    (hT : 0<T) (hL : 2*L≤T+1) (hc : ∀i, (c i).den≤L)
    (hR : 8≤R) (hRL : (L : ℝ)≤R) (hE : 0≤E)
    (hcoef : ∀b : ℚ, (b.den : ℝ)≤R →
      ‖zdq ε v t b-zct c z b‖≤E)
    (w : J → ℂ) (θ : J → ℝ)
    (hfourier : ∀m, (∑k, ε k*v k m)=∑j, w j*zd (θ j*m))
    (M N : ℕ) (hM : 1≤M) (hlo : M^2≤N) (hhi : N<(M+1)^2) (α : ℝ) :
    ‖zcH ε v M N α-∑i, z i*zZ N (α-c i)‖≤
      E+(∑k, ‖ε k‖*(2*(t k : ℝ)+1)*B k)*(4*R+8*Real.pi*N/((T : ℝ)+1))*M/N+
      (∑j, ‖w j‖)*(4*(M : ℝ)/N)*Real.sqrt
        (5*M+32*(M : ℝ)^2/R+(64*M+8*T)*(1+Real.log T))+
      (∑i, ‖z i‖)*((T : ℝ)*L/N) := by
  obtain ⟨b,hbT,ha,haRat⟩ := zuJ α T hT
  have hmodel := zuR c z N α b T L hc hL ha
  have hsmall : 0≤(∑k, ‖ε k‖*(2*(t k : ℝ)+1)*B k)*(4*R+8*Real.pi*N/((T : ℝ)+1))*M/N := by
    have : 0≤R := by linarith
    exact Q58 (mul_nonneg (mul_nonneg (sum_nonneg (fun k _ =>
      mul_nonneg (mul_nonneg (Qa _) (by positivity)) (hB k))) (by positivity)) (by positivity)) (by positivity)
  have hlarge : 0≤(∑j, ‖w j‖)*(4*(M : ℝ)/N)*Real.sqrt
        (5*M+32*(M : ℝ)^2/R+(64*M+8*T)*(1+Real.log T)) := by positivity
  have hmodel' : ‖(∑i, z i*zZ N (α-c i))-
      zct c z b*zZ N (α-b)‖≤
        (∑i, ‖z i‖)*((T : ℝ)*L/N) := by
    apply hmodel.trans
    gcongr
  by_cases hbr : (b.den : ℝ)≤R
  · have hactual := zuW ε v t ht hv B hB hb b α T R hbr ha M N hM hlo hhi
    have he : ‖zdq ε v t b*zZ N (α-b)-
        zct c z b*zZ N (α-b)‖≤E := by
      rw [←Q96,Q36]
      exact (mul_le_mul (hcoef b hbr) (zuM N (α-b))
        (Qa _) hE).trans_eq (Q10 E)
    have hh := Q2f (zcH ε v M N α)
      (zdq ε v t b*zZ N (α-b))
      (zct c z b*zZ N (α-b))
    have hh' := Q2f (zcH ε v M N α)
      (zct c z b*zZ N (α-b))
      (∑i, z i*zZ N (α-c i))
    rw [norm_sub_rev (zct c z b*zZ N (α-b))] at hh'
    linarith
  · have hbL : L<b.den := by exact_mod_cast (lt_of_le_of_lt hRL (Q82 hbr))
    rw [zuS c z b L hc hbL,zero_mul,sub_zero] at hmodel'
    have hb8 : 8≤b.den := by exact_mod_cast (hR.trans (le_of_not_ge hbr))
    have ha' : |α-(b : ℝ)|≤1/(b.den : ℝ)^2 := by
      simpa only [Q84] using haRat
    have hact := zuV w θ α b T R (by linarith) hb8
      (le_of_not_ge hbr) hbT ha' M N
    have heq : zcH ε v M N α=
        ∑m∈range M, zX N α m*∑j, w j*zd (θ j*(m+1)) := by
      unfold zcH
      simp_rw [Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      rw [←mul_sum,show (m : ℝ)+1=((m+1 : ℕ) : ℝ) by simp,←hfourier,mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    rw [←heq] at hact
    have hh := Q2f (zcH ε v M N α)
      (0 : ℂ) (∑i, z i*zZ N (α-c i))
    simp only [sub_zero,zero_sub,norm_neg] at hh
    linarith
def zaY (L:ℕ):Finset ℚ :=
 ((univ:Finset (Fin L×Fin L)).image
  (fun v=>((v.1.val:ℚ)/(v.2.val+1)))).filter (fun b=>0≤b∧b<1∧b.den≤L)
lemma zcI (L : ℕ) (b : ℚ) :
    b∈zaY L ↔ 0≤b ∧ b<1 ∧ b.den≤L := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · rintro ⟨hb0,hb1,hden⟩
    apply mem_filter.mpr
    refine ⟨?_,hb0,hb1,hden⟩
    have hnum0 : 0≤b.num := Rat.num_nonneg.mpr hb0
    have hnum1 : b.num<(b.den : ℤ) := by
      have hd : (0 : ℚ)<b.den := Nat.cast_pos.mpr b.pos
      have h := (div_lt_one hd).mp ((Rat.num_div_den b).trans_lt hb1)
      exact_mod_cast h
    have hn : b.num.toNat<L := by omega
    have hd : b.den-1<L := by have := b.pos; omega
    apply mem_image.mpr
    refine ⟨(⟨b.num.toNat,hn⟩,⟨b.den-1,hd⟩),mem_univ _,?_⟩
    dsimp only
    rw [show ((b.den-1 : ℕ) : ℚ)+1=(b.den : ℚ) by
      rw [Q76 (by have := b.pos; omega : 1≤b.den),Q37]; ring]
    rw [← Q9,Int.toNat_of_nonneg hnum0,Rat.num_div_den]
lemma zuY (L:ℕ):(zaY L).card≤L^2:=by
 exact (card_filter_le _ _).trans ((card_image_le).trans_eq (by simp [sq]))
lemma zuZ {L:ℕ} (b:ℚ) (hb:b.den≤L) :
  Int.fract b∈zaY L:=by
 rw [zcI]
 exact ⟨Int.fract_nonneg b,Int.fract_lt_one b,by simpa only [Rat.den_intFract] using hb⟩
lemma zva {L:ℕ} (b c:ℚ) (hc:c∈zaY L) :
  (∃k:ℤ,b-c=(k:ℚ))↔Int.fract b=c:=by
 rw [← Int.fract_eq_fract]
 rw [(Int.fract_eq_self).mpr ⟨(zcI L c |>.mp hc).1,
  (zcI L c |>.mp hc).2.1⟩]
open scoped Classical
lemma zvb (L : ℕ) (f : ℚ → ℂ) (b : ℚ) :
    (∑c∈zaY L, if ∃k : ℤ, b-c=(k:ℚ) then f c else 0)=
      if b.den≤L then f (Int.fract b) else 0 := by
  classical
  have he : (∑c∈zaY L, if ∃k : ℤ, b-c=(k:ℚ) then f c else 0)=
      ∑c∈zaY L, if Int.fract b=c then f c else 0 := by
    apply sum_congr rfl
    intro c hc
    rw [zva b c hc]
    split_ifs <;> rfl
  rw [he]
  by_cases hb : b.den≤L
  · rw [if_pos hb,sum_eq_single (Int.fract b)]
    · simp
    · intro c _ hc; rw [if_neg (Q7e hc)]
    · exact fun h => False.elim (h (zuZ b hb))
  · rw [if_neg hb]
    apply sum_eq_zero
    intro c hc
    rw [if_neg]
    rintro rfl
    exact hb (by simpa only [Rat.den_intFract] using (zcI L (Int.fract b)).mp hc |>.2.2)
section ActualKernelCoefficient
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c:∀i,ZMod (p i))
lemma zkc (b : ℚ) (t : ℕ)
    (hpt : ∀i,p i∣t) (hbt : b.den∣t) :
    Function.Periodic (fun n => zbR p R c (n+1)*zd ((b:ℝ)*(n+1)^2)) t := by
  apply Q6f
  · intro n
    simpa only [Nat.add_assoc,Q9d,Qb5] using
      ztX p R c t hpt (n+1)
  · exact zgS b t hbt
def zed (b:ℚ):ℂ :=
 zC (fun n=>zbR p R c (n+1)*zd ((b:ℝ)*(n+1)^2))
  (b.den*∏i,p i)
lemma zkd (b : ℚ) (t : ℕ) (ht : 0<t)
    (hpt : ∀i,p i∣t) (hbt : b.den∣t) :
    zed p R c b =
      zC (fun n => zbR p R c (n+1)*zd ((b:ℝ)*(n+1)^2)) t := by
  apply zjP
  · exact (mul_pos b.pos (prod_pos (fun i _ => (Q8 : (p i).Prime).pos))).ne'
  · exact ht.ne'
  · exact zkc p R c b _
      (fun i => dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _) (Q6 _ _)
  · exact zkc p R c b t hpt hbt
def zaB (H:ℝ) (b:ℚ):ℂ :=
 if ((∏i∈zO p b.den\R,p i:ℕ):ℝ)≤H then zed p R c b else 0
lemma zeR (hinj:Function.Injective p) (b:ℚ)
  (hb:b.den∣∏i,zi b.den (p i)) (H:ℝ) (htwo:∀i,p i=2→i∈R) :
  zbY p hinj b hb R c H=zaB p R c H b:=by
 rw [ztY p R c hinj b hb H htwo]
 unfold zaB
 rw [zkd p R c b (∏i,zi b.den (p i))
  (prod_pos (fun i _=>zea (Q8:(p i).Prime)))
  (fun i=>(zas b.den (p i)).trans
   (dvd_prod_of_mem (fun i=>zi b.den (p i)) (mem_univ i))) hb]
lemma zvc (b:ℚ) (k:ℤ) (n:ℕ) :
  zd (((b+k:ℚ):ℝ)*(n:ℝ)^2)=zd ((b:ℝ)*(n:ℝ)^2):=by
 rw [show (((b+k:ℚ):ℝ)*(n:ℝ)^2)=(b:ℝ)*(n:ℝ)^2+((k*(n:ℤ)^2:ℤ):ℝ) by push_cast; ring]
 rw [zbA,zdo,Q10]
lemma zvd (b:ℚ) (k:ℤ) :
  zed p R c (b+k)=zed p R c b:=by
 unfold zed
 rw [Qa5]
 congr 1
 funext n
 have h:=zvc b k (n+1)
 simpa only [Q27,Q37] using congrArg (fun z=>zbR p R c (n+1)*z) h
lemma zve (H:ℝ) (b:ℚ) (k:ℤ) :
  zaB p R c H (b+k)=zaB p R c H b:=by
 simp only [zaB,Qa5,zvd]
lemma zvf (H:ℝ) (b:ℚ) :
  zaB p R c H (Int.fract b)=zaB p R c H b:=by
 have h:=zve p R c H (Int.fract b) (Int.floor b)
 rw [Int.fract_add_floor] at h
 exact h.symm
lemma zvg (hinj:Function.Injective p) (b:ℚ)
  (hb:b.den∣∏i,zi b.den (p i)) (H:ℝ) (htwo:∀i,p i=2→i∈R) :
  ‖zaB p R c H b‖≤1:=by
 rw [← zeR p R c hinj b hb H htwo]
 exact ztE p hinj b hb R c H
lemma zvh (hinj:Function.Injective p) (b:ℚ)
  (hb:b.den∣∏i,zi b.den (p i)) (H:ℝ) (htwo:∀i,p i=2→i∈R)
  (hc:∀i∈R,if p i=2 then c i=1 else c i≠0)
  (hden:zat p R*H<(b.den:ℝ)) :
  zaB p R c H b=0:=by
 rw [← zeR p R c hinj b hb H htwo]
 exact ztF p hinj b hb R c H htwo hc hden
lemma zvi (hinj : Function.Injective p) (L : ℕ) (H : ℝ)
    (hL : zat p R*H≤(L:ℝ)) (htwo : ∀i,p i=2 → i∈R)
    (hc : ∀i∈R,if p i=2 then c i=1 else c i≠0)
    (b : ℚ) (hb : b.den∣∏i,zi b.den (p i)) :
    zct (fun z : zaY L => z.val)
      (fun z => zaB p R c H z.val) b = zaB p R c H b := by
  classical
  unfold zct
  change (∑ z : zaY L, (fun x : ℚ => if ∃k : ℤ, b-x=(k:ℚ) then zaB p R c H x else 0) z.val) = _
  rw [Qa8 (zaY L) (fun x : ℚ => if ∃k : ℤ, b-x=(k:ℚ) then zaB p R c H x else 0), zvb]
  by_cases hden : b.den≤L
  · rw [if_pos hden,zvf]
  · rw [if_neg hden]
    symm
    apply zvh p R c hinj b hb H htwo hc
    exact hL.trans_lt (by exact_mod_cast (Q82 hden))
end ActualKernelCoefficient
lemma zeG {p:ℕ} [NeZero p] (a:ZMod p) :
  ZMod.stdAddChar a=zd ((a.val:ℝ)/p):=by
 rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
 change Complex.exp _=Complex.exp _
 congr 1
 push_cast
 ring
section ActualKernelTerms
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c:∀i,ZMod (p i))
def zcb (H:ℝ):Finset (Finset I) :=
 (univ:Finset I).powerset.filter (fun T=>((∏i∈T,p i:ℕ):ℝ)≤H)
def zcu (T:Finset I):ℂ:=(-1)^T.card
def zbH (T:Finset I) (n:ℕ):ℂ :=
 zbZ p R c n*zch p R T n
def zdr (T:Finset I):ℕ:=(∏i∈R,p i)*(∏i∈T,p i)
omit [Fintype I] [DecidableEq I] in
lemma zke (T:Finset I):0<zdr p R T :=
 mul_pos (prod_pos (fun i _=>(Q8:(p i).Prime).pos))
  (prod_pos (fun i _=>(Q8:(p i).Prime).pos))
omit [Fintype I] in
lemma zkf (T:Finset I) :
  Function.Periodic (zbH p R c T) (zdr p R T) :=
 ztP p R c T
omit [Fintype I] in
lemma zvj (T:Finset I) (n:ℕ) :
  ‖zbH p R c T n‖≤(∏i∈R,p i:ℕ):=by
 rw [zbH,Q36]
 exact (mul_le_mul (ztN p R c n) (ztO p R T n)
  (Qa _) (Q0 _)).trans_eq (Q10 _)
omit [Fintype I] [DecidableEq I] in
lemma zvk (T:Finset I):‖zcu T‖=1:=by
 simp only [zcu,norm_pow,norm_neg,norm_one,Q97]
lemma zgT (H:ℝ) (n:ℕ) :
  zca p R c H n=
   ∑T:zcb p H,zcu T.val*zbH p R c T.val n:=by
 change _=∑ T:zcb p H,(fun S:Finset I=>zcu S*zbH p R c S n) T.val
 rw [Qa8 (zcb p H) (fun S:Finset I=>zcu S*zbH p R c S n)]
 unfold zcb zcu zbH zca
 rw [sum_filter,mul_sum]
 apply sum_congr rfl
 intro T _
 split_ifs <;> ring
omit [Fintype I] in
lemma zvl (T : Finset I) (b : ℚ) (t : ℕ)
    (hpt : ∀i,p i∣t) (hbt : b.den∣t) :
    Function.Periodic (fun n => zbH p R c T (n+1)*zd ((b:ℝ)*(n+1)^2)) t := by
  have hw : Function.Periodic (zbH p R c T) t :=
    (zgQ p R c t (fun i _ => hpt i)).mul
      (zjT p R T t (fun i _ => hpt i))
  apply Q6f
  · intro n
    simpa only [Nat.add_assoc,Q9d,Qb5] using hw (n+1)
  · exact zgS b t hbt
omit [Fintype I] in
lemma zvm (T:Finset I) (b:ℚ) (t:ℕ) (ht:0<t)
  (hpt:∀i,p i∣t) (hbt:b.den∣t) :
  zC (fun n=>zbH p R c T (n+1)*zd ((b:ℝ)*(n+1)^2))
    (b.den*zdr p R T)=
   zC (fun n=>zbH p R c T (n+1)*zd ((b:ℝ)*(n+1)^2)) t:=by
 apply zjP
 · exact (mul_pos b.pos (zke p R T)).ne'
 · exact ht.ne'
 · exact zkb _ _ (zkf p R c T) b
 · exact zvl p R c T b t hpt hbt
lemma zvn (H:ℝ) (b:ℚ) (t:ℕ) (ht:0<t)
  (hpt:∀i,p i∣t) (hbt:b.den∣t) :
  zdq (fun T:zcb p H=>zcu T.val)
   (fun T=>zbH p R c T.val) (fun T=>zdr p R T.val) b=
   zC (fun n=>zca p R c H (n+1)*zd ((b:ℝ)*(n+1)^2)) t:=by
 unfold zdq
 simp_rw [zvm p R c _ b t ht hpt hbt,zgT,sum_mul]
 rw [ztH]
 apply sum_congr rfl
 intro T _
 rw [← ztI]
 congr 1
 funext n
 ring
lemma zvo (hinj:Function.Injective p) (H:ℝ) (hH:0<H)
  (htwo:∀i,p i=2→i∈R) (b:ℚ) (hb:b.den∣∏i,zi b.den (p i)) :
  ‖zdq (fun T:zcb p H=>zcu T.val)
   (fun T=>zbH p R c T.val) (fun T=>zdr p R T.val) b-
   zaB p R c H b‖≤2^64*H^(-(1:ℝ)/3):=by
 rw [zvn p R c H b (∏i,zi b.den (p i))
   (prod_pos (fun i _=>zea (Q8:(p i).Prime)))
   (fun i=>(zas b.den (p i)).trans
    (dvd_prod_of_mem (fun i=>zi b.den (p i)) (mem_univ i))) hb,
  ← zeR p R c hinj b hb H htwo]
 exact ztC p hinj b hb R c H hH htwo
lemma zvp (hinj:Function.Injective p) (H:ℝ) (hH:0≤H) :
  ∃ (q:ℕ) (_:NeZero q) (w:ZMod q→ℂ),
   (∀n,zca p R c H n=
    ∑a:ZMod q,w a*zd (((a.val:ℝ)/q)*n)) ∧
   (∑a:ZMod q,‖w a‖)≤(∏i∈R,p i:ℕ)*H:=by
 let q:ℕ:=∏i,p i
 have hq:0<q:=prod_pos (fun i _=>(Q8:(p i).Prime).pos)
 let hq':NeZero q:=⟨hq.ne'⟩
 have hpq (i:I):p i∣q:=dvd_prod_of_mem p (mem_univ i)
 obtain ⟨w,hw,hbound⟩:=ztV p R c q hpq hinj H hH
 refine ⟨q,hq',w,?_,hbound⟩
 intro n
 rw [← ztS p R c q hpq H n,hw]
 apply sum_congr rfl
 intro a _
 congr 1
 have he:=Q39 (ZMod.stdAddChar (N:=q)) n a
 simp only [Qc] at he
 rw [Q11 a _,he,zeG,←zdn,Q11]
omit [DecidableEq I] in
lemma zvq (hinj:Function.Injective p) (H:ℝ) (hH:0≤H) :
  (Fintype.card (zcb p H):ℝ)≤H:=by
 have hc:=zjS p (fun i=>(Q8:(p i).Prime)) hinj
  (zcb p H) ⌊H⌋₊ (fun T hT=>Nat.le_floor ((mem_filter.mp hT).2))
 rw [Q8e]
 exact (Nat.cast_le.mpr hc).trans (Q9c hH)
omit [DecidableEq I] in
lemma zvr (hinj:Function.Injective p) (H:ℝ) (hH:0≤H) :
  (∑T:zcb p H,‖zcu T.val‖*
   (2*(zdr p R T.val:ℝ)+1)*(∏i∈R,p i:ℕ))≤
   H*(2*(∏i∈R,p i:ℕ)*H+1)*(∏i∈R,p i:ℕ):=by
 calc
  _≤∑T:zcb p H,
    (2*(∏i∈R,p i:ℕ)*H+1)*(∏i∈R,p i:ℕ):=by
   apply sum_le_sum
   intro T _
   rw [zvk,Q2c,zdr,Q26]
   have ht:=(mem_filter.mp T.property).2
   apply mul_le_mul_of_nonneg_right _ (Q0 _)
   apply Q21 _ le_rfl
   rw [← Qd]
   exact mul_le_mul_of_nonneg_left ht (by positivity)
  _=(Fintype.card (zcb p H):ℝ)*
    ((2*(∏i∈R,p i:ℕ)*H+1)*(∏i∈R,p i:ℕ)):=by simp
  _≤_:=by
   have hc:=zvq p hinj H hH
   nlinarith [show 0≤(2*(∏i∈R,p i:ℕ)*H+1)*(∏i∈R,p i:ℕ) by positivity]
def zfC (H:ℝ) (M N:ℕ) (α:ℝ):ℂ :=
 ∑m∈range M,zX N α m*zca p R c H (m+1)
def zkg (H:ℝ) (L N:ℕ) (α:ℝ):ℂ :=
 ∑b:zaY L,zaB p R c H b.val*
  zZ N (α-b.val)
lemma zvs (H:ℝ) (M N:ℕ) (α:ℝ) :
  zcH (fun T:zcb p H=>zcu T.val)
   (fun T=>zbH p R c T.val) M N α=zfC p R c H M N α:=by
 unfold zcH zfC
 simp_rw [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro m _
 rw [zgT,mul_sum]
 apply sum_congr rfl
 intro T _
 ring
lemma zvt (hinj:Function.Injective p)
  (H:ℝ) (hH:0<H) (L T:ℕ) (X:ℝ)
  (hT:0<T) (hL:2*L≤T+1) (hX:8≤X) (hLX:(L:ℝ)≤X)
  (hmodel:(zat p R:ℝ)*H≤L)
  (hcover:∀b:ℚ,(b.den:ℝ)≤X→b.den∣∏i,zi b.den (p i))
  (htwo:∀i,p i=2→i∈R)
  (hc:∀i∈R,if p i=2 then c i=1 else c i≠0)
  (M N:ℕ) (hM:1≤M) (hlo:M^2≤N) (hhi:N<(M+1)^2) (α:ℝ) :
  ‖zfC p R c H M N α-zkg p R c H L N α‖≤
   2^64*H^(-(1:ℝ)/3)+
   (H*(2*(∏i∈R,p i:ℕ)*H+1)*(∏i∈R,p i:ℕ))*(4*X+8*Real.pi*N/((T:ℝ)+1))*M/N+
   ((∏i∈R,p i:ℕ)*H)*(4*(M:ℝ)/N)*Real.sqrt
    (5*M+32*(M:ℝ)^2/X+(64*M+8*T)*(1+Real.log T))+
   (L:ℝ)^2*((T:ℝ)*L/N):=by
 classical
 obtain ⟨q,hq,w,hw,hwn⟩:=zvp p R c hinj H hH.le
 let:NeZero q:=hq
 have hz:(∑b:zaY L,‖zaB p R c H b.val‖)≤(L:ℝ)^2:=by
  calc
   _≤∑b:zaY L,(1:ℝ):=by
    apply sum_le_sum
    intro b _
    exact zvg p R c hinj b.val
     (hcover b.val ((Nat.cast_le.mpr ((zcI L b.val).mp b.property).2.2).trans hLX)) H htwo
   _=((zaY L).card:ℝ):=by simp
   _≤_:=by exact_mod_cast zuY L
 have hf:=zuX
  (fun T:zcb p H=>zcu T.val)
  (fun T=>zbH p R c T.val) (fun T=>zdr p R T.val)
  (fun T=>zke p R T.val) (fun T=>zkf p R c T.val)
  (fun _=>((∏i∈R,p i:ℕ):ℝ)) (fun _=>Q0 _)
  (fun T m=>zvj p R c T.val m)
  (fun b:zaY L=>b.val) (fun b=>zaB p R c H b.val)
  L T X (2^64*H^(-(1:ℝ)/3)) hT hL
  (fun b=>((zcI L b.val).mp b.property).2.2) hX hLX (by positivity)
  (fun b hb=>by
   rw [zvi p R c hinj L H hmodel htwo hc b (hcover b hb)]
   exact zvo p R c hinj H hH htwo b (hcover b hb))
  w (fun a:ZMod q=>(a.val:ℝ)/q)
  (fun m=>by rw [← zgT,hw]) M N hM hlo hhi α
 rw [zvs] at hf
 apply hf.trans
 have hcost:=zvr p R hinj H hH.le
 have hX0:0≤X:=by linarith
 gcongr
end ActualKernelTerms
end SquareDifference
namespace SquareDifference
open Finset
def zan (q:ℕ) (a:ZMod q):ℚ:=(a.val:ℚ)/q
lemma zvu (q:ℕ) (a:ZMod q):0≤zan q a:=by
 unfold zan
 positivity
lemma zvv (q:ℕ) [NeZero q] (a:ZMod q):zan q a<1:=by
 unfold zan
 rw [div_lt_one (Nat.cast_pos.mpr (NeZero.pos q))]
 exact_mod_cast ZMod.val_lt a
lemma zdI (q:ℕ) (a:ZMod q):(zan q a).den∣q:=by
 have h:=Rat.den_dvd (a.val:ℤ) (q:ℤ)
 rw [Rat.divInt_eq_div] at h
 simp only [Q9] at h
 exact Int.natCast_dvd_natCast.mp h
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
open Finset
lemma zvw (q:ℕ) [NeZero q]:Function.Injective (zan q):=by
 intro a b h
 apply Qaa
 have hq:(q:ℚ)≠0:=Nat.cast_ne_zero.mpr (Q19 q)
 have he:=(div_left_inj' hq).mp h
 exact_mod_cast he
lemma zvx (q:ℕ) [NeZero q] (b:ℚ)
  (hb0:0≤b) (hb1:b<1) (hbd:b.den∣q) :
  ∃a:ZMod q,zan q a=b:=by
 let n:ℕ:=b.num.toNat*(q/b.den)
 have hnum:0≤b.num:=Rat.num_nonneg.mpr hb0
 have hqeq:b.den*(q/b.den)=q:=Nat.mul_div_cancel' hbd
 have hden0:(b.den:ℚ)≠0:=Nat.cast_ne_zero.mpr b.den_nz
 have hq0:(q:ℚ)≠0:=Nat.cast_ne_zero.mpr (Q19 q)
 have he:(n:ℚ)/q=b:=by
  dsimp only [n]
  rw [Q26,← Q9,Int.toNat_of_nonneg hnum]
  apply (div_eq_iff hq0).mpr
  conv_rhs=>rw [← Rat.num_div_den b]
  rw [Qa9]
  apply (eq_div_iff hden0).mpr
  have heq:(b.den:ℚ)*(q/b.den:ℕ)=q:=by exact_mod_cast hqeq
  calc
   _=(b.num:ℚ)*((b.den:ℚ)*(q/b.den:ℕ)):=by ring
   _=_:=by rw [heq]
 have hn:n<q:=by
  have:(n:ℚ)<q:=(div_lt_one (Nat.cast_pos.mpr (NeZero.pos q))).mp (he.trans_lt hb1)
  exact_mod_cast this
 refine ⟨(n:ZMod q),?_⟩
 unfold zan
 rw [ZMod.val_natCast_of_lt hn]
 exact he
def zgU (q:ℕ) [NeZero q]:Finset ℚ :=
 univ.image (zan q)
lemma zfD (q : ℕ) [NeZero q] (b : ℚ) :
    b∈zgU q ↔ 0≤b ∧ b<1 ∧ b.den∣q := by
  classical
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨zvu q a,zvv q a,zdI q a⟩
  · rintro ⟨h0,h1,hd⟩
    obtain ⟨a,ha⟩ := zvx q b h0 h1 hd
    exact mem_image.mpr ⟨a,mem_univ _,ha⟩
lemma zvy {E:Type*} [AddCommMonoid E] (q:ℕ) [NeZero q] (f:ℚ→E) :
  (∑b∈zgU q,f b)=∑a:ZMod q,f (zan q a):=by
 classical
 exact sum_image (fun _ _ _ _ h=>zvw q h)
end SquareDifference
namespace SquareDifference
open Finset
lemma zvz {E : Type*} [AddCommMonoid E] (q : ℕ) [NeZero q]
    (L : ℕ) (f : ℚ → E)
    (hf₁ : ∀b∈zaY L, f b≠0 → b.den∣q)
    (hf₂ : ∀b∈zgU q, f b≠0 → b.den≤L) :
    (∑b∈zaY L,f b)=∑a : ZMod q,f (zan q a) := by
  classical
  rw [← zvy]
  apply sum_congr_of_eq_on_inter
  · intro b hb hbg
    by_contra h
    exact hbg ((zfD q b).mpr ⟨((zcI L b).mp hb).1,
      ((zcI L b).mp hb).2.1,hf₁ b hb h⟩)
  · intro b hb hbg
    by_contra h
    exact hbg ((zcI L b).mpr ⟨((zfD q b).mp hb).1,
      ((zfD q b).mp hb).2.1,hf₂ b hb h⟩)
  · intro b hb hbg; rfl
lemma zvA {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    r∣ze p ↔ r=p := by
  unfold ze
  split_ifs with h
  · subst p
    constructor
    · intro hd
      have hd2 := hr.dvd_of_dvd_pow (show r∣2^3 by simpa using hd)
      exact ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hr.ne_one
    · rintro rfl; norm_num
  · exact (Nat.dvd_prime hp).trans (or_iff_right hr.ne_one)
section GridModel
variable {I:Type*} [Fintype I] [instDecidableEqI:DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
include hinj
omit [DecidableEq I] [∀i,Fact (p i).Prime] in
lemma zvB (q:ℕ) (hq:q≠0)
  (hs:∀r,r.Prime → r∣q → ∃i,p i=r):q∣∏i,zi q (p i):=by
 classical
 have h:=zjG q hq (univ.image p) (by
  intro r hr
  obtain ⟨i,hi⟩:=hs r (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp hr).2.1
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩)
 rwa [prod_image (fun _ _ _ _ h=>hinj h)] at h
omit hinj in
lemma zvC {I : Type*}
  [Fintype I]
  [DecidableEq I]
  (p : I → ℕ)
  [∀ (i : I), Fact (Nat.Prime (p i))]
  (hinj : Function.Injective p) (b : ℚ)
  (hb : b.den∣∏i,ze (p i)) :
  b.den∣∏i,zi b.den (p i) := by
 apply zvB p hinj b.den b.den_nz
 intro r hr hrd
 obtain ⟨i,_,hi⟩ := (zjQ (fun i => ze (p i)) univ r hr).mp (hrd.trans hb)
 exact ⟨i,((zvA (Q8 : (p i).Prime) hr).mp hi).symm⟩
variable (R:Finset I) (c:∀i,ZMod (p i))
omit hinj [∀i,Fact (p i).Prime] in
lemma zvD (B:Finset I) :
  zat p R*(∏i∈B\R,p i)∣∏i,ze (p i):=by
 have h₁:(∏i∈B\R,p i)∣∏i∈Rᶜ,ze (p i):=by
  apply (prod_dvd_prod_of_dvd _ _ (fun i _=>zcG (p i))).trans
  exact prod_dvd_prod_of_subset _ _ _ (by intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2)
 have h₂:=Nat.mul_dvd_mul_left (zat p R) h₁
 simpa only [zat,ze,prod_mul_prod_compl] using h₂
lemma zvE (b:ℚ)
  (hb:b.den∣∏i,zi b.den (p i)) (H:ℝ)
  (htwo:∀i,p i=2→i∈R)
  (hc:∀i∈R,if p i=2 then c i=1 else c i≠0)
  (hne:zaB p R c H b≠0) :
  b.den∣∏i,ze (p i):=by
 rw [←zeR p R c hinj b hb H htwo] at hne
 exact (zjM p hinj b hb R c H htwo hc hne).trans
  (zvD p R (zO p b.den))
omit hinj in
instance zAK:NeZero (∏i,ze (p i)) :=
 ⟨(prod_pos (fun i _=>zeP (Q8:(p i).Prime))).ne'⟩
end GridModel
end SquareDifference
namespace SquareDifference
open Finset
section SmallCoordinates
variable {I:Type*} [instFintypeI:Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
def zkh :
  ZMod (∏i,ze (p i)) ≃+* ∀i,ZMod (ze (p i)) :=
 ZMod.prodEquivPi _ (zec p (fun _=>Q8) hinj)
def zcX (b:ℚ)
  (hb:b.den∣∏i,ze (p i)) (i:I) :
  AddChar (ZMod (ze (p i))) ℂ :=
 zbp (((zaD b).compAddMonoidHom
  (ZMod.castHom hb (ZMod b.den)).toAddMonoidHom).compAddMonoidHom
   (zkh p hinj).symm.toAddMonoidHom) i
lemma zvF (b:ℚ)
  (hb:b.den∣∏i,ze (p i)) (i:I) (hi:¬p i∣b.den) :
  zcX p hinj b hb i=1:=by
 apply zjB
 have hc:=(Q8:(p i).Prime).coprime_iff_not_dvd.mpr hi
 unfold ze
 split_ifs with h2
 · simpa only [h2,show 2^3=8 by norm_num] using hc.pow_left 3
 · exact hc
lemma zvG (b:ℚ)
  (hb:b.den∣∏i,ze (p i)) (i:I)
  (h2:p i≠2) (hi:p i∣b.den) :
  (zcX p hinj b hb i).IsPrimitive:=by
 apply zjA _ hb _ _ (zeK b)
 simpa only [ze,if_neg h2] using hi
variable (R:Finset I) (c:∀i,ZMod (p i))
lemma zvH {I : Type*}
    [Fintype I]
    [DecidableEq I]
    (p : I → ℕ)
    [∀ (i : I), Fact (Nat.Prime (p i))]
    (R : Finset I)
    (c : (i : I) → ZMod (p i)) (htwo : ∀i,p i=2 → i∈R)
    (hc : ∀i∈R,p i=2 → c i=1) (i : I)
    (ψ : AddChar (ZMod (ze (p i))) ℂ) :
    (𝔼 x : ZMod (ze (p i)),
      zbq p (fun i => ze (p i))
        (fun i => zcG (p i)) R c i x*
      (1-zby p (fun i => ze (p i))
        (fun i => zcG (p i)) R i x)*ψ (x^2))=
      if i∈R then ψ (zbm (p i) (c i)) else zbl ψ := by
  classical
  by_cases hi : i∈R
  · simp only [zbq,zby,if_pos hi,sub_zero,Q10]
    exact ztZ (c i) (hc i hi) ψ
  · simp only [zbq,zby,if_neg hi,Q2c]
    simp_rw [Q96,Q2c,expect_sub_distrib]
    exact zjx (zcG (p i))
      (if_neg (fun h => hi (htwo i h))) ψ
lemma zvI (b : ℚ)
    (hb : b.den∣∏i,ze (p i))
    (htwo : ∀i,p i=2 → i∈R) (hc : ∀i∈R,p i=2 → c i=1) :
    zed p R c b=
      ∏i, if i∈R then zcX p hinj b hb i (zbm (p i) (c i))
        else zbl (zcX p hinj b hb i) := by
  classical
  trans zC
    (fun n => zbR p R c (n+1)*zd ((b:ℝ)*(n+1)^2))
    (∏i,ze (p i))
  · exact zkd p R c b _
      (NeZero.pos _) (fun i => (zcG (p i)).trans
        (dvd_prod_of_mem _ (mem_univ i))) hb
  · trans ∏i,(𝔼 x : ZMod (ze (p i)),
      zbq p (fun i => ze (p i))
        (fun i => zcG (p i)) R c i x*
      (1-zby p (fun i => ze (p i))
        (fun i => zcG (p i)) R i x)*
      zcX p hinj b hb i (x^2))
    · exact zub p (fun i => ze (p i))
        (fun i => zcG (p i)) R c (zkh p hinj) b hb
    · apply prod_congr rfl
      intro i _
      exact zvH p R c htwo hc i _
lemma zvJ (b:ℚ)
  (hb:b.den∣∏i,ze (p i)) (H:ℝ)
  (htwo:∀i,p i=2→i∈R) (hc:∀i∈R,p i=2→c i=1) :
  zaB p R c H b=
   if ((∏i∈zO p b.den\R,p i:ℕ):ℝ)≤H then
    ∏i,if i∈R then zcX p hinj b hb i (zbm (p i) (c i))
     else zbl (zcX p hinj b hb i)
   else 0:=by
 unfold zaB
 rw [zvI p hinj R c b hb htwo hc]
end SmallCoordinates
end SquareDifference
open Filter
open scoped Topology
namespace SquareDifference
lemma zds (n:ℝ) (hn:1≤n) {a b:ℝ} (h:a≤b):n^a≤n^b :=
 Q5 hn h
lemma zvK (n T:ℝ) (hn:1≤n) (hT:0<T)
  (hTn:T≤2*n^((7:ℝ)/8)) :
  1+Real.log T ≤18*n^((1:ℝ)/16):=by
 have hn0:0<n:=by linarith
 have hn1:1≤n^((1:ℝ)/16):=Q66 hn (by norm_num)
 have hlog:Real.log n≤16*n^((1:ℝ)/16):=by
  simpa [Q31,Q11] using Real.log_le_rpow_div hn0.le (show 0<(1:ℝ)/16 by norm_num)
 have hl2:Real.log 2≤1:=by
  simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
 have hh:=Real.log_le_log hT hTn
 rw [Real.log_mul (by norm_num) (Q5a hn0 _).ne',Real.log_rpow hn0] at hh
 nlinarith [Real.log_nonneg hn]
lemma zvL (n D H T M:ℝ) (hn:1≤n)
  (hD:1≤D) (hH:1≤H) (hDn:D≤n^((1:ℝ)/1000))
  (hHn:H≤n^((1:ℝ)/1000)) (hT:n^((7:ℝ)/8)≤T+1)
  (hM0:0≤M) (hM:M≤n^((1:ℝ)/2)) :
  H*(2*D*H+1)*D*(4*n^((1:ℝ)/8)+8*Real.pi*n/(T+1))*M/n
   ≤3*(4+8*Real.pi)*n^((4:ℝ)/1000-3/8):=by
 have hn0:0<n:=by linarith
 have hp:0<n^((7:ℝ)/8):=Q5a hn0 _
 have hT0:0<T+1:=hp.trans_le hT
 have hDH:1≤D*H:=by nlinarith
 have hcost:H*(2*D*H+1)*D≤3*(n^((1:ℝ)/1000))^4:=by
  calc
   _≤H*(3*D*H)*D:=by gcongr; nlinarith
   _=3*D^2*H^2:=by ring
   _≤3*(n^((1:ℝ)/1000))^2*(n^((1:ℝ)/1000))^2:=by gcongr
   _=_:=by ring
 have hdiv:n/(T+1)≤n^((1:ℝ)/8):=by
  calc
   _≤n/n^((7:ℝ)/8):=Q5e hn0.le hp hT
   _=n^(1:ℝ)/n^((7:ℝ)/8):=by rw [Q54]
   _=_:=by rw [← Q79 hn0]; norm_num
 have hfreq:4*n^((1:ℝ)/8)+8*Real.pi*n/(T+1) ≤(4+8*Real.pi)*n^((1:ℝ)/8):=by
  calc
   _=4*n^((1:ℝ)/8)+8*Real.pi*(n/(T+1)):=by ring
   _≤4*n^((1:ℝ)/8)+8*Real.pi*n^((1:ℝ)/8):=by gcongr
   _=_:=by ring
 calc
  _≤(3*(n^((1:ℝ)/1000))^4)*((4+8*Real.pi)*n^((1:ℝ)/8))*n^((1:ℝ)/2)/n:=by
   exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hcost hfreq (by positivity) (by positivity)) hM hM0
     (by positivity)) hn0.le
  _=3*(4+8*Real.pi)*((n^((1:ℝ)/1000))^4*n^((1:ℝ)/8)*n^((1:ℝ)/2)/n^(1:ℝ)):=by
   rw [Q54]; ring
  _=_:=by
   rw [← Q3f (n^((1:ℝ)/1000)),← Q49 hn0.le,
    ← Qf hn0,← Qf hn0,← Q79 hn0]
   norm_num
lemma zvM (n T M:ℝ) (hn:1≤n) (hT:0<T)
  (hTn:T≤2*n^((7:ℝ)/8)) (hM0:0≤M) (hM:M≤n^((1:ℝ)/2)) :
  Real.sqrt (5*M+32*M^2/n^((1:ℝ)/8)+(64*M+8*T)*(1+Real.log T))
   ≤39*n^((15:ℝ)/32):=by
 have hn0:0<n:=by linarith
 have hx:0<n^((1:ℝ)/8):=Q5a hn0 _
 have h17:n^((1:ℝ)/2)≤n^((7:ℝ)/8):=zds n hn (by norm_num)
 have h79:n^((7:ℝ)/8)≤n^((15:ℝ)/16):=zds n hn (by norm_num)
 have h19:M≤n^((15:ℝ)/16):=hM.trans (h17.trans h79)
 have hs:M^2/n^((1:ℝ)/8)≤n^((7:ℝ)/8):=by
  calc
   _≤(n^((1:ℝ)/2))^2/n^((1:ℝ)/8):=by gcongr
   _=_:=by rw [← Q3f,← Q49 hn0.le,← Q79 hn0]; norm_num
 have hlin:64*M+8*T≤80*n^((7:ℝ)/8):=by nlinarith [hM.trans h17]
 have hlog:=zvK n T hn hT hTn
 have hprod:(64*M+8*T)*(1+Real.log T)≤1440*n^((15:ℝ)/16):=by
  calc
   _≤(64*M+8*T)*(18*n^((1:ℝ)/16)):=by gcongr
   _≤(80*n^((7:ℝ)/8))*(18*n^((1:ℝ)/16)):=by gcongr
   _=_:=by rw [mul_mul_mul_comm,← Qf hn0]; norm_num
 have hinside:5*M+32*M^2/n^((1:ℝ)/8)+(64*M+8*T)*(1+Real.log T)
   ≤1477*n^((15:ℝ)/16):=by
  rw [show 32*M^2/n^((1:ℝ)/8)=32*(M^2/n^((1:ℝ)/8)) by ring]
  linarith [hs.trans h79]
 apply (Real.sqrt_le_left (by positivity)).mpr
 have heq:(39*n^((15:ℝ)/32))^2=1521*n^((15:ℝ)/16):=by
  rw [Q3c,← Q3f (n^((15:ℝ)/32)),← Q49 hn0.le]; norm_num
 rw [heq]
 exact hinside.trans (by gcongr; norm_num)
lemma zvN (n D H T M:ℝ) (hn:1≤n)
  (_:0≤D) (hH:0≤H) (hDn:D≤n^((1:ℝ)/1000))
  (hHn:H≤n^((1:ℝ)/1000)) (hT:0<T)
  (hTn:T≤2*n^((7:ℝ)/8)) (hM0:0≤M) (hM:M≤n^((1:ℝ)/2)) :
  (D*H)*(4*M/n)*Real.sqrt
   (5*M+32*M^2/n^((1:ℝ)/8)+(64*M+8*T)*(1+Real.log T))
   ≤156*n^((2:ℝ)/1000-1/32):=by
 have hn0:0<n:=by linarith
 have hs:=zvM n T M hn hT hTn hM0 hM
 calc
  _≤(n^((1:ℝ)/1000)*n^((1:ℝ)/1000))*(4*n^((1:ℝ)/2)/n)*
   (39*n^((15:ℝ)/32)):=by gcongr
  _=156*(n^((1:ℝ)/1000)*n^((1:ℝ)/1000)*n^((1:ℝ)/2)*n^((15:ℝ)/32)/n^(1:ℝ)):=by
   rw [Q54]; ring
  _=_:=by
   rw [← Qf hn0,← Qf hn0,← Qf hn0,← Q79 hn0]
   norm_num
lemma zvO (n D H T L:ℝ) (hn:1≤n)
  (_:0≤D) (hH:0≤H) (hDn:D≤n^((1:ℝ)/1000))
  (hHn:H≤n^((1:ℝ)/1000)) (hT:0≤T)
  (hTn:T≤2*n^((7:ℝ)/8)) (hL:0≤L) (hLD:L≤2*D*H) :
  L^2*(T*L/n)≤16*n^((6:ℝ)/1000-1/8):=by
 have hn0:0<n:=by linarith
 have hLn:L≤2*n^((1:ℝ)/1000)*n^((1:ℝ)/1000):=by calc
  _≤2*D*H:=hLD
  _≤_:=by gcongr
 calc
  _≤(2*n^((1:ℝ)/1000)*n^((1:ℝ)/1000))^2*
   ((2*n^((7:ℝ)/8))*(2*n^((1:ℝ)/1000)*n^((1:ℝ)/1000))/n):=by gcongr
  _=16*((n^((1:ℝ)/1000))^6*n^((7:ℝ)/8)/n^(1:ℝ)):=by rw [Q54]; ring
  _=_:=by
   rw [← Q3f (n^((1:ℝ)/1000)),← Q49 hn0.le,
    ← Qf hn0,← Q79 hn0]
   norm_num
lemma zvP (n D H T L M:ℝ) (hn:1≤n)
  (hD:1≤D) (hH:1≤H) (hDn:D≤n^((1:ℝ)/1000))
  (hHn:H≤n^((1:ℝ)/1000)) (hT:0<T) (hTlo:n^((7:ℝ)/8)≤T+1)
  (hTn:T≤2*n^((7:ℝ)/8)) (hL:0≤L) (hLD:L≤2*D*H)
  (hM0:0≤M) (hM:M≤n^((1:ℝ)/2)) :
  H*(2*D*H+1)*D*(4*n^((1:ℝ)/8)+8*Real.pi*n/(T+1))*M/n+
   (D*H)*(4*M/n)*Real.sqrt
    (5*M+32*M^2/n^((1:ℝ)/8)+(64*M+8*T)*(1+Real.log T))+
   L^2*(T*L/n)≤(3*(4+8*Real.pi)+156+16)*H^(-(1:ℝ)/3):=by
 have hn0:0<n:=by linarith
 have hD0:0≤D:=by linarith
 have hH0:0<H:=by linarith
 have hh:n^(-(1:ℝ)/3000)≤H^(-(1:ℝ)/3):=by
  have hpow:=Q3e hH0 hHn (show -(1:ℝ)/3≤0 by norm_num)
  rw [← Q49 hn0.le] at hpow
  norm_num at hpow ⊢
  exact hpow
 have h1:=zvL n D H T M hn hD hH hDn hHn hTlo hM0 hM
 have h2:=zvN n D H T M hn hD0 hH0.le hDn hHn hT hTn hM0 hM
 have h3:=zvO n D H T L hn hD0 hH0.le hDn hHn hT.le hTn hL hLD
 have he1:n^((4:ℝ)/1000-3/8)≤H^(-(1:ℝ)/3) :=
  (zds n hn (by norm_num:(4:ℝ)/1000-3/8≤ -1/3000)).trans hh
 have he2:n^((2:ℝ)/1000-1/32)≤H^(-(1:ℝ)/3) :=
  (zds n hn (by norm_num:(2:ℝ)/1000-1/32≤ -1/3000)).trans hh
 have he3:n^((6:ℝ)/1000-1/8)≤H^(-(1:ℝ)/3) :=
  (zds n hn (by norm_num:(6:ℝ)/1000-1/8≤ -1/3000)).trans hh
 have hfirst:3*(4+8*Real.pi)*n^((4:ℝ)/1000-3/8)≤3*(4+8*Real.pi)*H^(-(1:ℝ)/3):=by gcongr
 linarith
lemma zvQ (n D H : ℝ) (hn : 1≤n)
    (hD : 1≤D) (hH : 1≤H) (hDn : D≤n^((1:ℝ)/1000))
    (hHn : H≤n^((1:ℝ)/1000)) (hlarge : 8≤n^((1:ℝ)/16)) :
    let L := ⌈D*H⌉₊
    let T := ⌈n^((7:ℝ)/8)⌉₊
    0<T ∧ 2*L≤T+1 ∧ 8≤n^((1:ℝ)/8) ∧ (L:ℝ)≤n^((1:ℝ)/8) ∧
      D*H≤L ∧ n^((7:ℝ)/8)≤(T:ℝ)+1 ∧ (T:ℝ)≤2*n^((7:ℝ)/8) ∧ (L:ℝ)≤2*D*H := by
  dsimp only
  have hn0 : 0<n := by linarith
  have hDH : 1≤D*H := by nlinarith
  have hDH0 : 0≤D*H := by linarith
  have hL : (⌈D*H⌉₊:ℝ)≤2*D*H := by
    have h := Qa7 hDH0
    nlinarith
  have hm : D*H≤n^((2:ℝ)/1000) := by
    calc
      _ ≤ n^((1:ℝ)/1000)*n^((1:ℝ)/1000) := by gcongr
      _ = _ := by rw [← Qf hn0]; norm_num
  have hLX : 2*D*H≤n^((1:ℝ)/8) := by
    calc
      _ = 2*(D*H) := by ring
      _ ≤ n^((1:ℝ)/16)*n^((2:ℝ)/1000) := mul_le_mul (by linarith) hm hDH0 (by positivity)
      _ = n^((1:ℝ)/16+2/1000) := (Qf hn0 _ _).symm
      _ ≤ _ := zds n hn (by norm_num)
  have hLT : 2*(⌈D*H⌉₊:ℝ)≤n^((7:ℝ)/8) := by
    calc
      _ ≤ 4*(D*H) := by linarith
      _ ≤ n^((1:ℝ)/16)*n^((2:ℝ)/1000) := mul_le_mul (by linarith) hm hDH0 (by positivity)
      _ = n^((1:ℝ)/16+2/1000) := (Qf hn0 _ _).symm
      _ ≤ _ := zds n hn (by norm_num)
  have hT : (⌈n^((7:ℝ)/8)⌉₊:ℝ)≤2*n^((7:ℝ)/8) := by
    have h := Qa7 (Qb hn0.le ((7:ℝ)/8))
    have h1 := Q66 hn (by norm_num : 0≤(7:ℝ)/8)
    linarith
  refine ⟨Nat.ceil_pos.mpr (Q5a hn0 _),?_,?_,hL.trans hLX,
    Q94 _,?_,hT,hL⟩
  · have h := hLT.trans (Q94 (n^((7:ℝ)/8)))
    have : 2*⌈D*H⌉₊≤⌈n^((7:ℝ)/8)⌉₊ := by exact_mod_cast h
    omega
  · exact hlarge.trans (zds n hn (by norm_num))
  · exact (Q94 _).trans (Q43 (by norm_num))
lemma zvR (N:ℕ) (hN:1≤N) :
  1≤N.sqrt∧N.sqrt^2≤N∧N<(N.sqrt+1)^2∧(N.sqrt:ℝ)≤(N:ℝ)^((1:ℝ)/2):=by
 refine ⟨Nat.sqrt_pos.mpr (by omega),Nat.sqrt_le' N,Nat.lt_succ_sqrt' N,?_⟩
 rw [← Q85]
 apply (Real.le_sqrt (Q0 _) (Q0 _)).mpr
 exact_mod_cast Nat.sqrt_le' N
end SquareDifference
namespace SquareDifference
open Finset
section UniformFinal
variable {I:Type*} [instFintypeI:Fintype I] [instDecidableEqI:DecidableEq I]
 (p:I→ℕ) [instFactNatPrimepi:∀i,Fact (p i).Prime]
 (R:Finset I) (c:∀i,ZMod (p i))
lemma zvS {I:Type*}
  [Fintype I]
  [DecidableEq I]
  (p:I→ℕ)
  [∀ (i:I),Fact (Nat.Prime (p i))]
  (R:Finset I):(∏i∈R,p i)≤zat p R:=by
 apply Finset.prod_le_prod'
 intro i _
 split_ifs with h
 · omega
 · exact le_rfl
def zaE:ℝ:=2^64+3*(4+8*Real.pi)+156+16
lemma zvT (hinj:Function.Injective p)
  (H:ℝ) (hH:1≤H) (N:ℕ) (hN:1≤N)
  (hD:(zat p R:ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:H≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀b:ℚ,(b.den:ℝ)≤(N:ℝ)^((1:ℝ)/8) →
   b.den∣∏i,zi b.den (p i))
  (htwo:∀i,p i=2→i∈R)
  (hc:∀i∈R,if p i=2 then c i=1 else c i≠0) (α:ℝ) :
  ‖zfC p R c H N.sqrt N α-
   zkg p R c H ⌈(zat p R:ℝ)*H⌉₊ N α‖≤
   zaE*H^(-(1:ℝ)/3):=by
 let D:ℝ:=zat p R
 have hD1:1≤D:=by
  dsimp [D]
  exact_mod_cast zgP p R
 have hn:1≤(N:ℝ):=by exact_mod_cast hN
 obtain ⟨hT,hLT,hX,hLX,hmodel,hTlo,hThi,hLD⟩ :=
  zvQ (N:ℝ) D H hn hD1 hH hD hHn hlarge
 obtain ⟨hM,hlo,hhi,hMn⟩:=zvR N hN
 have hk:=zvt p R c hinj H (by linarith) _ _ _
  hT hLT hX hLX hmodel hcover htwo hc _ N hM hlo hhi α
 have hroot:((∏i∈R,p i:ℕ):ℝ)≤D:=by
  dsimp [D]
  exact_mod_cast zvS p R
 have hT0:0<(⌈(N:ℝ)^((7:ℝ)/8)⌉₊:ℝ):=by exact_mod_cast hT
 have hn0:0<(N:ℝ):=by linarith
 have hX0:0≤(N:ℝ)^((1:ℝ)/8):=by positivity
 have hnorm:=zvP (N:ℝ) D H _ _ N.sqrt hn hD1 hH hD hHn hT0
  hTlo hThi (Q0 _) hLD (Q0 _) hMn
 have hmono :
   H*(2*(∏i∈R,p i:ℕ)*H+1)*(∏i∈R,p i:ℕ)*
    (4*(N:ℝ)^((1:ℝ)/8)+8*Real.pi*N/((⌈(N:ℝ)^((7:ℝ)/8)⌉₊:ℝ)+1))*N.sqrt/N+
   ((∏i∈R,p i:ℕ)*H)*(4*(N.sqrt:ℝ)/N)*Real.sqrt
    (5*N.sqrt+32*(N.sqrt:ℝ)^2/(N:ℝ)^((1:ℝ)/8)+
     (64*N.sqrt+8*⌈(N:ℝ)^((7:ℝ)/8)⌉₊)*(1+Real.log ⌈(N:ℝ)^((7:ℝ)/8)⌉₊))+
   (⌈D*H⌉₊:ℝ)^2*((⌈(N:ℝ)^((7:ℝ)/8)⌉₊:ℝ)*⌈D*H⌉₊/N)≤
    (3*(4+8*Real.pi)+156+16)*H^(-(1:ℝ)/3):=by
  apply Q65 _ hnorm
  gcongr
 calc
  _≤_:=hk
  _≤zaE*H^(-(1:ℝ)/3):=by
   unfold zaE
   linarith
end UniformFinal
end SquareDifference
open Finset Complex
open scoped BigOperators ComplexConjugate
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace SquareDifference
section CyclicFourier
variable {q:ℕ} [NeZero q]
def zR (a x:ZMod q):ℂ:=ZMod.stdAddChar (a*x)
lemma zki (a x y:ZMod q) :
  zR a (x-y)=zR a x*conj (zR a y):=by
 simp only [zR,Q8c]
 simp only [Q2b,Q4,Q1a]
lemma zvU (a x:ZMod q):zR (-a) x=conj (zR a x):=by
 simp only [zR,neg_mul,Q1a]
lemma zvV (a x:ZMod q):zR a x=zR x a:=by
 simp only [zR,Q11]
lemma zkj (a:ZMod q) :
  (𝔼 x,zR a x)=if a=0 then 1 else 0:=by
 classical
 rw [expect_eq_sum_div_card]
 simp only [zR,Q11 a]
 rw [Q28 _ (Q13 q)]
 simp only [card_univ, Q1b]
 split_ifs <;> simp_all
lemma zvW (a b:ZMod q) :
  (𝔼 x,zR a x*conj (zR b x))=if a=b then 1 else 0:=by
 classical
 have he x:zR (a-b) x=zR a x*conj (zR b x):=by
  simp only [zR,Q96]
  simp only [Q2b,Q4,Q1a]
 simp_rw [← he]
 rw [zkj]
 simp only [Q71]
def zee (c:ZMod q→ℂ) (x:ZMod q):ℂ :=
 ∑a,c a*zR a x
def zaS (f:ZMod q→ℂ) (a:ZMod q):ℂ :=
 𝔼 x,f x*conj (zR a x)
lemma zvX (c:ZMod q→ℂ) :
  (𝔼 x,‖zee c x‖^2)=∑a,‖c a‖^2:=by
 classical
 have he:(𝔼 x,zee c x*conj (zee c x))=
   ∑a,c a*conj (c a):=by
  simp only [zee,Q98,sum_mul,mul_sum,map_mul]
  rw [expect_sum_comm]
  apply sum_congr rfl; intro a _
  rw [expect_sum_comm]
  have he a b x:c a*zR a x*(conj (c b)*conj (zR b x))=
    c a*conj (c b)*(zR a x*conj (zR b x)):=by ring
  simp only [he,← mul_expect,zvW]
  simp
 apply Complex.ofReal_injective
 simpa only [Q4c,← Q80,← Q57,
  ← Complex.ofReal_expect] using he
lemma zkk (f:ZMod q→ℂ) (z:ZMod q) :
  zee (zaS f) z=f z:=by
 classical
 unfold zee zaS
 simp_rw [Finset.expect_mul]
 rw [← expect_sum_comm]
 have he x:(∑a,f x*conj (zR a x)*zR a z)=
   f x*q*(if z=x then 1 else 0):=by
  simp_rw [Qd,Q11 (conj _),← zki]
  rw [← mul_sum]
  have hs:=zkj (z-x)
  simp_rw [zvV _ (z-x)]
  rw [expect_eq_sum_div_card] at hs
  have hc:(Fintype.card (ZMod q):ℂ)≠0 :=
   Nat.cast_ne_zero.mpr Q14
  have hs':=(div_eq_iff hc).mp hs
  rw [hs']
  simp only [Q71,Q1b]
  ring
 simp only [he,expect_eq_sum_div_card,mul_ite,Q10,mul_zero,
  sum_ite_eq,mem_univ,Q25,card_univ,Q1b]
 exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Q19 q))
lemma zkl (f:ZMod q→ℂ) :
  (∑a,‖zaS f a‖^2)=𝔼 x,‖f x‖^2:=by
 rw [← zvX]
 simp only [zkk]
lemma zvY (f:ZMod q→ℂ) (a:ZMod q) :
  zaS f (-a)=𝔼 x,f x*zR a x:=by
 simp only [zaS,zvU,Complex.conj_conj]
lemma zvZ (F G k:ZMod q→ℂ) :
  (𝔼 x,𝔼 y,F x*G y*k (y-x))=
   ∑a,zaS k a*zaS F a*zaS G (-a):=by
 have hk z:k z=∑a,zaS k a*zR a z :=
  (zkk k z).symm
 simp_rw [hk,mul_sum,zki,expect_sum_comm]
 apply sum_congr rfl
 intro a _
 have he x y:F x*G y*(zaS k a*(zR a y*conj (zR a x)))=
   zaS k a*(F x*conj (zR a x))*(G y*zR a y):=by ring
 simp_rw [he,← mul_expect,← expect_mul]
 rw [zvY,← mul_expect]
 rfl
lemma zwa (F G k:ZMod q→ℂ)
  (δ:ℝ) (hδ:0≤δ) (hk:∀a,‖zaS k a‖≤δ) :
  ‖𝔼 x,𝔼 y,F x*G y*k (y-x)‖≤
   δ*Real.sqrt (𝔼 x,‖F x‖^2)*Real.sqrt (𝔼 x,‖G x‖^2):=by
 rw [zvZ]
 calc
  _≤∑a,‖zaS k a*zaS F a*zaS G (-a)‖:=Q1e _ _
  _≤δ*∑a,‖zaS F a‖*‖zaS G (-a)‖:=by
   rw [mul_sum]
   apply sum_le_sum
   intro a _
   simp only [Q36]
   rw [← Qd]
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hk a) (Qa _)) (Qa _)
  _≤δ*(Real.sqrt (∑a,‖zaS F a‖^2)*
    Real.sqrt (∑a,‖zaS G (-a)‖^2)) :=
   mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hδ
  _=_:=by
   have hs:(∑a,‖zaS G (-a)‖^2)=∑a,‖zaS G a‖^2 :=
    Q22 (Equiv.neg (ZMod q)) _ _ (fun a=>rfl)
   rw [hs,zkl,zkl]
   ring
lemma zwb (F G k:ZMod q→ℂ)
  (δ:ℝ) (hδ:0≤δ) (hk:∀a,‖∑x,k x*conj (zR a x)‖≤δ) :
  ‖∑x,∑y,F x*G y*k (y-x)‖≤
   δ*Real.sqrt (∑x,‖F x‖^2)*Real.sqrt (∑x,‖G x‖^2):=by
 have hq:0<(q:ℝ):=Nat.cast_pos.mpr (NeZero.pos q)
 have hq':(q:ℂ)≠0:=Nat.cast_ne_zero.mpr (Q19 q)
 have hf (a:ZMod q):‖zaS k a‖≤δ/q:=by
  simp only [zaS,expect_eq_sum_div_card,card_univ,Q1b,Q8b,
   Q3b]
  exact div_le_div_of_nonneg_right (hk a) hq.le
 have h:=zwa F G k (δ/q) (Q58 hδ hq.le) hf
 have he:(𝔼 x,𝔼 y,F x*G y*k (y-x))=
   (∑x,∑y,F x*G y*k (y-x))/(q:ℂ)^2:=by
  simp only [expect_eq_sum_div_card,card_univ,Q1b,← sum_div]
  field_simp
 rw [he,Q8b,norm_pow,Q3b] at h
 simp only [expect_eq_sum_div_card,card_univ,Q1b] at h
 simp only [Real.sqrt_div' _ hq.le] at h
 have hs:Real.sqrt (q:ℝ)*Real.sqrt q=q:=Qab hq.le
 have hs0:0<Real.sqrt (q:ℝ):=Real.sqrt_pos.mpr hq
 have hr:δ/q*(Real.sqrt (∑x,‖F x‖^2)/Real.sqrt q)*
   (Real.sqrt (∑x,‖G x‖^2)/Real.sqrt q)=
   (δ*Real.sqrt (∑x,‖F x‖^2)*Real.sqrt (∑x,‖G x‖^2))/q^2:=by
  field_simp
  rw [Q30 hq.le]
  ring
 rw [hr] at h
 exact (div_le_div_iff_of_pos_right (Q89 hq)).mp h
lemma zwc (F G k:ZMod q→ℂ)
  (N:ℝ) (hN:0<N) (δ:ℝ) (hδ:0≤δ)
  (hk:∀a,‖∑x,k x*conj (zR a x)‖≤δ)
  (hF:(∑x,‖F x‖^2)≤N) (hG:(∑x,‖G x‖^2)≤N) :
  ‖((∑x,∑y,F x*G y*k (y-x)):ℂ)/N‖≤δ:=by
 rw [Q8b,Q1d,Q17,abs_of_pos hN]
 apply (Q46 hN).mpr
 calc
  _≤δ*Real.sqrt (∑x,‖F x‖^2)*Real.sqrt (∑x,‖G x‖^2) :=
   zwb F G k δ hδ hk
  _≤δ*Real.sqrt N*Real.sqrt N:=by gcongr
  _=δ*N:=by rw [Qd,Qab hN.le]
end CyclicFourier
end SquareDifference
namespace SquareDifference
open Finset
lemma zkm {q:ℕ} [NeZero q] (a:ZMod q) (n:ℕ) :
  zR a (n:ZMod q)=zd (((a.val:ℝ)/q)*n):=by
 have hs:=Q39 (ZMod.stdAddChar (N:=q)) n a
 simp only [Qc] at hs
 rw [zR,Q11 a _,hs,zeG,← zdn,Q11]
section SequenceKernel
variable {q:ℕ} [instNeZeroq:NeZero q]
def zcc {T:Type*} (s:Finset T) (shift:T→ZMod q)
 (w:T→ℂ) (z:ZMod q):ℂ:=∑t∈s,if shift t=z then w t else 0
lemma zkn {T:Type*} (s:Finset T) (shift:T→ZMod q)
  (w:T→ℂ) (a:ZMod q) :
  (∑z,zcc s shift w z*conj (zR a z))=
   ∑t∈s,w t*conj (zR a (shift t)):=by
 classical
 simp only [zcc,sum_mul]
 rw [sum_comm]
 apply sum_congr rfl; intro t ht
 simp only [Qa4,zero_mul]
 simp
lemma zwd {q : ℕ}
    [NeZero q] {T : Type*} (s : Finset T) (shift : T → ZMod q)
    (w : T → ℂ) (hinj : Set.InjOn shift s) (t : T) (ht : t∈s) :
    zcc s shift w (shift t)=w t := by
  classical
  unfold zcc
  rw [sum_eq_single t]
  · simp
  · intro u hu hut
    exact if_neg (fun h => hut (hinj hu ht h))
  · exact fun hh => (hh ht).elim
lemma zwe {T:Type*} (s:Finset T) (shift:T→ZMod q)
  (w:T→ℂ) (F G:ZMod q→ℂ)
  (hz:∀x y t,t∈s→shift t=y-x→F x*G y=0) :
  (∑x,∑y,F x*G y*zcc s shift w (y-x))=0:=by
 classical
 apply sum_eq_zero; intro x _
 apply sum_eq_zero; intro y _
 rw [zcc,mul_sum]
 apply sum_eq_zero; intro t ht
 split_ifs with h
 · rw [hz x y t ht h,zero_mul]
 · exact mul_zero _
lemma zwf {q:ℕ}
  [NeZero q] (N:ℕ) (hN:N<q) :
  Set.InjOn (fun n:ℕ=>((n+1:ℕ):ZMod q)) (range N):=by
 intro n hn m hm he
 have hn':n+1<q:=lt_of_le_of_lt (by simpa using Q40 (mem_range.mp hn)) hN
 have hm':m+1<q:=lt_of_le_of_lt (by simpa using Q40 (mem_range.mp hm)) hN
 have h:=congrArg ZMod.val he
 simp only [Q72,Q33 hn',Q33 hm'] at h
 omega
lemma zwg (N:ℕ) (hN:N<q) (w:ℕ→ℂ) (z:ZMod q)
  (hz:1≤z.val∧z.val≤N) :
  zcc (range N) (fun n=>((n+1:ℕ):ZMod q)) w z=w (z.val-1):=by
 have hh:((z.val-1+1:ℕ):ZMod q)=z:=by
  rw [Q56 hz.1,Q3]
 rw [← hh]
 have hn:z.val-1∈range N:=mem_range.mpr (by omega)
 convert zwd (range N) _ w (zwf N hN) _ hn using 1
 rw [hh]
end SequenceKernel
end SquareDifference
namespace SquareDifference
open Finset
section OrderedModel
variable {q:ℕ} [NeZero q]
def zbr (N:ℕ) (F:ZMod q→ℂ) (α:ℝ):ℂ :=
 (N:ℂ)⁻¹*∑x,F x*zd (-(x.val:ℝ)*α)
def zef {B:Type*} [Fintype B]
  (N:ℕ) (β:B→ℝ) (c:B→ℂ) (n:ℕ):ℂ :=
 (N:ℂ)⁻¹*∑b,c b*zd (-β b*((n:ℝ)+1))
lemma zwh {B : Type*} [Fintype B]
    (N : ℕ) (hN : N<q) (β : B → ℝ) (c : B → ℂ) (F G : ZMod q → ℂ)
    (hord : ∀x y, F x*G y≠0 → x.val<y.val ∧ y.val≤N) :
    ((∑x, ∑y, F x*G y*zcc (range N) (fun n => ((n+1:ℕ):ZMod q))
      (zef N β c) (y-x)) : ℂ)/N=
      ∑b, c b*zbr N F (-β b)*zbr N G (β b) := by
  classical
  have he (x y : ZMod q) : F x*G y*zcc (range N)
      (fun n => ((n+1:ℕ):ZMod q)) (zef N β c) (y-x)=
      (N:ℂ)⁻¹*∑b, c b*(F x*zd (-(x.val:ℝ)*(-β b)))*
        (G y*zd (-(y.val:ℝ)*β b)) := by
    by_cases hz : F x*G y=0
    · rw [hz,zero_mul]
      symm
      rw [mul_eq_zero]
      refine Or.inr (sum_eq_zero (fun b _ => ?_))
      calc
        _ = c b*(F x*G y)*(zd (-(x.val:ℝ)*(-β b))*zd (-(y.val:ℝ)*β b)) := by ring
        _ = 0 := by rw [hz]; ring
    · obtain ⟨hxy,hy⟩ := hord x y hz
      have hval : (y-x).val=y.val-x.val := ZMod.val_sub (le_of_lt hxy)
      rw [zwg N hN _ _ (by rw [hval]; omega),zef]
      have hv : (((y-x).val-1:ℕ):ℝ)+1=(y.val:ℝ)-(x.val:ℝ) := by
        rw [hval,Q76 (by omega),Q76 (by omega)]
        norm_num
      rw [hv]
      simp only [mul_sum]
      apply sum_congr rfl
      intro b _
      have hp : zd (-β b*((y.val:ℝ)-(x.val:ℝ)))=
          zd (-(x.val:ℝ)*(-β b))*zd (-(y.val:ℝ)*β b) := by
        rw [← zbA]
        congr 1
        ring
      rw [hp]
      ring
  have hswap : (∑x, ∑y, ∑b, c b*(F x*zd (-(x.val:ℝ)*(-β b)))*
      (G y*zd (-(y.val:ℝ)*β b)))=
      ∑b, ∑x, ∑y, c b*(F x*zd (-(x.val:ℝ)*(-β b)))*
        (G y*zd (-(y.val:ℝ)*β b)) := by
    have hh (x : ZMod q) : (∑y, ∑b, c b*(F x*zd (-(x.val:ℝ)*(-β b)))*
        (G y*zd (-(y.val:ℝ)*β b)))=
        ∑b, ∑y, c b*(F x*zd (-(x.val:ℝ)*(-β b)))*
          (G y*zd (-(y.val:ℝ)*β b)) := sum_comm
    simp_rw [hh]
    exact sum_comm
  simp_rw [he]
  simp only [← mul_sum]
  rw [hswap]
  simp only [← mul_sum,← sum_mul]
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro b _
  unfold zbr
  ring
end OrderedModel
end SquareDifference
namespace SquareDifference
open Finset
section KernelTransforms
variable {q:ℕ} [NeZero q]
lemma zwi (M N:ℕ) (w:ℕ→ℂ) (a:ZMod q) :
  (∑z,zcc (range M) (fun m=>(((m+1)^2:ℕ):ZMod q))
   (fun m=>(2*((m:ℝ)+1)/(N:ℝ):ℝ)•w (m+1)) z*conj (zR a z))=
   ∑m∈range M,zX N (-(a.val:ℝ)/q) m*w (m+1):=by
 rw [zkn]
 apply sum_congr rfl
 intro m hm
 rw [zkm,← zcU]
 have he:-((a.val:ℝ)/q*((((m+1)^2:ℕ):ℝ)))=
   (-(a.val:ℝ)/q)*((m:ℝ)+1)^2:=by push_cast; ring
 rw [he]
 simp only [zX,Qb6]
 ring
lemma zwj {B:Type*} [Fintype B]
  (N:ℕ) (β:B→ℝ) (c:B→ℂ) (a:ZMod q) :
  (∑z,zcc (range N) (fun n=>((n+1:ℕ):ZMod q))
   (zef N β c) z*conj (zR a z))=
   ∑b,c b*zZ N (-(a.val:ℝ)/q-β b):=by
 rw [zkn]
 simp only [zef,zkm,← zcU,mul_sum,sum_mul]
 rw [sum_comm]
 apply sum_congr rfl
 intro b _
 unfold zZ
 simp only [Qb6,Complex.ofReal_inv,Q18,mul_sum]
 apply sum_congr rfl
 intro n hn
 have he:zd (-β b*((n:ℝ)+1))*zd (-((a.val:ℝ)/q*((n+1:ℕ):ℝ)))=
   zd ((-(a.val:ℝ)/q-β b)*((n:ℝ)+1)):=by
  rw [← zbA]
  congr 1
  push_cast
  ring
 calc
  _=c b*((N:ℂ)⁻¹*(zd (-β b*((n:ℝ)+1))*
    zd (-((a.val:ℝ)/q*((n+1:ℕ):ℝ))))):=by ring
  _=_:=by rw [he]
lemma zwk {B:Type*} [Fintype B]
  (M N:ℕ) (hN:0<N) (hq:N<q) (w:ℕ→ℂ)
  (β:B→ℝ) (c:B→ℂ) (δ:ℝ) (hδ:0≤δ)
  (hkernel:∀α:ℝ,
   ‖(∑m∈range M,zX N α m*w (m+1))-
    ∑b,c b*zZ N (α-β b)‖≤δ)
  (F G:ZMod q→ℂ)
  (hF:(∑x,‖F x‖^2)≤N) (hG:(∑x,‖G x‖^2)≤N)
  (hord:∀x y,F x*G y≠0→x.val<y.val∧y.val≤N)
  (hsquare:∀x y m,m∈range M→(((m+1)^2:ℕ):ZMod q)=y-x→F x*G y=0) :
  ‖∑b,c b*zbr N F (-β b)*zbr N G (β b)‖≤δ:=by
 let k₁:ZMod q→ℂ:=zcc (range M) (fun m=>(((m+1)^2:ℕ):ZMod q))
  (fun m=>(2*((m:ℝ)+1)/(N:ℝ):ℝ)•w (m+1))
 let k₂:ZMod q→ℂ:=zcc (range N) (fun n=>((n+1:ℕ):ZMod q))
  (zef N β c)
 have hk:∀a,‖∑z,(k₁ z-k₂ z)*conj (zR a z)‖≤δ:=by
  intro a
  simp only [Q96,sum_sub_distrib]
  rw [show (∑z,k₁ z*conj (zR a z))=
   ∑m∈range M,zX N (-(a.val:ℝ)/q) m*w (m+1) from
   zwi M N w a]
  rw [show (∑z,k₂ z*conj (zR a z))=
   ∑b,c b*zZ N (-(a.val:ℝ)/q-β b) from
   zwj N β c a]
  exact hkernel _
 have hz:(∑x,∑y,F x*G y*k₁ (y-x))=0 :=
  zwe _ _ _ F G hsquare
 have he:=zwh N hq β c F G hord
 have hb:=zwc F G (fun z=>k₁ z-k₂ z) N
  (Nat.cast_pos.mpr hN) δ hδ hk hF hG
 simp only [Q8c,sum_sub_distrib,hz,zero_sub] at hb
 simp only [neg_div,norm_neg,Q18] at hb
 exact he ▸ hb
end KernelTransforms
end SquareDifference
namespace SquareDifference
open Finset
section ActualBilinear
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime]
 (R:Finset I) (c:∀i,ZMod (p i))
lemma zwl (hinj : Function.Injective p)
    (H : ℝ) (hH : 1≤H) (N : ℕ) (hN : 1≤N)
    (hD : (zat p R:ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : H≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀b : ℚ,(b.den:ℝ)≤(N:ℝ)^((1:ℝ)/8) →
      b.den∣∏i,zi b.den (p i))
    (htwo : ∀i,p i=2 → i∈R)
    (hc : ∀i∈R,if p i=2 then c i=1 else c i≠0)
    {q : ℕ} [NeZero q] (hq : N<q) (F G : ZMod q → ℂ)
    (hF : (∑x,‖F x‖^2)≤N) (hG : (∑x,‖G x‖^2)≤N)
    (hord : ∀x y,F x*G y≠0 → x.val<y.val ∧ y.val≤N)
    (hsquare : ∀x y m,m∈range N.sqrt → (((m+1)^2:ℕ):ZMod q)=y-x → F x*G y=0) :
    ‖∑b : zaY ⌈(zat p R:ℝ)*H⌉₊,
      zaB p R c H b.val*
        zbr N F (-(b.val:ℝ))*zbr N G b.val‖≤
      zaE*H^(-(1:ℝ)/3) := by
  apply zwk N.sqrt N (by omega) hq
    (zca p R c H) (fun b : zaY ⌈(zat p R:ℝ)*H⌉₊ => (b.val:ℝ))
    (fun b => zaB p R c H b.val)
    (zaE*H^(-(1:ℝ)/3))
  · unfold zaE
    positivity
  · exact zvT p R c hinj H hH N hN hD hHn hlarge hcover htwo hc
  · exact hF
  · exact hG
  · exact hord
  · exact hsquare
end ActualBilinear
end SquareDifference
namespace SquareDifference
open Finset
section DualCoordinates
variable {q:ℕ} [NeZero q]
def zbz:ZMod q≃AddChar (ZMod q) ℂ :=
 Equiv.ofBijective (fun a=>(ZMod.stdAddChar (N:=q)).mulShift a) (by
  rw [Q8f,AddChar.card_eq]
  refine ⟨?_,rfl⟩
  intro a b h
  have h1:=congrArg (fun ψ:AddChar (ZMod q) ℂ=>ψ 1) h
  simp only [Q55,Q10] at h1
  exact Qbb h1)
lemma zfE (a x:ZMod q) :
 zbz a x=ZMod.stdAddChar (a*x):=rfl
lemma zwm (ψ:AddChar (ZMod q) ℂ) (x:ZMod q) :
  ZMod.stdAddChar ((zbz (q:=q)).symm ψ*x)=ψ x:=by
 rw [← zfE,(zbz (q:=q)).apply_symm_apply]
lemma zko:zbz (0:ZMod q)=1:=by
 ext x
 simp [zfE,Q12]
lemma zkp (a:ZMod q) :
  (zaD (zan q a)).compAddMonoidHom
   (ZMod.castHom (zdI q a) (ZMod (zan q a).den)).toAddMonoidHom=
   zbz a:=by
 ext x
 have hx:x=(x.val:ZMod q):=(Q3 x).symm
 rw [hx]
 change zaD (zan q a)
  ((ZMod.castHom (zdI q a) (ZMod (zan q a).den))
   (x.val:ZMod q))=ZMod.stdAddChar (a*(x.val:ZMod q))
 rw [Q1c]
 have he:=zgM (zan q a) (x.val:ℤ)
 simp only [Q9] at he
 rw [he]
 have hs:=Q39 (ZMod.stdAddChar (N:=q)) x.val a
 simp only [Qc] at hs
 rw [Q11 a _,hs,zeG,← zdn]
 congr 1
 simp only [zan,Rat.cast_div,Rat.cast_natCast]
 ring
end DualCoordinates
section ProductDual
variable {I:Type*} [Fintype I] [DecidableEq I]
 (m:I→ℕ) [∀i,NeZero (m i)] (hcop:Pairwise fun i j=>(m i).Coprime (m j))
local instance zAL:NeZero (∏i,m i) :=
 ⟨prod_ne_zero_iff.mpr (fun _ _=>Q19 _)⟩
def zfF (a:ZMod (∏i,m i)) (i:I):ZMod (m i) :=
 zbz.symm
  (zbp ((zbz a).compAddMonoidHom
   (ZMod.prodEquivPi m hcop).symm.toAddMonoidHom) i)
lemma zkq (a:ZMod (∏i,m i)) (i:I) (x:ZMod (m i)) :
  ZMod.stdAddChar (zfF m hcop a i*x)=
   zbp ((zbz a).compAddMonoidHom
    (ZMod.prodEquivPi m hcop).symm.toAddMonoidHom) i x:=by
 exact zwm _ x
lemma zgV (a:ZMod (∏i,m i)) (x:∀i,ZMod (m i)) :
  ZMod.stdAddChar (a*(ZMod.prodEquivPi m hcop).symm x)=
   ∏i,ZMod.stdAddChar (zfF m hcop a i*x i):=by
 simp_rw [zkq]
 exact zjt
  ((zbz a).compAddMonoidHom (ZMod.prodEquivPi m hcop).symm.toAddMonoidHom) x
lemma zwn:Function.Injective (zfF m hcop):=by
 intro a b hab
 apply zbz.injective
 ext x
 obtain ⟨y,rfl⟩:=(ZMod.prodEquivPi m hcop).symm.surjective x
 change ZMod.stdAddChar (a*(ZMod.prodEquivPi m hcop).symm y)=
  ZMod.stdAddChar (b*(ZMod.prodEquivPi m hcop).symm y)
 rw [zgV,zgV,hab]
def zeS:ZMod (∏i,m i)≃∀i,ZMod (m i) :=
 Equiv.ofBijective (zfF m hcop) (by
  rw [Q8f]
  exact ⟨zwn m hcop,by simp [Q44]⟩)
lemma zwo (a:ZMod (∏i,m i)) (n:ℕ) :
  ZMod.stdAddChar (a*(n:ZMod (∏i,m i)))=
   ∏i,ZMod.stdAddChar (zeS m hcop a i*(n:ZMod (m i))):=by
 have h:=zgV m hcop a (fun _=>(n:_))
 have hn:(ZMod.prodEquivPi m hcop).symm (fun _=>(n:_))=(n:ZMod (∏i,m i)):=by
  apply (ZMod.prodEquivPi m hcop).injective
  rw [Q7a]
  simp only [Q1c]
  rfl
 rw [hn] at h
 exact h
end ProductDual
end SquareDifference
namespace SquareDifference
open Finset
section SmallDual
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
local instance zAM (i:I):NeZero (ze (p i)) :=
 ⟨(zeP (Q8:(p i).Prime)).ne'⟩
def zcJ :
  ZMod (∏i,ze (p i))≃∀i,ZMod (ze (p i)) :=
 zeS _ (zec p (fun _=>Q8) hinj)
lemma zkr (a:ZMod (∏i,ze (p i))) (i:I) :
  zcX p hinj (zan _ a)
   (zdI _ a) i=zbz (zcJ p hinj a i):=by
 ext x
 unfold zcX
 rw [zkp]
 symm
 exact zkq _ _ a i x
lemma zwp (a : ZMod (∏i,ze (p i)))
    (i : I) (h2 : p i≠2) :
    p i∣(zan _ a).den ↔ zcJ p hinj a i≠0 := by
  have he := zkr p hinj a i
  constructor
  · intro hd hz
    have hp := zvG p hinj _ (zdI _ a) i h2 hd
    rw [he,hz,zko] at hp
    have hne : (1:ZMod (ze (p i)))≠0 := by
      rw [ne_eq,ZMod.one_eq_zero_iff]
      simpa only [ze,if_neg h2] using (Q8 : (p i).Prime).ne_one
    have hh := hp hne
    exact hh (by ext x; simp)
  · intro hn
    by_contra hd
    have ht := zvF p hinj _ (zdI _ a) i hd
    rw [he,← zko] at ht
    exact hn (zbz.injective ht)
lemma zwq (a : ZMod (∏i,ze (p i))) (R : Finset I)
    (htwo : ∀i,p i=2 → i∈R) :
    zO p (zan _ a).den\R=
      Rᶜ.filter (fun i => zcJ p hinj a i≠0) := by
  classical
  ext i
  by_cases hi : i∈R
  · simp [hi]
  · have h2 : p i≠2 := fun hh => hi (htwo i hh)
    simp only [Finset.mem_sdiff,zbQ,mem_filter,mem_compl,hi,not_false_eq_true,and_true,Q62]
    exact zwp p hinj a i h2
lemma zwr (a:ZMod (∏i,ze (p i)))
  (R:Finset I) (c:∀i,ZMod (p i)) (H:ℝ)
  (htwo:∀i,p i=2→i∈R) (hc:∀i∈R,p i=2→c i=1) :
  zaB p R c H (zan _ a)=
   if ((∏i∈Rᶜ.filter (fun i=>zcJ p hinj a i≠0),p i:ℕ):ℝ)≤H then
    ∏i,if i∈R then ZMod.stdAddChar
     (zcJ p hinj a i*zbm (p i) (c i))
     else zbl (zbz (zcJ p hinj a i))
   else 0:=by
 rw [zvJ p hinj R c _ (zdI _ a) H htwo hc,
  zwq p hinj a R htwo]
 simp only [zkr,zfE]
end SmallDual
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
open Finset
section PairFourier
variable {J:Type*} [Fintype J] [DecidableEq J]
 (p:J→ℕ) [∀j,NeZero (p j)]
def zt (F:zb p→ℂ) (a:zb p):ℂ :=
 𝔼 x,F x*conj (zq p a x)
def zaH (a:zb p):ℂ :=
 𝔼 u:∀j,(ZMod (p j))ˣ,zq p a (fun j=>(u j:ZMod (p j))^2)
def zeg (F G:zb p→ℂ):ℂ :=
 𝔼 u:∀j,(ZMod (p j))ˣ,𝔼 x,F x*G (x+(fun j=>(u j:ZMod (p j))^2))
lemma zgW (c:zb p→ℂ) (a:zb p) :
  zt p (zaR p c) a=c a:=by
 unfold zt zaR
 simp only [sum_mul,Qd,expect_sum_comm]
 simp only [← mul_expect,ziV,mul_ite,Q10,mul_zero]
 simp
lemma zgX (F:zb p→ℂ) :
  zaR p (zt p F)=F:=by
 funext x
 exact zrc p F x
lemma zks (F:zb p→ℂ) :
  (∑a,‖zt p F a‖^2)=𝔼 x,‖F x‖^2:=by
 rw [← zjb p,zgX]
lemma zws (f g:zb p→ℂ) :
  zeg p (zaR p f) (zaR p g)=
   ∑a,f (-a)*g a*zaH p a:=by
 unfold zeg zaR
 simp only [ziR,sum_mul,mul_sum,expect_sum_comm]
 have he (u:∀j,(ZMod (p j))ˣ) (a b:zb p) :
   (𝔼 x,f a*zq p a x*(g b*(zq p b x*
    zq p b (fun j=>(u j:ZMod (p j))^2))))=
   (f a*g b*zq p b (fun j=>(u j:ZMod (p j))^2))*(if a=-b then 1 else 0):=by
  have h₁:(fun x=>f a*zq p a x*(g b*(zq p b x*
     zq p b (fun j=>(u j:ZMod (p j))^2))))=
    (fun x=>(f a*g b*zq p b (fun j=>(u j:ZMod (p j))^2))*zq p (a+b) x):=by
   funext x; rw [ziQ]; ring
  rw [h₁,← mul_expect,zgt]
  simp only [add_eq_zero_iff_eq_neg]
 simp_rw [he]
 have hu (a b:zb p) :
   (𝔼 u:∀j,(ZMod (p j))ˣ,(f a*g b*zq p b
    (fun j=>(u j:ZMod (p j))^2))*(if a=-b then 1 else 0))=
   if a=-b then f a*g b*zaH p b else 0:=by
  split_ifs <;> simp only [Q10,mul_zero,expect_const_zero,← mul_expect,zaH]
 simp_rw [hu]
 simp
lemma zwt (F G:zb p→ℂ) :
  zeg p F G=∑a,zt p F (-a)*zt p G a*zaH p a:=by
 have h:=zws p (zt p F) (zt p G)
 rwa [zgX,zgX] at h
lemma zkt (a:zb p) :
  zaH p a=∏j,(𝔼 u:(ZMod (p j))ˣ,ZMod.stdAddChar (a j*(u:ZMod (p j))^2)):=by
 unfold zaH zq
 simp only [expect_eq_sum_div_card,card_univ,Q44,Q2e]
 rw [prod_div_distrib,Q3a]
lemma zwu (F G:zb p→ℂ) (s:Finset (zb p))
  (m:zb p→ℂ) (δ:ℝ) (_hδ:0≤δ) (hm:∀a∈s,‖m a‖≤δ) :
  ‖∑a∈s,zt p F (-a)*zt p G a*m a‖^2≤
   δ^2*(𝔼 x,‖F x‖^2)*(𝔼 x,‖G x‖^2):=by
 have hn:‖∑a∈s,zt p F (-a)*zt p G a*m a‖≤
   δ*∑a∈s,‖zt p F (-a)‖*‖zt p G a‖:=by
  apply (Q1e _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  simp only [Q36]
  calc
   _≤(‖zt p F (-a)‖*‖zt p G a‖)*δ :=
    mul_le_mul_of_nonneg_left (hm a ha) (by positivity)
   _=_:=by ring
 have hc:=sum_mul_sq_le_sq_mul_sq s
  (fun a=>‖zt p F (-a)‖) (fun a=>‖zt p G a‖)
 have hF:(∑a∈s,‖zt p F (-a)‖^2)≤𝔼 x,‖F x‖^2:=by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _=>Q7 _)).trans
  rw [Q22 (Equiv.neg (zb p))
   (fun a=>‖zt p F (-a)‖^2) (fun a=>‖zt p F a‖^2)
   (fun _=>rfl),zks]
 have hG:(∑a∈s,‖zt p G a‖^2)≤𝔼 x,‖G x‖^2:=by
  rw [← zks]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _=>Q7 _)
 have hc':=hc.trans (mul_le_mul hF hG
  (sum_nonneg (fun _ _=>Q7 _)) (expect_nonneg (fun _ _=>Q7 _)))
 calc
  _≤(δ*∑a∈s,‖zt p F (-a)‖*‖zt p G a‖)^2 :=
   pow_le_pow_left₀ (Qa _) hn _
  _=δ^2*(∑a∈s,‖zt p F (-a)‖*‖zt p G a‖)^2:=by rw [Q3c]
  _≤δ^2*((𝔼 x,‖F x‖^2)*(𝔼 x,‖G x‖^2)):=mul_le_mul_of_nonneg_left hc' (Q7 _)
  _=_:=by ring
end PairFourier
end SquareDifference
namespace SquareDifference
lemma zeH (m k:ℕ) (hk:k≠0) (b:ℤ) :
  (b:ZMod (m*k))*(k:ZMod (m*k))=0↔(b:ZMod m)=0:=by
 rw [← Q9 k,← Q9e,
  Q45,Q45]
 push_cast
 exact mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hk)
lemma zgz {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b : R) (ha : IsUnit (2*a)) :
    ‖∑ m : R, ψ (a*m^2+b*m)‖^2 = Fintype.card R := by
  have hz (h : R) : 2*a*h=0 ↔ h=0 := by
    rcases ha with ⟨u, hu⟩
    rw [← hu]
    constructor
    · intro he
      have := congrArg (fun x : R => ↑u⁻¹*x) he
      simpa only [← Qd, Units.inv_mul, Q2c, mul_zero] using this
    · rintro rfl; exact mul_zero _
  have he : (∑ m : R, ψ (a*m^2+b*m))*conj (∑ n : R, ψ (a*n^2+b*n)) = Fintype.card R := by
    calc
      _ = ∑ n : R, ∑ m : R, ψ ((a*m^2+b*m)-(a*n^2+b*n)) := by
        simp only [Q98, sum_mul, mul_sum, Q2b, Q4, Q1a]
      _ = ∑ n : R, ∑ h : R, ψ ((a*(h+n)^2+b*(h+n))-(a*n^2+b*n)) := by
        apply sum_congr rfl
        intro n _
        exact Q22 (Equiv.subRight n) _ _ (by intro m; simp)
      _ = ∑ h : R, ψ (a*h^2+b*h)*(∑ n : R, ψ ((2*a*h)*n)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro h _
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [← Q4]
        congr 1
        ring
      _ = _ := by
        simp_rw [Q11 (2*a*_) _, Q28 _ hψ, hz]
        simp
  rw [Q4c] at he
  exact_mod_cast he
lemma zgA {R:Type*} [CommRing R] [Fintype R] [DecidableEq R]
  (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a b:R) (ha:IsUnit (2*a)) :
  ‖𝔼 m:R,ψ (a*m^2+b*m)‖= (Fintype.card R:ℝ)^(-(1:ℝ)/2):=by
 have hc:(0:ℝ)<Fintype.card R:=Nat.cast_pos.mpr Q77
 have he:=congrArg Real.sqrt (zgz ψ hψ a b ha)
 rw [Real.sqrt_sq (Qa _)] at he
 rw [expect_eq_sum_div_card,Q8b,card_univ,Q3b,he,
  Q85,Q31,← Qb4,← Qf hc]
 congr 1
 norm_num
lemma zgB {R I:Type*} [CommRing R] [Fintype R] [DecidableEq R] [Fintype I]
  (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a))
  (b:I→R) (c:I→ℂ) :
  ‖𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2)‖ ≤
   (∑ i,‖c i‖)*(Fintype.card R:ℝ)^(-(1:ℝ)/2):=by
 have he:(𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2))=
   ∑ i,c i*(𝔼 m:R,ψ (a*m^2+b i*m)):=by
  simp only [sum_mul,expect_sum_comm,Q4]
  simp only [Qd,← mul_expect]
  apply sum_congr rfl
  intro i _
  apply congrArg (fun z=>c i*z)
  apply expect_congr rfl
  intro m _
  exact Q11 _ _
 rw [he]
 calc
  _≤∑ i,‖c i*(𝔼 m:R,ψ (a*m^2+b i*m))‖:=Q1e _ _
  _=_:=by simp only [Q36,zgA ψ hψ a _ ha,← sum_mul]
def zV (p:ℕ) (x:ZMod p):ℝ :=
 ((p:ℝ)*(if x=0 then 1 else 0)-1)/(p-1)
lemma zfw {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    1-zV p x=(p : ℝ)/(p-1)*(if x≠0 then 1 else 0) := by
  have hp : (p : ℝ)-1≠0 := by
    have h : (1:ℝ)<p := by exact_mod_cast (Q8 : p.Prime).one_lt
    linarith
  unfold zV
  by_cases hx : x=0
  · simp only [hx, Q25, ne_eq, not_true_eq_false, Q1f, Q10, mul_zero, div_self hp, Q87]
  · simp only [if_neg hx, if_pos hx, mul_zero, zero_sub, Q10]
    field_simp
    ring
def zbd (p k : ℕ) : ZMod p →+ ZMod (p*k) :=
  ZMod.lift p ⟨{ toFun := fun z : ℤ => (k : ZMod (p*k))*(z : ZMod (p*k))
                 map_zero' := by simp
                 map_add' := by intros; simp only [Int.cast_add, Qa3] }, by
    change (k : ZMod (p*k))*((p : ℤ) : ZMod (p*k))=0
    rw [Q9]
    rw [← Q26, Q11 k p, Q6e]⟩
lemma zdF (p k:ℕ) (z:ℤ) :
  zbd p k (z:ZMod p)=(k:ZMod (p*k))*(z:ZMod (p*k)) :=
 ZMod.lift_coe p _ z
lemma zgC (p k z:ℕ) :
  zbd p k (z:ZMod p)=(k:ZMod (p*k))*(z:ZMod (p*k)):=by
 simpa only [Q9] using zdF p k (z:ℤ)
lemma zfx (p k:ℕ) [NeZero p] (hk:k≠0):Function.Injective (zbd p k):=by
 apply (Qba _).mpr
 intro x hx
 have he:((x.val:ℤ):ZMod p)=0:=(zeH p k hk (x.val:ℤ)).mp (by
  rw [Q11 ((x.val:ℤ):ZMod (p*k)) (k:ZMod (p*k)),← zdF,Q9,Q3]
  exact hx)
 simpa only [Q9,Q3] using he
lemma zfy {p k:ℕ} [NeZero p] [NeZero k] (t:ZMod p) (x:ZMod (p*k)) :
  zbd p k (t*(ZMod.castHom (Q6 p k) (ZMod p) x))=
   zbd p k t*x:=by
 have ht:=Q3 t
 have hx:=Q3 x
 conv_lhs=>rw [← ht,← hx]
 simp only [Q1c,← Q26]
 rw [← Q9,zdF]
 simp only [Q9e,Q9,Q26]
 rw [Q3,← Qd,← zgC p k t.val,
  Q3]
lemma zgD {p k:ℕ} [Fact p.Prime] (hk:k≠0)
  (ψ:AddChar (ZMod (p*k)) ℂ) (hψ:ψ.IsPrimitive) :
  (ψ.compAddMonoidHom (zbd p k)).IsPrimitive:=by
 have:NeZero k:=⟨hk⟩
 apply Q51
 intro he
 have hh:=congrArg (fun χ:AddChar (ZMod p) ℂ=>χ 1) he
 simp only [Q24,Q4d] at hh
 have hz:=(hψ.zmod_char_eq_one_iff (p*k) _).mp hh
 have h1:(1:ZMod p)=0:=zfx p k hk (by simpa using hz)
 exact Q5d h1
lemma zgE {p : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (x : ZMod p) :
    (zV p x : ℂ)=(p-1 : ℂ)⁻¹*∑ a∈univ.erase 0, ψ (a*x) := by
  classical
  have he : ∑ a : ZMod p, ψ (a*x)=if x=0 then (p : ℂ) else 0 := by
    simpa only [Q1b, Nat.cast_ite, Q61] using Q28 x hψ
  have hs := sum_erase_add (univ : Finset (ZMod p)) (fun a => ψ (a*x)) (mem_univ 0)
  rw [zero_mul, Q12, he] at hs
  unfold zV
  push_cast
  rw [div_eq_inv_mul]
  congr 1
  by_cases hx : x=0
  · rw [if_pos hx] at hs ⊢
    push_cast
    linear_combination -hs
  · rw [if_neg hx] at hs ⊢
    push_cast
    linear_combination -hs
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
def zae {R:Type*} [CommRing R] [Fintype R]
  (ψ:AddChar R ℂ) (w:R→ℂ) (C:ℝ):Prop :=
 ∃ c:R→ℂ,(∀x,w x=∑a,c a*ψ (a*x))∧(∑a,‖c a‖)≤C
lemma zdG {R I : Type*} [CommRing R] [Fintype R] [Fintype I]
    (ψ : AddChar R ℂ) (w : R → ℂ) (b : I → R) (c : I → ℂ) (C : ℝ)
    (hw : ∀x, w x=∑i, c i*ψ (b i*x)) (hc : (∑i, ‖c i‖)≤C) :
    zae ψ w C := by
  classical
  refine ⟨fun a => ∑i, if b i=a then c i else 0, ?_, ?_⟩
  · intro x
    rw [hw]
    simp only [sum_mul, Qa4, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  · calc
      _ ≤ ∑a : R, ∑i : I, ‖if b i=a then c i else 0‖ := sum_le_sum fun _ _ => Q1e _ _
      _ = ∑i, ‖c i‖ := by
        simp only [apply_ite norm, Qa1]
        rw [sum_comm]
        simp
      _ ≤ C := hc
lemma zeI {R:Type*} [CommRing R] [Fintype R]
  (ψ:AddChar R ℂ):zae ψ (fun _=>1) 1:=by
 apply zdG ψ (fun _=>1) (fun _:Unit=>0) (fun _=>1)
 · intro x; simp
 · simp
lemma zgF {p k : ℕ} [Fact p.Prime] [NeZero k]
    (ψ : AddChar (ZMod (p*k)) ℂ) (hψ : ψ.IsPrimitive) :
    zae ψ (fun x => (zV p (ZMod.castHom (Q6 p k) (ZMod p) x) : ℂ)) 1 := by
  classical
  apply zdG ψ _ (fun a : ZMod p => zbd p k a)
    (fun a : ZMod p => if a=0 then 0 else (p-1 : ℂ)⁻¹)
  · intro x
    rw [zgE _ (zgD (Q19 k) ψ hψ)]
    simp only [Q24, zfy, mul_sum, Qa4, zero_mul]
    rw [← sum_erase (univ : Finset (ZMod p)) (a := 0) (f := fun a => if a=0 then 0 else (p-1 : ℂ)⁻¹*ψ (zbd p k a*x)) (by simp)]
    apply sum_congr rfl
    intro a ha
    rw [if_neg (mem_erase.mp ha).1]
  · have hp : (0:ℝ)<p-1 := by
      have h : (1:ℝ)<p := by exact_mod_cast (Q8 : p.Prime).one_lt
      linarith
    have hn : ‖(p-1 : ℂ)‖=(p : ℝ)-1 := by
      rw [← Q18, ← Q47, ← Qb0, Q1d,
        Q17, abs_of_pos hp]
    rw [← sum_erase (univ : Finset (ZMod p)) (a := 0) (f := fun a => ‖if a=0 then (0 : ℂ) else (p-1 : ℂ)⁻¹‖) (by simp)]
    have he : (∑a∈(univ : Finset (ZMod p)).erase 0, ‖if a=0 then (0 : ℂ) else (p-1 : ℂ)⁻¹‖)=
        ((p : ℝ)-1)*((p : ℝ)-1)⁻¹ := by
      calc
        _ = ∑_a∈(univ : Finset (ZMod p)).erase 0, ((p : ℝ)-1)⁻¹ := by
          apply sum_congr rfl
          intro a ha
          rw [if_neg (mem_erase.mp ha).1, norm_inv, hn]
        _ = _ := by
          rw [sum_const, Qc, card_erase_of_mem (mem_univ 0), card_univ, Q1b,
            Q76 (Q8 : p.Prime).one_lt.le, Q37]
    rw [he, mul_inv_cancel₀ hp.ne']
lemma zae.zeJ {R:Type*} [CommRing R] [Fintype R] [DecidableEq R]
  {ψ:AddChar R ℂ} {w:R→ℂ} {C:ℝ} (hw:zae ψ w C)
  (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a)) :
  ‖𝔼 x,w x*ψ (a*x^2)‖≤C*(Fintype.card R:ℝ)^(-(1:ℝ)/2):=by
 rcases hw with ⟨c,hc,hC⟩
 simp_rw [hc]
 exact (zgB ψ hψ a ha id c).trans
  (mul_le_mul_of_nonneg_right hC (Qb (Q0 _) _))
lemma zfz {p q:ℕ} [Fact p.Prime] [NeZero q]
  (hpq:p∣q) (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) :
  zae ψ (fun x=>(zV p (ZMod.castHom hpq (ZMod p) x):ℂ)) 1:=by
 obtain ⟨k,rfl⟩:=hpq
 have hk:k≠0:=by
  intro h; have hh:=Q19 (p*k); simp [h] at hh
 let:NeZero k:=⟨hk⟩
 exact zgF ψ hψ
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zfA {p q:ℕ} [Fact p.Prime] [NeZero q]
  (hpq:p∣q) (hq:IsUnit (2:ZMod q))
  (ψ:AddChar (ZMod q) ℂ) (hψ:ψ.IsPrimitive) :
  ‖𝔼 x:ZMod q,ψ (x^2)‖≤(q:ℝ)^(-(1:ℝ)/2) ∧
  ‖𝔼 x:ZMod q,
   (zV p (ZMod.castHom hpq (ZMod p) x):ℂ)*ψ (x^2)‖≤
   (q:ℝ)^(-(1:ℝ)/2):=by
 constructor
 · simpa only [Q10,Q2c,Q1b] using
   (zeI ψ).zeJ hψ 1 (by simpa only [Q10] using hq)
 · simpa only [Q10,Q2c,Q1b] using
   (zfz hpq ψ hψ).zeJ hψ 1 (by simpa only [Q10] using hq)
def zbl {R:Type*} [CommRing R] [Fintype R]
 [DecidableEq R] (ψ:AddChar R ℂ):ℂ:=𝔼 x:Rˣ,ψ ((x:R)^2)
lemma zgJ {p:ℕ} [Fact p.Prime] (ψ:AddChar (ZMod p) ℂ) :
  (𝔼 x:ZMod p,ψ (x^2))-
   (𝔼 x:ZMod p,(zV p x:ℂ)*ψ (x^2))=zbl ψ:=by
 classical
 have he (x:ZMod p):ψ (x^2)-(zV p x:ℂ)*ψ (x^2)=
   ((p:ℂ)/(p-1))*(if x≠0 then ψ (x^2) else 0):=by
  have hh:=congrArg (fun z:ℝ=>(z:ℂ)) (zfw x)
  push_cast at hh
  calc
   _=(1-(zV p x:ℂ))*ψ (x^2):=by ring
   _=_:=by rw [hh]; split_ifs <;> simp only [Q47,Q50] <;> ring
 rw [← expect_sub_distrib]
 simp_rw [he]
 rw [← mul_expect]
 have hs:(∑x:ZMod p,if x≠0 then ψ (x^2) else 0)=
   ∑x:(ZMod p)ˣ,ψ ((x:ZMod p)^2):=by
  rw [← sum_filter]
  rw [sum_subtype (p:=fun x:ZMod p=>x≠0) _ (by intro x; simp only [mem_filter,mem_univ,Q62])]
  symm
  exact Q22 unitsEquivNeZero _ _ (fun _=>rfl)
 rw [expect_eq_sum_div_card,hs,zbl,expect_eq_sum_div_card]
 simp only [Finset.card_univ,Fintype.card_units,Q1b]
 have hp:(p:ℂ)≠0:=by exact_mod_cast (Q8:p.Prime).ne_zero
 have hp1:(1:ℕ)≤p:=(Q8:p.Prime).one_lt.le
 rw [Q76 hp1,Q37]
 field_simp
lemma zgK {x:ℝ} (hx:64≤x):2≤x^((1:ℝ)/6):=by
 have h:(2:ℝ)≤x^(6:ℝ)⁻¹:=by
  apply (Qb8 (by norm_num) (by linarith:0≤x) (by norm_num)).mpr
  norm_num
  exact hx
 simpa only [one_div] using h
end SquareDifference
namespace SquareDifference
open scoped ComplexConjugate
lemma zwv {p:ℕ} [Fact p.Prime] (hp:64≤p)
  (a:ZMod p) (ha:a≠0) :
  ‖𝔼 u:(ZMod p)ˣ,ZMod.stdAddChar (a*(u:ZMod p)^2)‖≤(p:ℝ)^(-(1:ℝ)/3):=by
 let ψ:=(ZMod.stdAddChar (N:=p)).mulShift a
 have hψ:ψ.IsPrimitive:=Q51 (Q13 p ha)
 have htwo:IsUnit (2:ZMod p):=by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hd:=(Q4a (2:ℕ) p).mp (by simpa using hz)
  have:=Q8d (by decide:0<2) hd
  omega
 have hb:=zfA (p:=p) (q:=p) (dvd_refl p) htwo ψ hψ
 simp only [ZMod.castHom_self,Q53] at hb
 have he:=zgJ ψ
 have hle:‖zbl ψ‖≤2*(p:ℝ)^(-(1:ℝ)/2):=by
  rw [← he]
  exact (Q7d _ _).trans (by linarith [hb.1,hb.2])
 have hp0:(0:ℝ)<p:=by exact_mod_cast (Q8:p.Prime).pos
 have hpow:2*(p:ℝ)^(-(1:ℝ)/2)≤(p:ℝ)^(-(1:ℝ)/3):=by
  calc
   _≤(p:ℝ)^((1:ℝ)/6)*(p:ℝ)^(-(1:ℝ)/2) :=
    mul_le_mul_of_nonneg_right (zgK (by exact_mod_cast hp)) (by positivity)
   _=_:=by rw [← Qf hp0]; congr 1 ; norm_num
 exact hle.trans hpow
section PairTail
variable {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ)
 [∀j,Fact (p j).Prime]
lemma zww (hp:∀j,64≤p j) (a:zb p) :
  ‖zaH p a‖≤(zk p a:ℝ)^(-(1:ℝ)/3):=by
 rw [zkt,Qa2]
 have he:(∏j,‖𝔼 u:(ZMod (p j))ˣ,ZMod.stdAddChar (a j*(u:ZMod (p j))^2)‖)=
   ∏j∈zT p a,‖𝔼 u:(ZMod (p j))ˣ,ZMod.stdAddChar (a j*(u:ZMod (p j))^2)‖:=by
  symm
  apply prod_subset (subset_univ _)
  intro j _ hj
  have hz:a j=0:=by simpa [zT] using hj
  simp [hz]
 rw [he,zk,Q2e,← Q5b _ (fun j=>(p j:ℝ)) (fun j _=>Q0 (p j))]
 apply Q4f (fun _ _=>Qa _)
 intro j hj
 exact zwv (hp j) (a j) (by simpa [zT] using hj)
lemma zwx (hp:∀j,64≤p j) (F G:zb p→ℂ)
  (H:ℝ) (hH:0<H) :
  ‖∑a∈univ.filter (fun a=>H<(zk p a:ℝ)),
   zt p F (-a)*zt p G a*zaH p a‖^2≤
   H^(-(2:ℝ)/3)*(𝔼 x,‖F x‖^2)*(𝔼 x,‖G x‖^2):=by
 have he:(H^(-(1:ℝ)/3))^2=H^(-(2:ℝ)/3):=by
  rw [← Q15 hH.le]; congr 1 ; norm_num
 rw [← he]
 apply zwu p F G _ _ _ (by positivity)
 intro a ha
 apply (zww p hp a).trans
 exact Q3e hH (mem_filter.mp ha).2.le (by norm_num)
end PairTail
end SquareDifference
namespace SquareDifference
open Finset
section RootModel
variable {I:Type*} [instFintypeI:Fintype I] [instDecidableEqI:DecidableEq I]
 (m:I→ℕ) [∀i,NeZero (m i)] (R:Finset I)
abbrev zr:{i:I // i∉R}→ℕ:=fun i=>m i.val
def zbn (a s:zb m):ℂ :=
 ∏i∈R,ZMod.stdAddChar (a i*s i)
def zau (a:zb m):zb (zr m R):=fun i=>a i.val
lemma zku (a x:zb m) :
  zq m a x=zbn m R a x*
   zq (zr m R) (zau m R a) (zau m R x):=by
 unfold zq zbn zau zr
 rw [← prod_subtype Rᶜ (fun i=>mem_compl) (fun i=>ZMod.stdAddChar (a i*x i))]
 rw [prod_mul_prod_compl]
lemma zwy {I:Type*}
  [Fintype I]
  [DecidableEq I]
  (m:I→ℕ)
  [∀ (i:I),NeZero (m i)]
  (R:Finset I) (a s:zb m) :
  zbn m R (-a) s=conj (zbn m R a s):=by
 simp only [zbn,Pi.neg_apply,neg_mul,Q1a,map_prod]
lemma zwz (a r s t:zb m)
  (h:∀i∈R,r i=t i-s i) :
  zbn m R a r*conj (zbn m R (-a) s)*
   conj (zbn m R a t)=1:=by
 rw [zwy,Q88]
 simp only [zbn,map_prod,← prod_mul_distrib]
 apply prod_eq_one
 intro i hi
 rw [← Q1a,← Q4,← Q4]
 rw [h i hi,show a i*(t i-s i)+a i*s i+-(a i*t i)=0 by ring,Q12]
lemma zwA {E:Type*} [AddCommMonoid E]
  (f:zb (zr m R)→E) :
  (∑a:zb m,f (zau m R a))=
   (∏i∈R,m i)•∑b,f b:=by
 classical
 let e:=Equiv.piEquivPiSubtypeProd (fun i:I=>i∈R) (fun i=>ZMod (m i))
 rw [Q22 e (fun a=>f (zau m R a)) (fun b=>f b.2) (fun _=>rfl),Fintype.sum_prod_type]
 simp only [sum_const,card_univ,Q44,Q1b]
 congr 1
 exact (prod_subtype R (fun _=>Iff.rfl) m).symm
def zaf {Ω:Type*} [Fintype Ω]
  (L:ℕ) (F:Ω→ℂ) (n:Ω→ℕ) (a:zb m):ℂ :=
 (L:ℂ)⁻¹*∑z,F z*conj (zq m a (fun i=>(n z:ZMod (m i))))
lemma zkv {Ω : Type*} [Fintype Ω]
    (L : ℕ) (F : Ω → ℂ) (n : Ω → ℕ) (s a : zb m)
    (hF : ∀z,F z≠0 → ∀i∈R,(n z : ZMod (m i))=s i) :
    zaf m L F n a=conj (zbn m R a s)*
      zaf (zr m R) L F n (zau m R a) := by
  unfold zaf
  simp only [zku m R,map_mul,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases hz : F z=0
  · simp [hz]
  · have he : zbn m R a (fun i => (n z : ZMod (m i)))=zbn m R a s := by
      apply prod_congr rfl
      intro i hi
      change ZMod.stdAddChar (a i*(n z : ZMod (m i)))=_
      rw [hF z hz i hi]
    rw [he]
    ring_nf
    rfl
lemma zwB {Ω:Type*} [Fintype Ω]
  (L:ℕ) (F G:Ω→ℂ) (n:Ω→ℕ)
  (s t r:zb m) (hr:∀i∈R,r i=t i-s i)
  (hF:∀z,F z≠0→∀i∈R,(n z:ZMod (m i))=s i)
  (hG:∀z,G z≠0→∀i∈R,(n z:ZMod (m i))=t i)
  (c:zb (zr m R)→ℂ) :
  (∑a:zb m,zbn m R a r*c (zau m R a)*
   zaf m L F n (-a)*zaf m L G n a)=
   ((∏i∈R,m i:ℕ):ℂ)*∑b,c b*
    zaf (zr m R) L F n (-b)*
    zaf (zr m R) L G n b:=by
 have he (a:zb m):zbn m R a r*c (zau m R a)*
   zaf m L F n (-a)*zaf m L G n a=
   c (zau m R a)*
    zaf (zr m R) L F n (-(zau m R a))*
    zaf (zr m R) L G n (zau m R a):=by
  rw [zkv m R L F n s (-a) hF,
   zkv m R L G n t a hG]
  have hn:zau m R (-a)=-(zau m R a):=rfl
  rw [hn]
  calc
   _=(zbn m R a r*conj (zbn m R (-a) s)*
     conj (zbn m R a t))*(c (zau m R a)*
     zaf (zr m R) L F n (-(zau m R a))*
     zaf (zr m R) L G n (zau m R a)):=by ring
   _=_:=by rw [zwz m R a r s t hr,Q2c]
 simp_rw [he]
 rw [zwA m R (fun b=>c b*
  zaf (zr m R) L F n (-b)*
  zaf (zr m R) L G n b)]
 simp only [Qc]
end RootModel
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
open scoped ComplexConjugate
section ModelPair
variable {I:Type*} [Fintype I] [DecidableEq I]
 (m:I→ℕ) [∀i,NeZero (m i)]
 (hcop:Pairwise fun i j=>(m i).Coprime (m j))
local instance zAN:NeZero (∏i,m i) :=
 ⟨(prod_pos (fun i _=>Q29 (Q19 (m i)))).ne'⟩
lemma zkw (a:ZMod (∏i,m i)) (n:ℕ) :
  zd ((n:ℝ)*(zan _ a:ℝ))=
   LiftAnalysis.SquareDifference.zq m (zeS m hcop a) (fun i=>(n:ZMod (m i))):=by
 have he:=zgM (zan _ a) (n:ℤ)
 simp only [Q9] at he
 rw [show (n:ℝ)*(zan _ a:ℝ)=(zan _ a:ℝ)*(n:ℝ) by ring,←he]
 have hc:=congrArg (fun χ:AddChar (ZMod (∏i,m i)) ℂ=>χ (n:ZMod (∏i,m i))) (zkp (q:=∏i,m i) a)
 simp only [Q24,RingHom.toAddMonoidHom_eq_coe,AddMonoidHom.coe_coe,Q1c] at hc
 rw [hc]
 simpa only [LiftAnalysis.SquareDifference.zq,zfE] using zwo m hcop a n
lemma zwC {q:ℕ} [NeZero q] (N:ℕ) (F:ZMod q→ℂ)
  (a:ZMod (∏i,m i)) :
  zbr N F (zan _ a:ℝ)=
   LiftAnalysis.SquareDifference.zaf m N F ZMod.val (zeS m hcop a):=by
 unfold zbr LiftAnalysis.SquareDifference.zaf
 congr 1
 apply sum_congr rfl
 intro x _
 congr 1
 rw [neg_mul,zcU,zkw m hcop]
lemma zwD {q:ℕ} [NeZero q] (N:ℕ) (F:ZMod q→ℂ)
  (a:ZMod (∏i,m i)) :
  zbr N F (-(zan _ a:ℝ))=
   LiftAnalysis.SquareDifference.zaf m N F ZMod.val (-(zeS m hcop a)):=by
 unfold zbr LiftAnalysis.SquareDifference.zaf
 congr 1
 apply sum_congr rfl
 intro x _
 congr 1
 rw [neg_mul_neg,zkw m hcop,LiftAnalysis.SquareDifference.zgq,Q88]
end ModelPair
end SquareDifference
namespace SquareDifference
open Finset
section RootCombination
variable {I:Type*} [Fintype I] [DecidableEq I]
 (m:I→ℕ) [instNeZeromi:∀i,NeZero (m i)] (R:Finset I)
lemma zwE (a r : ∀i,ZMod (m i)) :
    (∏i,if i∈R then ZMod.stdAddChar (a i*r i) else zbl (zbz (a i)))=
      LiftAnalysis.SquareDifference.zbn m R a r*
        LiftAnalysis.SquareDifference.zaH (LiftAnalysis.SquareDifference.zr m R)
          (LiftAnalysis.SquareDifference.zau m R a) := by
  rw [←prod_mul_prod_compl R (fun i => if i∈R then ZMod.stdAddChar (a i*r i) else zbl (zbz (a i)))]
  congr 1
  · exact prod_congr rfl (fun i hi => if_pos hi)
  · rw [LiftAnalysis.SquareDifference.zkt]
    change (∏i∈Rᶜ,if i∈R then ZMod.stdAddChar (a i*r i) else zbl (zbz (a i)))=
      ∏i : {i : I // i∉R},zbl (zbz (a i))
    rw [←prod_subtype Rᶜ (fun i => mem_compl) (fun i => zbl (zbz (a i)))]
    apply prod_congr rfl
    intro i hi
    rw [if_neg (mem_compl.mp hi)]
lemma zwF {I:Type*}
  [Fintype I]
  [DecidableEq I]
  (m:I→ℕ)
  [∀ (i:I),NeZero (m i)]
  (R:Finset I) (a:∀i,ZMod (m i)) :
  LiftAnalysis.SquareDifference.zk (LiftAnalysis.SquareDifference.zr m R)
   (LiftAnalysis.SquareDifference.zau m R a)=
   ∏i∈Rᶜ.filter (fun i=>a i≠0),m i:=by
 classical
 unfold LiftAnalysis.SquareDifference.zk LiftAnalysis.SquareDifference.zT
 rw [prod_filter]
 change (∏i:{i:I // i∉R},if a i≠0 then m i else 1)=_
 rw [←prod_subtype Rᶜ (fun i=>mem_compl) (fun i=>if a i≠0 then m i else 1)]
 rw [prod_filter]
end RootCombination
section ActualRootCombination
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
lemma zwG (R:Finset I) (htwo:∀i,p i=2→i∈R)
  (a:∀i,ZMod (ze (p i))) :
  LiftAnalysis.SquareDifference.zk
   (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R)
   (LiftAnalysis.SquareDifference.zau _ R a)=
   ∏i∈Rᶜ.filter (fun i=>a i≠0),p i:=by
 rw [zwF]
 apply prod_congr rfl
 intro i hi
 exact if_neg (fun h=>mem_compl.mp (mem_filter.mp hi).1 (htwo i h))
lemma zwH (a:ZMod (∏i,ze (p i)))
  (R:Finset I) (c:∀i,ZMod (p i)) (H:ℝ)
  (htwo:∀i,p i=2→i∈R) (hc:∀i∈R,p i=2→c i=1) :
  zaB p R c H (zan _ a)=
   LiftAnalysis.SquareDifference.zbn (fun i=>ze (p i)) R
    (zcJ p hinj a) (fun i=>zbm (p i) (c i))*
   (if (LiftAnalysis.SquareDifference.zk
     (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R)
     (LiftAnalysis.SquareDifference.zau _ R (zcJ p hinj a)):ℝ)≤H then
    LiftAnalysis.SquareDifference.zaH
     (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R)
     (LiftAnalysis.SquareDifference.zau _ R (zcJ p hinj a)) else 0):=by
 rw [zwr p hinj a R c H htwo hc,zwG p R htwo]
 split_ifs
 · exact zwE _ R _ _
 · exact (mul_zero _).symm
end ActualRootCombination
end SquareDifference
namespace SquareDifference
open Finset
section BilinearGrid
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
include hinj
lemma zwI (R : Finset I) (c : ∀i,ZMod (p i)) (H : ℝ) (L N : ℕ)
    (hmodel : (zat p R:ℝ)*H≤L)
    (hcover : ∀b : ℚ,b.den≤L → b.den∣∏i,zi b.den (p i))
    (htwo : ∀i,p i=2 → i∈R)
    (hc : ∀i∈R,if p i=2 then c i=1 else c i≠0)
    {q : ℕ} [NeZero q] (F G : ZMod q → ℂ) :
    (∑b : zaY L,zaB p R c H b.val*
      zbr N F (-(b.val:ℝ))*zbr N G b.val)=
      ∑a : ZMod (∏i,ze (p i)),
        zaB p R c H (zan _ a)*
          zbr N F (-(zan _ a:ℝ))*
          zbr N G (zan _ a:ℝ) := by
  rw [Qa8 (zaY L) (fun b : ℚ =>
    zaB p R c H b*zbr N F (-(b:ℝ))*zbr N G b)]
  apply zvz
  · intro b hb hh
    exact zvE p hinj R c b
      (hcover b ((zcI L b).mp hb).2.2) H htwo hc
      (Q78 (Q78 hh))
  · intro b hb hh
    have hb' := zvC p hinj b ((zfD _ b).mp hb).2.2
    have hne := Q78 (Q78 hh)
    rw [←zeR p R c hinj b hb' H htwo] at hne
    exact_mod_cast (zjN p hinj b hb' R c H htwo hc hne).trans hmodel
lemma zwJ (R:Finset I) (c:∀i,ZMod (p i)) (H:ℝ) (L N:ℕ)
  (hmodel:(zat p R:ℝ)*H≤L)
  (hcover:∀b:ℚ,b.den≤L→b.den∣∏i,zi b.den (p i))
  (htwo:∀i,p i=2→i∈R)
  (hc:∀i∈R,if p i=2 then c i=1 else c i≠0)
  {q:ℕ} [NeZero q] (F G:ZMod q→ℂ)
  (s t:∀i,ZMod (ze (p i)))
  (hr:∀i∈R,zbm (p i) (c i)=t i-s i)
  (hF:∀z,F z≠0→∀i∈R,(z.val:ZMod (ze (p i)))=s i)
  (hG:∀z,G z≠0→∀i∈R,(z.val:ZMod (ze (p i)))=t i) :
  (∑b:zaY L,zaB p R c H b.val*
   zbr N F (-(b.val:ℝ))*zbr N G b.val)=
   ((∏i∈R,ze (p i):ℕ):ℂ)*
    ∑a:LiftAnalysis.SquareDifference.zb
      (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R),
     (if (LiftAnalysis.SquareDifference.zk
       (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R) a:ℝ)≤H then
      LiftAnalysis.SquareDifference.zaH
       (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R) a else 0)*
     LiftAnalysis.SquareDifference.zaf
      (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R) N F ZMod.val (-a)*
     LiftAnalysis.SquareDifference.zaf
      (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R) N G ZMod.val a:=by
 rw [zwI p hinj R c H L N hmodel hcover htwo hc]
 simp_rw [zwH p hinj _ R c H htwo (fun i hi h=>by simpa only [h,Q25] using hc i hi),
  zwC (fun i=>ze (p i))
   (zec p (fun i=>Q8) hinj),
  zwD (fun i=>ze (p i))
   (zec p (fun i=>Q8) hinj)]
 have hh:=LiftAnalysis.SquareDifference.zwB (fun i=>ze (p i)) R N F G ZMod.val s t
  (fun i=>zbm (p i) (c i)) hr hF hG
  (fun a=>if (LiftAnalysis.SquareDifference.zk
   (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R) a:ℝ)≤H then
   LiftAnalysis.SquareDifference.zaH
    (LiftAnalysis.SquareDifference.zr (fun i=>ze (p i)) R) a else 0)
 apply Eq.trans _ hh
 exact Q22 (zcJ p hinj) _ _ (fun a=>rfl)
end BilinearGrid
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
namespace PairBridge
open LiftAnalysis.SquareDifference
section Fourier
variable {J:Type*} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J→ℕ)
 [instNeZeropj:∀j,NeZero (p j)]
lemma zwK {J:Type*}
 [Fintype J]
 [DecidableEq J]
 (p:J→ℕ)
 [∀ (j:J),NeZero (p j)] (L:ℕ) (f:ℕ→ℝ) (U:Finset J) (x:zb p) :
 zQ p L f U x=zah p L f U x:=rfl
def zaZ (L:ℕ) (f:ℕ→ℝ) (a:zb p):ℂ :=
 (L:ℂ)⁻¹*∑n∈range L,(f n:ℂ)*conj (zq p a (fun j=>(n:ZMod (p j))))
lemma zwM (L:ℕ) (f:ℕ→ℝ) (z a:zb p) :
  zbG p L (fun n=>(f n:ℂ)) ∅ z a=zaZ p L f a:=by
 simp only [zbG,zz,prod_empty,Q47,Q10,
  zaZ,zfu,neg_mul,LiftAnalysis.SquareDifference.zcU]
lemma zkx (L:ℕ) (f:ℕ→ℝ) (U:Finset J) :
  (fun x=>(zQ p L f U x:ℂ))=
   zaR p (fun a=>if zT p a=U then zaZ p L f a else 0):=by
 funext x
 have h:=LiftAnalysis.SquareDifference.zgv p L f U ∅ (0:zb p) x
 have hc:LiftAnalysis.SquareDifference.zaO p ∅ (0:zb p) x=x:=by
  funext j
  simp only [LiftAnalysis.SquareDifference.zaO,notMem_empty,Q1f]
 rw [hc] at h
 simpa only [sdiff_empty,inter_empty,zwM,zwK] using h
lemma zgY {T:Type*} (s:Finset T) (c:T→zb p→ℂ) :
  (fun x=>∑t∈s,zaR p (c t) x)=
   zaR p (fun a=>∑t∈s,c t a):=by
 funext x
 simp only [zaR,sum_mul]
 rw [sum_comm]
lemma zwR (L : ℕ) (f : ℕ → ℝ) (F : Finset (Finset J)) :
    (fun x => ((∑U∈F,zQ p L f U x:ℝ):ℂ))=
      zaR p (fun a => if zT p a∈F then zaZ p L f a else 0) := by
  simp only [Q57]
  have he (U : Finset J) (x : zb p) := congrFun (zkx p L f U) x
  simp_rw [he]
  rw [zgY]
  congr 1
  funext a
  by_cases ha : zT p a∈F
  · rw [if_pos ha,sum_eq_single (zT p a)]
    · simp
    · intro U _ hU
      exact if_neg (Q7e hU)
    · exact fun h => (h ha).elim
  · rw [if_neg ha]
    apply sum_eq_zero
    intro U hU
    exact if_neg (fun (he : zT p a=U) => ha (he.symm ▸ hU))
lemma zwS (L:ℕ) (f:ℕ→ℝ) (F:Finset (Finset J)) (a:zb p) :
  zt p (fun x=>((∑U∈F,zQ p L f U x:ℝ):ℂ)) a=
   if zT p a∈F then zaZ p L f a else 0:=by
 rw [zwR,zgW]
lemma zkz (L:ℕ) (f:ℕ→ℝ) (F:Finset (Finset J))
  (B:Finset J) (z a:zb p) :
  zt p (fun x=>((∑U∈F,zQ p L f U (zs B z x):ℝ):ℂ)) a=
   ∑U∈F,if zT p a=U\B then zbG p L (fun n=>(f n:ℂ)) (U∩B) z a else 0:=by
 have he (U:Finset J) (x:zb p) :
   (zQ p L f U (zs B z x):ℂ)=
    zaR p (fun a=>if zT p a=U\B then
     zbG p L (fun n=>(f n:ℂ)) (U∩B) z a else 0) x :=
  zgv p L f U B z x
 simp_rw [Q57,he]
 rw [zgY,zgW]
lemma zwT (L Q H : ℕ) (f : ℕ → ℝ) (B : Finset J)
    (z a : zb p) (ha : zk p a≤H) :
    zt p (fun x => (zN p L Q f (zs B z x):ℂ)) a=
      zt p (fun x => ((∑U∈(zU p Q).filter (fun U => ∏j∈U\B,p j≤H),
        zQ p L f U (zs B z x):ℝ):ℂ)) a := by
  change zt p (fun x => ((∑U∈zU p Q,
    zQ p L f U (zs B z x):ℝ):ℂ)) a=_
  rw [zkz,zkz,sum_filter]
  apply sum_congr rfl
  intro U hU
  by_cases he : zT p a=U\B
  · have hUH : ∏j∈U\B,p j≤H := by
      simpa only [zk,he] using ha
    simp only [he,hUH,Q25]
  · simp only [he,Q1f,ite_self]
def zdJ (B:Finset J) (z:zb p) (f:ℕ→ℝ) (n:ℕ):ℝ :=
 (∏j∈B,p j:ℝ)*(if ∀j∈B,(n:ZMod (p j))=z j then f n else 0)
lemma zwU (L Q H:ℕ) (f:ℕ→ℝ) (B:Finset J)
  (hHQ:H*(∏j∈B,p j)≤Q) (z x:zb p) :
  (∑U∈(zU p Q).filter (fun U=>∏j∈U\B,p j≤H),
   zQ p L f U (zs B z x))=
   ∑U∈zbO p B H,zQ p L (zdJ p B z f) U x:=by
 change (∑U∈(LiftAnalysis.SquareDifference.zcV p Q).filter (fun U=>∏j∈U\B,p j≤H),
  LiftAnalysis.SquareDifference.zah p L f U (LiftAnalysis.SquareDifference.zaO p B z x))=_
 rw [LiftAnalysis.SquareDifference.zjo p L Q H f B hHQ z x]
 simp only [zQ,LiftAnalysis.SquareDifference.zah,zdJ,mul_sum,Q31]
 apply sum_congr rfl
 intro U hU
 apply sum_congr rfl
 intro n hn
 split_ifs <;> ring
lemma zwV (L Q H:ℕ) (f:ℕ→ℝ) (B:Finset J)
  (hHQ:H*(∏j∈B,p j)≤Q) (z a:zb p)
  (ha:zk p a≤H) (hB:Disjoint (zT p a) B) :
  zt p (fun x=>(zN p L Q f (zs B z x):ℂ)) a=
   zaZ p L (zdJ p B z f) a:=by
 rw [zwT p L Q H f B z a ha]
 simp_rw [zwU p L Q H f B hHQ z]
 rw [zwS,if_pos]
 exact mem_filter.mpr ⟨mem_univ _,hB,ha⟩
end Fourier
end PairBridge
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zaT (A:Finset ℕ):Prop :=
 ∀ a ∈ A,∀ b ∈ A,∀ m:ℕ,1 ≤ m → b ≠ a + m^2
def zaC (A:Finset ℕ) (n:ℕ):ℝ:=if n∈A then 1 else 0
lemma zgZ (A:Finset ℕ) (n:ℕ):|zaC A n|≤1:=by
 unfold zaC
 split_ifs <;> norm_num
lemma zha (N:ℕ) (A:Finset ℕ) (hA:A⊆range N) (n:ℕ) (hn:N≤n) :
  zaC A n=0:=by
 exact if_neg (fun h=>(Nat.not_lt.mpr hn) (mem_range.mp (hA h)))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section ResidueCombine
variable {J:Type*} [instDecidableEqJ:DecidableEq J] (p:J→ℕ) [instNeZeropj:∀j,NeZero (p j)]
 (hp:Pairwise fun i j=>(p i).Coprime (p j))
 (M:ℕ) [instNeZeroM:NeZero M] (hM:∀j,M.Coprime (p j))
include hp hM
omit hp hM in
lemma zxa {J:Type*}
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)]
  (hp:Pairwise fun i j=>(p i).Coprime (p j))
  (M:ℕ)
  [NeZero M]
  (hM:∀ (j:J),M.Coprime (p j)) (B:Finset J) (j:J) (hj:j∉B) :
  (M*(∏i∈B,p i)).Coprime (p j):=by
 apply (hM j).mul_left
 apply Nat.coprime_prod_left_iff.mpr
 intro i hi
 exact hp (fun he=>hj (he ▸ hi))
end ResidueCombine
def zF (M:ℕ) (A:Finset ℕ) (s:ZMod M) (n:ℕ):ℝ :=
 (M:ℝ)*(if (n:ZMod M)=s then zaC A n else 0)
lemma zfG (M:ℕ) (A:Finset ℕ) (s:ZMod M) (n:ℕ) :
  |zF M A s n|≤M:=by
 unfold zF
 rw [Q5f,Q20 (Q0 _)]
 apply Q6b (Q0 _)
 split_ifs
 · exact zgZ A n
 · norm_num
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zdt (L Q:ℕ):Prop :=
 0<L∧0<Q∧2*(Q:ℝ)≤L∧(Q:ℝ)^5≤L
lemma zhb (ε:ℝ) (hε:0<ε) :
  ∃C:ℝ,0<C∧∀{J:Type} [Fintype J] [DecidableEq J] (p:J→ℕ)
   [∀j,Fact (p j).Prime],Function.Injective p →
   ∀(L Q N:ℕ),zdt L Q→Q≤N →
   ∀(f:ℕ→ℝ) (M:ℝ),0≤M→(∀n<L,|f n|≤M) →
   ∀t,t⊆zU p Q→∀r,r=1∨r+1=Fintype.card za →
   (𝔼 x,(∑U∈t,zQ p L f U x)^(2*r))≤(C*M*(N:ℝ)^ε)^(2*r):=by
 obtain ⟨C,hC,hb⟩:=zrW (V:=za) ε hε
 refine ⟨C,hC,?_⟩
 intro J _ _ p _ hinj L Q N hs hQN f M hM hf t ht r hr
 have hp:Pairwise fun i j=>(p i).Coprime (p j):=by
  intro i j hij
  exact ((Q8:(p i).Prime).coprime_iff_not_dvd.mpr
   (fun h=>hij (hinj ((Nat.prime_dvd_prime_iff_eq (Q8:(p i).Prime) (Q8:(p j).Prime)).mp h))))
 apply (hb p hp hinj t Q hs.2.1 (fun U hU=>(mem_filter.mp (ht hU)).2)
  L hs.1 hs.2.2.1 hs.2.2.2 f M hM hf r hr).trans
 apply pow_le_pow_left₀ (by positivity)
 exact mul_le_mul_of_nonneg_left
  (Q86 (Q0 _) (by exact_mod_cast hQN) hε.le)
  (mul_nonneg hC.le hM)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zei (a L:ℕ) (f:ℕ→ℝ) (n:ℕ):ℝ :=
 if n∈Ico a (a+L) then f n else 0
lemma zxh {E:Type*} [AddCommMonoid E] (N a L:ℕ) (f:ℕ→E)
  (hf:∀n,N≤n→f n=0) :
  (∑n∈range N,if n∈Ico a (a+L) then f n else 0)=∑t∈range L,f (a+t):=by
 rw [←sum_filter,filter_mem_eq_inter,inter_comm]
 have h:=sum_subset (inter_subset_left (s₁:=Ico a (a+L)) (s₂:=range N))
  (f:=f) (fun n hn hni=>hf n (by simpa only [mem_inter,hn,Q62,mem_range,not_lt] using hni))
 rw [h,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
section Interval
variable {J:Type*} [instFintypeJ:Fintype J] [DecidableEq J] (p:J→ℕ) [instNeZeropj:∀j,NeZero (p j)]
def zaa (a L:ℕ) (f:ℕ→ℝ) (U:Finset J) (x:zb p):ℝ :=
 (L:ℝ)⁻¹*∑t∈range L,f (a+t)*zz p U (x-fun j=>((a+t:ℕ):ZMod (p j)))
def zal (a L Q:ℕ) (f:ℕ→ℝ) (x:zb p):ℝ :=
 ∑U∈zU p Q,zaa p a L f U x
lemma zkC {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (a L:ℕ) (f:ℕ→ℝ) (U:Finset J) (x:zb p) :
  zaa p a L f U x=zQ p L (fun n=>f (a+n)) U
   (x-fun j=>(a:ZMod (p j))):=by
 unfold zaa zQ LiftAnalysis.SquareDifference.zah
 congr 1
 apply sum_congr rfl
 intro n _
 congr 2
 funext j
 simp only [Q74,Q27]
 ring
lemma zxi {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (a L : ℕ) (f : ℕ → ℝ) (U : Finset J) :
    zak U (zaa p a L f U) := by
  constructor
  · intro j hj x
    simp only [zaa,←mul_expect,expect_sum_comm,zje p U j hj,
      mul_zero,sum_const_zero]
  · intro j hj x t
    simp only [zaa,zjf p U j hj]
lemma zxj {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (N a L:ℕ) (hN:0<N) (f:ℕ→ℝ)
  (hf:∀n,N≤n→f n=0) (U:Finset J) (x:zb p) :
  zaa p a L f U x=(N:ℝ)/L*zQ p N (zei a L f) U x:=by
 have hn:(N:ℝ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
 unfold zaa zQ LiftAnalysis.SquareDifference.zah zei
 simp only [Qa4,zero_mul]
 change (L:ℝ)⁻¹*(∑t∈range L,f (a+t)*zz p U (x-fun j=>((a+t:ℕ):ZMod (p j)))) =
  (N:ℝ)/L*((N:ℝ)⁻¹*∑n∈range N,if n∈Ico a (a+L) then f n*zz p U (x-fun j=>(n:ZMod (p j))) else 0)
 rw [zxh N a L (fun n=>f n*zz p U (x-fun j =>(n:ZMod (p j))))
  (fun n hn=>by rw [hf n hn,zero_mul])]
 field_simp
lemma zxk (N a L Q:ℕ) (hN:0<N) (f:ℕ→ℝ)
  (hf:∀n,N≤n→f n=0) (x:zb p) :
  zal p a L Q f x=(N:ℝ)/L*zN p N Q (zei a L f) x:=by
 simp only [zal,zxj p N a L hN f hf,zN,LiftAnalysis.SquareDifference.zjm,mul_sum]
lemma zxl (a L:ℕ) (f:ℕ→ℝ) (s:Finset (Finset J)) (r:ℕ) :
  (𝔼 x,(∑U∈s,zaa p a L f U x)^r)=
   𝔼 x,(∑U∈s,zQ p L (fun n=>f (a+n)) U x)^r:=by
 simp only [zkC]
 exact Q2 (Equiv.subRight (fun j=>(a:ZMod (p j)))) _ _ (fun _=>rfl)
lemma zxm {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (N K L:ℕ) (hN:0<N) (hL:0<L) (hcover:N≤K*L)
  (f:ℕ→ℝ) (hf:∀n,N≤n→f n=0) (U:Finset J) (x:zb p) :
  zQ p N f U x=(L:ℝ)/N*∑i∈range K,zaa p (L*i) L f U x:=by
 have hs:=sum_subset (range_mono hcover) (f:=fun n=>f n*zz p U (x-fun j =>(n:ZMod (p j))))
  (fun n hn hni=>by rw [hf n (by simpa only [mem_range,not_lt] using hni),zero_mul])
 rw [Q11 K L,LiftAnalysis.SquareDifference.zdX _ L K hL,sum_comm] at hs
 unfold zQ LiftAnalysis.SquareDifference.zah zaa
 change (N:ℝ)⁻¹*(∑n∈range N,f n*zz p U (x-fun j=>(n:ZMod (p j))))=_
 rw [hs]
 rw [←mul_sum]
 have hl:(L:ℝ)≠0:=Nat.cast_ne_zero.mpr hL.ne'
 field_simp
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro t _
 rw [Q9d t (L*i)]
lemma zxn (N K L Q:ℕ) (hN:0<N) (hL:0<L) (hcover:N≤K*L)
  (f:ℕ→ℝ) (hf:∀n,N≤n→f n=0) (x:zb p) :
  zN p N Q f x=(L:ℝ)/N*∑i∈range K,zal p (L*i) L Q f x:=by
 change (∑U∈zU p Q,zQ p N f U x)=_
 unfold zal
 simp_rw [zxm p N K L hN hL hcover f hf]
 rw [←mul_sum,sum_comm]
end Interval
lemma zxo (ε:ℝ) (hε:0<ε) :
  ∃C:ℝ,0<C∧∀{J:Type} [Fintype J] [DecidableEq J] (p:J→ℕ)
   [∀j,Fact (p j).Prime],Function.Injective p →
   ∀(a L Q N:ℕ),zdt L Q→Q≤N →
   ∀(f:ℕ→ℝ) (M:ℝ),0≤M→(∀n,|f n|≤M) →
   ∀s,s⊆zU p Q→∀r,r=1∨r+1=Fintype.card za →
   (𝔼 x,(∑U∈s,zaa p a L f U x)^(2*r))≤(C*M*(N:ℝ)^ε)^(2*r):=by
 obtain ⟨C,hC,hb⟩:=zhb ε hε
 refine ⟨C,hC,?_⟩
 intro J _ _ p _ hinj a L Q N hs hQN f M hM hf s hsub r hr
 rw [zxl]
 exact hb p hinj L Q N hs hQN _ M hM (fun _ _=>hf _) s hsub r hr
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
namespace SquareDifference
open Finset
section SupportCounting
variable {J:Type*} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J→ℕ)
 [∀j,Fact (p j).Prime] (hinj:Function.Injective p)
include hinj
omit hinj in
lemma zxp {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))]
    (hinj : Function.Injective p) : Function.Injective (fun U : Finset J => ∏j∈U,p j) := by
  intro U W he
  dsimp only at he
  apply subset_antisymm
  all_goals intro j hj
  · have hjd : p j∣∏i∈W,p i := by rw [←he]; exact dvd_prod_of_mem p hj
    obtain ⟨i,hi,hji⟩ := ((Q8 : (p j).Prime).prime.dvd_finsetProd_iff p).mp hjd
    have heq : p j=p i := ((Q8 : (p i).Prime).eq_one_or_self_of_dvd (p j) hji).resolve_left
      (Q8 : (p j).Prime).ne_one
    simpa only [hinj heq] using hi
  · have hjd : p j∣∏i∈U,p i := by rw [he]; exact dvd_prod_of_mem p hj
    obtain ⟨i,hi,hji⟩ := ((Q8 : (p j).Prime).prime.dvd_finsetProd_iff p).mp hjd
    have heq : p j=p i := ((Q8 : (p i).Prime).eq_one_or_self_of_dvd (p j) hji).resolve_left
      (Q8 : (p j).Prime).ne_one
    simpa only [hinj heq] using hi
lemma zxq (Q:ℕ):(zcV p Q).card≤Q:=by
 calc
  _≤(Icc 1 Q).card:=card_le_card_of_injOn (fun U=>∏j∈U,p j)
   (fun U hU=>mem_Icc.mpr ⟨zjn p U,(mem_filter.mp hU).2⟩)
   (zxp p hinj).injOn
  _≤Q:=by simp
omit hinj in
lemma zxr {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))]
    (_ : Function.Injective p) (L : ℕ) (f : ℕ → ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀n<L,|f n|≤M) (U : Finset J) (x : zb p) :
    |zah p L f U x|≤M*(∏j∈U,p j : ℝ) := by
  unfold zah
  rw [Q5f,abs_inv,Q20 (Q0 L)]
  by_cases hL : L=0
  · rw [hL,Q61,inv_zero,zero_mul]; positivity
  have hg (z : zb p) : |zz p U z|≤(∏j∈U,p j : ℝ) := by
    rw [zz,abs_prod]
    apply prod_le_prod (fun _ _ => Q38 _)
    intro j hj
    unfold zbc
    split_ifs
    · have hjp : (1:ℝ)≤p j := by exact_mod_cast (Q8 : (p j).Prime).one_lt.le
      rw [Q20 (sub_nonneg.mpr hjp)]
      linarith
    · simpa only [zero_sub,abs_neg,abs_one] using (show (1:ℝ)≤p j by exact_mod_cast (Q8 : (p j).Prime).one_lt.le)
  have hs : |∑n∈range L,f n*zz p U (x-fun j => (n:ZMod (p j)))|≤
      (L:ℝ)*(M*(∏j∈U,p j : ℝ)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply Q65 (sum_le_sum (fun n hn => ?_))
    · rw [sum_const,card_range,Qc]
    · rw [Q5f]
      exact mul_le_mul (hf n (mem_range.mp hn)) (hg _) (Q38 _) hM
  exact Q65 (mul_le_mul_of_nonneg_left hs (by positivity)) (by
    rw [←Qd,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL),Q2c])
end SupportCounting
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Counting
variable {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ) [∀j,Fact (p j).Prime]
lemma zxs (hinj:Function.Injective p) (Q:ℕ):(zU p Q).card≤Q :=
 LiftAnalysis.SquareDifference.zxq p hinj Q
lemma zxt (hinj:Function.Injective p) (a L:ℕ) (f:ℕ→ℝ) (M:ℝ) (hM:0≤M)
  (hf:∀n,|f n|≤M) (U:Finset J) (x:zb p) :
  |zaa p a L f U x|≤M*(∏j∈U,p j:ℝ):=by
 rw [zkC]
 exact LiftAnalysis.SquareDifference.zxr p hinj L _ M hM (fun n _=>hf _) U _
end Counting
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference.PairBridge
open LiftAnalysis.SquareDifference
section Outside
variable {J:Type*} [instFintypeJ:Fintype J] [DecidableEq J] (p:J→ℕ) [instNeZeropj:∀j,NeZero (p j)] (B:Finset J)
def zbI (a:zb (zr p B)):zb p :=
 fun j=>if hj:j∈B then 0 else a ⟨j,hj⟩
lemma zxu {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)]
  (B:Finset J) (a:zb (zr p B)) :
  Disjoint (zT p (zbI p B a)) B:=by
 apply disjoint_left.mpr
 intro j hj hB
 simp [zT,zbI,hB] at hj
lemma zkD (a:zb (zr p B)) (x:zb p) :
  zq p (zbI p B a) x=zq (zr p B) a (zau p B x):=by
 rw [zku p B]
 have ho:zau p B (zbI p B a)=a:=by
  funext j
  simp only [zau,zbI,j.property,dite_false]
 have hr:zbn p B (zbI p B a) x=1:=by
  apply prod_eq_one
  intro j hj
  simp only [zbI,hj,dite_true,zero_mul,Q12]
 rw [hr,ho,Q2c]
lemma zxv {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)]
  (B:Finset J) (a:zb (zr p B)) :
  zk p (zbI p B a)=zk (zr p B) a:=by
 unfold zk zT
 rw [prod_filter]
 have he:(∏j,if zbI p B a j≠0 then p j else 1)=
   ∏j∈Bᶜ,if zbI p B a j≠0 then p j else 1:=by
  symm
  apply prod_subset (subset_univ _)
  intro j _ hj
  have hB:j∈B:=by simpa using hj
  simp [zbI,hB]
 rw [he,prod_filter]
 rw [prod_subtype Bᶜ (fun j=>mem_compl) (fun j=>if zbI p B a j≠0 then p j else 1)]
 apply prod_congr rfl
 intro j _
 simp only [zbI,j.property,dite_false,zr]
lemma zhc {E:Type*} [AddCommMonoid E] [Module ℚ≥0 E]
  (f:zb (zr p B)→E) :
  (𝔼 x:zb p,f (zau p B x))=𝔼 y,f y:=by
 let e:=Equiv.piEquivPiSubtypeProd (fun j:J=>j∈B) (fun j=>ZMod (p j))
 rw [Q2 e (fun x=>f (zau p B x)) (fun x=>f x.2) (fun _=>rfl)]
 rw [←univ_product_univ,expect_product]
 simp only [Q1]
def zaI (z:zb p) (x:zb (zr p B)):zb p :=
 fun j=>if hj:j∈B then z j else x ⟨j,hj⟩
lemma zhd {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)]
  (B:Finset J) (z x:zb p) :
  zaI p B z (zau p B x)=zs B z x:=by
 funext j
 simp only [zaI,zau,zs]
 split_ifs <;> rfl
lemma zxw (F:zb p→ℂ) (z:zb p)
  (a:zb (zr p B)) :
  zt p (fun x=>F (zs B z x)) (zbI p B a)=
   zt (zr p B) (fun x=>F (zaI p B z x)) a:=by
 simp only [zt,zkD]
 rw [←zhc p B (fun x=>F (zaI p B z x)*conj (zq (zr p B) a x))]
 simp only [zhd]
lemma zxx (L:ℕ) (f:ℕ→ℝ) (a:zb (zr p B)) :
  zaZ p L f (zbI p B a)=zaZ (zr p B) L f a:=by
 simp only [zaZ,zkD]
 rfl
lemma zxy (L Q H:ℕ) (f:ℕ→ℝ)
  (hHQ:H*(∏j∈B,p j)≤Q) (z:zb p) (a:zb (zr p B))
  (ha:zk (zr p B) a≤H) :
  zt (zr p B)
   (fun x=>(zN p L Q f (zaI p B z x):ℂ)) a=
   zaZ (zr p B) L (zdJ p B z f) a:=by
 rw [←zxw p B (fun x=>(zN p L Q f x:ℂ)) z a,zwV p L Q H f B hHQ z _
  (by rwa [zxv]) (zxu p B a),zxx]
lemma zkE (F:zb p→ℝ) (z:zb p) :
  (𝔼 x,F (zaI p B z x)^2)≤(∏j∈B,p j:ℝ)*(𝔼 x,F x^2):=by
 have h:=zjh (fun x=>F x^2) (fun _=>Q7 _) B z
 rw [←zhc p B (fun x=>F (zaI p B z x)^2)]
 simpa only [zhd,Q1b] using h
end Outside
end SquareDifference.PairBridge
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
section TensorFreeze
variable {J V:Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J→Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (M L:∀j,((V→X j)→ℝ) →ₗ[ℝ] ℝ)
def zhe (B:Finset J):((V→∀j,X j)→ℝ) →ₗ[ℝ] ℝ where
 toFun F:=zm M (fun z=>zm L (fun x=>F (fun v j=>if j∈B then z v j else x v j)))
 map_add' F G:=by
  simp only [Q75]
  simp only [←Pi.add_def,map_add]
 map_smul' c F:=by
  simp only [Q60,←Pi.smul_def,Q9a,Q53]
lemma zkG (B : Finset J) (hL : ∀j,L j (fun _ => 1)=1)
    (hML : ∀j,j∉B → M j=L j) (F : (V → ∀j,X j) → ℝ) :
    zm M (fun z => zm L (fun x => F (fun v j => if j∈B then z v j else x v j)))=zm M F := by
  have hd (y : V → ∀j,X j) : zy (zhe M L B) y=zy (zm M) y := by
    change zm M (fun z => zm L (fun x => if (fun v j => if j∈B then z v j else x v j)=y then 1 else 0))=_
    have hind (z x : V → ∀j,X j) :
        (if (fun v j => if j∈B then z v j else x v j)=y then (1:ℝ) else 0)=
        ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else (if (fun v => x v j)=(fun v => y v j) then 1 else 0) := by
      have he : (fun v j => if j∈B then z v j else x v j)=y ↔
          ∀j,(if j∈B then (fun v => z v j) else (fun v => x v j))=(fun v => y v j) := by
        constructor
        · intro h j; funext v; simpa only [ite_apply] using congrFun (congrFun h v) j
        · intro h; funext v j; simpa only [ite_apply] using congrFun (h j) v
      simp only [he]
      rw [←zdP]
      apply prod_congr rfl
      intro j _
      split_ifs <;> rfl
    simp_rw [hind]
    have hi (z : V → ∀j,X j) :
        zm L (fun x => ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else (if (fun v => x v j)=(fun v => y v j) then 1 else 0))=
        ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else zy (L j) (fun v => y v j) := by
      rw [zcS L (fun j w => if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
        else (if w=(fun v => y v j) then 1 else 0))]
      apply prod_congr rfl
      intro j _
      by_cases hj : j∈B
      · simp only [hj,Q25]
        by_cases hz : (fun v => z v j)=(fun v => y v j)
        · simp only [hz,Q25,hL]
        · simp only [hz,Q1f]
          exact (L j).map_zero
      · simp only [hj,Q1f,zy]
    simp_rw [hi]
    rw [zcS M (fun j w => if j∈B then (if w=(fun v => y v j) then 1 else 0)
      else zy (L j) (fun v => y v j)),ziF]
    apply prod_congr rfl
    intro j _
    by_cases hj : j∈B
    · simp only [hj,Q25,zy]
    · simp only [hj,Q1f,hML j hj]
      simpa only [Pi.smul_def,Q16,Q10,hL] using
        (L j).map_smul (zy (L j) (fun v => y v j)) (fun _ => (1:ℝ))
  change zhe M L B F=zm M F
  rw [zdk (zhe M L B),zdk (zm M)]
  exact sum_congr rfl (fun y _ => congrArg (fun t => t*F y) (hd y))
end TensorFreeze
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section TensorPair
variable {J V:Type*} [Fintype J] [instDecidableEqJ:DecidableEq J] [Fintype V] [DecidableEq V]
 {X Ω:J→Type*} [instFintypeXj:∀j,Fintype (X j)] [∀j,DecidableEq (X j)] [∀j,Fintype (Ω j)]
 (L:∀j,((V→X j)→ℝ) →ₗ[ℝ] ℝ) (u v:V)
 (a b:∀j,Ω j→X j)
def zkH:(((∀j,X j)×(∀j,X j))→ℝ) →ₗ[ℝ] ℝ where
 toFun F:=zm L (fun z=>F (z u,z v))
 map_add' F G:=by simp only [Q75,←Pi.add_def,map_add]
 map_smul' c F:=by simp only [Q60,←Pi.smul_def,Q9a,Q53]
def zkI:(((∀j,X j)×(∀j,X j))→ℝ) →ₗ[ℝ] ℝ where
 toFun F:=𝔼 w:∀j,Ω j,F (fun j=>a j (w j),fun j=>b j (w j))
 map_add' F G:=by simp only [Q75,expect_add_distrib]
 map_smul' c F:=by simp only [Q60,Q16,mul_expect,Q53]
lemma zxD {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [(j : J) → DecidableEq (X j)] (x y r s : ∀j,X j) :
    (if (x,y)=(r,s) then (1:ℝ) else 0)=∏j,if (x j,y j)=(r j,s j) then 1 else 0 := by
  rw [zdP]
  congr 1
  apply propext
  constructor
  · intro h; cases h; simp
  · intro h
    apply Prod.ext
    · funext j; exact congrArg Prod.fst (h j)
    · funext j; exact congrArg Prod.snd (h j)
lemma zxE
  (hloc:∀j (F:X j→X j→ℝ),L j (fun z=>F (z u) (z v))=𝔼 w,F (a j w) (b j w))
  (F:(∀j,X j)→(∀j,X j)→ℝ) :
  zm L (fun z=>F (z u) (z v))=
   𝔼 w:∀j,Ω j,F (fun j=>a j (w j)) (fun j=>b j (w j)):=by
 have hd (y:(∀j,X j)×(∀j,X j)) :
   zy (zkH L u v) y=zy (zkI a b) y:=by
  rcases y with ⟨r,s⟩
  change zm L (fun z=>if (z u,z v)=(r,s) then (1:ℝ) else 0)=
   𝔼 w:∀j,Ω j,if ((fun j=>a j (w j)),(fun j=>b j (w j)))=(r,s) then 1 else 0
  simp_rw [zxD]
  rw [zcS L (fun j z=>if (z u,z v)=(r j,s j) then 1 else 0)]
  rw [zdV (fun j w=>if (a j w,b j w)=(r j,s j) then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro j _
  exact hloc j (fun x y=>if (x,y)=(r j,s j) then 1 else 0)
 change zkH L u v (fun z=>F z.1 z.2)=zkI a b (fun z=>F z.1 z.2)
 rw [zdk,zdk]
 exact sum_congr rfl (fun y _=>congrArg (fun t=>t*F y.1 y.2) (hd y))
end TensorPair
section PiProduct
variable {J:Type*} [Fintype J] [DecidableEq J] {X Y:J→Type*}
 [∀j,Fintype (X j)] [∀j,Fintype (Y j)]
def zxF:(∀j,X j×Y j)≃(∀j,X j)×(∀j,Y j) where
 toFun z:=(fun j=>(z j).1,fun j=>(z j).2)
 invFun z j:=(z.1 j,z.2 j)
 left_inv _:=rfl
 right_inv _:=rfl
lemma zxG (F:(∀j,X j)→(∀j,Y j)→ℝ) :
  (𝔼 w:∀j,X j×Y j,F (fun j=>(w j).1) (fun j=>(w j).2))=𝔼 x,𝔼 y,F x y:=by
 rw [Q2 zxF (fun w=>F (fun j=>(w j).1) (fun j=>(w j).2)) (fun w=>F w.1 w.2) (fun _=>rfl)]
 rw [←univ_product_univ,expect_product]
end PiProduct
lemma zxH {p:ℕ} [Fact p.Prime]
  (hp:zG≤(p:ℝ)) (k:ℕ) (G:ZMod p→ZMod p→ℝ) :
  zac (fun z=>G (z (zf k)) (z (zf (k+1))))=
   𝔼 w:(ZMod p)ˣ×ZMod p,G w.2 (w.2+(w.1:ZMod p)^2):=by
 rw [zpB hp,zcD,←univ_product_univ,expect_product]
lemma zxI {J V:Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  (p:J→ℕ) [∀j,Fact (p j).Prime]
  (L:∀j,((V→ZMod (p j))→ℝ) →ₗ[ℝ] ℝ) (u v:V)
  (hloc:∀j (G:ZMod (p j)→ZMod (p j)→ℝ),L j
   (fun z=>G (z u) (z v))=𝔼 w:(ZMod (p j))ˣ×ZMod (p j),G w.2 (w.2+(w.1:ZMod (p j))^2))
  (F:(∀j,ZMod (p j))→(∀j,ZMod (p j))→ℝ) :
  zm L (fun z=>F (z u) (z v))=
   𝔼 w:∀j,(ZMod (p j))ˣ×ZMod (p j),
    F (fun j=>(w j).2) (fun j=>(w j).2+((w j).1:ZMod (p j))^2):=by
 exact zxE (X:=fun j=>ZMod (p j))
  (Ω:=fun j=>(ZMod (p j))ˣ×ZMod (p j)) L u v
  (fun j (w:(ZMod (p j))ˣ×ZMod (p j))=>w.2)
  (fun j (w:(ZMod (p j))ˣ×ZMod (p j))=>w.2+(w.1:ZMod (p j))^2) hloc F
lemma zkJ [Fintype za] [DecidableEq za] {J:Type*} [Fintype J] [DecidableEq J]
  (p:J→ℕ) [∀j,Fact (p j).Prime] (hp:∀j,zG≤(p j:ℝ))
  (k:ℕ) (F:(∀j,ZMod (p j))→(∀j,ZMod (p j))→ℝ) :
  zm (fun j=>zac (p:=p j))
   (fun z=>F (z (zf k)) (z (zf (k+1))))=
   𝔼 w:∀j,(ZMod (p j))ˣ,𝔼 x:∀j,ZMod (p j),F x (fun j=>x j+(w j:ZMod (p j))^2):=by
 calc
  _=𝔼 w:∀j,(ZMod (p j))ˣ×ZMod (p j),
    F (fun j=>(w j).2) (fun j=>(w j).2+((w j).1:ZMod (p j))^2):=by
   apply zxI p (fun j=>zac (p:=p j))
    (zf k) (zf (k+1))
   intro j G
   exact zxH (hp j) k G
  _=_:=zxG (fun (w:∀j,(ZMod (p j))ˣ) (x:∀j,ZMod (p j)) =>
   F x (fun j=>x j+(w j:ZMod (p j))^2))
lemma zxJ {J:Type*} [Fintype J] [DecidableEq J]
  {X:J→Type*} [∀j,Fintype (X j)] [∀j,Nonempty (X j)] (B:Finset J)
  {E:Type*} [AddCommMonoid E] [Module ℚ≥0 E]
  (F:(∀j:{j:J // j∉B},X j.val)→E) :
  (𝔼 x:∀j,X j,F (fun j=>x j.val))=𝔼 x,F x:=by
 let e:=Equiv.piEquivPiSubtypeProd (fun j:J=>j∈B) X
 rw [Q2 e (fun x=>F (fun j=>x j.val)) (fun x=>F x.2) (fun _=>rfl)]
 rw [←univ_product_univ,expect_product]
 simp only [Q1]
section FrozenPair
variable [Fintype za] [DecidableEq za]
open LiftAnalysis.SquareDifference PairBridge
variable {J:Type*} [Fintype J] [DecidableEq J]
 (p:J→ℕ) [∀j,Fact (p j).Prime] (hp:∀j,zG≤(p j:ℝ))
include hp in
lemma zxK (k:ℕ) (B:Finset J) (r s:zb p)
  (F G:zb p→ℝ) :
  (zm (fun j=>zac (p:=p j)) (fun z =>
   F (zs B r (z (zf k)))*
   G (zs B s (z (zf (k+1))))):ℂ)=
   zeg (zr p B)
    (fun x=>(F (zaI p B r x):ℂ))
    (fun x=>(G (zaI p B s x):ℂ)):=by
 rw [zkJ p hp k (fun x y=>F (zs B r x)*G (zs B s y))]
 have he (w:∀j,(ZMod (p j))ˣ) (x:zb p) :
   zs B s (fun j=>x j+(w j:ZMod (p j))^2)=
    zaI p B s ((zau p B x)+(fun j:{j:J // j∉B}=>(w j.val:ZMod (p j.val))^2)):=by
  funext j
  simp only [zs,zaI,Q75,zau]
  split_ifs <;> rfl
 simp_rw [←zhd p B r,he]
 have hbase (w:∀j,(ZMod (p j))ˣ):=zhc p B
  (fun x=>F (zaI p B r x)*G (zaI p B s (x+(fun j:{j:J // j∉B}=>(w j.val:ZMod (p j.val))^2))))
 simp_rw [hbase]
 rw [zxJ (X:=fun j=>(ZMod (p j))ˣ) B
  (fun w=>𝔼 x,F (zaI p B r x)*G (zaI p B s (x+(fun j=>(w j:ZMod (p j.val))^2))))]
 simp only [zeg,expect_eq_sum_div_card,Q81,Q57,
  Q18,Q48]
end FrozenPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zhf {Ω:Type*} [Fintype Ω] [DecidableEq Ω]
 (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (hL:∀F,(∀z,0≤F z)→0≤L F) (z:Ω) :
 0≤zy L z:=hL _ (fun x=>by split_ifs <;> norm_num)
lemma zxL {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : ∀F,(∀z,0≤F z) → 0≤L F)
    (F : Ω → ℝ) (C : ℝ) (hF : ∀z,zy L z≠0 → |F z|≤C) :
    |L F|≤C*L (fun _ => 1) := by
  rw [zdk L F,zdk L (fun _ => 1)]
  calc
    _ ≤ ∑z,|zy L z*F z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑z,zy L z*C := by
      apply sum_le_sum
      intro z _
      by_cases hz : zy L z=0
      · simp only [hz,zero_mul,abs_zero,le_refl]
      · rw [Q5f,Q20 (zhf L hL z)]
        exact mul_le_mul_of_nonneg_left (hF z hz) (zhf L hL z)
    _ = _ := by simp only [Q10,mul_sum,zy]; apply sum_congr rfl; intros; ring
lemma zxM {Ω A:Type*} [Fintype Ω] [DecidableEq Ω]
  (L:(Ω→ℝ) →ₗ[ℝ] ℝ) (hL:∀F,(∀z,0≤F z)→0≤L F)
  (T:Ω→A) (P:A→Prop) [DecidablePred P]
  (hP:L (fun x=>if P (T x) then 0 else 1)=0)
  (z:Ω) (hz:zy L z≠0):P (T z):=by
 by_contra hn
 have hle:zy L z≤L (fun x=>if P (T x) then 0 else 1):=by
  apply zdW L hL
  intro x
  by_cases hx:x=z
  · subst x; simp only [Q25,hn,Q1f,le_refl]
  · simp only [hx,Q1f]; split_ifs <;> norm_num
 rw [hP] at hle
 exact hz (le_antisymm hle (zhf L hL z))
section Localized
variable {J V:Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J→Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (L:∀j,((V→X j)→ℝ) →ₗ[ℝ] ℝ)
 (hL:∀j F,(∀z,0≤F z)→0≤L j F) (hm:∀j,L j (fun _=>1)=1)
include hL hm in
lemma zxN (B:Finset J) (W:(V→∀j,X j)→ℝ)
  (F G:(∀j,X j)→ℝ) (u v:V) (C E:ℝ) (hC:0≤C) (_:0≤E)
  (hW:∀(z x:V→∀j,X j),W (fun v j=>if j∈B then z v j else x v j)=W z)
  (hWC:∀z,|W z|≤C)
  (hpair:∀z,zy (zm L) z≠0 →
   |zm L (fun x=>F (fun j=>if j∈B then z u j else x u j)*
    G (fun j=>if j∈B then z v j else x v j))|≤E) :
  |zm L (fun z=>W z*F (z u)*G (z v))|≤C*E:=by
 rw [←zkG L L B hm (fun _ _=>rfl)]
 have hh (z:V→∀j,X j) :
   zm L (fun x=>W (fun v j=>if j∈B then z v j else x v j)*
    F (fun j=>if j∈B then z u j else x u j)*G (fun j=>if j∈B then z v j else x v j))=
   W z*zm L (fun x=>F (fun j=>if j∈B then z u j else x u j)*
    G (fun j=>if j∈B then z v j else x v j)):=by
  simp_rw [hW,Qd]
  exact (zm L).map_smul (W z) _
 simp_rw [hh]
 have hpos:=zdA L hL
 have hmass:zm L (fun _=>1)=1:=by
  simpa only [prod_const_one,hm] using zcS L (fun _ _=>(1:ℝ))
 have hb:=zxL (zm L) hpos
  (fun z=>W z*zm L (fun x=>F (fun j=>if j∈B then z u j else x u j)*
   G (fun j=>if j∈B then z v j else x v j))) (C*E) (by
    intro z hz
    rw [Q5f]
    exact mul_le_mul (hWC z) (hpair z hz) (Q38 _) hC)
 simpa only [hmass,Q10] using hb
end Localized
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zxO [Fintype za] [DecidableEq za]
  {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ) [∀j,Fact (p j).Prime]
  (hp:∀j,zG≤(p j:ℝ)) (k:ℕ)
  (z:za→zb p)
  (hz:zy (zm (fun j=>zac (p:=p j))) z≠0) :
  ∀j,z (zf (k+1)) j-z (zf k) j≠0 ∧
   IsSquare (z (zf (k+1)) j-z (zf k) j):=by
 classical
 let P:zb p×zb p→Prop:=fun xy =>
  ∀j,xy.2 j-xy.1 j≠0∧IsSquare (xy.2 j-xy.1 j)
 have hprob:zm (fun j=>zac (p:=p j))
   (fun z=>if P (z (zf k),z (zf (k+1))) then 0 else 1)=0:=by
  rw [zkJ p hp k (fun x y=>if P (x,y) then 0 else 1)]
  have hp' (w:∀j,(ZMod (p j))ˣ) (x:zb p) :
    P (x,fun j=>x j+(w j:ZMod (p j))^2):=by
   intro j
   dsimp only
   rw [add_sub_cancel_left]
   exact ⟨Q91 _ (Units.ne_zero _),⟨(w j:ZMod (p j)),by ring⟩⟩
  simp only [hp',Q25,Q1]
 exact zxM _
  (zdA _ (fun _=>zeD))
  (fun z=>(z (zf k),z (zf (k+1)))) P hprob z hz
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zao {V:Type*} (u v:V):={w:V // w≠u∧w≠v}
instance {V:Type*} [Fintype V] [DecidableEq V] (u v:V):Fintype (zao u v):=inferInstanceAs (Fintype {w:V // w≠u∧w≠v})
instance {V:Type*} [DecidableEq V] (u v:V):DecidableEq (zao u v):=inferInstanceAs (DecidableEq {w:V // w≠u∧w≠v})
lemma zxP {V E:Type*} [Fintype V] [DecidableEq V] [CommMonoid E]
  (u v:V) (huv:u≠v) (f:V→E) :
  (∏w,f w)=f u*f v*∏w:zao u v,f w.val:=by
 rw [←prod_mul_prod_compl {u,v} f]
 rw [prod_insert (by simpa using huv),prod_singleton]
 congr 1
 exact prod_subtype _ (fun w=>by simp only [mem_compl,mem_insert,mem_singleton,not_or]) f
lemma zkK {V:Type*} [Fintype V] [DecidableEq V] (u v:V) (huv:u≠v) :
  Fintype.card (zao u v)+2=Fintype.card V:=by
 have he:Fintype.card (zao u v)=({u,v}ᶜ:Finset V).card:=by
  change Fintype.card {w:V // w≠u∧w≠v}=_
  rw [Q9f]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,Q62,mem_compl,mem_insert,mem_singleton,not_or]
 rw [he,card_compl,card_insert_of_notMem (by simpa using huv),card_singleton]
 have ht:2≤Fintype.card V:=by
  have hcard:=card_le_univ ({u,v}:Finset V)
  simpa [huv] using hcard
 omega
lemma zxQ {V X I:Type*} [Fintype V] [DecidableEq V] [Fintype I]
  (L:((V→X)→ℝ) →ₗ[ℝ] ℝ) (u v:V) (huv:u≠v)
  (F G:X→ℝ) (f:zao u v→I→X→ℝ) :
  zj L (fun w=>if hu:w=u then F else if hv:w=v then G else
   fun x=>∑i,f ⟨w,hu,hv⟩ i x)=
  ∑a:zao u v→I,L (fun z=>F (z u)*G (z v)*∏w,f w (a w) (z w.val)):=by
 classical
 unfold zj
 have he (z:V→X):(∏w,(if hu:w=u then F else if hv:w=v then G else
   fun x=>∑i,f ⟨w,hu,hv⟩ i x) (z w))=
   ∑a:zao u v→I,F (z u)*G (z v)*∏w,f w (a w) (z w.val):=by
  rw [zxP u v huv]
  simp only [dite_true,Q7e huv,dite_false]
  have hw (w:zao u v) :
    (if hu:w.val=u then F else if hv:w.val=v then G else
     fun x=>∑i,f ⟨w.val,hu,hv⟩ i x) (z w.val)=∑i,f w i (z w.val):=by
   rcases w with ⟨w,hw⟩
   simp only [hw.1,hw.2,dite_false]
  simp_rw [hw]
  rw [Q3a,mul_sum]
 simp_rw [he]
 have hs:(fun z:V→X=>∑a:zao u v→I,F (z u)*G (z v)*∏w,f w (a w) (z w.val))=
   ∑a:zao u v→I,fun z:V→X=>F (z u)*G (z v)*∏w,f w (a w) (z w.val):=by
  funext z
  exact (Q68 z (univ:Finset (zao u v→I))
   (fun a z=>F (z u)*G (z v)*∏w,f w (a w) (z w.val))).symm
 rw [hs,Q98]
lemma zxR {J:Type*} [DecidableEq J] (p:J→ℕ)
  (hp:∀j,1≤p j) (U W:Finset J):(∏j∈U∪W,p j)≤(∏j∈U,p j)*(∏j∈W,p j):=by
 have hge:1≤∏j∈U∩W,p j:=one_le_prod (fun j _=>hp j)
 calc
  _≤(∏j∈U∪W,p j)*(∏j∈U∩W,p j):=Nat.le_mul_of_pos_right _ (by omega)
  _=_:=prod_union_inter
lemma zxS {J I:Type*} [DecidableEq J] (p:J→ℕ)
  (hp:∀j,1≤p j) (s:Finset I) (U:I→Finset J) :
  (∏j∈s.biUnion U,p j)≤∏i∈s,∏j∈U i,p j:=by
 classical
 induction s using Qe with
 | empty=>simp
 | @insert i s hi ih =>
  rw [biUnion_insert,prod_insert hi]
  exact (zxR p hp _ _).trans (Qa6 _ ih)
lemma zxT {J:Type*} [Fintype J] [DecidableEq J]
  (p:J→ℕ) [∀j,NeZero (p j)] (a L:ℕ) (f:ℕ→ℝ) (U:Finset J)
  (x y:zb p) (hxy:∀j∈U,x j=y j):zaa p a L f U x=zaa p a L f U y:=by
 unfold zaa
 congr 1
 apply sum_congr rfl
 intro n hn
 congr 1
 unfold zz
 apply prod_congr rfl
 intro j hj
 simp only [Q74,hxy j hj]
section PieceBound
variable {J V:Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 (p:J→ℕ) [∀j,Fact (p j).Prime]
lemma zxU (hinj : Function.Injective p)
    (Llaw : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀j F,(∀z,0≤F z) → 0≤Llaw j F) (hmass : ∀j,Llaw j (fun _ => 1)=1)
    (u v : V) (a : V → ℕ) (L : ℕ) (f : V → ℕ → ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀v n,|f v n|≤M) (T : ℕ) (U : zao u v → Finset J)
    (hU : ∀w,∏j∈U w,p j≤T) (F G : zb p → ℝ) (E : ℝ) (hE : 0≤E)
    (hpair : ∀(B : Finset J),(∏j∈B,p j)≤T^(Fintype.card (zao u v)) →
      ∀z,zy (zm Llaw) z≠0 →
      |zm Llaw (fun x => F (zs B (z u) (x u))*
        G (zs B (z v) (x v)))|≤E) :
    |zm Llaw (fun z =>
      (∏w,zaa p (a w.val) L (f w.val) (U w) (z w.val))*F (z u)*G (z v))|≤
      (M*T)^(Fintype.card (zao u v))*E := by
  classical
  let B := univ.biUnion U
  have hB : (∏j∈B,p j)≤T^(Fintype.card (zao u v)) := by
    apply (zxS p (fun j => (Q8 : (p j).Prime).one_lt.le) univ U).trans
    calc
      _ ≤ ∏w : zao u v,T := prod_le_prod' (fun w _ => hU w)
      _ = _ := by simp
  apply zxN Llaw hpos hmass B
    (fun z => ∏w,zaa p (a w.val) L (f w.val) (U w) (z w.val)) F G u v
    ((M*T)^(Fintype.card (zao u v))) E (Q32 (mul_nonneg hM (Q0 T)) _) hE
  · intro z x
    apply prod_congr rfl
    intro w _
    apply zxT p
    intro j hj
    have hjB : j∈B := mem_biUnion.mpr ⟨w,mem_univ _,hj⟩
    simp only [hjB,Q25]
  · intro z
    rw [abs_prod]
    calc
      _ ≤ ∏w : zao u v,M*T := by
        apply prod_le_prod (fun _ _ => Q38 _)
        intro w _
        apply (zxt p hinj (a w.val) L (f w.val) M hM (hf w.val) (U w) (z w.val)).trans
        apply mul_le_mul_of_nonneg_left _ hM
        exact_mod_cast hU w
      _ = _ := by simp
  · intro z hz
    exact hpair B hB z hz
end PieceBound
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Truncate
variable {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ) [instFactNatPrimepj:∀j,Fact (p j).Prime]
def zcY (Q T:ℕ) (keep:Finset za) (v:za):Finset (Finset J) :=
 if v∈keep then zU p Q else (zU p Q).filter (fun U=>∏j∈U,p j≤T)
lemma zkL {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),Fact (Nat.Prime (p j))] (Q T:ℕ) (keep:Finset za) (v:za) :
  zcY p Q T keep v⊆zU p Q:=by
 unfold zcY
 split_ifs
 · exact Subset.rfl
 · exact filter_subset _ _
lemma zxV {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),Fact (Nat.Prime (p j))] (Q T:ℕ) (keep:Finset za) (v:za)
  (U:Finset J) (hU:U∈zU p Q\zcY p Q T keep v):T<∏j∈U,p j:=by
 have hu:=mem_sdiff.mp hU
 unfold zcY at hu
 split_ifs at hu with hv
 · exact False.elim (hu.2 hu.1)
 · exact Q82 (fun h=>hu.2 (mem_filter.mpr ⟨hu.1,h⟩))
def zcZ (a:za→ℕ) (L Q T:ℕ) (keep:Finset za)
  (f:za→ℕ→ℝ) (v:za) (x:zb p):ℝ :=
 ∑U∈zcY p Q T keep v,zaa p (a v) L (f v) U x
lemma zxW (a:za→ℕ) (L Q T:ℕ) (keep:Finset za)
  (f:za→ℕ→ℝ) (v:za) :
  zal p (a v) L Q (f v)-zcZ p a L Q T keep f v=
   fun x=>∑U∈zU p Q\zcY p Q T keep v,zaa p (a v) L (f v) U x:=by
 funext x
 exact (eq_sub_iff_add_eq.mpr (sum_sdiff (zkL p Q T keep v))).symm
lemma zkM {V X:Type*} [Fintype V] [DecidableEq V]
  [Nontrivial V] [Fintype X] (Llaw:((V→X)→ℝ) →ₗ[ℝ] ℝ)
  (hmar:∀(v:V) (g:X→ℝ),Llaw (fun z=>g (z v))=𝔼 x,g x)
  (F:V→X→ℝ) (R:ℝ)
  (hm:∀v r,r+1=Fintype.card V→(𝔼 x,F v x^(2*r))≤R^(2*r))
  (v w:V) :
  Llaw (fun z=>|F w (z w)|^(2*Fintype.card {w:V // w≠v}))≤
   1*R^(2*Fintype.card {w:V // w≠v}):=by
 rw [hmar w (fun x=>|F w x|^(2*Fintype.card {w:V // w≠v}))]
 simp only [(even_two_mul _).pow_abs,Q2c]
 apply hm
 rw [Qb9]
 simp only [Fintype.card_unique]
 exact Q56 (Q40 Q77)
lemma zxX (hp:∀j,max zG zaQ≤(p j:ℝ))
  (a:za→ℕ) (L Q T:ℕ) (hT:0<T) (keep:Finset za)
  (f:za→ℕ→ℝ) (R:ℝ)
  (hm:∀v s,s⊆zU p Q→(𝔼 x,(∑U∈s,zaa p (a v) L (f v) U x)^2)≤R^2)
  (v:za) :
  zB (zH (zm (fun j=>zac (p:=p j))) (Equiv.funSplitAt v _))
   (zal p (a v) L Q (f v)-zcZ p a L Q T keep f v)≤
   (T:ℝ)^(-(1:ℝ)/32)*(1*R^2):=by
 rw [zxW]
 apply (zqi p hp v _
  (zaa p (a v) L (f v)) (fun U _=>zxi p (a v) L (f v) U)
  T (by exact_mod_cast hT) (fun U hU=>by exact_mod_cast (zxV p Q T keep v U hU).le)).trans
 simpa only [Q2c] using mul_le_mul_of_nonneg_left (hm v _ sdiff_subset)
  (Qb (Q0 T) (-(1:ℝ)/32))
lemma zxY {V X:Type*} [Fintype V] [DecidableEq V]
  [Nontrivial V] [Fintype X] [Nonempty X] [DecidableEq X]
  (Llaw:((V→X)→ℝ) →ₗ[ℝ] ℝ) (hpos:∀F,(∀z,0≤F z)→0≤Llaw F)
  (hmar:∀(v:V) (g:X→ℝ),Llaw (fun z=>g (z v))=𝔼 x,g x)
  (F G:V→X→ℝ) (T R:ℝ) (hT:0<T) (hR:0≤R)
  (henergy:∀v,zB (zH Llaw (Equiv.funSplitAt v X)) (F v-G v)≤T^(-(1:ℝ)/32)*(1*R^2))
  (hmF:∀v r,r+1=Fintype.card V→(𝔼 x,F v x^(2*r))≤R^(2*r))
  (hmG:∀v r,r+1=Fintype.card V→(𝔼 x,G v x^(2*r))≤R^(2*r)) :
  |zj Llaw F-zj Llaw G|≤
   (Fintype.card V:ℝ)*T^(-(1:ℝ)/64)*R^(Fintype.card V):=by
 have hb:=zjk Llaw hpos F G T 1 R hT Q90 hR henergy
  (fun v w=>⟨zkM Llaw hmar F R hmF v w,
   zkM Llaw hmar G R hmG v w⟩)
 simpa only [Q10] using hb
lemma zxZ {V:Type*} [Fintype V] [DecidableEq V]
  (Llaw:∀j,((V→ZMod (p j))→ℝ) →ₗ[ℝ] ℝ)
  (hm:∀j (v:V) (g:ZMod (p j)→ℝ),Llaw j (fun z=>g (z v))=𝔼 x,g x) :
  ∀(v:V) (g:zb p→ℝ),zm Llaw (fun z=>g (z v))=𝔼 x,g x:=by
 exact fun v g=>ziG Llaw v (fun j=>hm j v) g
lemma zkN (hp:∀j,max zG zaQ≤(p j:ℝ))
  (v:za) (g:zb p→ℝ) :
  zm (fun j=>zac (p:=p j)) (fun z=>g (z v))=𝔼 x,g x:=by
 exact zxZ p (fun j=>zac (p:=p j))
  (fun j=>zgh ((Q4e _ _).trans (hp j))) v g
lemma zkO (a:za→ℕ) (L Q:ℕ) (f:za→ℕ→ℝ) (R:ℝ)
  (hm:∀v s,s⊆zU p Q→∀r,r=1∨r+1=Fintype.card za →
   (𝔼 x,(∑U∈s,zaa p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
  ∀v r,r+1=Fintype.card za→(𝔼 x,zal p (a v) L Q (f v) x^(2*r))≤R^(2*r):=by
 exact fun v r hr=>hm v _ Subset.rfl r (Or.inr hr)
lemma zya (a:za→ℕ) (L Q T:ℕ) (keep:Finset za)
  (f:za→ℕ→ℝ) (R:ℝ)
  (hm:∀v s,s⊆zU p Q→∀r,r=1∨r+1=Fintype.card za →
   (𝔼 x,(∑U∈s,zaa p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
  ∀v r,r+1=Fintype.card za →
   (𝔼 x,zcZ p a L Q T keep f v x^(2*r))≤R^(2*r):=by
 exact fun v r hr=>hm v _ (zkL p Q T keep v) r (Or.inr hr)
lemma zkP (a:za→ℕ) (L Q:ℕ) (f:za→ℕ→ℝ) (R:ℝ)
  (hm:∀v s,s⊆zU p Q→∀r,r=1∨r+1=Fintype.card za →
   (𝔼 x,(∑U∈s,zaa p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
  ∀v s,s⊆zU p Q→(𝔼 x,(∑U∈s,zaa p (a v) L (f v) U x)^2)≤R^2:=by
 exact fun v s hs=>hm v s hs 1 (Or.inl rfl)
lemma zyb (hp:∀j,max zG zaQ≤(p j:ℝ))
  (a:za→ℕ) (L Q T:ℕ) (hT:0<T) (keep:Finset za)
  (f:za→ℕ→ℝ) (R:ℝ) (hR:0≤R)
  (hm:∀v s,s⊆zU p Q→∀r,r=1∨r+1=Fintype.card za →
   (𝔼 x,(∑U∈s,zaa p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
  |zj (zm (fun j=>zac (p:=p j))) (fun v=>zal p (a v) L Q (f v))-
   zj (zm (fun j=>zac (p:=p j))) (zcZ p a L Q T keep f)|≤
   (Fintype.card za:ℝ)*(T:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card za):=by
 exact zxY (zm (fun j=>zac (p:=p j)))
  (zdA _ (fun _=>zeD)) (zkN p hp)
  _ _ _ _ (by exact_mod_cast hT) hR
  (zxX p hp a L Q T hT keep f R (zkP p a L Q f R hm))
  (zkO p a L Q f R hm) (zya p a L Q T keep f R hm)
end Truncate
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zyc {D a b E:ℝ} (hD:0<D) (ha:0≤a) (hb:0≤b)
  (S:ℂ) (h:‖(D:ℂ)*S‖≤E) :
  ‖(a:ℂ)*(b:ℂ)*S‖≤a*b/D*E:=by
 have he:(a:ℂ)*(b:ℂ)*S=((a*b/D:ℝ):ℂ)*((D:ℂ)*S):=by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hD.ne']
 rw [he,Q36,Q1d,Q17,Q20 (Q58 (mul_nonneg ha hb) hD.le)]
 exact mul_le_mul_of_nonneg_left h (Q58 (mul_nonneg ha hb) hD.le)
section KernelPair
variable {I:Type*} [Fintype I] [DecidableEq I]
 (p:I→ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
 (R:Finset I) (c:∀i,ZMod (p i))
include hinj in
lemma zyd
  (H:ℝ) (hH:1≤H) (N:ℕ) (hN:1≤N)
  (hD:(zat p R:ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:H≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀b:ℚ,(b.den:ℝ)≤(N:ℝ)^((1:ℝ)/8) →
   b.den∣∏i,zi b.den (p i))
  (hcover':∀b:ℚ,b.den≤⌈(zat p R:ℝ)*H⌉₊ →
   b.den∣∏i,zi b.den (p i))
  (htwo:∀i,p i=2→i∈R)
  (hc:∀i∈R,if p i=2 then c i=1 else c i≠0)
  {q:ℕ} [NeZero q] (hq:N<q) (F G:ZMod q→ℂ)
  (hF:(∑x,‖F x‖^2)≤N) (hG:(∑x,‖G x‖^2)≤N)
  (hord:∀x y,F x*G y≠0→x.val<y.val∧y.val≤N)
  (hsquare:∀x y m,m∈range N.sqrt→(((m+1)^2:ℕ):ZMod q)=y-x→F x*G y=0)
  (s t:∀i,ZMod (ze (p i)))
  (hr:∀i∈R,zbm (p i) (c i)=t i-s i)
  (hs:∀z,F z≠0→∀i∈R,(z.val:ZMod (ze (p i)))=s i)
  (ht:∀z,G z≠0→∀i∈R,(z.val:ZMod (ze (p i)))=t i)
  (f g:zb (zr (fun i=>ze (p i)) R)→ℂ)
  (a b:ℝ) (ha:0≤a) (hb:0≤b)
  (hf:∀ξ,(zk (zr (fun i=>ze (p i)) R) ξ:ℝ)≤H →
   zt _ f ξ=(a:ℂ)*zaf _ N F ZMod.val ξ)
  (hg:∀ξ,(zk (zr (fun i=>ze (p i)) R) ξ:ℝ)≤H →
   zt _ g ξ=(b:ℂ)*zaf _ N G ZMod.val ξ) :
  ‖∑ξ∈univ.filter (fun ξ=>(zk (zr (fun i=>ze (p i)) R) ξ:ℝ)≤H),
   zt _ f (-ξ)*zt _ g ξ*zaH _ ξ‖ ≤
   a*b/(zat p R:ℝ)*(zaE*H^(-(1:ℝ)/3)):=by
 let m:=zr (fun i=>ze (p i)) R
 have hk:=zwl p R c hinj H hH N hN hD hHn hlarge hcover htwo hc hq F G hF hG hord hsquare
 rw [zwJ p hinj R c H _ N (Q94 _) hcover' htwo hc F G s t hr hs ht] at hk
 have hd:(∏i∈R,ze (p i))=zat p R:=rfl
 rw [hd] at hk
 let S:ℂ:=∑ξ:zb m,(if (zk m ξ:ℝ)≤H then zaH m ξ else 0)*
  zaf m N F ZMod.val (-ξ)*zaf m N G ZMod.val ξ
 have hscaled:=zyc (Nat.cast_pos.mpr (zgP p R)) ha hb S hk
 apply Q65 (le_of_eq ?_) hscaled
 congr 1
 change (∑ξ∈univ.filter (fun ξ:zb m=>(zk m ξ:ℝ)≤H),
  zt m f (-ξ)*zt m g ξ*zaH m ξ)=(a:ℂ)*(b:ℂ)*S
 dsimp only [S]
 simp only [mul_sum,Qa4,mul_ite,zero_mul,mul_zero]
 rw [←sum_filter]
 apply sum_congr rfl
 intro ξ hξ
 have hξ':=(mem_filter.mp hξ).2
 have hneg:zk m (-ξ)=zk m ξ:=by
  unfold zk zT
  congr 1
  ext j
  simp only [mem_filter,mem_univ,Q62,Pi.neg_apply,neg_ne_zero]
 rw [hf (-ξ) (by rwa [hneg]),hg ξ hξ']
 ring
end KernelPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Reindex
variable {J K:Type*} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] [instFintypeK:Fintype K] [instDecidableEqK:DecidableEq K]
 (p:J→ℕ) (m:K→ℕ) [instNeZeropj:∀j,NeZero (p j)] [∀k,NeZero (m k)]
 (e:K≃J) (hm:m=fun k=>p (e k))
def zbs:zb p≃zb m:=by
 subst m
 exact (Equiv.piCongrLeft (fun j=>ZMod (p j)) e).symm
lemma zye {J:Type*}
  {K:Type*}
  [Fintype J]
  [DecidableEq J]
  [Fintype K]
  [DecidableEq K]
  (p:J→ℕ)
  (m:K→ℕ)
  [∀ (j:J),NeZero (p j)]
  [∀ (k:K),NeZero (m k)]
  (e:K≃J)
  (hm:m=fun k=>p (e k)) (a:zb p) :
  zbs p m e hm (-a)= -zbs p m e hm a:=by
 subst m
 rfl
lemma zyf {J:Type*}
  {K:Type*}
  [Fintype J]
  [DecidableEq J]
  [Fintype K]
  [DecidableEq K]
  (p:J→ℕ)
  (m:K→ℕ)
  [∀ (j:J),NeZero (p j)]
  [∀ (k:K),NeZero (m k)]
  (e:K≃J)
  (hm:m=fun k=>p (e k)) (n:ℕ) :
  zbs p m e hm (fun j=>(n:ZMod (p j)))=(fun k=>(n:ZMod (m k))):=by
 subst m
 rfl
lemma zkQ {J:Type*}
  {K:Type*}
  [Fintype J]
  [DecidableEq J]
  [Fintype K]
  [DecidableEq K]
  (p:J→ℕ)
  (m:K→ℕ)
  [∀ (j:J),NeZero (p j)]
  [∀ (k:K),NeZero (m k)]
  (e:K≃J)
  (hm:m=fun k=>p (e k)) (a x:zb p) :
  zq m (zbs p m e hm a) (zbs p m e hm x)=zq p a x:=by
 subst m
 exact Qae e _ _ (fun _=>rfl)
lemma zkR {J:Type*}
  {K:Type*}
  [Fintype J]
  [DecidableEq J]
  [Fintype K]
  [DecidableEq K]
  (p:J→ℕ)
  (m:K→ℕ)
  [∀ (j:J),NeZero (p j)]
  [∀ (k:K),NeZero (m k)]
  (e:K≃J)
  (hm:m=fun k=>p (e k)) (a:zb p) :
  zk m (zbs p m e hm a)=zk p a:=by
 subst m
 simp only [zk,zT,prod_filter]
 exact Qae e _ _ (fun _=>rfl)
lemma zhg (F:zb p→ℂ) (a:zb p) :
  zt m (fun x=>F ((zbs p m e hm).symm x)) (zbs p m e hm a)=
   zt p F a:=by
 symm
 apply Q2 (zbs p m e hm)
 intro x
 simp only [Equiv.symm_apply_apply,zkQ]
lemma zyg (a:zb p) :
  zaH m (zbs p m e hm a)=zaH p a:=by
 subst m
 unfold zaH
 let u:=(Equiv.piCongrLeft (fun j=>(ZMod (p j))ˣ) e).symm
 have hu:(𝔼 x:∀j,(ZMod (p j))ˣ,
   zq (fun k=>p (e k)) (zbs p (fun k=>p (e k)) e rfl a)
    (fun k=>(x (e k):ZMod (p (e k)))^2))=
   𝔼 y:∀k,(ZMod (p (e k)))ˣ,
    zq (fun k=>p (e k)) (zbs p (fun k=>p (e k)) e rfl a)
     (fun k=>(y k:ZMod (p (e k)))^2) :=
  Q2 u _ _ (fun _=>rfl)
 rw [←hu]
 apply expect_congr rfl
 intro x _
 unfold zq
 exact Qae e _ _ (fun _=>rfl)
lemma zyh {Ω:Type*} [Fintype Ω]
  (N:ℕ) (F:Ω→ℂ) (n:Ω→ℕ) (a:zb p) :
  zaf m N F n (zbs p m e hm a)=zaf p N F n a:=by
 unfold zaf
 congr 1
 apply sum_congr rfl
 intro x _
 rw [←zyf p m e hm,zkQ]
lemma zyi (F G:zb p→ℂ) (H:ℝ) :
  (∑a∈univ.filter (fun a=>(zk m a:ℝ)≤H),
   zt m (fun x=>F ((zbs p m e hm).symm x)) (-a)*
   zt m (fun x=>G ((zbs p m e hm).symm x)) a*zaH m a)=
  ∑a∈univ.filter (fun a=>(zk p a:ℝ)≤H),
   zt p F (-a)*zt p G a*zaH p a:=by
 simp only [sum_filter]
 symm
 apply Q22 (zbs p m e hm)
 intro a
 rw [zkR,←zye,zhg,
  zhg,zyg]
end Reindex
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Indexed
variable {S J:Type*} [instFintypeS:Fintype S] [instDecidableEqS:DecidableEq S] [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ)
abbrev zI:S ⊕ J→ℕ:=Sum.elim ps p
def zbt (B:Finset J):Finset (S ⊕ J):=univ.disjSum B
@[simp] lemma zfH {S:Type*}
 {J:Type*}
 [Fintype S]
 [DecidableEq S]
 [Fintype J]
 [DecidableEq J] (B:Finset J) (s:S):Sum.inl s∈zbt (S:=S) B:=by simp [zbt]
@[simp] lemma zhh {S:Type*}
 {J:Type*}
 [Fintype S]
 [DecidableEq S]
 [Fintype J]
 [DecidableEq J] (B:Finset J) (j:J):Sum.inr j∈zbt (S:=S) B↔j∈B:=by simp [zbt]
def outsideSumEquiv (B:Finset J) :
  {i:S ⊕ J // i∉zbt (S:=S) B}≃{j:J // j∉B} where
 toFun i:=match i with
  | ⟨Sum.inl s,hi⟩=>False.elim (hi (zfH B s))
  | ⟨Sum.inr j,hi⟩=>⟨j,fun hj=>hi ((zhh B j).mpr hj)⟩
 invFun j:=⟨Sum.inr j.val,by simpa using j.property⟩
 left_inv i:=by
  rcases i with ⟨s|j,hi⟩
  · exact False.elim (hi (zfH B s))
  · rfl
 right_inv _:=rfl
instance zAO [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime] :
 ∀i,Fact (zI ps p i).Prime:=fun i=>by cases i <;> dsimp [zI] <;> infer_instance
lemma zyj {S:Type*}
  {J:Type*}
  [Fintype S]
  [DecidableEq S]
  [Fintype J]
  [DecidableEq J]
  (ps:S→ℕ)
  (p:J→ℕ) (B:Finset J) (hp2:∀j,p j≠2) :
  zat (zI ps p) (zbt (S:=S) B)=
   (∏s,ze (ps s))*(∏j∈B,p j):=by
 unfold zat zbt
 rw [prod_disjSum]
 simp only [zI,Sum.elim_inl,Sum.elim_inr,ze,hp2,Q1f]
 rfl
lemma zyk (B:Finset J) (hp2:∀j,p j≠2) :
  zr (fun i=>ze (zI ps p i)) (zbt (S:=S) B)=
   fun i=>zr p B (outsideSumEquiv (S:=S) B i):=by
 funext i
 rcases i with ⟨s|j,hi⟩
 · exact False.elim (hi (zfH B s))
 · simp only [zr,outsideSumEquiv,zI,Sum.elim_inr,ze,hp2,Q1f,
   Equiv.coe_fn_mk]
end Indexed
lemma zkS {I:Type*} [Fintype I] [DecidableEq I]
  (p:I → ℕ) (hinj:Function.Injective p) (N:ℕ)
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,p i=r)
  (q:ℕ) (hq:0<q) (hqN:q≤N):q∣∏i,zi q (p i):=by
 have hS:q.primeFactors⊆univ.image p:=by
  intro r hr
  obtain ⟨hp,hd,_⟩:=Nat.mem_primeFactors.mp hr
  obtain ⟨i,hi⟩:=hcover r hp ((Q8d hq hd).trans hqN)
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩
 have h:=zjG q hq.ne' (univ.image p) hS
 rwa [prod_image (fun _ _ _ _ h=>hinj h)] at h
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zkT {J K:Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  (p:J→ℕ) (m:K→ℕ) [∀j,NeZero (p j)] [∀k,NeZero (m k)]
  (e:K≃J) (hm:m=fun k=>p (e k)) {Ω:Type*} [Fintype Ω]
  (N:ℕ) (F:Ω→ℂ) (n:Ω→ℕ) (f:zb p→ℂ) (a:ℝ) (H:ℝ)
  (hf:∀ξ,(zk p ξ:ℝ)≤H →
   zt p f ξ=(a:ℂ)*zaf p N F n ξ) :
  ∀ξ,(zk m ξ:ℝ)≤H →
   zt m (fun x=>f ((zbs p m e hm).symm x)) ξ=
    (a:ℂ)*zaf m N F n ξ:=by
 intro ξ hξ
 obtain ⟨η,rfl⟩:=(zbs p m e hm).surjective ξ
 rw [zkR] at hξ
 rw [zhg,zyh]
 exact hf η hξ
lemma zyl {I:Type*} [Fintype I] [DecidableEq I]
  (p:I → ℕ) (hinj:Function.Injective p) (N:ℕ) (hN:1≤N)
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,p i=r) :
  ∀b:ℚ,(b.den:ℝ)≤(N:ℝ)^((1:ℝ)/8) → b.den∣∏i,zi b.den (p i):=by
 intro b hb
 apply zkS p hinj N hcover b.den b.den_pos
 have hh:(b.den:ℝ)≤N:=hb.trans (by
  simpa using Q5 (by exact_mod_cast hN:(1:ℝ)≤N) (show (1:ℝ)/8≤1 by norm_num))
 exact_mod_cast hh
lemma zym {I:Type*} [Fintype I] [DecidableEq I]
  (p:I → ℕ) (hinj:Function.Injective p) (N:ℕ) (hN:1≤N)
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,p i=r)
  (D H:ℝ) (hH:0≤H) (hD:D≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:H≤(N:ℝ)^((1:ℝ)/1000)) :
  ∀b:ℚ,b.den≤⌈D*H⌉₊ → b.den∣∏i,zi b.den (p i):=by
 have hn:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
 have hh:D*H≤N:=by
  calc
   _ ≤ (N:ℝ)^((1:ℝ)/1000)*(N:ℝ)^((1:ℝ)/1000):=mul_le_mul hD hHn hH (by positivity)
   _ = (N:ℝ)^((1:ℝ)/1000+1/1000):=(Qf hn _ _).symm
   _ ≤ N:=by
    have h:=Q5 (by exact_mod_cast hN:(1:ℝ)≤N)
     (show (1:ℝ)/1000+1/1000≤1 by norm_num)
    simpa only [Q54] using h
 intro b hb
 exact zkS p hinj N hcover b.den b.den_pos (hb.trans (Nat.ceil_le.mpr hh))
section Extended
variable {S J:Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]
lemma zyn (hinj:Function.Injective (zI ps p)) (hp2:∀j,p j≠2)
  (B:Finset J) (c:∀i,ZMod (zI ps p i))
  (H:ℝ) (hH:1≤H) (N:ℕ) (hN:1≤N)
  (hD:((∏s,ze (ps s))*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:H≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r)
  (hc:∀i∈zbt (S:=S) B,if zI ps p i=2 then c i=1 else c i≠0)
  {q:ℕ} [NeZero q] (hq:N<q) (F G:ZMod q → ℂ)
  (hF:(∑x,‖F x‖^2)≤N) (hG:(∑x,‖G x‖^2)≤N)
  (hord:∀x y,F x*G y≠0 → x.val<y.val ∧ y.val≤N)
  (hsquare:∀x y m,m∈range N.sqrt → (((m+1)^2:ℕ):ZMod q)=y-x → F x*G y=0)
  (s t:∀i,ZMod (ze (zI ps p i)))
  (hr:∀i∈zbt (S:=S) B,zbm (zI ps p i) (c i)=t i-s i)
  (hs:∀z,F z≠0 → ∀i∈zbt (S:=S) B,(z.val:ZMod (ze (zI ps p i)))=s i)
  (ht:∀z,G z≠0 → ∀i∈zbt (S:=S) B,(z.val:ZMod (ze (zI ps p i)))=t i)
  (f g:zb (zr p B) → ℂ) (a b:ℝ) (ha:0≤a) (hb:0≤b)
  (hf:∀ξ,(zk (zr p B) ξ:ℝ)≤H →
   zt _ f ξ=(a:ℂ)*zaf _ N F ZMod.val ξ)
  (hg:∀ξ,(zk (zr p B) ξ:ℝ)≤H →
   zt _ g ξ=(b:ℂ)*zaf _ N G ZMod.val ξ) :
  ‖∑ξ∈univ.filter (fun ξ=>(zk (zr p B) ξ:ℝ)≤H),
   zt _ f (-ξ)*zt _ g ξ*zaH _ ξ‖≤
   a*b/((∏s,ze (ps s))*(∏j∈B,p j):ℝ)*
    (zaE*H^(-(1:ℝ)/3)):=by
 let m:=zr (fun i=>ze (zI ps p i)) (zbt (S:=S) B)
 let e:=outsideSumEquiv (S:=S) B
 have hm:m=fun i=>zr p B (e i):=zyk ps p B hp2
 let re:=zbs (zr p B) m e hm
 have hmod:=zyj ps p B hp2
 have hD':(zat (zI ps p) (zbt (S:=S) B):ℝ)≤(N:ℝ)^((1:ℝ)/1000):=by
  simpa only [hmod,Q26,Q2e] using hD
 have htwo:∀i,zI ps p i=2 → i∈zbt (S:=S) B:=by
  intro i hi
  cases i with
  | inl s=>exact zfH B s
  | inr j=>exact False.elim (hp2 j hi)
 have hk:=zyd (zI ps p) hinj (zbt (S:=S) B) c
  H hH N hN hD' hHn hlarge (zyl _ hinj N hN hcover)
  (zym _ hinj N hN hcover _ H (by linarith) hD' hHn)
  htwo hc hq F G hF hG hord hsquare s t hr hs ht
  (fun x=>f (re.symm x)) (fun x=>g (re.symm x)) a b ha hb
  (zkT _ m e hm N F ZMod.val f a H hf)
  (zkT _ m e hm N G ZMod.val g b H hg)
 rw [zyi _ m e hm f g H] at hk
 simpa only [hmod,Q26,Q2e] using hk
end Extended
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zyo {E : Type*} [AddCommMonoid E] (q : ℕ) [NeZero q] (f : ℕ → E) :
    (∑z : ZMod q,f z.val)=∑n∈range q,f n := by
  apply sum_bij (fun z _ => z.val)
  · intro z _; exact mem_range.mpr (ZMod.val_lt z)
  · intro x _ y _ h; exact Qaa q h
  · intro n hn
    refine ⟨(n:ZMod q),mem_univ _,?_⟩
    simp only [Q72,Q33 (mem_range.mp hn)]
  · intros; rfl
lemma zkU {E:Type*} [AddCommMonoid E] (q:ℕ) [NeZero q]
  (N:ℕ) (hN:N≤q) (f:ℕ→E) (hf:∀n,N≤n→f n=0) :
  (∑z:ZMod q,f z.val)=∑n∈range N,f n:=by
 rw [zyo]
 symm
 exact sum_subset (range_mono hN) (fun n _ hn=>hf n (by simpa only [mem_range,not_lt] using hn))
section Selected
variable {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ) [instNeZeropj:∀j,NeZero (p j)]
def zbf (M a L:ℕ) (A:Finset ℕ) (s:ZMod M)
  (B:Finset J) (z:zb p) (n:ℕ):ℝ :=
 if n∈A∧n∈Ico a (a+L)∧(n:ZMod M)=s∧∀j∈B,(n:ZMod (p j))=z j then 1 else 0
lemma zyp {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (M a L:ℕ) (A:Finset ℕ) (s:ZMod M)
  (B:Finset J) (z:zb p) (n:ℕ):|zbf p M a L A s B z n|≤1:=by
 unfold zbf
 split_ifs <;> norm_num
lemma zkV {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (M a L N:ℕ) (A:Finset ℕ) (hA:A⊆range N) (s:ZMod M)
  (B:Finset J) (z:zb p) (n:ℕ) (hn:N≤n):zbf p M a L A s B z n=0:=by
 apply if_neg
 intro h
 exact (Nat.not_lt.mpr hn) (mem_range.mp (hA h.1))
lemma zej {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (M a L:ℕ) (A:Finset ℕ) (s:ZMod M)
  (B:Finset J) (z:zb p) (n:ℕ) (hn:zbf p M a L A s B z n≠0) :
  n∈A∧n∈Ico a (a+L)∧(n:ZMod M)=s∧∀j∈B,(n:ZMod (p j))=z j:=by
 by_contra h
 exact hn (if_neg h)
lemma zkW (M a L N:ℕ) (A:Finset ℕ) (hA:A⊆range N) (s:ZMod M)
  (B:Finset J) (z:zb p) (q:ℕ) [NeZero q] (hN:N≤q) :
  (∑x:ZMod q,‖(zbf p M a L A s B z x.val:ℂ)‖^2)≤N:=by
 rw [zkU q N hN (fun n=>‖(zbf p M a L A s B z n:ℂ)‖^2)
  (fun n hn=>by rw [zkV p M a L N A hA s B z n hn]; simp)]
 calc
  _≤∑n∈range N,(1:ℝ):=by
   apply sum_le_sum
   intro n _
   rw [Q1d,Q17]
   exact pow_le_one₀ (Q38 _) (zyp p M a L A s B z n)
  _=_:=by simp
lemma zyq (M a b L N:ℕ) (hab:a+L≤b) (A:Finset ℕ) (hA:A⊆range N)
  (s t:ZMod M) (B:Finset J) (z w:zb p)
  {q:ℕ} [NeZero q] (x y:ZMod q)
  (hxy:(zbf p M a L A s B z x.val:ℂ)*(zbf p M b L A t B w y.val:ℂ)≠0) :
  x.val<y.val∧y.val≤N:=by
 have hx:=zej p M a L A s B z x.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).1)
 have hy:=zej p M b L A t B w y.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).2)
 exact ⟨(mem_Ico.mp hx.2.1).2.trans_le (hab.trans (mem_Ico.mp hy.2.1).1),le_of_lt (mem_range.mp (hA hy.1))⟩
lemma zyr (M a b L N:ℕ) (A:Finset ℕ) (hA:A⊆range N) (hfree:zaT A)
  (s t:ZMod M) (B:Finset J) (z w:zb p)
  {q:ℕ} [NeZero q] (hq:2*N<q) (x y:ZMod q) (m:ℕ) (hm:m∈range N.sqrt)
  (he:(((m+1)^2:ℕ):ZMod q)=y-x) :
  (zbf p M a L A s B z x.val:ℂ)*(zbf p M b L A t B w y.val:ℂ)=0:=by
 by_contra hxy
 have hx:=zej p M a L A s B z x.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).1)
 have hy:=zej p M b L A t B w y.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).2)
 have hxN:=mem_range.mp (hA hx.1)
 have hyN:=mem_range.mp (hA hy.1)
 have hmN:(m+1)^2≤N:=by
  have hs:=Nat.sqrt_le' N
  exact (Nat.pow_le_pow_left (Q40 (mem_range.mp hm)) 2).trans hs
 have hsum:x.val+(m+1)^2<q:=by omega
 have he':((x.val+(m+1)^2:ℕ):ZMod q)=(y.val:ZMod q):=by
  rw [Q27,Q3,Q3,he]
  ring
 have hv:=congrArg ZMod.val he'
 simp only [Q72,Q33 hsum,Q33 (ZMod.val_lt y)] at hv
 exact hfree _ hx.1 _ hy.1 (m+1) (by omega) hv.symm
end Selected
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section Coefficient
variable {J:Type*} [Fintype J] [instDecidableEqJ:DecidableEq J] (p:J→ℕ) [instNeZeropj:∀j,NeZero (p j)]
lemma zys (a:ℝ) (f:zb p→ℝ) (ξ:zb p) :
  zt p (fun x=>((a*f x:ℝ):ℂ)) ξ=(a:ℂ)*zt p (fun x=>(f x:ℂ)) ξ:=by
 simp only [zt,Q48,Qd,mul_expect]
lemma zyt {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (N:ℕ) (a:ℝ) (f:ℕ→ℝ) (ξ:zb p) :
  zaZ p N (fun n=>a*f n) ξ=(a:ℂ)*zaZ p N f ξ:=by
 simp only [zaZ,Q48,Qd,←mul_sum]
 ring
lemma zyu {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),NeZero (p j)] (M a L:ℕ) (A:Finset ℕ) (s:ZMod M) (B:Finset J) (z:zb p) (n:ℕ) :
  zdJ p B z (zei a L (zF M A s)) n=
   (M*(∏j∈B,p j):ℝ)*zbf p M a L A s B z n:=by
 unfold zdJ zei zF zaC zbf
 by_cases hA:n∈A <;> by_cases hi:n∈Ico a (a+L) <;>
  by_cases hs:(n:ZMod M)=s <;> by_cases hz:∀j∈B,(n:ZMod (p j))=z j <;>
  simp [hA,hi,hs,hz,Q2e] ; ring_nf
lemma zkX (M N:ℕ) (A:Finset ℕ) (hA:A⊆range N) (s:ZMod M)
  (n:ℕ) (hn:N≤n):zF M A s n=0:=by
 unfold zF
 rw [zha N A hA n hn]
 simp
lemma zyv (M a L N:ℕ) (A:Finset ℕ) (hA:A⊆range N)
  (s:ZMod M) (B:Finset J) (z:zb p) (q:ℕ) [NeZero q] (hN:N≤q)
  (ξ:zb (zr p B)) :
  zaZ (zr p B) N (zbf p M a L A s B z) ξ=
   zaf (zr p B) N
    (fun x:ZMod q=>(zbf p M a L A s B z x.val:ℂ)) ZMod.val ξ:=by
 unfold zaZ zaf
 congr 1
 symm
 exact zkU q N hN
  (fun n=>(zbf p M a L A s B z n:ℂ)*conj (zq (zr p B) ξ (fun j=>(n:ZMod (p j)))))
  (fun n hn=>by rw [zkV p M a L N A hA s B z n hn]; simp)
lemma zyw (M a L N Q H:ℕ) (hN:0<N)
  (A:Finset ℕ) (hA:A⊆range N) (s:ZMod M) (B:Finset J)
  (hHQ:H*(∏j∈B,p j)≤Q) (z:zb p) (q:ℕ) [NeZero q] (hNq:N≤q)
  (ξ:zb (zr p B)) (hξ:zk (zr p B) ξ≤H) :
  zt (zr p B)
   (fun x=>(zal p a L Q (zF M A s) (zaI p B z x):ℂ)) ξ=
   (((N:ℝ)/L*(M*(∏j∈B,p j):ℝ)):ℂ)*
    zaf (zr p B) N
     (fun x:ZMod q=>(zbf p M a L A s B z x.val:ℂ)) ZMod.val ξ:=by
 simp_rw [zxk p N a L Q hN (zF M A s)
  (zkX M N A hA s)]
 rw [zys,zxy p B N Q H _ hHQ z ξ hξ]
 have heg:zdJ p B z (zei a L (zF M A s))=
   fun n=>(M*(∏j∈B,p j):ℝ)*zbf p M a L A s B z n :=
  funext (zyu p M a L A s B z)
 rw [heg]
 rw [zyt,zyv p M a L N A hA s B z q hNq]
 push_cast
 ring
end Coefficient
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zda (p:ℕ) (x:ZMod (ze p)):Prop :=
 if p=2 then x=1 else x≠0∧IsSquare x
lemma zyx (p : ℕ) [Fact p.Prime] (x : ZMod (ze p))
    (hx : zda p x) : ∃c : ZMod p,(if p=2 then c=1 else c≠0) ∧ zbm p c=x := by
  classical
  by_cases h2 : p=2
  · subst p
    refine ⟨1,by simp,?_⟩
    simpa only [zda,zbm,Q25] using hx.symm
  · have he : ze p=p := by simp only [ze,h2,Q1f]
    let e : ZMod (ze p) ≃+* ZMod p := RingEquiv.cast he
    have hx' : x≠0 ∧ IsSquare x := by simpa only [zda,h2,Q1f] using hx
    have hn := hx'.1
    have hs := hx'.2
    obtain ⟨y,hy⟩ := hs
    refine ⟨e y,by simpa only [h2,Q1f] using (show e y≠0 from fun hz => hn (by
      have hy0 : y=0 := e.injective (by simpa using hz)
      simp only [hy0,mul_zero] at hy; exact hy)),?_⟩
    apply e.injective
    rw [hy,map_mul]
    have hh : e (zbm p (e y))=(e y)^2 := by
      simp only [zbm,h2,Q1f,map_pow,Q1c,Q3]
    rw [hh,Q7c]
section Small
variable {S:Type*} [Fintype S] [instDecidableEqS:DecidableEq S] (ps:S→ℕ)
def zl:ℕ:=∏s,ze (ps s)
lemma zkY {S:Type*}
 [Fintype S]
 [DecidableEq S]
 (ps:S→ℕ) (s:S):ze (ps s)∣zl ps:=dvd_prod_of_mem _ (mem_univ s)
def zdb (s:S):ZMod (zl ps) →+* ZMod (ze (ps s)) :=
 ZMod.castHom (zkY ps s) _
@[simp] lemma zyy (s:S) (n:ℕ):zdb ps s (n:ZMod (zl ps))=(n:ZMod (ze (ps s))):=Q1c _ _
def zdc (s t:ZMod (zl ps)):Prop :=
 ∀i,zda (ps i) (zdb ps i (t-s))
end Small
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zyz (p:ℕ) [Fact p.Prime] (hp:p≠2) (z w:ZMod p)
  (hne:w-z≠0) (hsq:IsSquare (w-z)):∃c:ZMod p,c≠0 ∧
   zbm p c=(w.val:ZMod (ze p))-(z.val:ZMod (ze p)):=by
 obtain ⟨c,hc⟩:=hsq
 refine ⟨c,(fun h=>hne (by simpa only [h,mul_zero] using hc)),?_⟩
 let e:ZMod (ze p) ≃+* ZMod p:=RingEquiv.cast (by simp only [ze,hp,Q1f])
 apply e.injective
 simp only [zbm,hp,Q1f,map_pow,Q1c,Q3,map_sub]
 simpa only [Q7c] using hc.symm
section Roots
variable {S J:Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ) [instFactNatPrimepsi:∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
def zeT (s:ZMod (zl ps)) (z:zb p) :
  ∀i,ZMod (ze (zI ps p i)):=fun i=>match i with
 | Sum.inl j=>zdb ps j s
 | Sum.inr j=>((z j).val:ZMod (ze (p j)))
lemma zkZ {S:Type*}
  {J:Type*}
  [Fintype S]
  [DecidableEq S]
  [Fintype J]
  [DecidableEq J]
  (ps:S→ℕ)
  (p:J→ℕ)
  [∀ (i:S),Fact (Nat.Prime (ps i))]
  [∀ (j:J),Fact (Nat.Prime (p j))] (hp2:∀j,p j≠2) (B:Finset J) (s:ZMod (zl ps))
  (z:zb p) (n:ℕ) (hn:(n:ZMod (zl ps))=s)
  (hz:∀j∈B,(n:ZMod (p j))=z j) :
  ∀i∈zbt (S:=S) B,(n:ZMod (ze (zI ps p i)))=zeT ps p s z i:=by
 intro i hi
 cases i with
 | inl j =>
  change (n:ZMod (ze (ps j)))=zdb ps j s
  rw [← zyy ps j n,hn]
 | inr j =>
  have hj:j∈B:=(zhh B j).mp hi
  have hpj:=hp2 j
  have he:ze (p j)=p j:=by simp only [ze,hpj,Q1f]
  let e:ZMod (ze (p j)) ≃+* ZMod (p j):=RingEquiv.cast he
  change (n:ZMod (ze (p j)))=((z j).val:ZMod (ze (p j)))
  apply e.injective
  simpa only [Q1c,Q3] using hz j hj
lemma zyA (hp2 : ∀j,p j≠2) (B : Finset J)
    (s t : ZMod (zl ps)) (hst : zdc ps s t) (z w : zb p)
    (hzw : ∀j∈B,w j-z j≠0 ∧ IsSquare (w j-z j)) :
    ∃c : ∀i,ZMod (zI ps p i),
      (∀i∈zbt (S:=S) B,if zI ps p i=2 then c i=1 else c i≠0) ∧
      (∀i∈zbt (S:=S) B,zbm (zI ps p i) (c i)=
        zeT ps p t w i-zeT ps p s z i) := by
  classical
  choose cs hcs using (fun i => zyx (ps i) (zdb ps i (t-s)) (hst i))
  have hex (j : J) : ∃c : ZMod (p j),c≠0 ∧ (j∈B → zbm (p j) c=
      ((w j).val:ZMod (ze (p j)))-((z j).val:ZMod (ze (p j)))) := by
    by_cases hj : j∈B
    · obtain ⟨c,hc,he⟩ := zyz (p j) (hp2 j) (z j) (w j) (hzw j hj).1 (hzw j hj).2
      exact ⟨c,hc,fun _ => he⟩
    · exact ⟨1,Q5d,fun h => False.elim (hj h)⟩
  choose cp hcp using hex
  let c : ∀i,ZMod (zI ps p i) := fun i => match i with
    | Sum.inl j => cs j
    | Sum.inr j => cp j
  refine ⟨c,?_,?_⟩
  · intro i hi
    cases i with
    | inl j => exact (hcs j).1
    | inr j =>
      change (if p j=2 then cp j=1 else cp j≠0)
      simpa only [hp2,Q1f] using (hcp j).1
  · intro i hi
    cases i with
    | inl j =>
      change zbm (ps j) (cs j)=zdb ps j t-zdb ps j s
      simpa only [map_sub] using (hcs j).2
    | inr j => exact (hcp j).2 ((zhh B j).mp hi)
end Roots
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section LowPair
variable {S J:Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
lemma zyB (hinj:Function.Injective (zI ps p)) (hp2:∀j,p j≠2)
  (B:Finset J) (a b L N Q H:ℕ) (hN:1≤N) (hH:1≤H) (hab:a+L≤b)
  (hHQ:H*(∏j∈B,p j)≤Q)
  (hD:(zl ps*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:(H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r)
  (A:Finset ℕ) (hA:A⊆range N) (hfree:zaT A)
  (s t:ZMod (zl ps)) (hst:zdc ps s t)
  (z w:zb p) (hzw:∀j∈B,w j-z j≠0 ∧ IsSquare (w j-z j)) :
  ‖∑ξ∈univ.filter (fun ξ=>(zk (zr p B) ξ:ℝ)≤H),
   zt (zr p B)
    (fun x=>(zal p a L Q (zF (zl ps) A s) (zaI p B z x):ℂ)) (-ξ)*
   zt (zr p B)
    (fun x=>(zal p b L Q (zF (zl ps) A t) (zaI p B w x):ℂ)) ξ*
   zaH (zr p B) ξ‖≤
   ((N:ℝ)/L)^2*(zl ps)*(∏j∈B,p j:ℝ)*
    (zaE*(H:ℝ)^(-(1:ℝ)/3)):=by
 classical
 obtain ⟨c,hc,hr⟩:=zyA ps p hp2 B s t hst z w hzw
 let q:=2*N+1
 have hq:2*N<q:=by dsimp [q]; omega
 have:NeZero q:=⟨by omega⟩
 let F:ZMod q → ℂ:=fun x=>(zbf p (zl ps) a L A s B z x.val:ℂ)
 let G:ZMod q → ℂ:=fun x=>(zbf p (zl ps) b L A t B w x.val:ℂ)
 have hF:=zkW p (zl ps) a L N A hA s B z q (by omega)
 have hG:=zkW p (zl ps) b L N A hA t B w q (by omega)
 have hs (x:ZMod q) (hx:F x≠0):=zej p (zl ps) a L A s B z x.val (by change ((zbf p (zl ps) a L A s B z x.val:ℝ):ℂ)≠0 at hx; exact_mod_cast hx)
 have ht (x:ZMod q) (hx:G x≠0):=zej p (zl ps) b L A t B w x.val (by change ((zbf p (zl ps) b L A t B w x.val:ℝ):ℂ)≠0 at hx; exact_mod_cast hx)
 have hco (a:ℕ) (s:ZMod (zl ps)) (z:zb p)
   (ξ:zb (zr p B)) (hξ:(zk (zr p B) ξ:ℝ)≤H) :=
  zyw p (zl ps) a L N Q H (by omega) A hA s B hHQ z q (by omega) ξ (by exact_mod_cast hξ)
 have hk:=zyn ps p hinj hp2 B c H (by exact_mod_cast hH) N hN
  hD hHn hlarge hcover hc (by omega:N<q) F G hF hG
  (zyq p (zl ps) a b L N hab A hA s t B z w)
  (zyr p (zl ps) a b L N A hA hfree s t B z w hq)
  (zeT ps p s z) (zeT ps p t w) hr
  (fun x hx=>zkZ ps p hp2 B s z x.val (hs x hx).2.2.1 (hs x hx).2.2.2)
  (fun x hx=>zkZ ps p hp2 B t w x.val (ht x hx).2.2.1 (ht x hx).2.2.2)
  (fun x=>(zal p a L Q (zF (zl ps) A s) (zaI p B z x):ℂ))
  (fun x=>(zal p b L Q (zF (zl ps) A t) (zaI p B w x):ℂ))
  ((N:ℝ)/L*(zl ps*(∏j∈B,p j):ℝ)) ((N:ℝ)/L*(zl ps*(∏j∈B,p j):ℝ))
  (by positivity) (by positivity)
  (by intro ξ hξ; simpa only [F,Q48,Q81,Q18] using hco a s z ξ hξ)
  (by intro ξ hξ; simpa only [G,Q48,Q81,Q18] using hco b t w ξ hξ)
 have hM:(zl ps:ℝ)≠0:=by
  unfold zl
  exact_mod_cast (prod_ne_zero_iff.mpr (fun i _=>(Q19 (ze (ps i)))))
 have hB:(∏j∈B,p j:ℝ)≠0:=by
  apply prod_ne_zero_iff.mpr
  intro j _
  exact_mod_cast (Q8:(p j).Prime).ne_zero
 convert hk using 1
 change _= ((N:ℝ)/L*(zl ps*(∏j∈B,p j):ℝ))*
  ((N:ℝ)/L*(zl ps*(∏j∈B,p j):ℝ))/((zl ps:ℝ)*(∏j∈B,p j:ℕ))*_
 push_cast
 field_simp
end LowPair
section PairTail
variable {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ) [∀j,Fact (p j).Prime]
lemma zyC (hp:∀j,64≤p j) (B:Finset J) (F G:zb p→ℝ)
  (R:ℝ) (hF:(𝔼 x,F x^2)≤R^2) (hG:(𝔼 x,G x^2)≤R^2)
  (z w:zb p) (H:ℝ) (hH:0<H) :
  ‖∑ξ∈univ.filter (fun ξ=>H<(zk (zr p B) ξ:ℝ)),
   zt (zr p B) (fun x=>(F (zaI p B z x):ℂ)) (-ξ)*
   zt (zr p B) (fun x=>(G (zaI p B w x):ℂ)) ξ*
   zaH (zr p B) ξ‖≤ H^(-(1:ℝ)/3)*(∏j∈B,p j:ℝ)*R^2:=by
 let m:=zr p B
 have hf:=zkE p B F z
 have hg:=zkE p B G w
 have hB:0≤(∏j∈B,p j:ℝ):=prod_nonneg (fun _ _=>Q0 _)
 have hfs:(𝔼 x,F (zaI p B z x)^2)≤(∏j∈B,p j:ℝ)*R^2:=hf.trans (mul_le_mul_of_nonneg_left hF hB)
 have hgs:(𝔼 x,G (zaI p B w x)^2)≤(∏j∈B,p j:ℝ)*R^2:=hg.trans (mul_le_mul_of_nonneg_left hG hB)
 have hk:=zwx m (fun j=>hp j.val) (fun x=>(F (zaI p B z x):ℂ))
  (fun x=>(G (zaI p B w x):ℂ)) H hH
 simp only [Q1d,Q17,sq_abs] at hk
 have hh:H^(-(2:ℝ)/3)=(H^(-(1:ℝ)/3))^2:=by
  rw [←Q15 hH.le]; congr 1 ; norm_num
 rw [hh] at hk
 have hb0:0≤ H^(-(1:ℝ)/3)*(∏j∈B,p j:ℝ)*R^2:=by positivity
 apply (Qa0 (Qa _) hb0).mp
 calc
  _≤_:=hk
  _≤(H^(-(1:ℝ)/3))^2*((∏j∈B,p j:ℝ)*R^2)*((∏j∈B,p j:ℝ)*R^2):=by
   apply mul_le_mul
   · exact mul_le_mul_of_nonneg_left hfs (Q7 _)
   · exact hgs
   · exact expect_nonneg (fun _ _=>Q7 _)
   · positivity
  _=_:=by ring
lemma zyD (F G:zb p→ℂ) (H e₁ e₂:ℝ)
  (hlo:‖∑a∈univ.filter (fun a=>(zk p a:ℝ)≤H),zt p F (-a)*zt p G a*zaH p a‖≤e₁)
  (hhi:‖∑a∈univ.filter (fun a=>H<(zk p a:ℝ)),zt p F (-a)*zt p G a*zaH p a‖≤e₂) :
  ‖zeg p F G‖≤e₁+e₂:=by
 rw [zwt]
 have he:=sum_filter_add_sum_filter_not univ (fun a:zb p=>(zk p a:ℝ)≤H)
  (fun a=>zt p F (-a)*zt p G a*zaH p a)
 simp only [not_le] at he
 rw [←he]
 exact (norm_add_le _ _).trans (Q21 hlo hhi)
end PairTail
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section FullPair
variable {S J:Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
lemma zyE (hinj:Function.Injective (zI ps p))
  (hp:∀j,64≤p j) (hmass:∀j,zG≤(p j:ℝ))
  (B:Finset J) (a b L N Q H:ℕ) (hN:1≤N) (hH:1≤H) (hab:a+L≤b)
  (hHQ:H*(∏j∈B,p j)≤Q)
  (hD:(zl ps*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:(H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r)
  (A:Finset ℕ) (hA:A⊆range N) (hfree:zaT A)
  (s t:ZMod (zl ps)) (hst:zdc ps s t)
  (z w:zb p) (hzw:∀j∈B,w j-z j≠0 ∧ IsSquare (w j-z j))
  (R:ℝ) (hm₁:(𝔼 x,zal p a L Q (zF (zl ps) A s) x^2)≤R^2)
  (hm₂:(𝔼 x,zal p b L Q (zF (zl ps) A t) x^2)≤R^2)
  (k:ℕ) :
  |zm (fun j=>zac (p:=p j)) (fun x =>
   zal p a L Q (zF (zl ps) A s) (zs B z (x (zf k)))*
   zal p b L Q (zF (zl ps) A t) (zs B w (x (zf (k+1)))))|≤
   (∏j∈B,p j:ℝ)*(H:ℝ)^(-(1:ℝ)/3)*
    (((N:ℝ)/L)^2*(zl ps)*zaE+R^2):=by
 have hlo:=zyB ps p hinj (fun j=>by have:=hp j; omega) B a b L N Q H hN hH hab hHQ hD hHn hlarge hcover A hA hfree s t hst z w hzw
 have hhi:=zyC p hp B _ _ R hm₁ hm₂ z w H (by exact_mod_cast (show 0<H by omega))
 have hb:=zyD (zr p B) _ _ (H:ℝ) _ _ hlo hhi
 rw [←zxK p hmass k B z w,Q1d,Q17] at hb
 apply hb.trans_eq
 ring
end FullPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section GenericLow
variable {J V:Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 (p:J→ℕ) [∀j,Fact (p j).Prime]
lemma zyF (hinj:Function.Injective p)
  (Llaw:∀j,((V→ZMod (p j))→ℝ) →ₗ[ℝ] ℝ)
  (hpos:∀j F,(∀z,0≤F z)→0≤Llaw j F) (hmass:∀j,Llaw j (fun _=>1)=1)
  (u v:V) (huv:u≠v) (a:V→ℕ) (L:ℕ) (f:V→ℕ→ℝ)
  (M:ℝ) (hM:0≤M) (hf:∀v n,|f v n|≤M) (T:ℕ)
  (s:Finset (Finset J)) (hcard:s.card≤T) (hs:∀U∈s,∏j∈U,p j≤T)
  (F G:zb p→ℝ) (E:ℝ) (hE:0≤E)
  (hpair:∀(B:Finset J),(∏j∈B,p j)≤T^(Fintype.card (zao u v)) →
   ∀z,zy (zm Llaw) z≠0 →
   |zm Llaw (fun x=>F (zs B (z u) (x u))*
    G (zs B (z v) (x v)))|≤E) :
  |zj (zm Llaw) (fun w=>if w=u then F else if w=v then G else
   fun x=>∑U∈s,zaa p (a w) L (f w) U x)|≤
   (M*(T:ℝ)^2)^(Fintype.card (zao u v))*E:=by
 classical
 have he:=zxQ (zm Llaw) u v huv F G
  (fun w (U:s)=>zaa p (a w.val) L (f w.val) U.val)
 simp only [dite_eq_ite] at he
 have hsum (w:V) (x:zb p) :
   (∑U:s,zaa p (a w) L (f w) U.val x)=∑U∈s,zaa p (a w) L (f w) U x :=
  sum_coe_sort s (fun U=>zaa p (a w) L (f w) U x)
 simp_rw [hsum] at he
 rw [he]
 apply (abs_sum_le_sum_abs _ _).trans
 have ht:0≤(M*T)^(Fintype.card (zao u v))*E:=mul_nonneg (Q32 (mul_nonneg hM (Q0 T)) _) hE
 calc
  _≤∑U:zao u v→s,(M*T)^(Fintype.card (zao u v))*E:=by
   apply sum_le_sum
   intro U _
   have hb:=zxU p hinj Llaw hpos hmass u v a L f M hM hf T
    (fun w=>(U w).val) (fun w=>hs _ (U w).property) F G E hE hpair
   simpa only [Qd,Q41,Q11] using hb
  _=(s.card:ℝ)^(Fintype.card (zao u v))*((M*T)^(Fintype.card (zao u v))*E):=by
   rw [sum_const,card_univ,Fintype.card_fun,Q8e,Qc,Nat.cast_pow]
  _≤(T:ℝ)^(Fintype.card (zao u v))*((M*T)^(Fintype.card (zao u v))*E):=by
   apply mul_le_mul_of_nonneg_right _ ht
   exact pow_le_pow_left₀ (Q0 _) (by exact_mod_cast hcard) _
  _=_:=by rw [←Qd,←Q3c]; congr 2; ring
end GenericLow
section Retained
variable {J:Type*} [Fintype J] [DecidableEq J] (p:J→ℕ) [instFactNatPrimepj:∀j,Fact (p j).Prime]
lemma zyG {J:Type*}
  [Fintype J]
  [DecidableEq J]
  (p:J→ℕ)
  [∀ (j:J),Fact (Nat.Prime (p j))] (a:za→ℕ) (L Q T:ℕ)
  (u v:za) (_:u≠v) (f:za→ℕ→ℝ) (w:za) :
  zcZ p a L Q T {u,v} f w =
   if w=u then zal p (a u) L Q (f u) else
   if w=v then zal p (a v) L Q (f v) else
   fun x=>∑U∈(zU p Q).filter (fun U=>∏j∈U,p j≤T),zaa p (a w) L (f w) U x:=by
 funext x
 by_cases hwu:w=u
 · subst w; simp only [zcZ,zcY,mem_insert,mem_singleton,true_or,Q25,zal]
 by_cases hwv:w=v
 · subst w; simp only [zcZ,zcY,mem_insert,mem_singleton,or_true,Q25,hwu,Q1f,zal]
 · simp only [zcZ,zcY,mem_insert,mem_singleton,hwu,hwv,false_or,Q1f]
lemma zyH (hinj : Function.Injective p) (Q T : ℕ) :
    ((zU p Q).filter (fun U => ∏j∈U,p j≤T)).card≤T := by
  apply (card_le_card (show (zU p Q).filter (fun U => ∏j∈U,p j≤T)⊆zU p T from ?_)).trans
  · exact zxs p hinj T
  · intro U hU
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hU).2⟩
end Retained
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zyI (p : ℕ) [Fact p.Prime] :
    ∃ δ : ℕ → ZMod p, (∀j, δ j≠0 ∧ IsSquare (δ j)) ∧ ∑j∈range 24, δ j=0 := by
  classical
  by_cases hs : IsSquare (-1 : ZMod p)
  · let δ : ℕ → ZMod p := fun j => if j%2=0 then 1 else -1
    refine ⟨δ,?_,?_⟩
    · intro j
      dsimp [δ]
      split_ifs
      · exact ⟨Q5d, ⟨1, by simp⟩⟩
      · exact ⟨neg_ne_zero.mpr Q5d,hs⟩
    · norm_num [δ,Finset.sum_range_succ]
  · obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
    have ha : a^2≠0 := by
      intro h
      have he : -1=b*b := by simpa [h,Q7c] using hab.symm
      exact hs ⟨b,he⟩
    have hb : b^2≠0 := by
      intro h
      have he : -1=a*a := by simpa [h,Q7c] using hab.symm
      exact hs ⟨a,he⟩
    let δ : ℕ → ZMod p := fun j => if j%3=0 then a^2 else if j%3=1 then b^2 else 1
    refine ⟨δ,?_,?_⟩
    · intro j
      dsimp [δ]
      split_ifs
      · exact ⟨ha,⟨a,by rw [Q7c]⟩⟩
      · exact ⟨hb,⟨b,by rw [Q7c]⟩⟩
      · exact ⟨Q5d,⟨1,by simp⟩⟩
    · norm_num only [δ,Finset.sum_range_succ,Finset.sum_range_zero,
        Nat.reduceMod,Nat.reduceEqDiff,Q25,Q1f,zero_add]
      linear_combination 8*hab
lemma zyJ {G : Type*} [AddCommGroup G]
    (δ : ℕ → G) (hδ : ∑j∈range 24, δ j=0) (j : Fin 24) :
    (∑k∈range (j+1).val, δ k)-(∑k∈range j.val, δ k)=δ j.val := by
  by_cases hj : j.val<23
  · have hval : (j+1).val=j.val+1 := by
      rw [Fin.val_add]
      norm_num only [Fin.val_one]
      exact Q33 (by omega)
    rw [hval,sum_range_succ,add_sub_cancel_left]
  · have hj23 : j.val=23 := by omega
    have hval : (j+1).val=0 := by rw [Fin.val_add,hj23]; norm_num
    rw [hval,hj23,sum_range_zero,zero_sub]
    have hh := hδ
    rw [show 24=23+1 by rfl,sum_range_succ] at hh
    simpa using congrArg Neg.neg (eq_neg_iff_add_eq_zero.mpr hh)
lemma zyK {G V:Type*} [AddCommGroup G]
  (ι:Fin 24→V) (hι:Function.Injective ι) (δ:ℕ→G)
  (hδ:∑j∈range 24,δ j=0) :
  ∃ s:V→G,∀j:Fin 24,s (ι (j+1))-s (ι j)=δ j.val:=by
 classical
 let f:Fin 24→G:=fun j=>∑k∈range j.val,δ k
 let s:V→G:=Function.extend ι f (fun _=>0)
 refine ⟨s,?_⟩
 intro j
 dsimp [s]
 rw [Qb2 hι,Qb2 hι]
 exact zyJ δ hδ j
end SquareDifference
namespace SquareDifference
lemma zla:orderOf zbh=24:=by
 change orderOf (finRotate 24)=24
 rw [(isCycle_finRotate_of_le (show 2≤24 by decide)).orderOf,
  support_finRotate_of_le (show 2≤24 by decide)]
 simp
lemma zyL:Function.Injective (fun j:Fin 24=>zf j.val):=by
 intro i j hij
 apply Fin.ext
 have he:=congrFun hij (⟨0,by decide⟩:Fin zc)
 change zbh^i.val=zbh^j.val at he
 exact pow_injOn_Iio_orderOf (by simp [zla])
  (by simp [zla]) he
lemma zyM (j : Fin 24) :
    zf (j+1).val=zf (j.val+1) := by
  by_cases hj : j.val<23
  · congr 1
    rw [Fin.val_add]
    norm_num only [Fin.val_one]
    exact Q33 (by omega)
  · have hj23 : j.val=23 := by omega
    have hv : (j+1).val=0 := by rw [Fin.val_add,hj23]; norm_num
    rw [hv,hj23]
    exact (zhK 0).symm
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zyO {β:Type*} [LinearOrder β] (f:ℕ→β)
  (hperiod:f 24=f 0) (hne:f 0≠f 1):∃k<24,f k<f (k+1):=by
 by_contra hn
 have hd:∀k<24,f (k+1)≤f k:=by
  intro k hk
  exact le_of_not_gt (fun h=>hn ⟨k,hk,h⟩)
 have hbound:∀k,k≤23→f (k+1)≤f 1:=by
  intro k hk
  induction k with
  | zero=>exact le_rfl
  | succ k ih=>exact (hd (k+1) (by omega)).trans (ih (by omega))
 have hf:=hbound 23 (by omega)
 rw [hperiod] at hf
 exact hne (le_antisymm hf (hd 0 (by omega)))
lemma zyP (a:za→ℕ)
  (ha:a (zf 0)≠a (zf 1)) :
  ∃k<24,a (zf k)<a (zf (k+1)):=by
 apply zyO (fun k=>a (zf k)) _ ha
 exact congrArg a (zhK 0)
lemma zeU (k:ℕ):zf k≠zf (k+1):=by
 intro he
 have hpow:zbh^k=zbh^(k+1):=congrFun he (⟨0,by decide⟩:Fin zc)
 rw [Q8a] at hpow
 exact zfR (mul_left_cancel (show zbh^k*zbh=zbh^k*1 by simpa using hpow.symm))
lemma zyQ {V I:Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [Nonempty I] [DecidableEq I] (u v:V) (huv:u≠v) :
  (𝔼 a:V→I,if a u=a v then (1:ℝ) else 0)=(Fintype.card I:ℝ)⁻¹:=by
 rw [zpw u v huv (fun x y=>if x=y then (1:ℝ) else 0)]
 have he (x:I):(𝔼 y:I,if x=y then (1:ℝ) else 0)=(Fintype.card I:ℝ)⁻¹:=by
  simp_rw [eq_comm]
  simp [expect_eq_sum_div_card]
 simp only [he,Q1]
lemma zyR {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [Nonempty I] [DecidableEq I] (u v : V) (huv : u≠v)
    (F : (V → I) → ℝ) (B E : ℝ) (hE : 0≤E)
    (hb : ∀a,|F a|≤B) (hg : ∀a,a u≠a v → |F a|≤E) :
    |𝔼 a,F a|≤(Fintype.card I:ℝ)⁻¹*B+E := by
  apply (abs_expect_le _ _).trans
  calc
    _ ≤ 𝔼 a : V → I,((if a u=a v then (1:ℝ) else 0)*B+E) := by
      apply expect_le_expect
      intro a _
      by_cases ha : a u=a v
      · simp only [ha,Q25,Q2c]
        exact (hb a).trans (Q43 hE)
      · simp only [ha,Q1f,zero_mul,zero_add]
        exact hg a ha
    _ = _ := by rw [expect_add_distrib,←expect_mul,Q1,zyQ u v huv]
lemma zlb {V X I:Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [Nonempty I] (Llaw:((V→X)→ℝ) →ₗ[ℝ] ℝ)
  (f:V→I→X→ℝ) (c:ℝ) :
  zj Llaw (fun v x=>c*(𝔼 i,f v i x))=
   c^(Fintype.card V)*(𝔼 a:V→I,zj Llaw (fun v=>f v (a v))):=by
 unfold zj
 have he (z:V→X):(∏v,c*(𝔼 i,f v i (z v)))=
   c^(Fintype.card V)*(𝔼 a:V→I,∏v,f v (a v) (z v)):=by
  rw [prod_mul_distrib,prod_const,card_univ]
  congr 1
  exact (zdV (fun v i=>f v i (z v))).symm
 simp_rw [he]
 rw [show (fun z:V→X=>c^(Fintype.card V)*(𝔼 a:V→I,∏v,f v (a v) (z v)))=
  c^(Fintype.card V)•(fun z=>𝔼 a:V→I,∏v,f v (a v) (z v)) by rfl,
  Q9a,Q16,zgf]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zdu:0≤zaE:=by
 unfold zaE
 positivity
section Low
variable {S J:Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
lemma zyS (hinj:Function.Injective (zI ps p))
  (hp:∀j,64≤p j) (hmass:∀j,zG≤(p j:ℝ))
  (a:za → ℕ) (L N Q H T:ℕ) (hN:1≤N) (hH:1≤H) (hT:1≤T)
  (hHQ:H*T^(Fintype.card za)≤Q)
  (hD:(zl ps*(T^(Fintype.card za)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:(H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r)
  (A:Finset ℕ) (hA:A⊆range N) (hfree:zaT A)
  (s:za → ZMod (zl ps)) (k:ℕ)
  (hab:a (zf k)+L≤a (zf (k+1)))
  (hst:zdc ps (s (zf k)) (s (zf (k+1))))
  (R:ℝ)
  (hm:∀v,(𝔼 x,zal p (a v) L Q (zF (zl ps) A (s v)) x^2)≤R^2)
  (B:Finset J) (hB:(∏j∈B,p j)≤T^(Fintype.card (zao (zf k) (zf (k+1)))))
  (z:za → zb p) (hz:zy (zm (fun j=>zac (p:=p j))) z≠0) :
  |zm (fun j=>zac (p:=p j)) (fun x =>
   zal p (a (zf k)) L Q (zF (zl ps) A (s (zf k)))
    (zs B (z (zf k)) (x (zf k)))*
   zal p (a (zf (k+1))) L Q (zF (zl ps) A (s (zf (k+1))))
    (zs B (z (zf (k+1))) (x (zf (k+1)))))|≤
   (T:ℝ)^(Fintype.card za)*(H:ℝ)^(-(1:ℝ)/3)*
    (((N:ℝ)/L)^2*(zl ps)*zaE+R^2):=by
 have hc:=zkK (zf k) (zf (k+1)) (zeU k)
 have hq:(∏j∈B,p j)≤T^(Fintype.card za) :=
  hB.trans (Nat.pow_le_pow_right hT (by omega))
 have hq':(∏j∈B,p j:ℝ)≤(T:ℝ)^(Fintype.card za):=by exact_mod_cast hq
 have hDB:(zl ps*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000):=by
  exact_mod_cast (mul_le_mul_of_nonneg_left hq' (Q0 (zl ps))).trans hD
 have hsq:=zxO p hmass k z hz
 have hb:=zyE ps p hinj hp hmass B _ _ L N Q H hN hH hab
  ((Qa6 H hq).trans hHQ) hDB hHn hlarge hcover A hA hfree
  _ _ hst _ _ (fun j _=>hsq j) R (hm _) (hm _) k
 apply hb.trans
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right hq' (Qb (Q0 H) _))
  (Q6c (mul_nonneg (mul_nonneg (Q7 _) (Q0 _)) zdu) (Q7 R))
lemma zyT (hinj:Function.Injective (zI ps p))
  (hp:∀j,64≤p j) (hmass:∀j,zG≤(p j:ℝ))
  (a:za → ℕ) (L N Q H T:ℕ) (hN:1≤N) (hH:1≤H) (hT:1≤T)
  (hHQ:H*T^(Fintype.card za)≤Q)
  (hD:(zl ps*(T^(Fintype.card za)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:(H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r)
  (A:Finset ℕ) (hA:A⊆range N) (hfree:zaT A)
  (s:za → ZMod (zl ps)) (k:ℕ)
  (hab:a (zf k)+L≤a (zf (k+1)))
  (hst:zdc ps (s (zf k)) (s (zf (k+1))))
  (R:ℝ)
  (hm:∀v,(𝔼 x,zal p (a v) L Q (zF (zl ps) A (s v)) x^2)≤R^2) :
  |zj (zm (fun j=>zac (p:=p j)))
   (zcZ p a L Q T {zf k,zf (k+1)}
    (fun v=>zF (zl ps) A (s v)))|≤
   ((zl ps:ℝ)*(T:ℝ)^2)^(Fintype.card (zao (zf k) (zf (k+1))))*
   ((T:ℝ)^(Fintype.card za)*(H:ℝ)^(-(1:ℝ)/3)*
    (((N:ℝ)/L)^2*(zl ps)*zaE+R^2)):=by
 have hinjp:Function.Injective p:=fun x y h=>Sum.inr_injective (hinj h)
 have he:0≤(T:ℝ)^(Fintype.card za)*(H:ℝ)^(-(1:ℝ)/3)*
   (((N:ℝ)/L)^2*(zl ps)*zaE+R^2):=by
  exact mul_nonneg (mul_nonneg (Q32 (Q0 _) _) (Qb (Q0 _) _))
   (Q6c (mul_nonneg (mul_nonneg (Q7 _) (Q0 _)) zdu) (Q7 R))
 have hb:=zyF p hinjp (fun j=>zac (p:=p j))
  (fun _=>zeD) (fun j=>zpC (hmass j))
  (zf k) (zf (k+1)) (zeU k) a L
  (fun v=>zF (zl ps) A (s v)) (zl ps) (Q0 _)
  (fun _ n=>zfG _ _ _ n) T _ (zyH p hinjp Q T)
  (fun U hU=>(mem_filter.mp hU).2) _ _ _ he
  (zyS ps p hinj hp hmass a L N Q H T hN hH hT hHQ hD hHn hlarge hcover A hA hfree s k hab hst R hm)
 convert hb using 1
 congr 2
 funext w
 exact zyG p a L Q T _ _ (zeU k) _ w
end Low
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zlc {x:ℝ} (hx:0≤x) {m n:ℕ} (hmn:m≤n) :
  x^m≤1+x^n:=by
 by_cases h:x≤1
 · exact (pow_le_one₀ hx h).trans (Q43 (Q32 hx _))
 · exact (pow_le_pow_right₀ (le_of_not_ge h) hmn).trans (le_add_of_nonneg_left Q90)
lemma zyU {V X:Type*} [Fintype V] [DecidableEq V]
  [Nontrivial V] [Fintype X] [Nonempty X]
  (Llaw:((V→X)→ℝ) →ₗ[ℝ] ℝ) (hpos:∀F,(∀z,0≤F z)→0≤Llaw F)
  (hmar:∀(v:V) (g:X→ℝ),Llaw (fun z=>g (z v))=𝔼 x,g x)
  (F:V→X→ℝ) (R:ℝ) (hR:1≤R)
  (hm:∀v r,r+1=Fintype.card V→(𝔼 x,F v x^(2*r))≤R^(2*r)) :
  |zj Llaw F|≤2*R^(2*Fintype.card V):=by
 apply zgm Llaw hpos (fun v z=>F v (z v)) _
 intro v
 rw [hmar v (fun x=>|F v x|^(Fintype.card V))]
 have hd:2≤Fintype.card V:=Fintype.one_lt_card
 have hn:Fintype.card V≤2*(Fintype.card V-1):=by omega
 have hpow:R^(2*(Fintype.card V-1))≤R^(2*Fintype.card V) :=
  pow_le_pow_right₀ hR (by omega)
 calc
  _≤𝔼 x:X,(1+|F v x|^(2*(Fintype.card V-1))) :=
   expect_le_expect (fun x _=>zlc (Q38 _) hn)
  _=1+(𝔼 x:X,F v x^(2*(Fintype.card V-1))):=by
   rw [expect_add_distrib,Q1]
   simp only [(even_two_mul _).pow_abs]
  _≤1+R^(2*(Fintype.card V-1)):=Q21 le_rfl (hm v (Fintype.card V-1) (by omega))
  _≤_:=by have hp:1≤R^(2*Fintype.card V):=Q92 hR; linarith
lemma zyV {J:Type*} [Fintype J] [DecidableEq J]
  (p:J→ℕ) [∀j,Fact (p j).Prime]
  (hp:∀j,max zG zaQ≤(p j:ℝ))
  (a:za→ℕ) (L Q:ℕ) (f:za→ℕ→ℝ) (R:ℝ) (hR:1≤R)
  (hm:∀v s,s⊆zU p Q→∀r,r=1∨r+1=Fintype.card za →
   (𝔼 x,(∑U∈s,zaa p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
  |zj (zm (fun j=>zac (p:=p j)))
   (fun v=>zal p (a v) L Q (f v))|≤2*R^(2*Fintype.card za):=by
 exact zyU _ (zdA _ (fun _=>zeD))
  (zkN p hp) _ R hR (zkO p a L Q f R hm)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
def zg:ℝ:=1/100000
def zW:ℝ:=1/64
def zh (d:ℕ):ℝ:=zg*zW/(1000*((d:ℝ)+1))
def zav (d:ℕ):ℝ:=zW*zh d/4
def zA (d:ℕ):ℝ:=zW*zh d/(100*((d:ℝ)+1))
def zw (N:ℕ) (a:ℝ):ℕ:=⌊(N:ℝ)^a⌋₊
lemma zbJ:0<zg:=by norm_num [zg]
lemma zeV:zg≤1:=by norm_num [zg]
lemma zcL:0<zW:=by norm_num [zW]
lemma zcj (d:ℕ):0<zh d:=by
 unfold zh
 exact div_pos (mul_pos zbJ zcL) (by positivity)
lemma zfI (d:ℕ):zh d≤ zg*zW/1000:=by
 unfold zh
 apply Q5e (mul_nonneg zbJ.le zcL.le) (by norm_num)
 nlinarith [Q0 (α:=ℝ) d]
lemma zeW (d:ℕ):zh d<1/4 :=
 (zfI d).trans_lt (by norm_num [zg,zW])
lemma zyW (d:ℕ):0<zav d:=by
 unfold zav; exact div_pos (mul_pos zcL (zcj d)) (by norm_num)
lemma zeX (d:ℕ):0<zA d:=by
 unfold zA; exact div_pos (mul_pos zcL (zcj d)) (by positivity)
lemma zdd (C a b:ℝ) (hab:a<b) :
  ∀ᶠ N:ℕ in atTop,C*(N:ℝ)^a≤(N:ℝ)^b:=by
 have h:=((Q6a (sub_pos.mpr hab)).comp Q3d).eventually_ge_atTop C
 filter_upwards [h,eventually_ge_atTop 1] with N hN hN1
 have hN0:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
 calc
  _≤(N:ℝ)^(b-a)*(N:ℝ)^a:=mul_le_mul_of_nonneg_right hN (by positivity)
  _=_:=by rw [←Qf hN0]; congr 1; ring
lemma zcv (N:ℕ) (a:ℝ):(zw N a:ℝ)≤(N:ℝ)^a :=
 Q9c (Qb (Q0 _) _)
lemma zdK (N:ℕ) (hN:1≤N) (a:ℝ) (ha:0≤a):0<zw N a:=by
 exact Nat.floor_pos.mpr (Q66 (by exact_mod_cast hN) ha)
lemma zek (N:ℕ) (hN:1≤N) (a:ℝ) (ha:a≤1):zw N a≤N:=by
 have hh:=(zcv N a).trans (Q5 (by exact_mod_cast hN) ha)
 rw [Q54] at hh
 exact_mod_cast hh
lemma zhi (N:ℕ) (a:ℝ) (h:2≤(N:ℝ)^a) :
  (N:ℝ)^a/2≤(zw N a:ℝ):=by
 have hf:=Nat.lt_floor_add_one ((N:ℝ)^a)
 change (N:ℝ)^a<(zw N a:ℝ)+1 at hf
 linarith
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
lemma zhk (a b:ℝ) (hb:0<b) (hba:b<a) :
  ∀ᶠ N:ℕ in atTop,(N:ℝ)^b≤(zw N a:ℝ):=by
 have ha:0<a:=hb.trans hba
 have hh:=zdd 2 b a hba
 have htwo:=((Q6a ha).comp Q3d).eventually_ge_atTop 2
 filter_upwards [hh,htwo] with N hh htwo
 exact (by linarith:(N:ℝ)^b≤(N:ℝ)^a/2).trans (zhi N a htwo)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
def zcw (N K:ℕ):ℕ:=⌈(N:ℝ)/K⌉₊
lemma zlj (N K:ℕ) (hN:0<N) (hK:0<K):0<zcw N K :=
 Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hN) (by exact_mod_cast hK))
lemma zlk (N K:ℕ) (hK:0<K):N≤K*zcw N K:=by
 have hk:(0:ℝ)<K:=by exact_mod_cast hK
 have h:=(Q46 hk).mp (Q94 ((N:ℝ)/K))
 change (N:ℝ)≤(zcw N K:ℝ)*(K:ℝ) at h
 have h':N≤zcw N K*K:=by exact_mod_cast h
 simpa only [Q11] using h'
lemma zzi (N K : ℕ) (hN : 0<N) (hK : 0<K) (hKN : K≤N) :
    (K:ℝ)*(zcw N K:ℝ)/N≤2 ∧ (N:ℝ)/(zcw N K:ℝ)≤K := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  constructor
  · have hc := Qa7 (show 0≤(N:ℝ)/K by positivity)
    change (zcw N K:ℝ)<(N:ℝ)/K+1 at hc
    have hm := mul_lt_mul_of_pos_left hc hk
    have hK' : (K:ℝ)≤N := by exact_mod_cast hKN
    apply (Q46 hn).mpr
    have he : (K:ℝ)*((N:ℝ)/K+1)=N+K := by field_simp
    rw [he] at hm
    linarith
  · apply (Q46 (show (0:ℝ)<zcw N K by exact_mod_cast zlj N K hN hK)).mpr
    exact_mod_cast zlk N K hK
lemma zhl (d:ℕ):(d:ℝ)*zh d≤ zg*zW/1000:=by
 unfold zh
 have hd:0<(d:ℝ)+1:=by positivity
 have hf:(d:ℝ)/((d:ℝ)+1)≤1:=(div_le_one hd).mpr (by linarith)
 calc
  _=zg*zW/1000*((d:ℝ)/((d:ℝ)+1)):=by field_simp
  _≤_:=Q6b (by norm_num [zg,zW]) hf
lemma zzj (d:ℕ):zg/2+(d:ℝ)*zh d<zg:=by
 have hd:=zhl d
 norm_num [zg,zW] at *
 linarith
lemma zzk (d N:ℕ) (hN:1≤N) :
  (N:ℝ)^((1:ℝ)/2)≤(zcw N (zw N (zh d)):ℝ):=by
 have hn:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
 have hk:(0:ℝ)<zw N (zh d):=by exact_mod_cast zdK N hN _ (zcj d).le
 apply Q65 _ (Q94 _)
 apply (le_div_iff₀ hk).mpr
 calc
  _≤(N:ℝ)^((1:ℝ)/2)*(N:ℝ)^(zh d) :=
   mul_le_mul_of_nonneg_left (zcv N _) (by positivity)
  _=(N:ℝ)^((1:ℝ)/2+zh d):=(Qf hn _ _).symm
  _≤N:=by
   have h:=Q5 (show (1:ℝ)≤N by exact_mod_cast hN)
    (show (1:ℝ)/2+zh d≤1 by have:=zeW d; linarith)
   simpa only [Q54] using h
lemma zzl (d M : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let K := zw N (zh d)
      let L := zcw N K
      let Q := zw N zg
      let H := zw N (zg/2)
      1≤N ∧ 0<K ∧ 0<L ∧ N≤K*L ∧ (K:ℝ)*L/N≤2 ∧ (N:ℝ)/L≤K ∧
      zdt L Q ∧ Q≤N ∧ 0<H ∧ H*K^d≤Q ∧
      ((M:ℝ)*(K:ℝ)^d≤(N:ℝ)^((1:ℝ)/1000)) ∧ (H:ℝ)≤(N:ℝ)^((1:ℝ)/1000) ∧
      8≤(N:ℝ)^((1:ℝ)/16) ∧ (N:ℝ)^(zh d/2)≤K ∧ (N:ℝ)^(zg/3)≤H := by
  have hsize := zdd 2 zg ((1:ℝ)/2) (by norm_num [zg])
  have hprod := zdd 2 (zg/2+(d:ℝ)*zh d) zg (zzj d)
  have hQ := ((Q6a zbJ).comp Q3d).eventually_ge_atTop 2
  have hD := zdd M ((d:ℝ)*zh d) ((1:ℝ)/1000) (by
    apply (zhl d).trans_lt
    norm_num [zg,zW])
  have hlarge := ((Q6a (by norm_num : (0:ℝ)<1/16)).comp Q3d).eventually_ge_atTop 8
  have hK := zhk (zh d) (zh d/2) (by have := zcj d; linarith) (by have := zcj d; linarith)
  have hH := zhk (zg/2) (zg/3) (by have := zbJ; linarith) (by have := zbJ; linarith)
  filter_upwards [hsize,hprod,hQ,hD,hlarge,hK,hH,eventually_ge_atTop 1] with N hsize hprod hQ hD hlarge hK hH hN
  dsimp only
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hk := zdK N hN (zh d) (zcj d).le
  have hl := zlj N _ (by omega) hk
  have hKN := zek N hN (zh d) (by have := zeW d; linarith)
  have hfac := zzi N _ (by omega) hk hKN
  have hhalf := zzk d N hN
  have hpow : (zw N (zh d):ℝ)^d≤(N:ℝ)^((d:ℝ)*zh d) := by
    calc
      _ ≤ ((N:ℝ)^(zh d))^d := pow_le_pow_left₀ (Q0 _) (zcv N _) _
      _ = _ := by rw [←Q15 hn.le]; congr 1; ring
  refine ⟨hN,hk,hl,zlk N _ hk,hfac.1,hfac.2,
    ⟨hl,zdK N hN zg zbJ.le,?_,?_⟩,
    zek N hN zg zeV,
    zdK N hN _ (by have := zbJ; linarith),?_,?_,?_,hlarge,hK,hH⟩
  · exact ((mul_le_mul_of_nonneg_left (zcv N zg) (by norm_num)).trans hsize).trans hhalf
  · apply Q65 _ hhalf
    calc
      _ ≤ ((N:ℝ)^zg)^5 := pow_le_pow_left₀ (Q0 _) (zcv N _) _
      _ = (N:ℝ)^(5*zg) := by rw [←Q15 hn.le]; congr 1; ring
      _ ≤ _ := Q5 (by exact_mod_cast hN) (by norm_num [zg])
  · have hprod' : (zw N (zg/2):ℝ)*(zw N (zh d):ℝ)^d≤(zw N zg:ℝ) := by
      calc
        _ ≤ (N:ℝ)^(zg/2)*(N:ℝ)^((d:ℝ)*zh d) :=
          mul_le_mul (zcv N _) hpow (Q32 (Q0 _) _) (by positivity)
        _ = (N:ℝ)^(zg/2+(d:ℝ)*zh d) := (Qf hn _ _).symm
        _ ≤ (N:ℝ)^zg/2 := by linarith
        _ ≤ _ := zhi N zg hQ
    exact_mod_cast hprod'
  · exact (mul_le_mul_of_nonneg_left hpow (Q0 M)).trans hD
  · exact (zcv N _).trans (Q5 (by exact_mod_cast hN) (by norm_num [zg]))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zde (d M K H:ℕ) (R:ℝ):ℝ :=
 (M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*((K:ℝ)^2*M*zaE+R^2)
lemma zzm (d M K H:ℕ) (R:ℝ):0≤zde d M K H R:=by
 unfold zde
 exact mul_nonneg (mul_nonneg (mul_nonneg (Q32 (Q0 _) _) (Q32 (Q0 _) _))
  (Qb (Q0 _) _))
  (Q6c (mul_nonneg (mul_nonneg (Q7 _) (Q0 _)) zdu) (Q7 R))
lemma zzn (d m M N L K H:ℕ) (hm:m≤d) (hM:1≤M) (hK:1≤K)
  (hNL:(N:ℝ)/L≤K) (R:ℝ) :
  ((M:ℝ)*(K:ℝ)^2)^m*((K:ℝ)^d*(H:ℝ)^(-(1:ℝ)/3)*
   (((N:ℝ)/L)^2*M*zaE+R^2))≤zde d M K H R:=by
 have hb:1≤(M:ℝ)*(K:ℝ)^2:=Qb3 (by exact_mod_cast hM) (Q92 (by exact_mod_cast hK))
 have hn:0≤(N:ℝ)/L:=by positivity
 have hs:((N:ℝ)/L)^2*M*zaE+R^2≤(K:ℝ)^2*M*zaE+R^2:=by
  exact Q21 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hNL 2)
   (Q0 M)) zdu) le_rfl
 calc
  _≤((M:ℝ)*(K:ℝ)^2)^d*((K:ℝ)^d*(H:ℝ)^(-(1:ℝ)/3)*
    ((K:ℝ)^2*M*zaE+R^2)):=by
   apply mul_le_mul (pow_le_pow_right₀ hb hm) _ (by
    exact mul_nonneg (mul_nonneg (Q32 (Q0 _) _) (Qb (Q0 _) _))
     (Q6c (mul_nonneg (mul_nonneg (Q7 _) (Q0 _)) zdu) (Q7 R))) (by positivity)
   exact mul_le_mul_of_nonneg_left hs (by positivity)
  _=_:=by unfold zde; rw [Q3c,←Q52,show 3*d=2*d+d by omega,pow_add]; ring
section Ordered
variable {S J:Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
lemma zzo (hinj:Function.Injective (zI ps p))
  (hp:∀j,64≤p j) (hmass:∀j,max zG zaQ≤(p j:ℝ))
  (a:za → ℕ) (L N Q H K:ℕ) (hN:1≤N) (hH:1≤H) (hK:1≤K)
  (hHQ:H*K^(Fintype.card za)≤Q)
  (hD:(zl ps*(K^(Fintype.card za)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:(H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r)
  (A:Finset ℕ) (hA:A⊆range N) (hfree:zaT A)
  (s:za → ZMod (zl ps)) (k:ℕ)
  (hab:a (zf k)+L≤a (zf (k+1)))
  (hst:zdc ps (s (zf k)) (s (zf (k+1))))
  (hNL:(N:ℝ)/L≤K) (R:ℝ) (hR:0≤R)
  (hm:∀v t,t⊆zU p Q → ∀r,r=1 ∨ r+1=Fintype.card za →
   (𝔼 x,(∑U∈t,zaa p (a v) L (zF (zl ps) A (s v)) U x)^(2*r))≤R^(2*r)) :
  |zj (zm (fun j=>zac (p:=p j)))
   (fun v=>zal p (a v) L Q (zF (zl ps) A (s v)))|≤
   (Fintype.card za:ℝ)*(K:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card za)+
    zde (Fintype.card za) (zl ps) K H R:=by
 have ht:=zyb p hmass a L Q K (by omega) {zf k,zf (k+1)}
  (fun v=>zF (zl ps) A (s v)) R hR hm
 have hl:=zyT ps p hinj hp (fun j=>(Q4e _ _).trans (hmass j)) a L N Q H K
  hN hH hK hHQ hD hHn hlarge hcover A hA hfree s k hab hst R
  (fun v=>zkP p a L Q _ R hm v _ Subset.rfl)
 have hc:=zzn (Fintype.card za) (Fintype.card (zao (zf k) (zf (k+1)))) (zl ps) N L K H
  (by have:=zkK (zf k) (zf (k+1)) (zeU k); omega)
  (show 1≤ zl ps from prod_pos (fun i _=>zeP (Q8:(ps i).Prime))) hK hNL R
 have htri (x y:ℝ):|x|≤|x-y|+|y|:=by simpa only [sub_add_cancel] using abs_add_le (x-y) y
 exact (htri _ _).trans (Q21 ht (hl.trans hc))
lemma zzp (N K L Q:ℕ) (hN:0<N) (hK:0<K) (hL:0<L) (hcover:N≤K*L)
  (f:ℕ→ℝ) (hf:∀n,N≤n→f n=0) (x:zb p) :
  zN p N Q f x=((K:ℝ)*L/N)*(𝔼 i:Fin K,zal p (L*i.val) L Q f x):=by
 rw [zxn p N K L Q hN hL hcover f hf,expect_eq_sum_div_card,card_univ,Q67]
 rw [←Q35]
 have hk:(K:ℝ)≠0:=Nat.cast_ne_zero.mpr hK.ne'
 field_simp
end Ordered
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Global
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S→ℕ) (p:J→ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
lemma zzq {V:Type*} [Fintype V] [DecidableEq V]
  (Llaw:((V→zb p)→ℝ) →ₗ[ℝ] ℝ)
  (N K L Q:ℕ) (hN:0<N) (hK:0<K) (hL:0<L) (hNKL:N≤K*L)
  (f:V→ℕ→ℝ) (hf:∀v n,N≤n→f v n=0) :
  zj Llaw (fun v=>zN p N Q (f v))=
   ((K:ℝ)*L/N)^(Fintype.card V)*(𝔼 a:V→Fin K,
    zj Llaw (fun v=>zal p (L*(a v).val) L Q (f v))):=by
 let:NeZero K:=⟨hK.ne'⟩
 have heq:(fun v=>zN p N Q (f v))=
   (fun v x=>((K:ℝ)*L/N)*(𝔼 i:Fin K,zal p (L*i.val) L Q (f v) x)) :=
  funext (fun v=>funext (zzp p N K L Q hN hK hL hNKL (f v) (hf v)))
 rw [heq]
 exact zlb (I:=Fin K) Llaw (fun v (i:Fin K)=>zal p (L*i.val) L Q (f v)) _
lemma zzr (hinj:Function.Injective (zI ps p))
  (hp:∀j,64≤p j) (hmass:∀j,max zG zaQ≤(p j:ℝ))
  (L N Q H K:ℕ) (hN:1≤N) (hL:0<L) (hH:1≤H) (hK:1≤K)
  (hNKL:N≤K*L) (hfac:(K:ℝ)*L/N≤2) (hNL:(N:ℝ)/L≤K)
  (hHQ:H*K^(Fintype.card za)≤Q)
  (hD:(zl ps*(K^(Fintype.card za)):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
  (hHn:(H:ℝ)≤(N:ℝ)^((1:ℝ)/1000)) (hlarge:8≤(N:ℝ)^((1:ℝ)/16))
  (hcover:∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r)
  (A:Finset ℕ) (hA:A⊆range N) (hfree:zaT A)
  (s:za → ZMod (zl ps))
  (hgood:∀k<24,zdc ps (s (zf k)) (s (zf (k+1))))
  (R:ℝ) (hR:1≤R)
  (hm:∀a v t,t⊆zU p Q → ∀r,r=1 ∨ r+1=Fintype.card za →
   (𝔼 x,(∑U∈t,zaa p a L (zF (zl ps) A (s v)) U x)^(2*r))≤R^(2*r)) :
  |zj (zm (fun j=>zac (p:=p j)))
   (fun v=>zN p N Q (zF (zl ps) A (s v)))|≤
   (2:ℝ)^(Fintype.card za)*((K:ℝ)⁻¹*(2*R^(2*Fintype.card za))+
   ((Fintype.card za:ℝ)*(K:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card za)+
    zde (Fintype.card za) (zl ps) K H R)):=by
 let:NeZero K:=⟨by omega⟩
 let F (a:za → Fin K):ℝ:=zj (zm (fun j=>zac (p:=p j)))
  (fun v=>zal p (L*(a v).val) L Q (zF (zl ps) A (s v)))
 let E:ℝ:=(Fintype.card za:ℝ)*(K:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card za)+
  zde (Fintype.card za) (zl ps) K H R
 have hE:0≤E:=Q6c (by positivity) (zzm _ _ _ _ _)
 have hb:∀a,|F a|≤2*R^(2*Fintype.card za):=by
  intro a
  exact zyV p hmass (fun v=>L*(a v).val) L Q _ R hR (fun v=>hm _ v)
 have hg:∀a,a (zf 0)≠a (zf 1) → |F a|≤E:=by
  intro a ha
  have ha':(a (zf 0)).val≠(a (zf 1)).val:=fun h=>ha (Fin.ext h)
  obtain ⟨k,hk,hasc⟩:=zyP (fun v=>(a v).val) ha'
  have hasc':L*(a (zf k)).val+L≤L*(a (zf (k+1))).val:=by
   calc
    _ = L*((a (zf k)).val+1):=by ring
    _ ≤ _:=Qa6 _ (Q40 hasc)
  exact zzo ps p hinj hp hmass (fun v=>L*(a v).val) L N Q H K
   hN hH hK hHQ hD hHn hlarge hcover A hA hfree s k hasc' (hgood k hk) hNL R (by linarith)
   (fun v=>hm _ v)
 have hav:=zyR (zf 0) (zf 1) (zeU 0)
  F (2*R^(2*Fintype.card za)) E hE hb hg
 simp only [Q67] at hav
 have hid:zj (zm (fun j=>zac (p:=p j)))
   (fun v=>zN p N Q (zF (zl ps) A (s v)))=
   ((K:ℝ)*L/N)^(Fintype.card za)*(𝔼 a,F a):=by
  exact zzq p _ N K L Q (by omega) (by omega) hL hNKL
   (fun v=>zF (zl ps) A (s v))
   (fun v=>zkX _ N A hA _)
 rw [hid,Q5f,Q20 (Q32 (by positivity) _)]
 exact mul_le_mul (pow_le_pow_left₀ (by positivity) hfac _) hav (Q38 _) (by positivity)
end Global
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
lemma zzs (d:ℕ):(d:ℝ)*zA d≤ zW*zh d/100:=by
 unfold zA
 have hd:0<(d:ℝ)+1:=by positivity
 have hf:(d:ℝ)/((d:ℝ)+1)≤1:=(div_le_one hd).mpr (by linarith)
 calc
  _=zW*zh d/100*((d:ℝ)/((d:ℝ)+1)):=by field_simp
  _≤_:=Q6b (by have:=zcL; have:=zcj d; positivity) hf
lemma zzt (d:ℕ) :
  2*(d:ℝ)*zA d-zh d/2≤ -zav d ∧
  (d:ℝ)*zA d-zW*zh d/2≤ -zav d ∧
  (3*(d:ℝ)+2)*zh d-zg/9≤ -zav d ∧
  3*(d:ℝ)*zh d-zg/9+2*zA d≤ -zav d:=by
 have hl:=zzs d
 have hd:=zhl d
 have ht:=zfI d
 have hpos:=(zcj d).le
 have he:zA d≤ zW*zh d/100:=by
  unfold zA
  apply Q5e (mul_nonneg zcL.le hpos) (by norm_num)
  have:=Q0 (α:=ℝ) d
  linarith
 unfold zav
 norm_num [zg,zW] at *
 constructor
 · nlinarith
 constructor
 · nlinarith
 constructor <;> nlinarith
lemma zll (N K d:ℕ) (t:ℝ) (hN:0<N) (hK:(K:ℝ)≤(N:ℝ)^t) :
  (K:ℝ)^d≤(N:ℝ)^((d:ℝ)*t):=by
 have hn:(0:ℝ)<N:=by exact_mod_cast hN
 calc
  _≤((N:ℝ)^t)^d:=pow_le_pow_left₀ (Q0 _) hK d
  _=_:=by rw [←Q15 hn.le]; congr 1; ring
lemma zhm (N K:ℕ) (t b:ℝ) (hN:0<N) (hb:b≤0)
  (hK:(N:ℝ)^t≤K):(K:ℝ)^b≤(N:ℝ)^(t*b):=by
 have hn:(0:ℝ)<N:=by exact_mod_cast hN
 exact (Q3e (Q5a hn _) hK hb).trans_eq (Q49 hn.le _ _).symm
def zfJ (d M N K H:ℕ) (C:ℝ):ℝ :=
 (K:ℝ)⁻¹*(2*(C*(N:ℝ)^(zA d))^(2*d))+
  (d:ℝ)*(K:ℝ)^(-zW)*(C*(N:ℝ)^(zA d))^d+
  zde d M K H (C*(N:ℝ)^(zA d))
def zel (d M:ℕ) (C:ℝ):ℝ :=
 2*C^(2*d)+(d:ℝ)*C^d+(M:ℝ)^(d+1)*zaE+(M:ℝ)^d*C^2
lemma zzu (d M N K H:ℕ) (C:ℝ) (hC:0≤C) (hN:1≤N)
  (hKu:(K:ℝ)≤(N:ℝ)^(zh d))
  (hKl:(N:ℝ)^(zh d/2)≤K) (hHl:(N:ℝ)^(zg/3)≤H) :
  zfJ d M N K H C≤zel d M C*(N:ℝ)^(-zav d):=by
 have hn:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
 have hn1:(1:ℝ)≤N:=by exact_mod_cast hN
 have hg:=zzt d
 have hk:=zhm N K (zh d/2) (-1) (by omega) (by norm_num) hKl
 have hkg:=zhm N K (zh d/2) (-zW) (by omega) (neg_nonpos.mpr zcL.le) hKl
 have hh:=zhm N H (zg/3) (-(1:ℝ)/3) (by omega) (by norm_num) hHl
 have hk3:=zll N K (3*d) (zh d) (by omega) hKu
 have hk32:=zll N K (3*d+2) (zh d) (by omega) hKu
 have hbad:(K:ℝ)⁻¹*(2*(C*(N:ℝ)^(zA d))^(2*d))≤
   2*C^(2*d)*(N:ℝ)^(-zav d):=by
  rw [Qb4] at hk
  calc
   _≤(N:ℝ)^((zh d/2)*(-1))*(2*(C*(N:ℝ)^(zA d))^(2*d)) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
   _=2*C^(2*d)*(N:ℝ)^(2*(d:ℝ)*zA d-zh d/2):=by
    rw [Q3c,←Q15 hn.le]
    rw [show 2*(d:ℝ)*zA d-zh d/2=(zh d/2)*(-1)+zA d*(2*d:ℕ) by push_cast; ring,Qf hn]
    ring
   _≤_:=mul_le_mul_of_nonneg_left (Q5 hn1 hg.1) (by positivity)
 have htr:(d:ℝ)*(K:ℝ)^(-zW)*(C*(N:ℝ)^(zA d))^d≤
   (d:ℝ)*C^d*(N:ℝ)^(-zav d):=by
  calc
   _≤(d:ℝ)*(N:ℝ)^((zh d/2)*(-zW))*(C*(N:ℝ)^(zA d))^d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkg (Q0 _)) (by positivity)
   _=(d:ℝ)*C^d*(N:ℝ)^((d:ℝ)*zA d-zW*zh d/2):=by
    rw [Q3c,←Q15 hn.le]
    rw [show (d:ℝ)*zA d-zW*zh d/2=(zh d/2)*(-zW)+zA d*d by ring,Qf hn]
    ring
   _≤_:=mul_le_mul_of_nonneg_left (Q5 hn1 hg.2.1) (by positivity)
 have hlo1:(M:ℝ)^(d+1)*(K:ℝ)^(3*d+2)*(H:ℝ)^(-(1:ℝ)/3)*zaE≤
   (M:ℝ)^(d+1)*zaE*(N:ℝ)^(-zav d):=by
  calc
   _≤(M:ℝ)^(d+1)*(N:ℝ)^((3*d+2:ℕ)*zh d)*(N:ℝ)^((zg/3)*(-(1:ℝ)/3))*zaE:=by
    apply mul_le_mul_of_nonneg_right _ zdu
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk32 (by positivity)) hh (by positivity) (by positivity)
   _=(M:ℝ)^(d+1)*zaE*(N:ℝ)^((3*(d:ℝ)+2)*zh d-zg/9):=by
    rw [show (3*(d:ℝ)+2)*zh d-zg/9=((3*d+2:ℕ):ℝ)*zh d+(zg/3)*(-(1:ℝ)/3) by push_cast; ring,Qf hn]
    ring
   _≤_:=mul_le_mul_of_nonneg_left (Q5 hn1 hg.2.2.1)
    (mul_nonneg (Q32 (Q0 _) _) zdu)
 have hlo2:(M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*(C*(N:ℝ)^(zA d))^2≤
   (M:ℝ)^d*C^2*(N:ℝ)^(-zav d):=by
  calc
   _≤(M:ℝ)^d*(N:ℝ)^((3*d:ℕ)*zh d)*(N:ℝ)^((zg/3)*(-(1:ℝ)/3))*(C*(N:ℝ)^(zA d))^2:=by
    apply mul_le_mul_of_nonneg_right _ (Q7 _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk3 (by positivity)) hh (by positivity) (by positivity)
   _=(M:ℝ)^d*C^2*(N:ℝ)^(3*(d:ℝ)*zh d-zg/9+2*zA d):=by
    rw [Q3c,←Q15 hn.le]
    rw [show 3*(d:ℝ)*zh d-zg/9+2*zA d=((3*d:ℕ):ℝ)*zh d+(zg/3)*(-(1:ℝ)/3)+zA d*2 by push_cast; ring,
     Qf hn,Qf hn]
    ring_nf
   _≤_:=mul_le_mul_of_nonneg_left (Q5 hn1 hg.2.2.2) (by positivity)
 unfold zfJ zel zde
 have halg:(M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*((K:ℝ)^2*M*zaE+(C*(N:ℝ)^(zA d))^2)=
   (M:ℝ)^(d+1)*(K:ℝ)^(3*d+2)*(H:ℝ)^(-(1:ℝ)/3)*zaE+
   (M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*(C*(N:ℝ)^(zA d))^2:=by
  rw [Q8a,pow_add]
  ring
 rw [halg]
 nlinarith
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zzv (d M:ℕ) (C:ℝ) (hC:0≤C):0≤zel d M C:=by
 unfold zel
 exact Q6c (Q6c (Q6c (by positivity) (by positivity))
  (mul_nonneg (by positivity) zdu)) (by positivity)
lemma zzw {S:Type} [Fintype S] [DecidableEq S]
  (ps:S → ℕ) [∀s,Fact (ps s).Prime] :
  ∃C:ℝ,0<C ∧ ∀ᶠ N:ℕ in atTop,
   ∀{J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime],
   Function.Injective (zI ps p) → (∀j,64≤p j) →
   (∀j,max zG zaQ≤(p j:ℝ)) →
   (∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r) →
   ∀(A:Finset ℕ),A⊆range N → zaT A →
   ∀s:za → ZMod (zl ps),
   (∀k<24,zdc ps (s (zf k)) (s (zf (k+1)))) →
   |zj (zm (fun j=>zac (p:=p j)))
    (fun v=>zN p N (zw N zg)
     (zF (zl ps) A (s v)))|≤C*(N:ℝ)^(-zav (Fintype.card za)):=by
 let d:=Fintype.card za
 let M:=zl ps
 obtain ⟨C,hC,hb⟩:=zxo (zA d) (zeX d)
 let C':=(C+1)*((M:ℝ)+1)
 have hC':1≤C':=by dsimp [C']; nlinarith [Q0 (α:=ℝ) M]
 let E:=(2:ℝ)^d*zel d M C'
 have hE:0≤E:=mul_nonneg (by positivity) (zzv d M C' (by linarith))
 refine ⟨E+1,by linarith,?_⟩
 filter_upwards [zzl d M] with N hscale
 intro J _ _ p _ hinj hp hmass hcover A hA hfree s hgood
 dsimp only at hscale
 obtain ⟨hN,hK,hL,hNKL,hfac,hNL,hsize,hQN,hH,hHQ,hD,hHn,hlarge,hKl,hHl⟩:=hscale
 let K:=zw N (zh d)
 let L:=zcw N K
 let H:=zw N (zg/2)
 have hinjp:Function.Injective p:=fun i j hij=>Sum.inr.inj (hinj (show zI ps p (Sum.inr i)=zI ps p (Sum.inr j) from hij))
 have hR:1≤C'*(N:ℝ)^(zA d):=Qb3 hC'
  (Q66 (by exact_mod_cast hN) (zeX d).le)
 have hm (a:ℕ) (v:za) (t:Finset (Finset J)) (ht:t⊆zU p (zw N zg))
   (r:ℕ) (hr:r=1 ∨ r+1=d) :
   (𝔼 x,(∑U∈t,zaa p a L (zF M A (s v)) U x)^(2*r))≤
    (C'*(N:ℝ)^(zA d))^(2*r):=by
  apply (hb p hinjp a L (zw N zg) N hsize hQN _ M (Q0 _) (zfG M A _) t ht r hr).trans
  apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC.le (Q0 M)) (Qb (Q0 N) _))
  apply mul_le_mul_of_nonneg_right _ (Qb (Q0 _) _)
  dsimp [C']; nlinarith [Q0 (α:=ℝ) M]
 have he:=zzr ps p hinj hp hmass L N (zw N zg) H K hN hL
  hH hK hNKL hfac hNL hHQ (by simpa only [Q26,Nat.cast_pow] using hD) hHn hlarge hcover
  A hA hfree s hgood _ hR hm
 have hr:=zzu d M N K H C' (by linarith) hN (zcv N _) hKl hHl
 have he':|zj (zm (fun j=>zac (p:=p j)))
    (fun v=>zN p N (zw N zg) (zF M A (s v)))|≤
   (2:ℝ)^d*zfJ d M N K H C':=by
  simpa only [zfJ,zW,neg_div,add_assoc] using he
 calc
  _ ≤ (2:ℝ)^d*(zel d M C'*(N:ℝ)^(-zav d)) :=
   he'.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  _ ≤ (E+1)*(N:ℝ)^(-zav d):=by
   dsimp [E]
   nlinarith [Qb (Q0 N) (-zav d)]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zzG (p : ℕ) [Fact p.Prime] :
    ∃δ : ℕ → ZMod (ze p),(∀j,zda p (δ j)) ∧ ∑j∈range 24,δ j=0 := by
  by_cases h2 : p=2
  · subst p
    refine ⟨fun _ => 1,fun j => ?_,?_⟩
    · simp only [zda,Q25]
    · simp only [sum_const,card_range,Qc,Q10]
      change (24 : ZMod 8)=0
      decide
  · let e : ZMod (ze p) ≃+* ZMod p := RingEquiv.cast (if_neg h2)
    obtain ⟨δ,hδ,h0⟩ := zyI p
    refine ⟨fun j => e.symm (δ j),?_,?_⟩
    · intro j
      simp only [zda,h2,Q1f]
      refine ⟨fun he => (hδ j).1 (e.symm.injective (he.trans e.symm.map_zero.symm)),?_⟩
      obtain ⟨a,ha⟩ := (hδ j).2
      exact ⟨e.symm a,by rw [ha,map_mul]⟩
    · rw [←Q98,h0,map_zero]
section Small
variable {S:Type*} [Fintype S] [instDecidableEqS:DecidableEq S] (ps:S→ℕ) [∀s,Fact (ps s).Prime]
def zlo (hinj:Function.Injective ps) :
  ZMod (zl ps) ≃+* (∀s,ZMod (ze (ps s))) :=
 ZMod.prodEquivPi _ (zec ps (fun _=>Q8) hinj)
lemma zzH (hinj:Function.Injective ps) (x:ZMod (zl ps)) (s:S) :
  zlo ps hinj x s=zdb ps s x:=by
 exact Q6d (fun s=>ze (ps s))
  (zec ps (fun _=>Q8) hinj) x s
lemma zzI (hinj : Function.Injective ps) :
    ∃δ : ℕ → ZMod (zl ps),(∀j s,zda (ps s) (zdb ps s (δ j))) ∧ ∑j∈range 24,δ j=0 := by
  classical
  choose δ hδ hs using fun s => zzG (ps s)
  let e := zlo ps hinj
  refine ⟨fun j => e.symm (fun s => δ s j),?_,?_⟩
  · intro j s
    rw [←zzH ps hinj]
    change zda (ps s) (e (e.symm (fun s => δ s j)) s)
    rw [e.apply_symm_apply]
    exact hδ s j
  · apply e.injective
    rw [Q98,map_zero]
    simp only [e.apply_symm_apply]
    funext s
    simp only [Q68,Pi.zero_apply]
    exact hs s
def zeY (s:za→ZMod (zl ps)):Prop :=
 ∀k<24,zdc ps (s (zf k)) (s (zf (k+1)))
lemma zzJ (hinj:Function.Injective ps):∃s,zeY ps s:=by
 obtain ⟨δ,hδ,hδ0⟩:=zzI ps hinj
 obtain ⟨s,hs⟩:=zyK (fun j:Fin 24=>zf j.val) zyL δ hδ0
 refine ⟨s,fun k hk i=>?_⟩
 have hh:=hs (⟨k,hk⟩:Fin 24)
 rw [zyM] at hh
 change s (zf (k+1))-s (zf k)=δ k at hh
 rw [hh]
 exact hδ k i
end Small
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
namespace SquareDifference
def zAk (P:ℕ):Finset ℕ:=(range P).filter Nat.Prime
abbrev zfL (P:ℕ):=↥(zAk P)
def zbE (P:ℕ):zfL P→ℕ:=Subtype.val
instance zAP (P:ℕ) (s:zfL P):Fact (zbE P s).Prime :=
 ⟨(mem_filter.mp s.property).2⟩
lemma zho (P:ℕ) (s:zfL P):zbE P s<P:=mem_range.mp (mem_filter.mp s.property).1
lemma zAm (P:ℕ):Function.Injective (zbE P):=Subtype.val_injective
end SquareDifference
end
end OAI
open OAI.SquareDifference Finset
lemma validity_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (Y:zag S→ZMod q) :
  zaz S Y=(∏ e∈(by classical exact if S.card≤80 then univ.filter fun e:zag S×zag S =>
    80+1≤(univ.filter fun b=>e.2.1 b=e.1.1 b*finRotate zn).card else ∅),
   (by classical exact if Y e.2 - Y e.1≠0∧IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)):=by
 unfold zaz zay zbS zJ zbh zx
 congr!
lemma weight_expl (S:Finset (Fin zc)) (i:za→zS S):zbu S i=Real.exp (1/2*∑ v,∑ w,(∑ b∈S,∑ π:{π:Fin 24×Fin 24 // π.1<π.2},
   if w=Function.update v b (v b*Equiv.swap π.1.1 π.1.2) then (1/(10*((24:ℕ):ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
  if i v=i w then 1 else 0):=by
 unfold zbu zaJ zdg zap zab zaF zam
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma component_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (G:(za→ZMod q)→ℝ) :
  zM S G=(let H:=24; let T:=80; let E:=({b // b∉S}→Equiv.Perm (Fin H))×Fin ((H.factorial/2)^S.card)
   univ.expect fun Y:E→ZMod q=>univ.expect fun i:(Fin (2*T+1)→Equiv.Perm (Fin H))→Fin ((H.factorial/2)^S.card) =>
   (∏ e∈(by classical exact if S.card≤T then univ.filter fun e:E×E =>
     T+1≤(univ.filter fun b=>e.2.1 b=e.1.1 b*finRotate H).card else ∅),
    (by classical exact if Y e.2 - Y e.1≠0∧IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
   Real.exp (1/2*∑ v,∑ w,(∑ b∈S,∑ π:{π:Fin H×Fin H // π.1<π.2},
     if w=Function.update v b (v b*Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
    if i v=i w then 1 else 0) *
   G fun v=>Y (fun b=>v b.1,i v)):=by
 unfold zM
 simp only [validity_expl,weight_expl]
 rfl
open OAI.SquareDifference Finset Filter
/-! Adapted from openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open Filter Finset
noncomputable section

/-! Adapted from openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open Finset OAI.SquareDifference
namespace PrincipalLaw
set_option maxRecDepth 100000 in
lemma cutoff (q:ℕ) [Fact q.Prime] (k:ℕ) (G:(za→ZMod q)→ℝ) :
 zaX (zbV k) G=∑ S∈(univ:Finset (Fin zc)).powerset,if S.card≤k∧0≤S.card then zaW q S*zM (p:=q) S G else 0:=by
 rw [zdC]
 simp only [zbV,sum_filter,powerset_univ,Q7f,and_true]
set_option maxRecDepth 100000 in
lemma mlaw {V J:Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
 {X:J→Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)] (L:∀ j,((V→X j)→ℝ)→ₗ[ℝ]ℝ)
 (F:(V→∀j,X j)→ℝ):zm (fun j=>(L j fun _=>1)⁻¹•L j) F =
 ∑ z:∀j,V→X j,(∏j,(L j fun _=>1)⁻¹*L j (fun y=>if y=z j then 1 else 0))*F (fun v j=>z j v):=by
 unfold zm zy
 simp only [LinearMap.coe_mk,AddHom.coe_mk,Q4b,Q16]
end PrincipalLaw
namespace PrincipalBridge
open Filter Finset OAI.SquareDifference
set_option maxRecDepth 100000 in
abbrev V:=Fin (2*80+1)→Equiv.Perm (Fin 24)
set_option maxRecDepth 100000 in
def Mx (k u:ℕ) (q:ℕ) [NeZero q] (G:(V→ZMod q)→ℝ):ℝ :=
 ∑ S∈(univ:Finset (Fin (2*80+1))).powerset,let E:=({b // b∉S}→Equiv.Perm (Fin 24))×Fin (((24:ℕ).factorial/2)^S.card)
 if S.card≤u∧k≤S.card then (q:ℝ)^(-(S.card:ℝ)/16) *
  univ.expect fun Y:E→ZMod q=>univ.expect fun i:V→Fin (((24:ℕ).factorial/2)^S.card) =>
  (∏ e∈(by classical exact if S.card≤80 then univ.filter fun e:E×E =>
    80+1≤(univ.filter fun b=>e.2.1 b=e.1.1 b*finRotate 24).card else ∅),
   (by classical exact if Y e.2 - Y e.1≠0∧IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
  Real.exp (1/2*∑ v,∑ w,(∑ b∈S,∑ π:{π:Fin 24×Fin 24 // π.1<π.2},
    if w=Function.update v b (v b*Equiv.swap π.1.1 π.1.2) then (1/(10*((24:ℕ):ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
   if i v=i w then 1 else 0) *
  G fun v=>Y (fun b=>v b.1,i v)
 else 0
set_option maxRecDepth 100000 in
def Ux {J:Type} [Fintype J] [DecidableEq J] (p:J→ℕ) [∀j,NeZero (p j)] (k n:ℕ) (f:V→ℕ→ℝ):ℝ :=
 ∑ z:∀j,V→ZMod (p j),(∏j,(Mx 0 k (p j) fun _=>1)⁻¹*Mx 0 k (p j) fun y=>if y=z j then 1 else 0)*∏v,∑ W∈univ.filter (fun W:Finset J=>∏j∈W,p j≤⌊(n:ℝ)^(1/100000:ℝ)⌋₊),(n:ℝ)⁻¹*∑ l∈range n,f v l*∏j∈W,((if z j v-(l:ℕ)=0 then (p j:ℝ) else 0)-1)
set_option maxRecDepth 100000 in
def H1':Prop :=
 ∀ᶠ P:ℕ in atTop,let m:=∏ q∈(range P).filter Nat.Prime,if q=2 then 8 else q
 ∃ s:V→ZMod m,∃ σ:ℝ,0<σ∧∀ᶠ N:ℕ in atTop,∀ B:Finset ℕ,(Icc P N).filter Nat.Prime⊆B→∀ (h:∀j:B,P≤j.1∧j.1.Prime),
  ∀ A:Finset ℕ,(A⊆range N∧∀ x∈A,∀ y∈A,∀ t:ℕ,1≤t→y≠x+t^2) →
  |@Ux B _ _ Subtype.val (fun j=>⟨(h j).2.ne_zero⟩) 80 N (fun v l=>(m:ℝ)*(if (l:ZMod m)=s v then (if l∈A then 1 else 0) else 0))|≤(N:ℝ)^(-σ)
set_option maxRecDepth 100000 in
theorem eqv:OMA.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1.H1 ↔ H1':=Iff.rfl
end PrincipalBridge


namespace PrincipalBridge
open Filter Finset OAI.SquareDifference
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma Mx_eq (q k:ℕ) [Fact q.Prime] (G:(za→ZMod q)→ℝ):Mx 0 k q G=zaX (zbV k) G:=by
 rw [PrincipalLaw.cutoff]
 unfold Mx zaW
 simp only [component_expl]
 rfl
set_option maxRecDepth 100000 in
lemma zN_eq {J:Type} [Fintype J] [DecidableEq J] (p:J→ℕ) [∀j,Fact (p j).Prime] (n:ℕ) (f:ℕ→ℝ) (x:∀j,ZMod (p j)) :
 zN p n (zw n zg) f x=∑ W∈univ.filter (fun W:Finset J=>∏j∈W,p j≤⌊(n:ℝ)^(1/100000:ℝ)⌋₊),(n:ℝ)⁻¹*∑ l∈range n,f l*∏j∈W,((if x j-(l:ℕ)=0 then (p j:ℝ) else 0)-1):=by
 unfold zN OAI.LiftAnalysis.SquareDifference.zjm OAI.LiftAnalysis.SquareDifference.zcV OAI.LiftAnalysis.SquareDifference.zah OAI.LiftAnalysis.SquareDifference.zz OAI.LiftAnalysis.SquareDifference.zbc zw zg
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma key {J:Type} [Fintype J] [DecidableEq J] (p:J→ℕ) [∀j,Fact (p j).Prime] (M:ℕ) (s:za→ZMod M) (A:Finset ℕ) (n:ℕ) :
 zj (zm (fun j=>zac (p:=p j))) (fun v=>zN p n (zw n zg) (zF M A (s v))) =
 Ux p 80 n (fun v l=>(M:ℝ)*(if (l:ZMod M)=s v then (if l∈A then 1 else 0) else 0)):=by
 obtain ⟨L,hL⟩:∃ L:∀ j,((za→ZMod (p j))→ℝ)→ₗ[ℝ]ℝ,L=fun j=>zaX (p:=p j) (zbV zx):=⟨_,rfl⟩
 have hLx:∀ j G,L j G=Mx 0 80 (p j) G:=by intro j G; subst hL; exact (Mx_eq _ _ G).symm
 have e1:zm (fun j=>zac (p:=p j))=zm (fun j=>(L j fun _=>1)⁻¹•L j):=by subst hL; rfl
 unfold zj
 rw [e1,PrincipalLaw.mlaw]
 unfold Ux
 simp only [hLx,zN_eq]
 rfl
end PrincipalBridge

namespace PrincipalBridge
open Filter Finset OAI.SquareDifference
set_option maxRecDepth 100000 in
theorem principal' : H1' := by
 classical
 have he : ∀ᶠ P : ℕ in atTop, max zG zaQ ≤ (P:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
 filter_upwards [he,eventually_ge_atTop 64] with P hc hP
 have hM : (∏ q ∈ (range P).filter Nat.Prime, if q=2 then 8 else q) = zl (zbE P) := by
  simp [zl,zbE,zAk,ze]
  exact (Finset.prod_attach _ _).symm
 show ∃ s:V→ZMod (∏ q ∈ (range P).filter Nat.Prime, if q=2 then 8 else q), _
 rw [hM]
 obtain ⟨s,hs⟩ := zzJ (zbE P) (zAm P)
 obtain ⟨C,_,h⟩ := zzw (zbE P)
 let a := zav (Fintype.card za)
 have ha : 0<a := zyW _
 refine ⟨s,a/2,by positivity,?_⟩
 filter_upwards [h,zdd C (-a) (-(a/2)) (by linarith)] with N hN hcut
 intro B hcover hb A hA
 let p : B → ℕ := Subtype.val
 letI : ∀ j:B,Fact (p j).Prime := fun j => ⟨(hb j).2⟩
 have hlarge (j:B) : P ≤ p j := (hb j).1
 have hinj : Function.Injective (zI (zbE P) p) := by
  intro i j hij
  cases i with
  | inl i => cases j with
   | inl j => exact congrArg Sum.inl (Subtype.ext hij)
   | inr j => change zbE P i = p j at hij; have := zho P i; have := hlarge j; omega
  | inr i => cases j with
   | inl j => change p i = zbE P j at hij; have := zho P j; have := hlarge i; omega
   | inr j => exact congrArg Sum.inr (Subtype.ext hij)
 have hcov : ∀ r:ℕ,r.Prime → r≤N → ∃i,zI (zbE P) p i=r := by
  intro r hr hrN
  by_cases hrP : r<P
  · exact ⟨Sum.inl ⟨r,mem_filter.mpr ⟨mem_range.mpr hrP,hr⟩⟩,rfl⟩
  · exact ⟨Sum.inr ⟨r,hcover (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hrN⟩,hr⟩)⟩,rfl⟩
 have hu := (hN p hinj (fun j => hP.trans (hlarge j)) (fun j => hc.trans (by exact_mod_cast hlarge j)) hcov A hA.1 hA.2 s hs).trans hcut
 rw [key p (zl (zbE P)) s A N] at hu
 exact hu
end PrincipalBridge
set_option maxRecDepth 100000 in
theorem OMA.solution:OMA.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1.H1:=PrincipalBridge.eqv.2 PrincipalBridge.principal'
