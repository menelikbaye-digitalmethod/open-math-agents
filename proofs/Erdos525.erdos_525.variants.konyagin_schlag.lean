import FormalConjectures.ErdosProblems.«525»
import Mathlib
/-! # The Konyagin–Schlag minimum modulus bound

The first moment bounds the probability of finding a small value by counting
mesh sites near a minimum. The common Fourier estimates use a symmetric
block of independent signs. An optional final sign extends this block to odd
degree. Dropping it gives even degree on the same probability space. At the
two real endpoints the even-degree polynomial is a sum of an odd number of
signs, so its value there has absolute value at least one.

The shared estimates and the odd-degree argument come from the companion
proof at Thomassien/open-math-agents, commit 786f90311bfae6d4107be317e52b5699fcd09663.
The optional final sign and the joint parity conclusion are the adaptation here.

Copyright 2026 The Formal Conjectures Authors. Copyright (c) 2026. All rights reserved. Authors: OpenAI Codex. Adapted from plby/lean-proofs, commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, Apache-2.0. Original formalization: Codex and GPT-5.6 Sol. Adaptation credit: @Thomassien. -/
noncomputable section
lemma _A {α:Type*}{a c:α}(b:α){r:α→α→Prop}(h:a=b)(g:r b c):r a c:=by cases h;exact g
lemma _B {α:Type*}{a c:α}(b:α){r:α→α→Prop}(h:r a b)(g:b=c):r a c:=by cases g;exact h
lemma _C {α:Type*}[Preorder α]{a c:α}(b:α)(h:a≤b)(g:b≤c):a≤c:=le_trans h g
lemma _D {α:Type*}[Preorder α]{a c:α}(b:α)(h:a≤b)(g:b<c):a<c:=lt_of_le_of_lt h g
lemma _O {α:Type*}{a c:α}{b:α}{r:α→α→Prop}(h:a=b)(g:r b c):r a c:=by cases h;exact g
lemma _P {α:Type*}{a c:α}{b:α}{r:α→α→Prop}(h:r a b)(g:b=c):r a c:=by cases g;exact h
lemma _Q {α:Type*}[Preorder α]{a c:α}{b:α}(h:a≤b)(g:b≤c):a≤c:=le_trans h g
lemma _S {α:Type*}[Preorder α]{a c:α}{b:α}(h:a≤b)(g:b<c):a<c:=lt_of_le_of_lt h g
lemma _U {α:Type*}[Preorder α]{a c:α}{b:α}(h:a<b)(g:b<c):a<c:=lt_trans h g
open _root_.Finset renaming sum_le_sum->ce,sum_div->m7,sum_add_distrib->gH,sum_comm->qe,sum_congr->bI,mul_sum->cX,mem_univ->h1,sum_nonneg->k7,sum_mul->h2,prod_congr->qf,prod_mul_distrib->CJ,prod_const->qg,card_univ->h3,sum_neg_distrib->oh,sum_image->qh,sum_le_sum_of_subset_of_nonneg->i4,mem_Ico->sd,sum_sub_distrib->qi,card_le_card->wJ,mem_filter->qk,abs_sum_le_sum_abs->sg,sum_const->iA,induction_on->wS,mem_insert_self->VF,mem_insert_of_mem->VG,sum_insert->wT,card_image_of_injective->VH,sum_range_succ->wV,mem_range->CX,range_mono->sp,subset_univ->CY,sum_lt_sum_of_nonempty->VL,single_le_sum->qs,sum_fin_eq_sum_range->VN,ne_of_mem_erase->VO,card_biUnion_le->VV,univ->ed,range->aG,Icc->lj,Ico->dk
open _root_.Real renaming exp_add->e1,exp_nonneg->jR,exp_pos->cv,norm_eq_abs->bx,pi_pos->ct,exp_sum->CK,sqrt_nonneg->e2,sqrt_pos->jT,sqrt_mul->se,sq_sqrt->fA,mul_self_sqrt->sf,sqrt_div->CS,abs_cos_le_one->CT,mul_abs_le_abs_sin->VM,pi_ne_zero->eb,rpow_add->ng,rpow_natCast->lh,rpow_neg->iC,rpow_le_rpow_of_exponent_le->op,rpow_sub->kt,rpow_zero->C3,one_le_rpow->or,exp_zero->qx,exp_le_one_iff->iD,sqrt_eq_rpow->ni,sqrt_le_sqrt->sz,sqrt_le_iff->w3,add_one_le_exp->w4,volume_Icc->w7,rpow_one->sF,pi_gt_three->ow,pi_le_four->xh,cos_neg->Dn,sin_neg->Do,exp_neg->Dq,sqrt->O,exp->B,pi->r,cos->cx,sin->eQ
open _root_ renaming mul_le_mul_of_nonneg_left->aF,add_comm->gI,abs_le->gJ,le_trans->og,pow_succ->km,le_rfl->ez,mul_div_assoc->sb,le_div_iff₀->fz,div_nonneg->cj,mul_nonneg->aA,sq_nonneg->a5,norm_div->js,norm_sum_le->sc,div_le_div_of_nonneg_right->dj,norm_nonneg->bg,mul_assoc->dt,abs_of_nonneg->bv,ne_of_gt->m8,abs_mul->du,abs_of_pos->b6,abs_nonneg->cB,congrArg->co,lt_div_iff₀->wH,norm_sub_le->gb,add_le_add->bE,div_le_iff₀->fm,div_lt_iff₀->kn,mul_comm->dq,mul_le_mul_of_nonneg_right->bX,div_le_div_iff_of_pos_right->qj,true_and->ql,div_le_one->i5,sq_abs->fI,norm_mul->bl,tendsto_natCast_atTop_atTop->gK,sub_zero->g7,pow_two->jU,sq_le_sq₀->eO,le_add_of_nonneg_right->l4,abs_div->dQ,abs_neg->m9,mul_le_mul->ea,zero_le_one->qm,mul_le_of_le_one_right->VC,hasDerivAt_id->kp,div_eq_mul_inv->dR,mul_left_comm->i6,nsmul_eq_mul->h4,norm_image_sub_le_of_norm_deriv_le_segment'->h5,hasDerivAt_const->wM,norm_neg->jt,div_self_mul_self'->wP,zero_div->l5,add_zero->gL,sub_self->na,zero_add->lb,abs_of_nonpos->nb,abs_sub->sm,abs_add_le->gc,pow_le_pow_left₀->eP,div_pow->g8,inv_pow->qp,abs_zero->sn,neg_le_of_abs_le->so,le_of_not_ge->jW,not_lt_of_ge->ld,lt_of_le_of_ne->sr,min_le_left->ss,min_le_right->qq,lt_of_lt_of_le->st,lt_of_not_ge->gM,neg_le_neg->i7,norm_add_le->eA,norm_pow->kq,map_mul->on,pow_nonneg->fX,map_sum->su,mul_lt_mul_of_pos_left->lg,add_nonneg->fJ,mul_pos->ec,add_le_add_right->oo,add_lt_add->l6,sq_pos_of_pos->ks,div_pos->gr,Iio_mem_nhds->b1,div_le_div_of_nonneg_left->oq,one_div->jv,one_div_le_one_div_of_le->l7,mul_lt_mul_of_pos_right->w0,le_of_not_gt->qv,lt_of_le_of_lt->C4,not_le_of_gt->qw,measurableSet_le->ku,measurable_const->kv,mul_nonpos_of_nonpos_of_nonneg->li,squeeze_zero'->en,tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero->VR,mul_sub->sB,measurableSet_ball->C7,add_sub_cancel_left->C9,abs_sub_comm->qz,div_lt_one->w5,pow_mul->sC,mul_le_of_le_one_left->qA,dist_zero_right->nj,dist_eq_norm->qB,norm_sub_rev->qC,measurableSet_Icc->De,norm_zero->ot,tendsto_const_nhds->ou,sq_eq_sq₀->w8,norm_sub_norm_le->Dl,mul_ne_zero->xc,Ioi_mem_nhds->sH,half_pos->iE,add_pos_of_pos_of_nonneg->VW,norm_smul->sJ,one_le_inv₀->Dp,tendsto_one_div_add_atTop_nhds_zero_nat->VY,mul_le_one₀->nl,Real->b,Complex->p,Nat->d,Int->A,Fin->s,Fintype->b9,Continuous->l8,IsCompact->xm
open _root_.Fintype renaming univ_bool->wG,card_pos->CN,card_fin->g6,card_bool->wK,sum_prod_type->hz,card_subtype->xl,card->eB
open _root_.Complex renaming norm_exp->gp,exp_ofReal_mul_I->Vy,norm_real->cw,exp_nat_mul->CO,exp_add->iy,norm_exp_ofReal_mul_I->wL,normSq_apply->gq,add_re->la,add_im->oj,mul_re->dC,ofReal_re->hy,ofReal_im->iz,mul_im->fW,conj_re->CQ,conj_im->CR,normSq_eq_norm_sq->jV,normSq_nonneg->ko,norm_I->qo,exp_ofReal_mul_I_re->VD,exp_ofReal_mul_I_im->VE,ofReal_div->sh,ofReal_natCast->si,inv_re->wN,normSq_ofReal->wO,re_sum->sj,inv_im->wQ,im_sum->wR,div_natCast_re->CV,I_re->sk,div_natCast_im->CW,I_im->sl,ext->lc,exp_conj->wY,norm_conj->iB,abs_re_le_norm->ju,sq_norm->nf,I_sq->C5,ofReal_exp->Da,ofReal_zero->Df,finrank_real_complex->Dh,norm_le_abs_re_add_abs_im->Dk,abs_im_le_norm->xb,exp->al,normSq->a3,I->ab,reCLM->Ds,re->xn
open _root_.Nat renaming floor_lt->CL,cast_nonneg->cu,floor_le->jS,lt_floor_add_one->l3,sub_ne_zero_of_lt->Vz,cast_sub->oi,cast_pow->k8,cast_ofNat->k9,pos_of_ne_zero->ok,div_le_self->wU,eventually_pos->ba,mul_le_mul_left->wW,mul_le_mul_right->om,add_lt_add_left->wX,cast_mul->qt,cast_add->kr,cast_one->nd,mul_assoc->wZ,add_le_add_right->sv,succ_le_succ->C6,ne_of_gt->xa,div_mul_le_self->xg,sub_one_lt_floor->xi,floor_div_eq_div->xj,floor_mono->sI,floor->ee,choose->qG
open _root_.Int renaming fract_nonneg->CM,fract_add_floor->wI,cast_add->CZ,cast_natCast->qu,cast_sub->C2,fract->fn
open _root_.Set renaming injOn_of_injective->VA,mem_ofPred_eq->nh,mem_union_left->qy,mem_union_right->C8,indicator_of_mem->jX,indicator_of_notMem->i8,mem_preimage->Dd,Icc->bp,Ico->i9
open _root_.Metric renaming mem_ball->w6,mem_thickening_iff->sG,mem_closedBall->xd,sphere->Dr,ball->gd,closedBall->h6,thickening->fK
open _root_.HasDerivAt renaming const_mul->qn,fun_sum->CU
open _root_.Fin renaming ext->ol,sum_univ_four->lf,sum_univ_two->xf,cons->gs,inductionOn->sK,isValue->sL,castLE->oy
open _root_.Classical renaming choose_spec->VI
open _root_.AddCircle renaming coe_eq_zero_iff->VJ
open _root_.QuotientAddGroup renaming mk_add->VK
open _root_.EuclideanSpace renaming real_norm_sq_eq->qr,inner_toLp_toLp->VP
open _root_.List renaming replicate_succ->C0,length_cons->nc,replicate->cC
open _root_.GaussianFourier renaming integral_cexp_neg_mul_sq_norm_add->VQ,integrable_cexp_neg_mul_sq_norm_add->os,integral_rexp_neg_mul_sq_norm->sA
open _root_.Eq renaming trans->sw
open _root_.ENNReal renaming toReal_mul->sx,toReal_pow->w1,toReal_ofReal->kw,ofReal_ne_top->VS
open _root_.Function renaming comp_apply->sy,comp_def->sE,Injective->ox
open _root_.InnerProductSpace renaming volume_closedBall_of_dim_even->w2
open _root_.MeasureTheory renaming integral_sub_right_eq_self->Db,setIntegral_mono_set->lk,setIntegral_le_integral->oz,integrableOn_const->sM,setIntegral_mono_of_nonneg->sN,measureReal_def->l9,setIntegral_mono_on->oA
open _root_.LinearIsometryEquiv renaming norm_map->Dc,measurePreserving->sD
open _root_.MeasureTheory.Measure renaming volume_eq_prod->Dg
open _root_.PiLp renaming ext->qD,norm_sq_eq_of_L2->Di
open _root_.WithLp renaming ofLp_injective->qE,prod_norm_sq_eq_of_L2->w9,volume_preserving_ofLp->VT,ofLp->iF
open _root_.Prod renaming ext->nk
open _root_.Filter renaming Tendsto->aa,atTop->J,tendsto_atTop_add_const_right->qH
open _root_.Module renaming finrank->dS
open _root_.MeasurableEquiv renaming toLp->Dt
open _root_.Norm renaming norm->f
open _root_.Inv renaming inv->av
open _root_.Filter.Eventually renaming of_forall->Z0
open _root_.Real renaming exp_le_exp->Z1
open _root_.MeasureTheory renaming Integrable->Z2,integral_const_mul->Z3,integral_indicator->Z4,integral_congr_ae->Z5,integral_nonneg->Z6,IntegrableOn->Z7,setIntegral_const->Z8
open _root_ renaming MeasurableSet->Z9,HasDerivAt->Y0,DecidableEq->Y1,Nonempty->Y2,mul_zero->Y3,mul_one->Y4,zero_mul->Y5,one_mul->Y6,mul_pow->Y7,neg_nonpos->Y8,sub_nonneg->Y9,sub_nonpos->Zd,continuous_norm->Zh,tendsto_inv_atTop_zero->Zl
open _root_.Filter renaming eventually_ge_atTop->Zi,eventually_gt_atTop->Zj
open _root_.Set renaming right_mem_Icc->Zm
section
open scoped BigOperators
namespace df
namespace xo
open Finset Real
section UniformFinite
variable{a2:Type*}[b9 a2][Y2 a2]
omit[Y2 a2]in lemma Dv(aj:a2 → b)(C:b)(_p4:0<C)(cR:∀di,0 ≤ aj di):((ed.filter λdi ↦ aj di ≥ C).card:b)*C ≤ ∑di,aj di:=by (have h:=ce λj(p5:j∈ed) ↦ show aj j ≥ if aj j ≥ C then C else 0 by split_ifs<;>linarith[cR j]);simpa[Finset.sum_ite]using h
end UniformFinite
section CubeAzuma
lemma Dw(g K:b):exp (g+K)+exp (g-K) ≤ 2*exp (g+K^2/2):=by have eC:B K+B (-K) ≤ 2*B (K^2/2):=by{have h:=Real.cosh_le_exp_half_sq K;rw[Real.cosh_eq]at h;linarith};exact (_P (_O (by rw[sub_eq_add_neg,e1,e1];ring) (aF eC (jR g))) (by rw[e1];ring))
lemma xp{a:d}(y:(s (a+1) → Bool) → b):∑j:s (a+1) → Bool,y j=∑o:Bool,∑q:s a → Bool,y (gs o q):=by rw[←Finset.sum_product'];refine Finset.sum_bij (λj _ ↦ (j 0,j∘Fin.succ)) ?_ ?_ ?_ ?_<;>simp+decide only[wG,mem_product,mem_insert,mem_singleton,Bool.eq_true_or_eq_false_self,mem_univ,and_self,exists_const,forall_const,Prod.forall,Prod.mk.injEq,Bool.forall_bool,and_imp];{exactλZn Zo j9 lE ↦ funext λF ↦ (by induction F using sK<;>simp_all+decide[funext_iff])};{exact⟨λo ↦ ⟨gs false o,rfl,rfl⟩,λo ↦ ⟨gs true o,rfl,rfl⟩⟩};{exactλj ↦ (by congr;ext F;induction F using sK<;>aesop)}
def ma{a:d}(y:(s (a+1) → Bool) → b):(s a → Bool) → b:=λq ↦ (y (gs false q)+y (gs true q))/2
lemma Dx{a:d}(y:(s (a+1) → Bool) → b):(∑q:s a → Bool,ma y q)/((2:b)^a)=(∑j:s (a+1) → Bool,y j)/((2:b)^(a+1)):=by simp+decide[xp,ma];simpa only[←m7 _ _ _,gH,gI]using(by ring)
lemma Dy{a:d}(y:(s (a+1) → Bool) → b)(o:s (a+1) → b)(ja:∀F j q,(∀n,n≠F → j n=q n) → |y j-y q| ≤ o F):∀F:s a,∀j q:s a → Bool,(∀n,n≠F → j n=q n) → |ma y j-ma y q| ≤ o (Fin.succ F):=by intros F j q cL;simp only[ma];rw[gJ];constructor<;>linarith[abs_le.mp (ja F.succ (gs false j) (gs false q) (λn cE ↦ (by cases n using sK<;>aesop))),abs_le.mp (ja F.succ (gs true j) (gs true q) (λn cE ↦ (by cases n using sK<;>aesop)))]
theorem Dz(a:d)(y:(s a → Bool) → b)(o:s a → b)(ja:∀F j q,(∀n,n≠F → j n=q n) → |y j-y q| ≤ o F)(a8:b):∑j:s a → Bool,exp (a8*((∑V:s a → Bool,y V)/((2:b)^a)-y j)) ≤ ((2:b)^a)*exp (a8^2/8*∑F,(o F)^2):=by revert a y o ja;refineλa ↦ Nat.recOn a ?_ ?_;{intros y o ja;norm_num};{intro a bk y o ja;set jw:b:=(∑j,y j)/2^(a+1);set aj:(s a → Bool) → b:=ma y;set ll:b:=(∑q,aj q)/2^a;have DA:ll=jw:=Dx y;have mb:∀q:s a → Bool,B (a8*(jw-y (gs false q)))+B (a8*(jw-y (gs true q))) ≤ 2*B (a8*(ll-aj q)+a8^2*(o 0)^2/8):=by{intro q;set K:=(y (gs true q)-y (gs false q))/2;have bt:B (a8*(jw-y (gs false q)))+B (a8*(jw-y (gs true q))) ≤ 2*B (a8*(ll-aj q)+a8^2*K^2/2):=by{convert Dw (a8*(ll-aj q)) (a8*K)using 1<;>ring_nf;simp+zetaDelta only[Nat.succ_eq_add_one]at*;rw[DA];ring_nf;unfold ma;ring_nf};have V1:K^2 ≤ (o 0)^2/4:=by{simp+zetaDelta at*;nlinarith only[abs_le.mp (ja 0 (gs true q) (gs false q) (λn cE ↦ (by cases n using sK<;>tauto)))]};exact bt.trans (aF (Z1.mpr (by nlinarith)) zero_le_two)};have oB:∑q:s a → Bool,B (a8*(ll-aj q)) ≤ 2^a*B (a8^2/8*∑F:s a,(o F.succ)^2):=(bk aj (λF ↦ o (Fin.succ F)) (Dy y o ja));have DB:∑j:s (a+1) → Bool,B (a8*(jw-y j)) ≤ 2*B (a8^2*(o 0)^2/8)*∑q:s a → Bool,B (a8*(ll-aj q)):=by{exact (_B (∑q:s a → Bool,2*B (a8*(ll-aj q)+a8^2*(o 0)^2/8)) (_A (∑q:s a → Bool,(B (a8*(jw-y (gs false q)))+B (a8*(jw-y (gs true q))))) (by rw[xp,qe];exact bI rfl λ_ _ ↦ (by rw[Finset.sum_eq_add false true]<;>simp+decide)) (ce λq _ ↦ mb q)) (by rw[cX];exact bI rfl λq _ ↦ (by rw[e1];ring)))};refine og (DB.trans (aF oB (by positivity))) ?_;exact (_A (2^a.succ*B (a8^2/8*∑F:s a.succ,(o F)^2)) (_A (2^a.succ*B (a8^2*(o 0)^2/8+a8^2/8*∑F:s a,(o F.succ)^2)) (by rw[e1,km];norm_num;ring) (by congr 1;rw[Fin.sum_univ_succ];ring_nf)) ez)}
theorem DC:∀(a:d)(y:(s a → Bool) → b)(o:s a → b),(∀F j q,(∀n,n≠F → j n=q n) → |y j-y q| ≤ o F) → (∀F,0 ≤ o F) → ∀e:b,e ≥ 0 → (let jw:=(∑j:s a → Bool,y j)/(2^a:b);((ed.filter λj:s a → Bool ↦ y j ≤ jw-e).card:b) ≤ (2^a:b)*exp (-2*e^2/∑F,(o F)^2)):=by intros a y o ja aC e aR;set a8:=4*e/(∑F,o F^2);have bt:∑j:s a → Bool,B (a8*((∑V,y V)/((2:b)^a)-y j)) ≤ ((2:b)^a)*B (a8^2/8*∑F,(o F)^2):=Dz a y o ja a8;have sO:((ed.filter λj ↦ B (a8*((∑V,y V)/((2:b)^a)-y j)) ≥ B (a8*e)).card:b) ≤ ((2:b)^a)*B (a8^2/8*∑F,(o F)^2-a8*e):=by{have ax:((ed.filter λj ↦ B (a8*((∑V,y V)/((2:b)^a)-y j)) ≥ B (a8*e)).card:b)*B (a8*e) ≤ ∑j:s a → Bool,B (a8*((∑V,y V)/((2:b)^a)-y j)):=Dv (λj ↦ B (a8*((∑V,y V)/2^a-y j))) (B (a8*e)) (cv _) (λj ↦ jR _);rw[Real.exp_sub,←sb,fz (cv _)];linarith};refine og ?_ (sO.trans ?_);{norm_num;exact Finset.card_mono λj bF ↦ (Finset.mem_filter.mpr ⟨h1 _,(by (nlinarith[Finset.mem_filter.mp bF,show 0 ≤ a8 by exact cj (aA zero_le_four aR) (k7 λ_ _ ↦ a5 _)]))⟩)};{grind}
end CubeAzuma
end xo
end df
end
section
open scoped BigOperators
namespace df
namespace dv
universe c Q
def fd(a2:Type c)[b9 a2][Y2 a2]{aw:Type Q}[DivisionRing aw](y:a2 → aw):aw:=(∑di,y di)/(eB a2:aw)
def g9(a2:Type c)[b9 a2][Y2 a2](bm:a2 → b)(e:b):p:=fd a2 (λdi ↦ al ((e*bm di:b)*ab))
lemma card_ne_zero(a2:Type c)[b9 a2][Y2 a2]:(eB a2:p)≠0:=by exact_mod_cast Fintype.card_ne_zero
@[simp]lemma V2(a2:Type c)[b9 a2][Y2 a2](V:p):fd a2 (λ_ ↦ V)=V:=by simp[fd]
@[simp]lemma V3(a2:Type c)[b9 a2][Y2 a2](bm:a2 → b):g9 a2 bm 0=1:=by simp[g9]
lemma DD(a2:Type c)[b9 a2][Y2 a2](bm:a2 → b)(e:b):f (g9 a2 bm e) ≤ 1:=by rw[g9,fd,js];have bc:f (∑di,al ((e*bm di:b)*ab)) ≤ ∑di,f (al ((e*bm di:b)*ab)):=sc _ _;have bY:∀di,f (al ((e*bm di:b)*ab))=1:=by{intro di;rw[gp];simp};simp_rw[bY]at bc;simpa[card_ne_zero]using(dj bc (bg (eB a2:p)))
def fL(o:Bool):b:=if o then 1 else-1
@[simp]lemma V4:fL false=-1:=rfl
@[simp]lemma V5:fL true=1:=rfl
@[simp]lemma V6(o:Bool):fL o^2=1:=by cases o<;>simp[fL]
lemma DE(g:b):(∑o:Bool,al ((g*fL o:b)*ab))=2*cx g:=by simp[fL,Vy];ring
lemma DF{I:Type c}[b9 I][Y1 I](g:I → b):(∑h0:I → Bool,al ((((∑F,g F*fL (h0 F):b)):p)*ab))=(2:p)^eB I*∏F,(cx (g F):p):=by exact (_A (∏F,(2:p)*cx (g F)) (_A (∏F,∑o:Bool,al ((g F*fL o:b)*ab)) (_A (∑h0:I → Bool,∏F,al ((g F*fL (h0 F):b)*ab)) (by apply bI rfl;intro h0 _;rw[←Complex.exp_sum ed];congr 1;have h7:(((∑F,g F*fL (h0 F):b)):p)=∑F,((g F*fL (h0 F):b):p):=by{push_cast;rfl};rw[h7];simpa using(h2 (ed:Finset I) (λF ↦ ((g F*fL (h0 F):b):p)) ab)) (by rw[Fintype.prod_sum])) (by apply qf rfl;intro F _;exact_mod_cast DE (g F))) (by rw[CJ,qg,h3]))
lemma xq{I:Type c}[b9 I][Y1 I](g:I → b)(e:b):g9 (I → Bool) (λh0 ↦ ∑F,g F*fL (h0 F)) e=∏F,(cx (e*g F):p):=by rw[g9,fd];have bc:=DF (λF ↦ e*g F);have e3:∀di:I → Bool,e*(∑F,g F*fL (di F))=∑F,(e*g F)*fL (di F):=by{intro di;simpa only[dt]using cX (ed:Finset I) (λF ↦ g F*fL (di F)) e};simp_rw[e3];rw[bc];have fY:(eB (I → Bool):p)=(2:p)^eB I:=by{simp};rw[fY];exact mul_div_cancel_left₀ _ (pow_ne_zero _ ((by norm_num):(2:p)≠0))
lemma DG{I:Type c}[b9 I][Y1 I](g:I → b)(e:b):f (g9 (I → Bool) (λh0 ↦ ∑F,g F*fL (h0 F)) e)=∏F,|cx (e*g F)|:=by rw[xq,norm_prod];apply qf rfl;intro F _;simpa[bx]using cw (cx (e*g F))
def sP(j K:b):Prop:=|K| ≤ 1/2∧∃t:A,j=t+K
lemma DH{j:b}(bF:|j| ≤ r/2):|cx j| ≤ B (-(j/r)^2):=by have sQ:j∈bp (-(r/2)) (r/2):=by{simpa[gJ]using bF};rw[bv (Real.cos_nonneg_of_mem_Icc sQ)];exact (_C (1-(j/r)^2) (_C (1-2/r^2*j^2) (Real.cos_le_one_sub_mul_cos_sq (bF.trans (by nlinarith[ct]))) (by have bM:2/r^2*j^2=2*(j/r)^2:=by{field_simp[m8 ct]};rw[bM];nlinarith[a5 (j/r)])) (Real.one_sub_le_exp_neg _))
lemma DI{k K:b}(h:sP (k/r) K):|cx k| ≤ B (-K^2):=by rcases h with⟨cg,t,eg⟩;have e4:r≠0:=m8 ct;have a0:k=r*((t:b)+K):=by{exact (_A (r*(k/r)) (by field_simp) (by rw[eg]))};have oC:|cx k|=|cx (r*K)|:=by{rw[a0];have bM:r*((t:b)+K)=r*K+t*r:=by{ring};rw[bM,Real.cos_add_int_mul_pi];simp};rw[oC];have mc:|r*K| ≤ r/2:=by{rw[du,b6 ct];exact (_P (aF cg ct.le) (by ring))};simpa[e4]using DH mc
lemma DJ{I:Type c}[b9 I][Y1 I](g K:I → b)(e:b)(cg:∀F,sP (e*g F/r) (K F)):f (g9 (I → Bool) (λh0 ↦ ∑F,g F*fL (h0 F)) e) ≤ B (-∑F,K F^2):=by rw[DG];exact (_B (B (∑F,-(K F)^2)) (_B (∏F,B (-(K F)^2)) (by apply Finset.prod_le_prod;{intro F _;exact cB _};{intro F _;have fZ:=DI (cg F);simpa[sb]using fZ}) (by rw[CK])) (by congr 1;rw[oh]))
end dv
end df
end
section
namespace xr
open scoped BigOperators
section
private def md{aw:Type*}(bS:aw → b)(aT:d)(c0:0<aT)(k:d)(l:aw):s aT:=⟨⌊fn ((k:b)*bS l)*aT⌋₊,(by rw[CL (aA (CM _) (cu _))];have qI:=Int.fract_lt_one ((k:b)*bS l);have sR:(0:b)<aT:=Nat.cast_pos.mpr c0;nlinarith)⟩
private lemma xs{aw:Type*}(bS:aw → b)(aT:d)(c0:0<aT){g o:d}{l:aw}(me:md bS aT c0 g l=md bS aT c0 o l):|fn ((o:b)*bS l)-fn ((g:b)*bS l)|<(1:b)/aT:=by have e5:⌊fn ((g:b)*bS l)*aT⌋₊=⌊fn ((o:b)*bS l)*aT⌋₊:=co Fin.val me;have ha:0 ≤ fn ((g:b)*bS l)*(aT:b):=aA (CM _) (cu _);have h8:0 ≤ fn ((o:b)*bS l)*(aT:b):=aA (CM _) (cu _);have DK:(⌊fn ((g:b)*bS l)*aT⌋₊:b) ≤ fn ((g:b)*bS l)*aT:=jS ha;have DL:(⌊fn ((o:b)*bS l)*aT⌋₊:b) ≤ fn ((o:b)*bS l)*aT:=jS h8;have DM:fn ((g:b)*bS l)*aT<(⌊fn ((g:b)*bS l)*aT⌋₊:b)+1:=by{exact_mod_cast l3 (fn ((g:b)*bS l)*aT)};have DN:fn ((o:b)*bS l)*aT<(⌊fn ((o:b)*bS l)*aT⌋₊:b)+1:=by{exact_mod_cast l3 (fn ((o:b)*bS l)*aT)};have sR:(0:b)<aT:=Nat.cast_pos.mpr c0;have eD:fn ((g:b)*bS l)-fn ((o:b)*bS l)<(1:b)/aT:=by{apply(wH sR).2;rw[←e5]at DL DN;nlinarith};have jx:fn ((o:b)*bS l)-fn ((g:b)*bS l)<(1:b)/aT:=by{apply(wH sR).2;rw[e5]at DK DM;nlinarith};exact abs_lt.mpr ⟨(by linarith),jx⟩
theorem DO{aw:Type*}[b9 aw](bS:aw → b)(aT:d)(c0:0<aT):∃v:d,1 ≤ v∧v ≤ aT^eB aw∧∀l,∃V:A,|(v:b)*bS l-V|<(1:b)/aT:=by (classical let y:s (aT^eB aw+1) → (aw → s aT):=λk l ↦ md bS aT c0 k l;have fY:eB (aw → s aT)<eB (s (aT^eB aw+1)):=by{simp[Fintype.card_pi,qg]};obtain⟨j,q,cL,dG⟩:=Fintype.exists_ne_map_eq_of_card_lt y fY;rcases lt_or_gt_of_ne cL with Cy|Cz;{refine⟨q-j,Nat.one_le_iff_ne_zero.mpr (Vz Cy),?_,?_⟩;{exact(Nat.sub_le q j).trans (Nat.le_of_lt_succ q.isLt)};{intro l;let V:A:=⌊(q:b)*bS l⌋-⌊(j:b)*bS l⌋;refine⟨V,?_⟩;have me:md bS aT c0 j l=md bS aT c0 q l:=congrFun dG l;have qI:=xs bS aT c0 me;have DP:=wI ((j:b)*bS l);have DQ:=wI ((q:b)*bS l);dsimp[V];have bM:((q-j:d):b)*bS l-(↑(⌊(q:b)*bS l⌋-⌊(j:b)*bS l⌋):b)=fn ((q:b)*bS l)-fn ((j:b)*bS l):=by{rw[oi Cy.le];push_cast;linarith};rw[bM];exact qI}};{refine⟨j-q,Nat.one_le_iff_ne_zero.mpr (Vz Cz),?_,?_⟩;{exact(Nat.sub_le j q).trans (Nat.le_of_lt_succ j.isLt)};{intro l;let V:A:=⌊(j:b)*bS l⌋-⌊(q:b)*bS l⌋;refine⟨V,?_⟩;have me:md bS aT c0 q l=md bS aT c0 j l:=(congrFun dG l).symm;have qI:=xs bS aT c0 me;have DP:=wI ((j:b)*bS l);have DQ:=wI ((q:b)*bS l);dsimp[V];have bM:((j-q:d):b)*bS l-(↑(⌊(j:b)*bS l⌋-⌊(q:b)*bS l⌋):b)=fn ((j:b)*bS l)-fn ((q:b)*bS l):=by{rw[oi Cz.le];push_cast;linarith};rw[bM];exact qI}})
end
end xr
end
section
open scoped BigOperators Topology
namespace hA.hB
open Filter Finset
def eR(j:b):b:=f ((j:AddCircle (1:b)))
lemma sS{j:b}(bF:|j| ≤ 1/2):eR j=|j|:=((AddCircle.norm_coe_eq_abs_iff (1:b) (by norm_num)).2 (by simpa using bF))
lemma xt(j:b):0 ≤ eR j:=bg _
lemma DR(j q:b):eR (j-q) ≤ eR j+eR q:=by change f (((j-q:b):AddCircle (1:b))) ≤ _;rw[QuotientAddGroup.mk_sub];exact gb _ _
lemma DS(j aO:b)(lm:1/4 ≤ aO)(oE:aO ≤ 1/2):1/32 ≤ eR j^2+eR (j+aO)^2:=by have DT:|aO| ≤ 1/2:=by{rw[bv (by linarith)];exact oE};have cg:eR ((j+aO)-j)=aO:=by{(rw[show j+aO-j=aO by ring,sS DT,bv (by linarith)])};have gN:aO ≤ eR j+eR (j+aO):=by{exact (_P (_O cg.symm (DR (j+aO) j)) (gI _ _))};have bF:=xt j;have cY:=xt (j+aO);nlinarith[a5 (eR j-eR (j+aO))]
def hC (v:d)(e:b):b:=∑k∈dk 1 v,eR ((k:b)*e)^2
private lemma DU(v h:d)(e:b)(bD:40 ≤ v)(eF:20*h ≤ v)(lm:1/4 ≤ (h:b)*e)(oE:(h:b)*e ≤ 1/2):(v:b)/4096 ≤ hC v e:=by let l:d → b:=λk ↦ eR ((k:b)*e)^2;let x:=aG (v/2);have bd(k:d)(a0:k∈x):1/32 ≤ l (k+1)+l (k+1+h):=by{have oD:=DS ((k+1:d)*e) ((h:b)*e) lm oE;dsimp[l];(rw[show((k+1+h:d):b)*e=((k+1:d):b)*e+(h:b)*e by push_cast;ring]);exact oD};have DV:((v/2:d):b)*(1/32) ≤ (∑k∈x,l (k+1))+∑k∈x,l (k+1+h):=by{rw[←gH];exact (_A (∑_r∈x,(1/32:b)) (by simp[x]) (ce λk a0 ↦ bd k a0))};have dl:(∑k∈x,l (k+1)) ≤ hC v e:=by{have mf:Set.InjOn (λk:d ↦ k+1) (x:Set d):=VA (by intro g o eD;dsimp at eD;omega);rw[←qh mf];apply i4;{intro j bF;simp only[Finset.mem_image]at bF;rcases bF with⟨k,a0,rfl⟩;simp only[sd];have DW:k<v/2:=Finset.mem_range.mp a0;omega};{intro F fZ CA;exact a5 _}};have eE:(∑k∈x,l (k+1+h)) ≤ hC v e:=by{have mf:Set.InjOn (λk:d ↦ k+1+h) (x:Set d):=VA (by intro g o eD;dsimp at eD;omega);rw[←qh mf];apply i4;{intro j bF;simp only[Finset.mem_image]at bF;rcases bF with⟨k,a0,rfl⟩;simp only[sd];have DW:k<v/2:=Finset.mem_range.mp a0;omega};{intro F fZ CA;exact a5 _}};have DX:(v:b)/4 ≤ ((v/2:d):b):=by{have eC:v ≤ 2*(v/2)+1:=by{omega};have V7:(v:b) ≤ 2*((v/2:d):b)+1:=by{exact_mod_cast eC};have V8:(40:b) ≤ v:=by{exact_mod_cast bD};linarith};have kx:((v/2:d):b)*(1/32) ≤ 2*hC v e:=by{exact (_P (_Q DV (bE dl eE)) (by ring))};norm_num at kx DX ⊢;nlinarith
lemma xu(v:d)(e:b)(bD:40 ≤ v)(d1:0<e)(mY:10/(v:b) ≤ e)(YL:e ≤ 1/2):(v:b)/4096 ≤ hC v e:=by let h:d:=⌊1/(2*e)⌋₊;have sT:(0:b)<v:=by{(exact_mod_cast(show 0<v by omega))};have sU:0<2*e:=by{positivity};have fo:0 ≤ (1/(2*e):b):=by{positivity};have sV:(1:b) ≤ 1/(2*e):=by{rw[fz sU];linarith};have xv:0<h:=(Nat.floor_pos (a:=(1/(2*e):b))).2 sV;have V9:(h:b) ≤ 1/(2*e):=jS fo;have eF:20*h ≤ v:=by{have DY:(20:b)*(h:b) ≤ v:=by{have DZ:(10:b) ≤ e*v:=(fm sT).mp mY;have bZ:(20:b)*h*e ≤ 10:=by{exact (_B (20*(1/(2*e))*e) (by gcongr) (by field_simp;norm_num))};nlinarith};exact_mod_cast DY};have oE:(h:b)*e ≤ 1/2:=by{exact (_B ((1/(2*e))*e) (by gcongr) (by field_simp))};have lm:1/4 ≤ (h:b)*e:=by{by_cases aR:e ≤ 1/4;{have e5:=l3 (1/(2*e):b);change 1/(2*e)<(h:b)+1 at e5;have:1/2-e<(h:b)*e:=by{apply(kn sU).mp at e5;nlinarith};linarith};{have qJ:(1/(2*e):b)<2:=by{rw[kn sU];nlinarith};have Wa:h<2:=(CL fo).2 qJ;have sW:h=1:=by{omega};rw[sW];norm_num;linarith}};exact DU v h e bD eF lm oE
lemma xw(v:d)(e:b)(bD:800 ≤ v)(d1:0 ≤ e)(mY:e ≤ 10/(v:b)):(v:b)^3*e^2/64000000 ≤ hC v e:=by let x:=dk (v/80) (v/40);let l:d → b:=λk ↦ eR ((k:b)*e)^2;have gt:0<v:=by{omega};have sT:(0:b)<v:=by{exact_mod_cast gt};have Wb:v/200 ≤ x.card:=by{simp only[x,Nat.card_Ico];omega};have D0:(v:b)/400 ≤ (x.card:b):=by{have ef:v ≤ 400*x.card:=by{omega};have D1:(v:b) ≤ 400*(x.card:b):=by{exact_mod_cast ef};linarith};have D2:x⊆dk 1 v:=by{intro k a0;simp only[x,sd]at a0;simp only[sd];have eo:1 ≤ v/80:=by{omega};omega};have e6(k:d)(a0:k∈x):((v:b)*e/400)^2 ≤ l k:=by{have Wc:v/80 ≤ k∧k<v/40:=by{simpa[x]using a0};have Wd:v/200 ≤ k:=by{omega};have We:(v:b)/400 ≤ (k:b):=by{have ef:v ≤ 400*k:=by{omega};have D1:(v:b) ≤ 400*(k:b):=by{exact_mod_cast ef};linarith};have Wf:(k:b) ≤ (v:b)/40:=by{have D3:40*k ≤ v:=by{omega};apply(fz ((by norm_num):(0:b)<40)).2;have h7:(40:b)*k ≤ v:=by{exact_mod_cast D3};simpa[dq]using h7};have xx:0 ≤ (k:b)*e:=aA (by positivity) d1;have D4:(k:b)*e ≤ 1/2:=by{have DZ:e*v ≤ 10:=(fz sT).mp mY;nlinarith};have dw:eR ((k:b)*e)=(k:b)*e:=by{rw[sS];{rw[bv xx]};{rw[bv xx];exact D4}};dsimp[l];rw[dw];have aC:0 ≤ (v:b)*e/400:=by{positivity};have ln:(v:b)*e/400 ≤ (k:b)*e:=by{nlinarith};nlinarith[a5 ((k:b)*e-(v:b)*e/400)]};have D5:(x.card:b)*(((v:b)*e/400)^2) ≤ ∑k∈x,l k:=by{exact (_A (∑_r∈x,(((v:b)*e/400)^2)) (by simp) (ce λk a0 ↦ e6 k a0))};have D6:(∑k∈x,l k) ≤ hC v e:=(i4 D2 (λF fZ CA ↦ a5 _));have D7:0 ≤ ((v:b)*e/400)^2:=a5 _;have D8:((v:b)/400)*(((v:b)*e/400)^2) ≤ (x.card:b)*(((v:b)*e/400)^2):=bX D0 D7;exact (_Q (_Q (_O (by ring) D8) D5) D6)
end hA.hB
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
open Asymptotics
def aM(o:Bool):b:=if o then 1 else-1
@[simp]lemma Wg:aM false=-1:=rfl
@[simp]lemma Wh:aM true=1:=rfl
@[simp]lemma Wi(o:Bool):aM o^2=1:=by cases o<;>simp[aM]
@[simp]lemma xy(o:Bool):aM (! o)=-aM o:=by cases o<;>simp[aM]
lemma D9(o C:Bool):|aM o-aM C| ≤ 2:=by cases o<;>cases C<;>norm_num[aM]
def nm{I:Type*}[Y1 I](F:I)(b8:I → Bool):I → Bool:=λn ↦ if n=F then !(b8 n)else b8 n
@[simp]lemma Wj{I:Type*}[Y1 I](F:I)(b8:I → Bool):nm F b8 F=!(b8 F):=by simp[nm]
lemma xz{I:Type*}[Y1 I]{F n:I}(m0:n≠F)(b8:I → Bool):nm F b8 n=b8 n:=by simp[nm,m0]
def sX {I : Type*} [Y1 I] (F : I) : (I → Bool) ≃ (I → Bool) where
 toFun := nm F
 invFun := nm F
 left_inv
  b8 := by
  ext n
  by_cases m0 : n = F
  ·
   subst n
   simp
  · simp [xz m0]
 right_inv
  b8 := by
  ext n
  by_cases m0 : n = F
  ·
   subst n
   simp
  · simp [xz m0]
def fM{I:Type*}[b9 I][Y1 I](bm:(I → Bool) → b):b:=(∑b8,bm b8)/eB (I → Bool)
@[simp]lemma Wk{I:Type*}[b9 I][Y1 I](C:b):fM (λ_:I → Bool ↦ C)=C:=by simp[fM]
lemma Ea{I:Type*}[b9 I][Y1 I](bm:(I → Bool) → b):fM (λb8 ↦ -bm b8)=-fM bm:=by unfold fM;rw[oh];ring
lemma Eb{I:Type*}[b9 I][Y1 I](C:b)(bm:(I → Bool) → b):fM (λb8 ↦ C*bm b8)=C*fM bm:=by unfold fM;rw[←cX];ring
lemma Ec{I b0:Type*}[b9 I][Y1 I][b9 b0](bm:b0 → (I → Bool) → b):fM (λb8 ↦ ∑n,bm n b8)=∑n,fM (bm n):=by unfold fM;rw[qe,m7]
lemma Ed{I:Type*}[b9 I][Y1 I](l:(I → Bool)≃(I → Bool))(bm:(I → Bool) → b):fM (λb8 ↦ bm (l b8))=fM bm:=by simp only[fM,l.sum_comp]
lemma Ee{I:Type*}[b9 I][Y1 I](F:I):fM (λb8:I → Bool ↦ aM (b8 F))=0:=by let bm:(I → Bool) → b:=λb8 ↦ aM (b8 F);have ck:=Ed (sX F) bm;have hD:fM (λb8 ↦ bm (sX F b8))=-fM bm:=by{rw[←Ea bm];apply co fM;funext b8;simp[bm,sX]};rw[hD]at ck;change fM bm=0;linarith
lemma Ef{I:Type*}[b9 I][Y1 I](g:I → b):fM (λb8:I → Bool ↦ ∑F,g F*aM (b8 F))=0:=by rw[Ec];simp_rw[Eb,Ee,Y3];simp
lemma Eg{K:d}(g:s K → b)(F:s K)(j q:s K → Bool)(cL:∀n,n≠F → j n=q n):|∑n,g n*aM (j n)-∑n,g n*aM (q n)| ≤ 2*|g F|:=by have bc:∑n,g n*aM (j n)-∑n,g n*aM (q n)=g F*(aM (j F)-aM (q F)):=by{rw[←qi];exact (_A (∑n,g n*(aM (j n)-aM (q n))) (by apply bI rfl;intro n _;ring) (by apply Finset.sum_eq_single F;{intro n _ m0;rw[cL n m0];simp};{simp}))};rw[bc,du];nlinarith[D9 (j F) (q F),cB (g F)]
abbrev R(br:d):=s (br+1) → Bool
def aS(a:d)(n:s (2*a+1)):b:=(n:b)-a
def eG{br:d}(U:R br)(V:p):p:=∑n,(aM (U n):p)*V^(n:d)
lemma Eh{br:d}(U:R br):l8 (eG U):=by unfold eG;fun_prop
def iG:Set p:=Dr 0 1
lemma Ei:iG.Nonempty:=by refine⟨1,?_⟩;simp[iG]
lemma Ej:xm iG:=by simpa[iG]using(isCompact_sphere (0:p) 1)
def oF{br:d}(U:R br):Set b:=(λV:p ↦ f (eG U V))'' iG
lemma Ek{br:d}(U:R br):(oF U).Nonempty:=Ei.image _
lemma xA{br:d}(U:R br):xm (oF U):=(Ej.image_of_continuousOn (Eh U).norm.continuousOn)
def ky{br:d}(U:R br):b:=sInf (oF U)
lemma El{br:d}(U:R br):ky U∈oF U:=((xA U).sInf_mem (Ek U))
lemma Em{br:d}(U:R br):∃V:p,V∈iG∧f (eG U V)=ky U:=by rcases El U with⟨V,c8,jz⟩;exact⟨V,c8,jz⟩
lemma xB{br:d}(U:R br){V:p}(c8:V∈iG):ky U ≤ f (eG U V):=(csInf_le (xA U).bddBelow ⟨V,c8,rfl⟩)
open Classical in def Y{a2:Type*}[b9 a2][Y2 a2](X:a2 → Prop):b:=((ed.filter X).card:b)/eB a2
def cD{a2:Type*}[b9 a2][Y2 a2](bm:a2 → b):b:=(∑di,bm di)/eB a2
lemma sY{a2:Type*}[b9 a2][Y2 a2]{bm gv:a2 → b}(h:∀di,bm di ≤ gv di):cD bm ≤ cD gv:=by unfold cD;apply dj _ (cu _);exact ce λdi _ ↦ h di
lemma oG{a2:Type*}[b9 a2][Y2 a2](C:b)(bm:a2 → b):cD (λdi ↦ C*bm di)=C*cD bm:=by unfold cD;rw[←cX];ring
open Classical in lemma kz{a2:Type*}[b9 a2][Y2 a2](X:a2 → Prop):cD (λdi ↦ if X di then 1 else 0)=Y X:=by unfold cD Y;congr 1;simp
lemma iH{a2:Type*}[b9 a2][Y2 a2](X:a2 → Prop):0 ≤ Y X:=by unfold Y;positivity
lemma hb{a2:Type*}[b9 a2][Y2 a2]{X aT:a2 → Prop}(h:∀di,X di → aT di):Y X ≤ Y aT:=by unfold Y;rw[qj ((by exact_mod_cast CN):(0:b)<eB a2)];exact_mod_cast wJ (by intro di CB;simp only[qk,h1,ql]at CB ⊢;exact h di CB)
lemma hE{a2:Type*}[b9 a2][Y2 a2](X aT:a2 → Prop):Y (λomega ↦ X omega∨aT omega) ≤ Y X+Y aT:=by (classical unfold Y;rw[←add_div];apply dj _ (by positivity);norm_cast;refine(wJ ?_).trans (Finset.card_union_le (ed.filter X) (ed.filter aT));intro omega Uq;have En:X omega∨aT omega:=by{simpa using Uq};rcases En with gg|c0;{exact Finset.mem_union_left _ (by simp[gg])};{exact Finset.mem_union_right _ (by simp[c0])})
@[simp]lemma Wl{a2:Type*}[b9 a2][Y2 a2]:Y (λ_:a2 ↦ True)=1:=by simp[Y,m8 ((by exact_mod_cast CN):(0:b)<eB a2)]
lemma Ep(K:d)(g:s K → b)(e:b)(aR:0 ≤ e):((ed.filter λb8:s K → Bool ↦ ∑F,g F*aM (b8 F) ≤ -e).card:b) ≤ (2:b)^K*B (-e^2/(2*∑F,(g F)^2)):=by (classical let y:(s K → Bool) → b:=λb8 ↦ ∑F,g F*aM (b8 F);let o:s K → b:=λF ↦ 2*|g F|;have ja:∀F j q,(∀n,n≠F → j n=q n) → |y j-y q| ≤ o F:=by{intro F j q cL;exact Eg g F j q cL};have aC:∀F,0 ≤ o F:=λF ↦ aA (by norm_num) (cB _);have Er:(∑b8:s K → Bool,y b8)/(2:b)^K=0:=by{have jY:=Ef g;unfold fM at jY;simpa only[y,Fintype.card_fun,g6,wK,k8,k9]using jY};have h:=df.xo.DC K y o ja aC e aR;dsimp only at h;rw[Er,zero_sub]at h;have Es:∑F,(o F)^2=4*∑F,(g F)^2:=by{simp only[o,Y7,fI];rw[←cX];norm_num};rw[Es]at h;have sZ:-2*e^2/(4*∑F,(g F)^2)=-e^2/(2*∑F,(g F)^2):=by{ring};rw[sZ]at h;simpa only[y]using h)
lemma xC (K:d)(g:s K → b)(e:b)(aR:0 ≤ e):Y (λb8:s K → Bool ↦ ∑F,g F*aM (b8 F) ≤ -e) ≤ B (-e^2/(2*∑F,(g F)^2)):=by unfold Y;simp only[Fintype.card_fun,g6,wK];norm_num only[k8,k9];rw[fm ((by positivity):(0:b)<2^K)];exact (_P (Ep K g e aR) (by ring))
lemma Et(K:d)(g:s K → b)(e:b)(aR:0 ≤ e):Y (λb8:s K → Bool ↦ e ≤ ∑F,g F*aM (b8 F)) ≤ B (-e^2/(2*∑F,(g F)^2)):=by have h:=xC K (λF ↦ -g F) e aR;convert h using 1;{apply co Y;funext b8;apply propext;simp only[neg_mul,oh,neg_le_neg_iff]};{congr 3;apply bI rfl;intro F _;ring}
lemma Eu(K:d)(g:s K → b)(e:b)(aR:0 ≤ e):Y (λb8:s K → Bool ↦ e ≤ |∑F,g F*aM (b8 F)|) ≤ 2*B (-e^2/(2*∑F,(g F)^2)):=by let bm:(s K → Bool) → b:=λb8 ↦ ∑F,g F*aM (b8 F);exact (_B (B (-e^2/(2*∑F,(g F)^2))+B (-e^2/(2*∑F,(g F)^2))) (_C (Y (λb8 ↦ bm b8 ≤ -e)+Y (λb8 ↦ e ≤ bm b8)) (_C (Y (λb8 ↦ bm b8 ≤ -e∨e ≤ bm b8)) (by apply hb;intro b8 Ur;rcases le_abs.mp Ur with gQ|fs;{exact Or.inr gQ};{exact Or.inl (by linarith)}) (hE _ _)) (by apply bE;{exact xC K g e aR};{exact Et K g e aR})) (by ring))
@[simp]lemma s0(br:d):eB (R br)=2^(br+1):=by simp[R]
@[simp]lemma Wm(br:d):(ed:Finset (R br)).card=2^(br+1):=by simp
def kA(a:d)(U:R (2*a))(j:b):p:=av ((O (2*a+1:b):p))*∑n:s (2*a+1),(aM (U n):p)*al ((aS a n:p)*(j:p)*ab)
lemma Ev(a:d)(U:R (2*a))(j:b):kA a U j=av ((O (2*a+1:b):p))*al (((-(a:b)*j:b):p)*ab)*eG U (al ((j:p)*ab)):=by unfold kA eG;rw[cX,cX];apply bI rfl;intro n hY;rw[←CO];have bt:al ((aS a n:p)*(j:p)*ab)=al (((-(a:b)*j:b):p)*ab)*al ((n:d)*((j:p)*ab)):=by{rw[←iy];congr 1;rw[aS];push_cast;ring};rw[bt];ring
def iI(g o:p):b:=-(g*conj o).re/a3 o
lemma s1(g o:p)(e:b):a3 (g+(e:p)*o)=a3 g+2*e*(g*conj o).re+e^2*a3 o:=by simp only[gq,la,oj,dC,hy,iz,Y5,g7,fW,CQ,CR];ring
lemma EG(g o:p)(aC:o≠0):a3 (g+(iI g o:p)*o)=(g*conj o).im^2/a3 o:=by rw[s1];have j0:a3 o≠0:=(Complex.normSq_eq_zero.not.mpr aC);have EH:o.re^2+o.im^2≠0:=by{simpa[gq,jU]using j0};simp only[iI];rw[gq g,gq o];simp only[dC,fW,CQ,CR];field_simp[EH];ring
lemma EI(g o:p)(aC:o≠0)(e:b):a3 (g+(e:p)*o)=a3 (g+(iI g o:p)*o)+a3 o*(e-iI g o)^2:=by rw[s1,s1];have j0:a3 o≠0:=(Complex.normSq_eq_zero.not.mpr aC);simp only[iI];field_simp;ring
lemma EJ(g o:p)(aC:o≠0):f (g+(iI g o:p)*o)=|(g*conj o).im|/f o:=by rw[Complex.norm_def,EG g o aC];rw[CS (a5 _),Real.sqrt_sq_eq_abs];rfl
lemma EK(g o:p)(aC:o≠0)(e:b):f (g+(iI g o:p)*o) ≤ f (g+(e:p)*o):=by rw[←eO (bg _) (bg _)];simp only[←jV];rw[EI g o aC e];exact l4 (aA (ko _) (a5 _))
abbrev aE:=s 4 → b
def ep(a:d)(i:b)(n:s (2*a+1)):aE:=let jb:=aS a n*(i/a);let Q:=aS a n/a;![cx jb,eQ jb,-Q*eQ jb,Q*cx jb]
lemma EL(a:d)(n:s (2*a+1)):|aS a n| ≤ a:=by have EM:(n:d) ≤ 2*a:=by{omega};have Wo:(n:b) ≤ 2*a:=by{exact_mod_cast EM};rw[gJ];constructor<;>simp only[aS]<;>linarith
lemma qM(a:d)(u:0<a)(n:s (2*a+1)):|aS a n/a| ≤ 1:=by have bw:(0:b)<a:=by{exact_mod_cast u};rw[dQ,b6 bw];exact(i5 bw).2 (EL a n)
lemma xJ(a:d)(i:b)(n:s (2*a+1))(C:s 4):|ep a i n C| ≤ 1:=by by_cases u:a=0;{subst a;fin_cases C<;>simp[ep,aS]};have ff:=qM a (ok u) n;fin_cases C;{exact CT _};{exact Real.abs_sin_le_one _};{change|-(aS a n/(a:b))*eQ (aS a n*(i/a))| ≤ 1;rw[du,m9];exact(_B (1*1) (ea ff (Real.abs_sin_le_one _) (cB _) qm) (by norm_num))};{change|(aS a n/(a:b))*cx (aS a n*(i/a))| ≤ 1;rw[du];exact(_B (1*1) (ea ff (CT _) (cB _) qm) (by norm_num))}
lemma EO(a:d)(i:b)(n:s (2*a+1))(C:s 4):(ep a i n C)^2 ≤ 1:=by nlinarith[fI (ep a i n C),xJ a i n C,cB (ep a i n C)]
lemma EP(a:d)(i:b)(C:s 4):∑n:s (2*a+1),(ep a i n C)^2 ≤ (2*a+1:b):=by exact(_B (∑_j:s (2*a+1),(1:b)) (ce λn _ ↦ EO a i n C) (by simp))
def gO(a:d)(U:R (2*a))(i:b):aE:=λC ↦ ∑n:s (2*a+1),aM (U n)*ep a i n C
def bL(a:d)(i:b)(c:aE)(n:s (2*a+1)):b:=∑C:s 4,c C*ep a i n C
lemma s2(a:d)(i:b)(c:aE)(n:s (2*a+1)):|bL a i c n| ≤ ∑C:s 4,|c C|:=by unfold bL;exact(sg _ _).trans (ce λC _ ↦ (by rw[du];exact VC (cB _) (xJ a i n C)))
def gu(a:d)(U:R (2*a))(i:b)(c:aE):b:=∑n:s (2*a+1),bL a i c n*aM (U n)
lemma EQ(a:d)(U:R (2*a))(i:b)(c:aE):gu a U i c=∑C:s 4,c C*gO a U i C:=by simp only[gu,bL,gO];simp_rw[h2];rw[qe];apply bI rfl;intro C _;rw[cX];apply bI rfl;intro n _;ring
lemma ER(a:d)(i:b)(c:aE)(e:b):df.dv.g9 (R (2*a)) (λU ↦ gu a U i c) e=∏n:s (2*a+1),(cx (e*bL a i c n):p):=by simpa[gu,aM,df.dv.fL]using(df.dv.xq (λn:s (2*a+1) ↦ bL a i c n) e)
def gP(a:d)(U:R (2*a))(e:b):p:=kA a U (e/a)
def dJ(a:d)(U:R (2*a))(e:b):p:=av ((O (2*a+1:b):p))*∑n:s (2*a+1),(aM (U n):p)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((e/a:b):p)*ab)
def ca(a:d)(U:R (2*a))(e:b):p:=av ((O (2*a+1:b):p))*∑n:s (2*a+1),(aM (U n):p)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((e/a:b):p)*ab)
lemma ES(a:d)(U:R (2*a))(e:b):Y0 (gP a U) (dJ a U e) e:=by unfold gP kA dJ;apply qn;exact CU (u:=ed) λn _ ↦ (by have fq:Y0 (λx:b ↦ (aS a n:p)*((x/a:b):p)*ab) (((aS a n/a:b):p)*ab) e:=by{simpa[dR]using(((kp e).div_const (a:b)).ofReal_comp.const_mul (aS a n:p)).mul_const ab};simpa only[dt,i6,dq]using(qn (aM (U n):p) fq.cexp))
lemma ET (a:d)(U:R (2*a))(e:b):Y0 (dJ a U) (ca a U e) e:=by unfold dJ ca;apply qn;exact CU (u:=ed) λn _ ↦ (by have fq:Y0 (λx:b ↦ (aS a n:p)*((x/a:b):p)*ab) (((aS a n/a:b):p)*ab) e:=by{simpa[dR]using(((kp e).div_const (a:b)).ofReal_comp.const_mul (aS a n:p)).mul_const ab};simpa only[dt,i6,dq]using(qn ((aM (U n):p)*(((aS a n/a:b):p)*ab)) fq.cexp))
lemma EU(a:d)(U:R (2*a))(e:b):f (ca a U e) ≤ O (2*a+1:b):=by by_cases u:a=0;{subst a;simp[ca,aS]};have eq:0<a:=ok u;have bG:0<O (2*a+1:b):=by{positivity};have er:∀n:s (2*a+1),f ((aM (U n):p)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((e/a:b):p)*ab)) ≤ 1:=by{intro n;have oL:|aM (U n)|=1:=by{cases U n<;>simp[aM]};have bt:f (al ((aS a n:p)*((e/a:b):p)*ab))=1:=by{rw[gp];simp[dC]};rw[bl,bl,bl,bt,cw,bx,oL];simp only[bl,cw,bx,qo,Y6,Y4];nlinarith[qM a eq n,cB (aS a n/(a:b))]};unfold ca;rw[bl,norm_inv,cw,bx,b6 bG];exact(_B (av (O (2*a+1:b))*∑_j:s (2*a+1),(1:b)) (by gcongr;exact(sc _ _).trans (ce λn _ ↦ er n)) (by rw[iA,h3,g6];simp only[h4];have eH:=fA ((by positivity):(0:b) ≤ 2*a+1);norm_num at eH ⊢;field_simp[bG.ne'];nlinarith))
lemma M7(y bC jP:b → p)(N j q:b)(cL:j ≤ q)(dG:∀x,Y0 y (bC x) x)(k4:∀x,Y0 bC (jP x) x)(dy:0 ≤ N)(cm:∀x∈bp j q,f (jP x) ≤ N):f (y q-(y j+((q-j:b):p)*bC j)) ≤ N*(q-j)^2:=by have dD:∀x∈bp j q,f (bC x-bC j) ≤ N*(x-j):=(h5 (λx _ ↦ (k4 x).hasDerivWithinAt) (λx aH ↦ cm x ⟨aH.1,aH.2.le⟩));let e7:b → p:=λx ↦ ((x-j:b):p)*bC j;let aj:b → p:=y-((λ_ ↦ y j)+e7);have cR:∀x∈bp j q,HasDerivWithinAt aj (bC x-bC j) (bp j q) x:=by{intro x _;have fq:Y0 e7 (bC j) x:=by{dsimp only[e7];simpa[id_eq]using((kp x).sub_const j).ofReal_comp.mul_const (bC j)};exact((dG x).sub (by simpa using(wM x (y j)).add fq)).hasDerivWithinAt};have mh:∀x∈i9 j q,f (bC x-bC j) ≤ N*(q-j):=λx aH ↦ (dD x ⟨aH.1,aH.2.le⟩).trans (aF (sub_le_sub_right aH.2.le j) dy);simpa[aj,e7,jU,dt]using h5 cR mh q (Zm.mpr cL)
lemma M8(y bC jP:b → p)(N j q:b)(hk:q ≤ j)(dG:∀x,Y0 y (bC x) x)(k4:∀x,Y0 bC (jP x) x)(dy:0 ≤ N)(cm:∀x∈bp q j,f (jP x) ≤ N):f (y q-(y j+((q-j:b):p)*bC j)) ≤ N*(q-j)^2:=by have dD:∀x∈bp q j,f (bC j-bC x) ≤ N*(j-x):=λx aH ↦ h5 (a:=x) (b:=j) (λk _ ↦ (k4 k).hasDerivWithinAt) (λk a0 ↦ cm k ⟨aH.1.trans a0.1,a0.2.le⟩) j ⟨aH.2,ez⟩;let e7:b → p:=λx ↦ ((x-j:b):p)*bC j;let aj:b → p:=y-((λ_ ↦ y j)+e7);have cR:∀x∈bp q j,HasDerivWithinAt aj (bC x-bC j) (bp q j) x:=by{intro x _;have fq:Y0 e7 (bC j) x:=by{dsimp only[e7];simpa[id_eq]using((kp x).sub_const j).ofReal_comp.mul_const (bC j)};exact((dG x).sub (by simpa using(wM x (y j)).add fq)).hasDerivWithinAt};have mh:∀x∈i9 q j,f (bC x-bC j) ≤ N*(j-q):=λx aH ↦ (by rw[←jt,neg_sub];exact(dD x ⟨aH.1,aH.2.le⟩).trans (aF (sub_le_sub_left aH.1 j) dy));have j1:=h5 cR mh j (Zm.mpr hk);have s3:aj j=0:=by{simp[aj,e7]};have bY:f (aj q) ≤ N*(j-q)^2:=by{simpa[s3,jt,jU,dt]using j1};exact(_P (_O (by simp[aj,e7]) bY) (by ring))
lemma EV(y bC jP:b → p)(N j q:b)(cL:j ≤ q)(dG:∀x,Y0 y (bC x) x)(k4:∀x,Y0 bC (jP x) x)(dy:0 ≤ N)(cm:∀x,f (jP x) ≤ N):f (y q-(y j+((q-j:b):p)*bC j)) ≤ N*(q-j)^2:=M7 y bC jP N j q cL dG k4 dy λx _ ↦ cm x
lemma EW(y bC jP:b → p)(N j q:b)(hk:q ≤ j)(dG:∀x,Y0 y (bC x) x)(k4:∀x,Y0 bC (jP x) x)(dy:0 ≤ N)(cm:∀x,f (jP x) ≤ N):f (y q-(y j+((q-j:b):p)*bC j)) ≤ N*(q-j)^2:=M8 y bC jP N j q hk dG k4 dy λx _ ↦ cm x
@[simp]lemma xK(a:d)(n:s (2*a+1))(j:b):(al ((aS a n:p)*(j:p)*ab)).re=cx (aS a n*j):=by convert VD (aS a n*j)using 1;push_cast;rfl
@[simp]lemma xL(a:d)(n:s (2*a+1))(j:b):(al ((aS a n:p)*(j:p)*ab)).im=eQ (aS a n*j):=by convert VE (aS a n*j)using 1;push_cast;rfl
@[simp]lemma qN(a:d)(n:s (2*a+1))(e:b):(al ((aS a n:p)*((e:p)/a)*ab)).re=cx (aS a n*(e/a)):=by convert xK a n (e/a)using 1;push_cast;rfl
@[simp]lemma qO(a:d)(n:s (2*a+1))(e:b):(al ((aS a n:p)*((e:p)/a)*ab)).im=eQ (aS a n*(e/a)):=by convert xL a n (e/a)using 1;push_cast;rfl
lemma EX(a:d)(U:R (2*a))(i:b):gO a U i 0/O (2*a+1:b)=(gP a U i).re:=by unfold gO ep gP kA;simp only[neg_mul,sL,Matrix.cons_val_zero,sh,si,dC,wN,hy,wO,wP,sj,qN,iz,qO,Y5,g7,wQ,neg_zero,l5,wR,fW,gL];have bG:O (2*a+1:b)≠0:=by{positivity};field_simp[bG];ring_nf;apply bI rfl;intro n _;congr 2;ring
lemma EY(a:d)(U:R (2*a))(i:b):gO a U i 1/O (2*a+1:b)=(gP a U i).im:=by unfold gO ep gP kA;simp only[neg_mul,sL,Matrix.cons_val_one,Matrix.cons_val_zero,sh,si,fW,wN,hy,wO,wP,wR,qO,iz,qN,Y5,gL,wQ,neg_zero,l5,sj,dC,g7];have bG:O (2*a+1:b)≠0:=by{positivity};field_simp[bG];ring_nf;apply bI rfl;intro n _;congr 2;ring
lemma xM(a:d)(U:R (2*a))(i:b):gO a U i 2/O (2*a+1:b)=(dJ a U i).re:=by by_cases u:a=0;{subst a;simp[gO,ep,dJ,aS]};unfold gO ep dJ;simp only[neg_mul,sL,Matrix.cons_val,mul_neg,sum_neg_distrib,sh,si,dC,wN,hy,wO,wP,sj,CV,sk,Y3,CW,iz,l5,sl,Y4,na,fW,gL,Y5,qN,qO,zero_sub,wQ,neg_zero,wR,lb,g7];have oM:(a:b)≠0:=by{exact_mod_cast u};have bG:O (2*a+1:b)≠0:=by{positivity};field_simp[oM,bG];ring_nf;congr 1;apply bI rfl;intro n _;(rw[show aS a n*i*av ((a:b))=i*av ((a:b))*aS a n by ring]);ring
lemma xN(a:d)(U:R (2*a))(i:b):gO a U i 3/O (2*a+1:b)=(dJ a U i).im:=by by_cases u:a=0;{subst a;simp[gO,ep,dJ,aS]};unfold gO ep dJ;simp only[neg_mul,sL,Matrix.cons_val,sh,si,fW,wN,hy,wO,wP,wR,dC,CV,sk,Y3,CW,iz,l5,sl,Y4,na,gL,Y5,qO,qN,lb,wQ,neg_zero,sj,zero_sub,sum_neg_distrib,mul_neg];have oM:(a:b)≠0:=by{exact_mod_cast u};have bG:O (2*a+1:b)≠0:=by{positivity};field_simp[oM,bG];ring_nf;apply bI rfl;intro n _;(rw[show aS a n*i*av ((a:b))=i*av ((a:b))*aS a n by ring]);ring
def dx(a:d)(U:R (2*a))(i:b):aE:=λC ↦ gO a U i C/O (2*a+1:b)
def mi(c V:aE):b:=∑C:s 4,c C*V C
def b4(a:d)(i:b)(c:aE):p:=df.dv.fd (R (2*a)) λU ↦ al (((mi c (dx a U i):b):p)*ab)
lemma EZ(a:d)(U:R (2*a))(i:b)(c:aE):mi c (dx a U i)=gu a U i c/O (2*a+1:b):=by rw[EQ];unfold mi dx;simp_rw[dR,←dt];rw[h2]
lemma oN(a:d)(i:b)(c:aE):b4 a i c=df.dv.g9 (R (2*a)) (λU ↦ gu a U i c) (av (O (2*a+1:b))):=by unfold b4 df.dv.g9;apply co (df.dv.fd (R (2*a)));funext U;rw[EZ];congr 2;push_cast;ring
lemma E0(a:d)(i:b)(c:aE):b4 a i c=∏n:s (2*a+1),(cx (bL a i c n/O (2*a+1:b)):p):=by rw[oN,ER];apply qf rfl;intro n _;congr 2;ring
def fr(a:d)(i:b)(c:aE):b:=(∑n:s (2*a+1),(bL a i c n)^2)/(2*a+1:b)
lemma E1(a:d)(i:b)(c:aE):0 ≤ fr a i c:=by unfold fr;positivity
lemma E2(j:b)(bF:|j| ≤ 1):|cx j-B (-(j^2)/2)| ≤ j^4:=by have qJ:j^2 ≤ 1:=by{have nn:0 ≤ (1-|j|)*(1+|j|):=aA (Y9.mpr bF) (by positivity);nlinarith[fI j]};have cY:|-j^2/2| ≤ 1:=by{rw[nb ((by nlinarith[a5 j]):-j^2/2 ≤ 0)];nlinarith[a5 j]};have oC:=Real.cos_bound bF;have xO:=Real.abs_exp_sub_one_sub_id_le cY;have bt:|B (-(j^2)/2)-(1-j^2/2)| ≤ j^4/4:=by{convert xO using 1<;>ring_nf};have s4:|cx j-B (-(j^2)/2)| ≤ |cx j-(1-j^2/2)|+|B (-(j^2)/2)-(1-j^2/2)|:=by{exact(_A (|(cx j-(1-j^2/2))-(B (-(j^2)/2)-(1-j^2/2))|) (by ring_nf) (sm _ _))};have E4:|j|^4=j^4:=by{rw[←abs_pow,bv (by positivity)]};exact(_Q (_Q s4 (bE oC bt)) (by rw[E4];norm_num;nlinarith[show 0 ≤ j^4 by positivity]))
lemma E5{p6:Type*}(x:Finset p6)(g o:p6 → b)(aP:∀F∈x,|g F| ≤ 1)(aC:∀F∈x,|o F| ≤ 1):|∏F∈x,g F-∏F∈x,o F| ≤ ∑F∈x,|g F-o F|:=by (classical(induction x using wS with|empty=>simp|@insert F x his bk=>have Wp:=aP F (VF F x);have Wq:=aC F (VF F x);have E6:∀n∈x,|g n| ≤ 1:=λn cE ↦ aP n (VG cE);have xP:∀n∈x,|o n| ≤ 1:=λn cE ↦ aC n (VG cE);have Wr:|∏n∈x,o n| ≤ 1:=by{rw[abs_prod];exact Finset.prod_le_one (λn _ ↦ cB _) xP};have s4:|g F*∏n∈x,g n-o F*∏n∈x,o n| ≤ |g F| *|∏n∈x,g n-∏n∈x,o n|+|g F-o F| *|∏n∈x,o n|:=by{exact(_B (|g F*(∏n∈x,g n-∏n∈x,o n)|+|(g F-o F)*∏n∈x,o n|) (_A (|g F*(∏n∈x,g n-∏n∈x,o n)+(g F-o F)*∏n∈x,o n|) (by ring_nf) (gc _ _)) (by rw[du,du]))};rw[Finset.prod_insert his,Finset.prod_insert his,wT his];exact(_B (1*(∑n∈x,|g n-o n|)+|g F-o F| *1) (_Q s4 (by gcongr;exact bk E6 xP)) (by ring))))
lemma E7(a:d)(i:b)(c:aE)(bN:(∑C:s 4,|c C|) ≤ O (2*a+1:b)):f (b4 a i c-(B (-(fr a i c)/2):p)) ≤ (∑C:s 4,|c C|)^4/(2*a+1:b):=by let N:b:=2*a+1;let ae:b:=∑C:s 4,|c C|;let j:s (2*a+1) → b:=λn ↦ bL a i c n/O N;have dy:0<N:=by{dsimp[N];positivity};have s5:0<O N:=jT.2 dy;have s6:0 ≤ ae:=by{dsimp[ae];positivity};have bF:∀n,|j n| ≤ 1:=λn ↦ (_Q (_O (by simp[j,dQ,b6 s5]) (dj (s2 a i c n) s5.le)) ((i5 s5).2 (by simpa[ae,N]using bN)));have oC:∀n∈(ed:Finset (s (2*a+1))),|cx (j n)| ≤ 1:=λn _ ↦ CT _;have bt:∀n∈(ed:Finset (s (2*a+1))),|B (-(j n^2)/2)| ≤ 1:=λn _ ↦ (by rw[b6 (cv _)];exact Real.exp_le_one_iff.mpr (by nlinarith[a5 (j n)]));have cJ:=E5 (ed:Finset (s (2*a+1))) (λn ↦ cx (j n)) (λn ↦ B (-(j n^2)/2)) oC bt;have E8:∑n:s (2*a+1),j n^4 ≤ ae^4/N:=by{have mj:O N^2=N:=fA dy.le;have er:∀n:s (2*a+1),j n^4 ≤ ae^4/N^2:=λn ↦ (by have cZ:=eP (cB _) (s2 a i c n) 4;have s8:(bL a i c n)^4 ≤ ae^4:=by{have fs:|bL a i c n|^4=(bL a i c n)^4:=by{rw[←abs_pow,bv (by positivity)]};have gQ:ae^4=|ae|^4:=by{rw[bv s6]};simpa[fs,gQ,ae]using cZ};dsimp[j];(rw[g8,show O N^4=N^2 by nlinarith]);exact dj s8 (a5 N));exact(_B (N*(ae^4/N^2)) (_B (∑_j:s (2*a+1),ae^4/N^2) (ce λn _ ↦ er n) (by simp[N])) (by field_simp))};have E9:∏n:s (2*a+1),B (-(j n^2)/2)=B (-(fr a i c)/2):=by{rw[←CK];congr 1;unfold fr;dsimp[j,N];have mj:O (2*(a:b)+1)^2=2*(a:b)+1:=fA (by positivity);simp only[dR,Y7];rw[qp,mj,←h2,oh,h2]};rw[E0];have no:|∏n:s (2*a+1),cx (j n)-∏n:s (2*a+1),B (-(j n^2)/2)| ≤ ae^4/N:=cJ.trans ((ce λn _ ↦ E2 (j n) (bF n)).trans E8);rw[E9]at no;have Fa:(∏n:s (2*a+1),(cx (bL a i c n/O (2*a+1:b)):p))-(B (-(fr a i c)/2):p)=((∏n:s (2*a+1),cx (bL a i c n/O (2*a+1:b)))-B (-(fr a i c)/2):b):=by{push_cast;rfl};rw[Fa,cw,bx];simpa[j,ae,N]using no
def np(V:aE):p:=⟨V 0,V 1⟩
def j2(V:aE):p:=⟨V 2,V 3⟩
lemma lo(a:d)(U:R (2*a))(i:b):np (dx a U i)=gP a U i:=lc (EX a U i) (EY a U i)
lemma iJ(a:d)(U:R (2*a))(i:b):j2 (dx a U i)=dJ a U i:=lc (xM a U i) (xN a U i)
def qP(V:aE):b:=iI (np V) (j2 V)
def qQ(a:d)(V:aE):b:=a*((np V*conj (j2 V)).im/f (j2 V))
def s9(a:d)(c Z:b)(V:aE):Prop:=j2 V≠0∧|qP V| ≤ Z∧|qQ a V| ≤ c
def af(a:d):d:=a^2+1
lemma eI(a:d):0<af a:=by simp[af]
def f0(a:d):d:=af a/2
def lq(a:d)(g:s (f0 a)):s (af a):=⟨af a-f0 a+g,(by have aP:g.val<f0 a:=g.isLt;have bo:f0 a ≤ af a:=wU _ _;omega)⟩
def ge(a:d):Finset (s (af a)):=ed.image (lq a)
lemma Fd(a:d)(g:s (f0 a)):af a ≤ 2*(lq a g).val:=by change af a ≤ 2*(af a-af a/2+g.val);omega
def ay(a:d)(g:s (af a)):b:=-r*a+2*r*a*(g:b)/af a
def ac(a:d):b:=r*a/af a
lemma tb:aa (λa:d ↦ O (2*a+1:b)/a) J (𝓝 0):=by have ck:aa (λa:d ↦ av ((a:b))) J (𝓝 0):=Zl.comp gK;have dl:aa (λa:d ↦ O (2+av ((a:b)))) J (𝓝 (O 2)):=(by simpa using tendsto_const_nhds.add ck:aa (λa:d ↦ 2+av ((a:b))) J (𝓝 2)).sqrt;have eE:aa (λa:d ↦ av (O (a:b))) J (𝓝 0):=Zl.comp (Real.tendsto_sqrt_atTop.comp gK);have cJ:=dl.mul eE;simp only[Y3]at cJ;apply cJ.congr';filter_upwards[ba]with a u;have bw:(0:b)<a:=by{exact_mod_cast u};have cb:(2*a+1:b)=(2+av ((a:b)))*a:=by{field_simp};rw[cb,se (by positivity),sb,Real.sqrt_div_self]
lemma xR:aa (λa:d ↦ (a:b)^2/((a:b)^2+1)) J (𝓝 1):=by have ck:aa (λa:d ↦ av ((a:b))) J (𝓝 0):=Zl.comp gK;have h:=((by simpa using tendsto_const_nhds.add (ck.pow 2)):aa (λa:d ↦ 1+av ((a:b))^2) J (𝓝 1)).inv₀ (by norm_num);simpa using h.congr' (by filter_upwards[ba]with a u;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};field_simp)
def be(j:b):b:=toIocMod ((by norm_num):(0:b)<1) (-1/2) j
def aY(j:b):b:=|be j|
lemma xS(j:b):be j∈Set.Ioc (-1/2) (1/2):=by unfold be;convert toIocMod_mem_Ioc ((by norm_num):(0:b)<1) (-1/2) j using 1;norm_num
lemma oP(j:b):|be j| ≤ 1/2:=by apply(gJ).2;constructor;{convert(xS j).1.le using 1;norm_num};{exact(xS j).2}
lemma qR(j:b):0 ≤ aY j:=cB _
lemma te(j:b):aY j ≤ 1/2:=oP j
lemma jy(j:b):∃t:A,j=t+be j:=by refine⟨toIocDiv ((by norm_num):(0:b)<1) (-1/2) j,?_⟩;have h:=toIocMod_add_toIocDiv_zsmul ((by norm_num):(0:b)<1) (-1/2) j;simpa only[be,zsmul_eq_mul,Y4,gI]using h.symm
lemma Fh(j:b):df.dv.sP j (be j):=by refine⟨oP j,?_⟩;rcases jy j with⟨t,eg⟩;exact⟨t,eg⟩
@[simp]lemma Ws:aY 0=0:=by have Fi:toIocMod ((by norm_num):(0:b)<1) (-1/2) 0=0:=(toIocMod_eq_self ((by norm_num):(0:b)<1)).2 (by constructor<;>norm_num);simp only[aY,be];rw[Fi,sn]
lemma Fj(j:b)(t:A):|be j| ≤ |j-(t:b)|:=by rcases jy j with⟨v,bD⟩;have cg:=oP j;have tf:∀V:A,|be j| ≤ |(V:b)+be j|:=by{intro V;rcases lt_trichotomy V 0 with c8|c8|c8;{have tg:V ≤ -1:=by{omega};have Fk:(V:b) ≤ -1:=by{exact_mod_cast tg};exact (_C (-((V:b)+be j)) (_Q cg (by have bH:=og (le_abs_self (be j)) cg;linarith)) (neg_le_abs _))};{subst V;simp};{have tg:1 ≤ V:=by{omega};have Fk:(1:b) ≤ V:=by{exact_mod_cast tg};exact (_C ((V:b)+be j) (_Q cg (by have c4:=so cg;linarith)) (le_abs_self _))}};exact (_P (tf (v-t)) (by congr 1;push_cast;linarith))
lemma mm(j:b)(t:A):aY j ≤ |j-(t:b)|:=Fj j t
@[simp]lemma th(j:b):aY (-j)=aY j:=by apply le_antisymm;{rcases jy j with⟨t,eg⟩;have bM:-j-((-t:A):b)=-be j:=by{push_cast;linarith};exact (_B (|be j|) (_P (mm (-j) (-t)) (by rw[bM,m9])) rfl)};{rcases jy (-j)with⟨t,eg⟩;have bM:j-((-t:A):b)=-be (-j):=by{push_cast at eg ⊢;linarith};exact (_B (|be (-j)|) (_P (mm j (-t)) (by rw[bM,m9])) rfl)}
lemma xT (j q:b):aY (j+q) ≤ aY j+aY q:=by rcases jy j with⟨t,eg⟩;rcases jy q with⟨CC,r2⟩;exact (_C (|be j+be q|) (_P (mm (j+q) (t+CC)) (by congr 1;push_cast;linarith)) (gc _ _))
def fg(v:A)(y:A → b):A → b:=λn ↦ y (n+v)-y n
def bh(v:A):d → (A → b) → (A → b)|0,y=>y|t+1,y=>fg v (bh v t y)
@[simp]lemma Wt(v:A)(y:A → b):bh v 0 y=y:=rfl
@[simp]lemma ia(v:A)(t:d)(y:A → b):bh v (t+1) y=fg v (bh v t y):=rfl
lemma Fl(H v:A)(y:A → b):fg H (fg v y)=fg v (fg H y):=by funext n;unfold fg;(rw[show n+H+v=n+v+H by ring]);ring
lemma xU(H v:A)(t:d)(y:A → b):bh H t (fg v y)=fg v (bh H t y):=by (induction t with|zero=>rfl|succ t bk=>rw[ia,ia,bk];exact Fl H v _)
lemma Fm(v:A)(t:d)(y:A → b):bh v (t+1) y=bh v t (fg v y):=by rw[ia,xU]
lemma Fn(v:A)(ad:d)(y:A → b)(n:A):fg ((ad:A)*v) y n=∑g∈aG ad,fg v y (n+(g:A)*v):=by (induction ad with|zero=>simp[fg]|succ ad bk=>rw[wV,←bk];unfold fg;push_cast;ring_nf)
lemma Fo(v:A)(ad t:d)(y:A → b)(n:A)(et:∀Q:d,Q ≤ t*ad → bh v t y (n+(Q:A)*v)=0):bh ((ad:A)*v) t y n=0:=by (induction t generalizing y n with|zero=>simpa using et 0 (by omega)|succ t bk=>rw[Fm];apply bk;intro Q ff;rw[xU];rw[Fn];apply Finset.sum_eq_zero;intro o aC;have Fp:o<ad:=Finset.mem_range.mp aC;rw[←ia];have hc:n+(Q:A)*v+(o:A)*v=n+((Q+o:d):A)*v:=by{push_cast;ring};rw[hc];apply et (Q+o);simpa[Nat.succ_mul]using Nat.add_le_add ff (Nat.le_of_lt Fp))
lemma Fq(v:A)(g o:d)(y:A → b):bh v (g+o) y=bh v g (bh v o y):=by (induction g with|zero=>simp|succ g bk=>simp only[Nat.succ_add,ia,bk])
lemma xV(v:A)(t:d)(C:b)(y:A → b)(n:A):bh v t (λk ↦ C*y k) n=C*bh v t y n:=by (induction t generalizing n with|zero=>rfl|succ t bk=>rw[ia,fg,ia,fg,bk,bk];ring)
lemma xW(v:A)(t:d)(y aj:A → b)(n:A):bh v t (λj ↦ y j-aj j) n=bh v t y n-bh v t aj n:=by (induction t generalizing n with|zero=>rfl|succ t bk=>rw[ia,fg,ia,fg,ia,fg,bk,bk];ring)
lemma Fr(v:A)(ad t:d)(y:A → b)(n:A)(ch:∀Q:d,Q ≤ t*ad → bh v t y (n+(Q:A)*v)=bh v t (λj ↦ be (y j)) (n+(Q:A)*v)):bh ((ad:A)*v) t y n=bh ((ad:A)*v) t (λj ↦ be (y j)) n:=by let aj:A → b:=λj ↦ y j-be (y j);have et:∀Q:d,Q ≤ t*ad → bh v t aj (n+(Q:A)*v)=0:=by{intro Q ff;(rw[show bh v t aj (n+(Q:A)*v)=bh v t y (n+(Q:A)*v)-bh v t (λj ↦ be (y j)) (n+(Q:A)*v)by exact xW v t y (λj ↦ be (y j)) _]);rw[ch Q ff,na]};have ti:=Fo v ad t aj n et;(rw[show bh ((ad:A)*v) t aj n=bh ((ad:A)*v) t y n-bh ((ad:A)*v) t (λj ↦ be (y j)) n by exact xW ((ad:A)*v) t y (λj ↦ be (y j)) n]at ti);linarith
lemma Fs (v:A)(t:d)(y:A → b)(g:b)(n:A)(h:∀k:d,k ≤ t → |y (n+(k:A)*v)| ≤ g):|bh v t y n| ≤ (2:b)^t*g:=by (induction t generalizing n with|zero=>simpa using h 0 (by omega)|succ t bk=>rw[ia,fg];have fs:|bh v t y (n+v)| ≤ (2:b)^t*g:=by{apply bk;intro k a0;(rw[show n+v+(k:A)*v=n+((k+1:d):A)*v by push_cast;ring]);exact h (k+1) (by omega)};have gQ:|bh v t y n| ≤ (2:b)^t*g:=by{apply bk;intro k a0;exact h k (by omega)};exact (_P (_Q (sm _ _) (bE fs gQ)) (by rw[km];ring)))
lemma tj(aj:d → b)(cR:∀j,0 ≤ aj j)(v E z:d)(q8:E+v ≤ z):∑j∈aG E,aj (j+v) ≤ ∑j∈aG z,aj j:=by let l:d → d:=λj ↦ j+v;have cf:ox l:=by{intro j q cL;dsimp[l]at cL;omega};have gR:(aG E).image l⊆aG z:=by{intro q cY;rcases Finset.mem_image.mp cY with⟨j,bF,rfl⟩;simp only[CX]at bF ⊢;dsimp[l];omega};exact (_A (∑q∈(aG E).image l,aj q) (by rw[qh];intro j p5 q Ut cL;exact cf cL) (i4 gR (λj p5 of ↦ cR j)))
lemma Ft(v t ap:d)(y:A → b)(n:A)(dP:t*v ≤ ap):∑Q∈aG (ap-t*v),(bh (v:A) t y (n+Q))^2 ≤ (4:b)^t*∑k∈aG ap,(y (n+k))^2:=by (induction t with|zero=>simp[bh]|succ t bk=>have Fu:t*v+v ≤ ap:=by{simpa[Nat.add_mul]using dP};have Fv:t*v ≤ ap:=by{omega};let E:d:=ap-(t+1)*v;let z:d:=ap-t*v;let aj:d → b:=λQ ↦ (bh (v:A) t y (n+Q))^2;have Fw:E+v ≤ z:=by{dsimp[E,z];have bZ:(t+1)*v=t*v+v:=by{simp[Nat.add_mul]};rw[bZ];omega};have ch:∑Q∈aG E,aj Q ≤ ∑Q∈aG z,aj Q:=by{apply i4 (sp (by omega));intro Q kl of;exact a5 _};have Fx:∑Q∈aG E,aj (Q+v) ≤ ∑Q∈aG z,aj Q:=tj aj (λQ ↦ a5 _) v E z Fw;have e6:∀Q:d,(bh (v:A) (t+1) y (n+Q))^2 ≤ 2*aj (Q+v)+2*aj Q:=by{intro Q;rw[ia,fg];have e3:(n+(Q:A))+(v:A)=n+((Q+v:d):A):=by{push_cast;ring};rw[e3];dsimp[aj];let bm:b:=bh (v:A) t y (n+((Q:A)+(v:A)));let gv:b:=bh (v:A) t y (n+Q);change(bm-gv)^2 ≤ 2*bm^2+2*gv^2;nlinarith[a5 (bm+gv)]};have gf:∑Q∈aG E,(bh (v:A) (t+1) y (n+Q))^2 ≤ 4*∑Q∈aG z,aj Q:=by{exact (_B (2*(∑Q∈aG z,aj Q)+2*(∑Q∈aG z,aj Q)) (_C (2*(∑Q∈aG E,aj (Q+v))+2*(∑Q∈aG E,aj Q)) (_B (∑Q∈aG E,(2*aj (Q+v)+2*aj Q)) (ce λQ kl ↦ e6 Q) (by simp only[gH,←cX])) (by gcongr)) (by ring))};have oB:=bk Fv;change∑Q∈aG E,(bh (v:A) (t+1) y (n+Q))^2 ≤ (4:b)^(t+1)*∑k∈aG ap,(y (n+k))^2;exact (_B (4*((4:b)^t*∑k∈aG ap,(y (n+k))^2)) (_Q gf (by apply aF _ (by norm_num);simpa[z,aj]using oB)) (by rw[km];ring)))
lemma Fy(j:b):|be j|=aY j:=rfl
lemma Fz(v:A)(t:d)(y:A → b)(n:A):∃V:A,bh v t y n=V+bh v t (λk ↦ be (y k)) n:=by (induction t generalizing n with|zero=>rcases jy (y n)with⟨V,c8⟩;exact⟨V,(by simpa using c8)⟩|succ t bk=>rcases bk (n+v)with⟨Uu,Uv⟩;rcases bk n with⟨Uw,Ux⟩;refine⟨Uu-Uw,?_⟩;rw[ia,ia,fg,fg,Uv,Ux];push_cast;ring)
lemma FA(v:A)(t:d)(y:A → b)(n:A)(E z:b)(q1:|bh v t y n| ≤ E)(tM:|bh v t (λk ↦ be (y k)) n| ≤ z)(bN:E+z<1):bh v t y n=bh v t (λk ↦ be (y k)) n:=by rcases Fz v t y n with⟨V,c8⟩;have FB:(V:b)=bh v t y n-bh v t (λk ↦ be (y k)) n:=by{linarith};have FC:|(V:b)|<1:=by{rw[FB];exact (_S (_Q (sm _ _) (bE q1 tM)) bN)};have xX:=abs_lt.mp FC;have Wu:(-1:A)<V:=by{exact_mod_cast xX.1};have Wv:V<(1:A):=by{exact_mod_cast xX.2};have qS:V=0:=by{omega};simpa[qS]using c8
lemma xY(v:d)(j:b):aY (v*j) ≤ v*aY j:=by (induction v with|zero=>simp|succ v bk=>rw[Nat.cast_succ,add_mul,Y6];exact (_B (v*aY j+aY j) (_C (aY ((v:b)*j)+aY j) (xT _ _) (by gcongr)) (by ring)))
lemma xZ(j q:b)(cY:q∈Set.Ioc (-1/2) (1/2))(cL:∃t:A,j=t+q):be j=q:=by unfold be;apply(toIocMod_eq_iff ((by norm_num):(0:b)<1)).2;refine⟨(by convert cY using 1;norm_num),?_⟩;rcases cL with⟨t,eg⟩;refine⟨t,?_⟩;simpa only[zsmul_eq_mul,Y4,gI]using eg
lemma FD{j:b}(bF:|j|<1/2):aY j=|j|:=by have ib:j∈Set.Ioc (-1/2) (1/2):=by{have aC:=abs_lt.mp bF;constructor;{norm_num at aC ⊢;exact aC.1};{exact aC.2.le}};rw[aY,xZ j j ib];exact⟨0,(by norm_num)⟩
lemma FE{aw:Type*}[b9 aw](bS:aw → b)(aT:d)(c0:0<aT):∃v:d,1 ≤ v∧v ≤ aT^eB aw∧∀l,aY (v*bS l)<(1:b)/aT:=by rcases xr.DO bS aT c0 with⟨v,mR,hqQ,happrox⟩;refine⟨v,mR,hqQ,?_⟩;intro l;rcases happrox l with⟨V,c8⟩;exact(mm ((v:b)*bS l) V).trans_lt c8
lemma FF{I:Type*}[b9 I](y:I → b)(g:b)(aP:0 ≤ g):(((ed.filter λF ↦ g< |y F|).card:d):b)*g^2 ≤ ∑F,(y F)^2:=by let x:Finset I:=ed.filter λF ↦ g< |y F|;have er:∀F∈x,g^2 ≤ y F^2:=by{intro F fZ;have Ww:g< |y F|:=by{simpa[x]using fZ};nlinarith[fI (y F),cB (y F)]};exact (_Q (_O (by simp[x]) (ce er)) (by apply i4;{exact CY x};{intro F _ _;exact a5 _}))
lemma FG{I:Type*}[b9 I](y:I → b)(g:b)(aP:0 ≤ g):(((ed.filter λF ↦ g<aY (y F)).card:d):b)*g^2 ≤ ∑F,aY (y F)^2:=by unfold aY;simpa only[fI]using FF (λF ↦ be (y F)) g aP
lemma FH(br ap:d)(gi:Finset d)(_YM:0<ap)(dP:ap*(gi.card+1) ≤ br):∃x:d,x+ap ≤ br∧∀k:d,k<ap → x+k∉gi:=by (classical by_contra hnone;push Not at hnone;have tk:∀F:s (gi.card+1),∃k:d,k<ap∧F.val*ap+k∈gi:=by{intro F;have fZ:F.val+1 ≤ gi.card+1:=by{omega};have bZ:ap*(F.val+1) ≤ ap*(gi.card+1):=wW ap fZ;have cm:F.val*ap+ap ≤ br:=by{exact (_Q (_O (by ring) bZ) dP)};exact hnone (F.val*ap) cm};let kB:s (gi.card+1) → d:=λF ↦ Classical.choose (tk F);have x0:∀F,kB F<ap:=λF ↦ (VI (tk F)).1;have FI:∀F,F.val*ap+kB F∈gi:=λF ↦ (VI (tk F)).2;let x1:s (gi.card+1) → {g//g∈gi}:=λF ↦ ⟨F.val*ap+kB F,FI F⟩;have FJ:ox x1:=by{intro F n hij;apply ol;by_contra fp;rcases lt_or_gt_of_ne fp with Y6|Y7;{have tl:(F.val+1)*ap ≤ n.val*ap:=om ap (by omega);have tm:F.val*ap+kB F<(F.val+1)*ap:=by{exact (_B (F.val*ap+ap) (wX (x0 F) _) (by ring))};have jz:=co (λg:{g//g∈gi} ↦ g.1) hij;have tn:n.val*ap ≤ n.val*ap+kB n:=Nat.le_add_right _ _;exact(ne_of_lt (tm.trans_le (tl.trans tn))) jz};{have tl:(n.val+1)*ap ≤ F.val*ap:=om ap (by omega);have tm:n.val*ap+kB n<(n.val+1)*ap:=by{exact (_B (n.val*ap+ap) (wX (x0 n) _) (by ring))};have jz:=co (λg:{g//g∈gi} ↦ g.1) hij;have tn:F.val*ap ≤ F.val*ap+kB F:=Nat.le_add_right _ _;exact(m8 (tm.trans_le (tl.trans tn))) jz}};have fY:=Fintype.card_le_of_injective x1 FJ;simp at fY)
lemma FK(j:b):aY j=hA.hB.eR j:=by rcases jy j with⟨t,eg⟩;let q:b:=be j;have tp:j=(t:b)+q:=by{simpa[q]using eg};have tq:(((t:A):b):AddCircle (1:b))=0:=by{rw[VJ];exact⟨t,(by simp)⟩};have fN:(j:AddCircle (1:b))=(q:AddCircle (1:b)):=by{rw[tp];rw[VK,tq,lb]};have oJ:hA.hB.eR j=hA.hB.eR q:=co norm fN;have cY:|q| ≤ 1/2:=by{simpa[q]using oP j};rw[oJ,hA.hB.sS cY];simp[aY,q]
lemma FL(v:d)(j:b):aY (v*j)=hA.hB.eR (v*aY j):=by rw[FK];unfold hA.hB.eR;rcases jy j with⟨t,eg⟩;let q:b:=be j;have tp:j=(t:b)+q:=by{simpa[q]using eg};have tq:(((t:A):b):AddCircle (1:b))=0:=by{rw[VJ];exact⟨t,(by simp)⟩};have fN:(j:AddCircle (1:b))=(q:AddCircle (1:b)):=by{rw[tp];rw[VK,tq,lb]};have bZ:((((v:b)*j:b):AddCircle (1:b)))=(((v:b)*q:b):AddCircle (1:b)):=by{have bD:=co (λV:AddCircle (1:b) ↦ v•V) fN;simpa[h4]using bD};rw[bZ];change f ((((v:b)*q:b):AddCircle (1:b)))=f ((((v:b)*|q|:b):AddCircle (1:b)));by_cases cY:0 ≤ q;{rw[bv cY]};{rw[nb (jW cY)];have hD:(((v:b)*-q:b):AddCircle (1:b))=-(((v:b)*q:b):AddCircle (1:b)):=by{simp};rw[hD,jt]}
lemma x2{I:Type*}(x:Finset I)(aH:x.Nonempty)(y:I → b)(C:b)(h:(x.card:b)*C ≤ ∑F∈x,y F):∃F∈x,C ≤ y F:=by by_contra hnone;push Not at hnone;have jd:(∑F∈x,y F)<∑_i∈x,C:=VL aH λF fZ ↦ hnone F fZ;simp only[iA,h4]at jd;exact(ld h) jd
lemma tr(v:d)(j:b):hA.hB.hC v (aY j)=∑k∈dk 1 v,aY (k*j)^2:=by unfold hA.hB.hC;apply bI rfl;intro k e0;rw[FL]
lemma FM(v:d)(j aO:b)(bD:800 ≤ v)(lm:0 ≤ aO)(YN:aO<1/64)(bZ:∀k∈dk 1 v,aY (k*j) ≤ aO):aY j ≤ 8000*aO/v:=by let K:b:=aY j;have gt:0<v:=by{omega};have oQ:(0:b)<v:=by{exact_mod_cast gt};have nq:0 ≤ K:=by{simpa[K]using qR j};have ts:K ≤ 1/2:=by{simpa[K]using te j};have x3:hA.hB.hC v K ≤ (v:b)*aO^2:=by{(rw[show hA.hB.hC v K=∑k∈dk 1 v,aY (k*j)^2 by simpa[K]using tr v j]);exact (_C (((dk 1 v).card:b)*aO^2) (_B (∑_r∈dk 1 v,aO^2) (by apply ce;intro k a0;exact eP (qR (k*j)) (bZ k a0) 2) (by simp)) (by gcongr;simp))};by_cases cg:K=0;{change K ≤ _;rw[cg];positivity};have qT:0<K:=sr nq (Ne.symm cg);have FN:K ≤ 10/(v:b):=by{by_contra fw;have FO:10/(v:b) ≤ K:=jW fw;have c4:=hA.hB.xu v K (by omega) qT FO ts;have dT:(1/64:b)^2 ≤ aO^2:=by{have:=c4.trans x3;nlinarith};nlinarith[a5 (aO-1/64)]};have c4:=hA.hB.xw v K bD nq FN;have eH:((v:b)*K)^2 ≤ (8000*aO)^2:=by{have:=c4.trans x3;nlinarith};have fs:0 ≤ (v:b)*K:=aA oQ.le nq;have gQ:0 ≤ 8000*aO:=by{positivity};have fq:(v:b)*K ≤ 8000*aO:=by{nlinarith};exact(fz oQ).2 (by simpa[K,dq]using fq)
def qU(v:d)(j:b):b:=min (1/64) ((v:b)*aY j/8000)
theorem FP(v:d)(j:b)(bD:800 ≤ v)(bF:0<aY j):∃k∈dk 1 v,qU v j ≤ aY (k*j):=by let K:b:=aY j;have nq:0<K:=by{simpa[K]using bF};have ts:K ≤ 1/2:=by{simpa[K]using te j};have aH:(dk 1 v).Nonempty:=by{refine⟨1,?_⟩;simp;omega};have fY:((dk 1 v).card:b) ≤ v:=by{norm_cast;simp};by_cases fQ:10/(v:b) ≤ K;{have hG:=hA.hB.xu v K (by omega) nq fQ ts;rw[tr v j]at hG;have tt:((dk 1 v).card:b)*(1/4096:b) ≤ ∑k∈dk 1 v,aY (k*j)^2:=by{exact (_Q (_B ((v:b)*(1/4096:b)) (bX fY (by norm_num)) (by ring)) hG)};rcases x2 (dk 1 v) aH (λk ↦ aY (k*j)^2) (1/4096) tt with⟨k,a0,hrSq⟩;have mn:=qR (k*j);have ic:1/64 ≤ aY (k*j):=by{nlinarith};exact⟨k,a0,(ss _ _).trans ic⟩};{have bN:K ≤ 10/(v:b):=jW fQ;have hG:=hA.hB.xw v K bD nq.le bN;rw[tr v j]at hG;let C:b:=(v:b)^2*K^2/64000000;have FQ:0 ≤ C:=by{positivity};have tt:((dk 1 v).card:b)*C ≤ ∑k∈dk 1 v,aY (k*j)^2:=by{exact (_Q (_P (bX fY FQ) (by simp[C];ring)) hG)};rcases x2 (dk 1 v) aH (λk ↦ aY (k*j)^2) C tt with⟨k,a0,hrSq⟩;have mn:=qR (k*j);have x4:0 ≤ (v:b)*K/8000:=by{positivity};have FR:C=((v:b)*K/8000)^2:=by{simp[C];ring};rw[FR]at hrSq;have ic:(v:b)*K/8000 ≤ aY (k*j):=by{nlinarith};exact⟨k,a0,(qq _ _).trans (by simpa[K]using ic)⟩}
def ft(j:b):p:=al (((2*r*j:b):p)*ab)
lemma FS(j:b)(t:A):ft (j+t)=ft j:=by unfold ft;have e3:(((2*r*(j+t):b):p)*ab)=(((t:p)*(2*r*ab))+(((2*r*j:b):p)*ab)):=by{push_cast;ring};rw[e3,iy,Complex.exp_int_mul_two_pi_mul_I];simp
lemma FT (j:b):ft j=ft (be j):=by rcases jy j with⟨t,eg⟩;exact (_A (ft (be j+t)) (_O (co ft eg) (by rw[gI])) (FS _ _))
lemma x5(j:b):f (ft j-1)=2*|eQ (r*be j)|:=by rw[FT];unfold ft;(rw[show(((2*r*be j:b):p)*ab)=ab*((2*r*be j:b):p)by ring]);rw[Complex.norm_exp_I_mul_ofReal_sub_one];(rw[show 2*r*be j/2=r*be j by ring]);simp
lemma tu(j:b):4*aY j ≤ f (ft j-1):=by rw[x5];have cg:=oP j;have e3:|r*be j| ≤ r/2:=by{rw[du,b6 ct];nlinarith[ct]};have cE:=VM e3;have e4:r≠0:=eb;have FU:2/r*|r*be j|=2*aY j:=by{rw[du,b6 ct];unfold aY;field_simp};rw[FU]at cE;linarith
lemma FV(j:b):f (ft j-1) ≤ 2*r*aY j:=by rw[x5];have oR:=Real.abs_sin_le_abs (x:=r*be j);have e4:0 ≤ r:=ct.le;exact (_B (2*|r*be j|) (aF oR (by norm_num)) (by rw[du,bv e4];simp[aY];ring))
def dz(a:d)(i:b)(c:aE)(e:b):b:=∑n:s (2*a+1),aY (e*bL a i c n/r)^2
def kC (a:d)(i:b)(c:aE)(e g:b):Finset d:=(ed.filter λn:s (2*a+1) ↦ g<aY (e*bL a i c n/r)).image Fin.val
lemma FW(a:d)(i:b)(c:aE)(e g:b)(aP:0 ≤ g):((kC a i c e g).card:b)*g^2 ≤ dz a i c e:=by have fY:(kC a i c e g).card=(ed.filter λn:s (2*a+1) ↦ g<aY (e*bL a i c n/r)).card:=VH _ Fin.val_injective;rw[fY];simpa[dz]using FG (λn:s (2*a+1) ↦ e*bL a i c n/r) g aP
lemma FX(a ap:d)(i:b)(c:aE)(e g:b)(gU:0<ap)(dP:ap*((kC a i c e g).card+1) ≤ 2*a+1):∃x:d,x+ap ≤ 2*a+1∧∀k:d,k<ap → ∀n:s (2*a+1),n.val=x+k → aY (e*bL a i c n/r) ≤ g:=by rcases FH (2*a+1) ap (kC a i c e g) gU dP with⟨x,aH,cq⟩;refine⟨x,aH,λk a0 n cE ↦ (by by_contra fQ;have x7:n.val∈kC a i c e g:=Finset.mem_image.mpr ⟨n,(by simp only[qk,h1,ql];exact gM fQ),rfl⟩;rw[cE]at x7;exact cq k a0 x7)⟩
lemma FZ(a:d)(i:b)(c:aE)(e:b):f (df.dv.g9 (R (2*a)) (λU ↦ gu a U i c) e) ≤ B (-dz a i c e):=by simpa[gu,aM,df.dv.fL,aY,dz]using(df.dv.DJ (λn:s (2*a+1) ↦ bL a i c n) (λn:s (2*a+1) ↦ be (e*bL a i c n/r)) e (λn ↦ Fh (e*bL a i c n/r)))
lemma tv(a:d)(i:b)(c:aE)(e ae:b)(fi:ae ≤ dz a i c e):f (df.dv.g9 (R (2*a)) (λU ↦ gu a U i c) e) ≤ B (-ae):=(FZ a i c e).trans (Z1.mpr (i7 fi))
lemma x8(a:d)(i:b)(c:aE)(e:b)(bN:|e| *(∑C:s 4,|c C|)/r<1/2):dz a i c e=(e/r)^2*∑n:s (2*a+1),(bL a i c n)^2:=by unfold dz;rw[cX];apply bI rfl;intro n _;have e3:|e*bL a i c n/r|<1/2:=_S (_A (|e| *|bL a i c n|/r) (by rw[dQ,du,b6 ct]) (by gcongr;exact s2 a i c n)) bN;rw[FD e3,fI];ring
def bn(c:aE):b:=∑C:s 4,(c C)^2
abbrev P:=EuclideanSpace b (s 4)
def fB(c:aE):P:=WithLp.toLp 2 c
def bu(j:P):aE:=λC ↦ j C
@[simp]lemma F0(c:aE)(C:s 4):fB c C=c C:=rfl
@[simp]lemma Wx(j:P)(C:s 4):bu j C=j C:=rfl
@[simp]lemma Wy(c:aE):bu (fB c)=c:=rfl
@[simp]lemma x9(j:P):fB (bu j)=j:=by ext F;rfl
lemma oS(c:aE):bn c=f (fB c)^2:=by rw[qr];unfold bn;simp
lemma jA(j:P):bn (bu j)=f j^2:=by rw[oS,x9]
lemma ya(c:aE)(C:s 4):|c C| ≤ f (fB c):=by have dT:(c C)^2 ≤ f (fB c)^2:=by{rw[←oS];exact qs (λK _ ↦ a5 (c K)) (h1 C)};nlinarith[fI (c C),cB (c C),bg (fB c)]
lemma tw(c:aE):(∑C:s 4,|c C|) ≤ 4*f (fB c):=by exact(_B (∑_c:s 4,f (fB c)) (ce λC _ ↦ ya c C) (by simp only[iA,h3,g6,h4];norm_num))
lemma yb(c:aE):0 ≤ bn c:=by unfold bn;positivity
def mo(g:b)(c:aE):aE:=λC ↦ g*c C
def kD(c:aE):aE:=λC ↦ c C/O (bn c)
lemma F1(g:b)(c:aE):bn (mo g c)=g^2*bn c:=by unfold bn mo;simp_rw[Y7,cX]
lemma F2(a:d)(i g:b)(c:aE)(n:s (2*a+1)):bL a i (mo g c) n=g*bL a i c n:=by unfold bL mo;simp_rw[dt,←cX]
lemma F3(a:d)(U:R (2*a))(i g:b)(c:aE):gu a U i (mo g c)=g*gu a U i c:=by unfold gu;simp_rw[F2,dt];rw[←cX]
lemma yc(c:aE)(aq:0<bn c):mo (O (bn c)) (kD c)=c:=by funext C;unfold mo kD;rw[mul_div_cancel₀];exact(jT.2 aq).ne'
lemma F4(c:aE)(aq:0<bn c):bn (kD c)=1:=by have ef:=co bn (yc c aq);rw[F1,fA aq.le]at ef;apply(mul_left_cancel₀ aq.ne');simpa using ef
lemma F5(a:d)(U:R (2*a))(i:b)(c:aE)(aq:0<bn c):gu a U i c=O (bn c)*gu a U i (kD c):=by rw[←F3,yc c aq]
lemma F6(a:d)(i:b)(c:aE)(aq:0<bn c):b4 a i c=df.dv.g9 (R (2*a)) (λU ↦ gu a U i (kD c)) (O (bn c)/O (2*a+1:b)):=by rw[oN];unfold df.dv.g9;apply co (df.dv.fd (R (2*a)));funext U;dsimp only;rw[F5 a U i c aq];congr 2;push_cast;ring
def mq(a:d)(c:aE):b:=O (bn c)/O (2*a+1:b)
lemma F7(a:d)(i:b)(c:aE)(aq:0<bn c)(aw:b)(hG:aw ≤ dz a i (kD c) (mq a c)):f (b4 a i c) ≤ B (-aw):=by rw[F6 a i c aq];exact tv a i (kD c) (mq a c) aw hG
def j3(a:d)(i cr:b):Prop:=∀c:aE,cr*(2*a+1:b)*bn c ≤ ∑n:s (2*a+1),(bL a i c n)^2
lemma tx(a:d)(i cr:b)(cd:j3 a i cr)(c:aE):cr*bn c ≤ fr a i c:=by unfold fr;rw[fz (by positivity)];simpa only[dt,dq,i6]using cd c
lemma F8(a:d)(i cr:b)(cd:j3 a i cr)(c:aE)(e:b)(bN:|e| *(∑C:s 4,|c C|)/r<1/2):f (df.dv.g9 (R (2*a)) (λU ↦ gu a U i c) e) ≤ B (-((e/r)^2*(cr*(2*a+1:b)*bn c))):=by apply tv;rw[x8 a i c e bN];exact aF (cd c) (a5 _)
lemma F9(a:d)(i cr:b)(cd:j3 a i cr)(c:aE)(bN:|av (O (2*a+1:b))| *(∑C:s 4,|c C|)/r<1/2):f (b4 a i c) ≤ B (-((av (O (2*a+1:b))/r)^2*(cr*(2*a+1:b)*bn c))):=by rw[oN];exact F8 a i cr cd c (av (O (2*a+1:b))) bN
lemma Ga(a:d)(i:b)(cd:j3 a i (1/12))(c:aE)(bN:|av (O (2*a+1:b))| *(∑C:s 4,|c C|)/r<1/2):f (b4 a i c) ≤ B (-(bn c/(12*r^2))):=by have h:=F9 a i (1/12) cd c bN;convert h using 1;have bG:O (2*a+1:b)^2=(2*a+1:b):=fA (by positivity);congr 2;rw[g8,qp,bG];field_simp[eb]
def bz(a:d)(aJ e:b):Prop:=∀H:d,1 ≤ H → H ≤ ee aJ+1 → aJ/a<aY (H*e/(r*a))
def W(a:d)(e:b)(n:A):p:=al (((((n:b)*e)/a:b):p)*ab)
@[simp]lemma Wz(a:d)(e:b)(n:A):(W a e n).re=cx ((n:b)*e/a):=(VD _)
@[simp]lemma WA(a:d)(e:b)(n:A):(W a e n).im=eQ ((n:b)*e/a):=(VE _)
@[simp]lemma hH(a:d)(e:b)(n:A):f (W a e n)=1:=(wL _)
lemma Gb(g:d → p)(V:p)(br:d):(∑v∈aG (br+1),g v*V^v)*(V-1)=g br*V^(br+1)-g 0+∑v∈dk 1 (br+1),(g (v-1)-g v)*V^v:=by (induction br with|zero=>simp;ring|succ br bk=>rw[wV,add_mul,bk];rw[Finset.sum_Ico_succ_top ((by omega):1 ≤ br+1)];simp only[Nat.add_sub_cancel,km];ring)
lemma Gc(g:d → p)(V:p)(br:d)(c8:f V=1):f (∑v∈aG (br+1),g v*V^v)*f (V-1) ≤ f (g br)+f (g 0)+∑v∈dk 1 (br+1),f (g (v-1)-g v):=by rw[←bl,Gb];exact (_C (f (g br*V^(br+1))+f (g 0)+f (∑v∈dk 1 (br+1),(g (v-1)-g v)*V^v)) (_C (f (g br*V^(br+1)-g 0)+f (∑v∈dk 1 (br+1),(g (v-1)-g v)*V^v)) (eA _ _) (by gcongr;exact gb (g br*V^(br+1)) (g 0))) (by rw[bl,kq,c8,one_pow,Y4];gcongr;exact (_B (∑v∈dk 1 (br+1),f ((g (v-1)-g v)*V^v)) (sc _ _) (by apply bI rfl;intro v _;rw[bl,kq,c8,one_pow,Y4]))))
def gS(a t v:d):p:=((((v:b)-a)/a)^t:b)
lemma yd(a t v:d)(u:0<a)(bD:v ≤ 2*a):f (gS a t v) ≤ 1:=by have bw:(0:b)<a:=by{exact_mod_cast u};have oQ:(v:b) ≤ 2*a:=by{exact_mod_cast bD};have ch:|((v:b)-a)/a| ≤ 1:=by{rw[gJ];constructor;{rw[fz bw];linarith};{rw[fm bw];linarith}};simp only[gS,cw,bx,abs_pow];exact pow_le_one₀ (cB _) ch
lemma Gd(a t v:d)(u:0<a)(eg:t ≤ 2)(mR:1 ≤ v)(bD:v ≤ 2*a):f (gS a t (v-1)-gS a t v) ≤ 2/a:=by have bw:(0:b)<a:=by{exact_mod_cast u};have WB:v-1 ≤ 2*a:=by{omega};have WC:(1:b) ≤ v:=by{exact_mod_cast mR};have oQ:(v:b) ≤ 2*a:=by{exact_mod_cast bD};interval_cases t<;>simp only[gS,pow_zero,pow_one];{norm_num;positivity};{rw[←Complex.ofReal_sub,cw,bx];rw[oi mR];norm_num;(rw[show(((v:b)-1-a)/a-((v:b)-a)/a)=-1/a by ring]);rw[dQ,m9,abs_one,b6 bw];exact dj (by norm_num) bw.le};{rw[←Complex.ofReal_sub,cw,bx];rw[oi mR];norm_num;let j:b:=((v:b)-1-a)/a;let q:b:=((v:b)-a)/a;have cL:|j-q|=1/a:=by{dsimp[j,q];(rw[show(((v:b)-1-a)/a-((v:b)-a)/a)=-1/a by ring]);rw[dQ,m9,abs_one,b6 bw]};have WD:|j| ≤ 1:=by{dsimp[j];rw[dQ,b6 bw];apply(i5 bw).2;rw[gJ];constructor<;>linarith};have qV:|q| ≤ 1:=by{dsimp[q];rw[dQ,b6 bw];apply(i5 bw).2;rw[gJ];constructor<;>linarith};change|j^2-q^2| ≤ 2/(a:b);(rw[show j^2-q^2=(j-q)*(j+q)by ring,du,cL]);exact (_B (1/(a:b)*(1+1)) (_C (1/(a:b)*(|j|+|q|)) (by gcongr;exact gc j q) (by gcongr)) (by ring))}
lemma Ge(a t:d)(u:0<a)(eg:t ≤ 2)(V:p)(c8:f V=1)(delta:b)(dB:0<delta)(c6:delta ≤ f (V-1)):f (∑v∈aG (2*a+1),gS a t v*V^v) ≤ 6/delta:=by have eD:=Gc (gS a t) V (2*a) c8;have WE:=yd a t 0 u (by omega);have WF:=yd a t (2*a) u (by omega);have f1:∑v∈dk 1 (2*a+1),f (gS a t (v-1)-gS a t v) ≤ 4:=by{exact (_B (∑_q∈dk 1 (2*a+1),(2/(a:b))) (by apply ce;intro v bD;simp only[sd]at bD;exact Gd a t v u eg bD.1 (by omega)) (by rw[iA,Nat.card_Ico];simp only[h4];have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};push_cast;field_simp;norm_num))};have cJ:f (∑v∈aG (2*a+1),gS a t v*V^v)*f (V-1) ≤ 6:=by{exact (_B (1+1+4) (_Q eD (by gcongr)) (by norm_num))};have no:f (∑v∈aG (2*a+1),gS a t v*V^v)*delta ≤ 6:=((aF c6 (bg _)).trans cJ);exact(fz dB).2 (by simpa[dq]using no)
lemma ty(a:d)(u:0<a)(e:b)(h:A):W a e h=ft ((h:b)*e/(2*r*a)):=by unfold W ft;congr 1;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have e4:r≠0:=eb;push_cast;field_simp
@[simp]lemma tz(a:d)(e:b)(n:A):conj (W a e n)=W a (-e) n:=by unfold W;rw[←wY];congr 1;push_cast;simp;ring
lemma Gf(a:d)(u:0<a)(x e:b)(h:A):W a e h=W a x h*ft ((h:b)*(e-x)/(2*r*a)):=by unfold W ft;rw[←iy];congr 1;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have e4:r≠0:=eb;push_cast;field_simp;ring
lemma Gg(a:d)(u:0<a)(x e:b)(h:A):f (W a e h-W a x h)=f (ft ((h:b)*(e-x)/(2*r*a))-1):=by rw[Gf a u x e h];have cb:W a x h*ft ((h:b)*(e-x)/(2*r*a))-W a x h=W a x h*(ft ((h:b)*(e-x)/(2*r*a))-1):=by{ring};rw[cb,bl,hH,Y6]
lemma ye(a:d)(u:0<a)(x e:b)(h:A):4*aY ((h:b)*(e-x)/(2*r*a)) ≤ f (W a e h-W a x h):=by rw[Gg a u x e h];exact tu _
lemma Gh(a ae ai:d)(u:0<a)(fi:800 ≤ ae)(e U:b)(n4:0 ≤ U)(n5:U<1/16)(bZ:∀k∈dk 1 ae,f (W a e ((k*ai:d):A)-1) ≤ U):aY ((ai:b)*e/(2*r*a)) ≤ 2000*U/ae:=by let j:b:=(ai:b)*e/(2*r*a);have dw:∀k∈dk 1 ae,aY ((k:b)*j) ≤ U/4:=by{intro k a0;have iL:=tu ((k:b)*j);have Gi:W a e ((k*ai:d):A)=ft ((k:b)*j):=by{rw[ty a u];simp only[qt];dsimp[j];congr 1;push_cast;ring};rw[←Gi]at iL;nlinarith[bZ k a0]};have qW:=FM ae j (U/4) fi (by positivity) (by linarith) dw;change aY ((ai:b)*e/(2*r*a)) ≤ 8000*(U/4)/ae at qW;exact qW.trans_eq (by ring)
lemma bz.Gj{a ai:d}{aJ e:b}(a1:bz a aJ e)(u:0<a)(wa:1 ≤ ai)(t1:ai ≤ ee aJ+1)(ae:d)(fi:800 ≤ ae)(U:b)(n4:0 ≤ U)(n5:U<1/16)(ef:4000*U/ae ≤ aJ/a):∃k∈dk 1 ae,U<f (W a e ((k*ai:d):A)-1):=by by_contra hnone;push Not at hnone;have ch:=Gh a ae ai u fi e U n4 n5 hnone;let j:b:=(ai:b)*e/(2*r*a);have kx:aY (ai*e/(r*a)) ≤ 2*aY j:=by{have h:=xY 2 j;convert h using 1<;>dsimp[j];ring_nf};have bH:aY (ai*e/(r*a)) ≤ 4000*U/ae:=by{exact (_B (2*(2000*U/ae)) (_Q kx (aF (by simpa[j]using ch) (by norm_num))) (by ring))};exact(ld (bH.trans ef)) (a1 ai wa t1)
def cp(a:d)(e:b)(n:A):p:=(((n:b)/a:b):p)*W a e n
lemma Gk(a:d)(u:0<a)(e:b)(n:A):f (cp a e n)=|(n:b)|/a:=by unfold cp;rw[bl,hH,Y4,cw,bx,dQ,b6 ((by exact_mod_cast u):(0:b)<a)]
lemma yf(a:d)(e:b)(E z:p)(n:A):f (E*W a e n+z*cp a e n)=f (E+((((n:b)/a:b):p)*z)):=by unfold cp;(rw[show E*W a e n+z*((((n:b)/a:b):p)*W a e n)=(E+((((n:b)/a:b):p)*z))*W a e n by ring]);simp
lemma yg(a:d)(u:0<a)(e:b)(E z:p)(n:A)(an:d):(an:b)*(((an:b)*f z/a)^2) ≤ 2*∑Q∈aG (2*an),f (E*W a e (n+Q)+z*cp a e (n+Q))^2:=by have bw:(0:b)<a:=by{exact_mod_cast u};let V:d → p:=λQ ↦ E+(((((n+(Q:A):A):b)/a:b):p)*z);have e6:∀Q:d,(((an:b)*f z/a)^2) ≤ 2*(f (V Q)^2+f (V (an+Q))^2):=by{intro Q;have f1:((((an:b)/a:b):p)*z)=V (an+Q)-V Q:=by{dsimp[V];push_cast;field_simp;ring};have Gl:(an:b)*f z/a=f (V (an+Q)-V Q):=by{rw[←f1,bl,cw,bx,dQ,b6 bw,bv (cu an)];ring};have gN:(an:b)*f z/a ≤ f (V (an+Q))+f (V Q):=by{rw[Gl];exact gb _ _};have fs:0 ≤ (an:b)*f z/a:=by{positivity};have bF:0 ≤ f (V Q):=bg _;have cY:0 ≤ f (V (an+Q)):=bg _;nlinarith[a5 (f (V (an+Q))-f (V Q))]};exact (_B (2*∑Q∈aG (2*an),f (V Q)^2) (_B (∑Q∈aG an,2*(f (V Q)^2+f (V (an+Q))^2)) (_A (∑_v∈aG an,(((an:b)*f z/a)^2)) (by simp) (ce λQ kl ↦ e6 Q)) (by (rw[show 2*an=an+an by omega,Finset.sum_range_add]);simp only[gH,←cX])) (by apply co (λj:b ↦ 2*j);apply bI rfl;intro Q kl;rw[yf]))
lemma Gm(a:d)(u:0<a)(e:b)(E z:p)(n:A)(an:d)(e9:0<an)(b0:b)(iX:0 ≤ b0)(cE:|(n:b)| ≤ b0*an):(an:b)*f E^2 ≤ (2+4*(b0+1)^2)*∑Q∈aG (2*an),f (E*W a e (n+Q)+z*cp a e (n+Q))^2:=by have bw:(0:b)<a:=by{exact_mod_cast u};let V:d → p:=λQ ↦ E+(((((n+(Q:A):A):b)/a:b):p)*z);let aT:b:=(b0+1)*((an:b)*f z/a);have c0:0 ≤ aT:=by{dsimp[aT];positivity};have e6:∀Q∈aG an,f E^2 ≤ 2*(f (V Q)^2+aT^2):=by{intro Q ff;have Gn:(Q:b) ≤ an:=by{exact_mod_cast(Finset.mem_range.mp ff).le};have e3:|((n+(Q:A):A):b)| ≤ (b0+1)*an:=by{rw[CZ,qu];exact (_P (_Q (_B (|(n:b)|+|(Q:b)|) (gc _ _) (by (rw[show|(Q:b)|=(Q:b)by exact bv (cu Q)]))) (bE cE Gn)) (by ring))};have Go:f (((((n+(Q:A):A):b)/a:b):p)*z) ≤ aT:=by{rw[bl,cw,bx,dQ,b6 bw];dsimp[aT];exact (_B (((b0+1)*(an:b))/(a:b)*f z) (by gcongr) (by ring))};have dE:E=V Q-(((((n+(Q:A):A):b)/a:b):p)*z):=by{dsimp[V];ring};have bY:f E ≤ f (V Q)+aT:=by{rw[dE];exact(gb _ _).trans (bE ez Go)};have yh:0 ≤ f E:=bg _;have qS:0 ≤ f (V Q):=bg _;nlinarith[a5 (f (V Q)-aT)]};let bq:b:=∑Q∈aG (2*an),f (E*W a e (n+Q)+z*cp a e (n+Q))^2;have dl:∑Q∈aG an,f (V Q)^2 ≤ bq:=by{have gR:aG an⊆aG (2*an):=sp (by omega);exact (_A (∑Q∈aG an,f (E*W a e (n+Q)+z*cp a e (n+Q))^2) (by apply bI rfl;intro Q kl;rw[yf]) (by dsimp[bq];apply i4 gR;intro Q kl of;exact a5 _))};have nr:(an:b)*(((an:b)*f z/a)^2) ≤ 2*bq:=by{simpa[bq]using yg a u e E z n an};have Gp:(an:b)*f E^2 ≤ 2*(∑Q∈aG an,f (V Q)^2)+2*(an:b)*aT^2:=by{exact (_P (_O (by simp) (ce e6)) (by simp[mul_add,gH,←cX];ring))};exact (_B (2*bq+2*(b0+1)^2*(2*bq)) (_C (2*bq+2*(b0+1)^2*((an:b)*(((an:b)*f z/a)^2))) (_Q Gp (by have Gq:2*(an:b)*aT^2=2*(b0+1)^2*((an:b)*(((an:b)*f z/a)^2)):=by{dsimp[aT];ring};rw[Gq];gcongr)) (by gcongr)) (by ring))
@[simp]lemma Gr(a:d)(e:b)(n:A):conj (cp a e n)=cp a (-e) n:=by simp[cp,on]
def dU(h:A)(as:p)(y:A → p):A → p:=λn ↦ y (n+h)-as*y n
lemma yi(h:A)(as:p)(y aj:A → p)(n:A):dU h as (λt ↦ y t+aj t) n=dU h as y n+dU h as aj n:=by unfold dU;ring
lemma yj(h:A)(as g:p)(y:A → p)(n:A):dU h as (λt ↦ g*y t) n=g*dU h as y n:=by unfold dU;ring
lemma yk{I:Type*}[b9 I](h:A)(as:p)(y:I → A → p)(n:A):dU h as (λt ↦ ∑F,y F t) n=∑F,dU h as (y F) n:=by unfold dU;simp_rw[cX,←qi]
def cM(h:A)(as:p)(y:A → p):A → p:=dU h as (dU h as y)
lemma tA(h:A)(as:p)(y:A → p)(n:A):cM h as y n=y ((n+h)+h)-(2:p)*as*y (n+h)+as^2*y n:=by unfold cM dU;ring
lemma Gs (h:A)(as:p)(bO:f as=1)(y:A → p)(n:A):f (cM h as y n) ≤ f (y ((n+h)+h))+2*f (y (n+h))+f (y n):=by rw[tA];exact (_B (f (y ((n+h)+h))+f ((2:p)*as*y (n+h))+f (as^2*y n)) ((eA _ _).trans (bE (gb _ _) ez)) (by simp[bO]))
lemma Gt(h:A)(as:p)(y aj:A → p)(n:A):cM h as (λt ↦ y t+aj t) n=cM h as y n+cM h as aj n:=by unfold cM;(rw[show dU h as (λt ↦ y t+aj t)=λt ↦ dU h as y t+dU h as aj t by funext t;exact yi h as y aj t]);exact yi h as _ _ n
lemma yl(h:A)(as g:p)(y:A → p)(n:A):cM h as (λt ↦ g*y t) n=g*cM h as y n:=by unfold cM;(rw[show dU h as (λt ↦ g*y t)=λt ↦ g*dU h as y t by funext t;exact yj h as g y t]);exact yj h as g _ n
lemma ym{I:Type*}[b9 I](h:A)(as:p)(y:I → A → p)(n:A):cM h as (λt ↦ ∑F,y F t) n=∑F,cM h as (y F) n:=by unfold cM;(rw[show dU h as (λt ↦ ∑F,y F t)=λt ↦ ∑F,dU h as (y F) t by funext t;exact yk h as y t]);exact yk h as _ n
lemma Gu(h t:A)(as ak:p)(y:A → p)(n:A):cM h as (cM t ak y) n=cM t ak (cM h as y) n:=by unfold cM dU;simp only[add_left_comm,gI];ring
def dm(h:A)(G:List p)(y:A → p):A → p:=G.foldr (λas aj ↦ cM h as aj) y
@[simp]lemma WG(h:A)(y:A → p):dm h [] y=y:=rfl
@[simp]lemma oT (h:A)(as:p)(G:List p)(y:A → p):dm h (as::G) y=cM h as (dm h G y):=rfl
lemma Gv(h:A)(y:A → p)(n:A):(cM h 1 y n).re=bh h 2 (λv ↦ (y v).re) n:=by rw[tA];simp[bh,fg];ring
lemma yn(h:A)(t:d)(y:A → p)(n:A):(dm h (cC t 1) y n).re=bh h (2*t) (λv ↦ (y v).re) n:=by (induction t generalizing n with|zero=>simp|succ t bk=>rw[C0,oT,Gv];have mr:(λv ↦ (dm h (cC t 1) y v).re)=bh h (2*t) (λv ↦ (y v).re):=by{funext v;exact bk v};rw[mr,←Fq];(rw[show 2+2*t=2*(t+1)by omega]))
lemma Gw(h:A)(t:d)(y:A → p)(o4:∀n,(y n).im=0):dm h (cC t 1) y=λn ↦ ((bh h (2*t) (λv ↦ (y v).re) n:b):p):=by funext n;apply lc;{simpa using yn h t y n};{have fO:(dm h (cC t 1) y n).im=0:=by{(induction t generalizing n with|zero=>simpa using o4 n|succ t bk=>have kE:=bk n;have kF:=bk (n+h);have lr:=bk ((n+h)+h);rw[C0,oT,tA];simp[kE,kF,lr])};simp[fO]}
lemma Gx(t h:A)(as:p)(G:List p)(y:A → p):cM t as (dm h G y)=dm h G (cM t as y):=by (induction G with|nil=>rfl|cons ak G bk=>simp only[oT];(rw[show cM t as (cM h ak (dm h G y))=cM h ak (cM t as (dm h G y))by funext n;exact Gu t h as ak _ n]);rw[bk])
@[simp]lemma Gy(h:A)(as:p):cM h as (0:A → p)=0:=by funext n;simp[cM,dU]
@[simp]lemma WH(h:A)(G:List p):dm h G (0:A → p)=0:=by (induction G with|nil=>rfl|cons as G bk=>simp[bk])
lemma Gz{I:Type*}[b9 I](h:A)(G:List p)(y:I → A → p):dm h G (λv ↦ ∑F,y F v)=λv ↦ ∑F,dm h G (y F) v:=by (induction G with|nil=>rfl|cons as G bk=>simp only[oT];rw[bk];funext v;exact ym h as _ v)
lemma yq1(h:d)(as:p)(oV:f as=1)(y:A → p)(n:A)(ap:d)(dP:2*h ≤ ap):∑Q∈aG (ap-2*h),f (cM (h:A) as y (n+Q))^2 ≤ 36*∑k∈aG ap,f (y (n+k))^2:=by let E:d:=ap-2*h;let aj:d → b:=λQ ↦ f (y (n+Q))^2;have ch:∑Q∈aG E,aj Q ≤ ∑Q∈aG ap,aj Q:=i4 (sp (by omega)) λQ _ _ ↦ a5 _;have Fx:∑Q∈aG E,aj (Q+h) ≤ ∑Q∈aG ap,aj Q:=tj aj (λ_ ↦ a5 _) h E ap (by omega);have WL:∑Q∈aG E,aj (Q+2*h) ≤ ∑Q∈aG ap,aj Q:=tj aj (λ_ ↦ a5 _) (2*h) E ap (by omega);have e6:∀Q:d,f (cM (h:A) as y (n+Q))^2 ≤ 12*(aj (Q+2*h)+aj (Q+h)+aj Q):=by{intro Q;let bm:=f (y ((n+(Q:A)+h)+h));let gv:=f (y (n+(Q:A)+h));let fP:=f (y (n+Q));have bY:f (cM (h:A) as y (n+Q)) ≤ bm+2*gv+fP:=by{simpa[bm,gv,fP,add_assoc]using Gs (h:A) as oV y (n+Q)};have GF:aj (Q+h)=gv^2:=by{dsimp[aj,gv];congr 2;ring_nf};have GG:aj (Q+2*h)=bm^2:=by{dsimp[aj,bm];congr 2;ring_nf};rw[GG,GF];change f (cM (h:A) as y (n+Q))^2 ≤ 12*(bm^2+gv^2+fP^2);nlinarith[bg (y ((n+(Q:A)+h)+h)),bg (y (n+(Q:A)+h)),bg (y (n+Q)),bg (cM (h:A) as y (n+Q)),a5 (bm-2*gv),a5 (bm-fP),a5 (2*gv-fP)]};exact(_B (12*(∑Q∈aG ap,aj Q)+12*(∑Q∈aG ap,aj Q)+12*(∑Q∈aG ap,aj Q)) (_C (12*(∑Q∈aG E,aj (Q+2*h))+12*(∑Q∈aG E,aj (Q+h))+12*(∑Q∈aG E,aj Q)) (_B (∑Q∈aG E,12*(aj (Q+2*h)+aj (Q+h)+aj Q)) (ce λQ _ ↦ e6 Q) (by simp only[mul_add,gH,←cX])) (by gcongr)) (by ring))
lemma oW(a:d)(e:b)(n h:A):W a e (n+h)=W a e n*W a e h:=by unfold W;rw[←iy];congr 1;push_cast;ring
lemma ys (a:d)(x e:b)(n:A):W a (x+e) n=W a x n*W a e n:=by unfold W;rw[←iy];congr 1;push_cast;ring
lemma GH(a:d)(x e:b)(n:A):W a e n*conj (W a x n)=W a (e-x) n:=by unfold W;rw[←wY,←iy];congr 1;push_cast;simp;ring
lemma GI(a:d)(x e:b)(n:A):f (W a (e-x) n-1)=f (W a e n-W a x n):=by have nn:W a e n=W a x n*W a (e-x) n:=by{rw[←ys];congr 2;ring};rw[nn,show W a x n*W a (e-x) n-W a x n=W a x n*(W a (e-x) n-1)by ring,bl,hH,Y6]
lemma GJ(a:d)(e:b)(v k:d):W a e ((k*v:d):A)=(W a e (v:A))^k:=by induction k with|zero=>simp[W]|succ k bk=>rw[Nat.succ_mul,kr,oW,bk,km]
def d2(a t:d)(e:b):p:=∑n:s (2*a+1),(((((n:d):b)-a)/a)^t:b)*W a e ((n:A)-a)
def kG(a:d)(e:b)(E z:p)(n:s (2*a+1)):p:=(E+(((((n:d):b)-a)/a:b):p)*z)*W a e ((n:A)-a)
def c5(a:d)(x e:b)(E z N aU:p):p:=∑n:s (2*a+1),kG a e E z n*conj (kG a x N aU n)
def ls{I:Type*}[b9 I](a:d)(d9:I → b)(E z:I → p)(n:s (2*a+1)):p:=∑g:I,kG a (d9 g) (E g) (z g) n
lemma yt(a:d)(x e:b)(E z N aU:p):c5 a x e E z N aU=(E*conj N)*d2 a 0 (e-x)+(E*conj aU+z*conj N)*d2 a 1 (e-x)+(z*conj aU)*d2 a 2 (e-x):=by unfold c5 kG d2;simp_rw[cX];rw[←gH,←gH];apply bI rfl;intro n _;simp only[on,map_add,Complex.conj_ofReal];let Q:b:=(((n:d):b)-a)/a;have gT:=GH a x e ((n:A)-a);exact(_A (((E+(Q:p)*z)*(conj N+(Q:p)*conj aU))*(W a e ((n:A)-a)*conj (W a x ((n:A)-a)))) (by ring) (by dsimp[Q];rw[gT];push_cast;ring))
lemma ns (a:d)(x e:b)(E z N aU:p)(bJ:b)(_YO:0 ≤ bJ)(hI:∀t:s 3,f (d2 a t (e-x)) ≤ bJ):f (c5 a x e E z N aU) ≤ bJ*(f E+f z)*(f N+f aU):=by rw[yt];have kE:f (d2 a 0 (e-x)) ≤ bJ:=by{simpa using hI ⟨0,(by decide)⟩};have kF:f (d2 a 1 (e-x)) ≤ bJ:=by{simpa using hI ⟨1,(by decide)⟩};have lr:f (d2 a 2 (e-x)) ≤ bJ:=by{simpa using hI ⟨2,(by decide)⟩};have iM:f (E*conj aU+z*conj N) ≤ f E*f aU+f z*f N:=_B (f (E*conj aU)+f (z*conj N)) (eA _ _) (by simp);have WP:f ((E*conj N)*d2 a 0 (e-x)) ≤ (f E*f N)*bJ:=by{rw[bl,bl,iB];gcongr};have WQ:f ((E*conj aU+z*conj N)*d2 a 1 (e-x)) ≤ (f E*f aU+f z*f N)*bJ:=by{rw[bl];exact ea iM kF (bg _) (by positivity)};have WR:f ((z*conj aU)*d2 a 2 (e-x)) ≤ (f z*f aU)*bJ:=by{rw[bl,bl,iB];gcongr};exact(_B ((f E*f N)*bJ+(f E*f aU+f z*f N)*bJ+(f z*f aU)*bJ) (_C (f ((E*conj N)*d2 a 0 (e-x))+f ((E*conj aU+z*conj N)*d2 a 1 (e-x))+f ((z*conj aU)*d2 a 2 (e-x))) (_C (f ((E*conj N)*d2 a 0 (e-x)+(E*conj aU+z*conj N)*d2 a 1 (e-x))+f ((z*conj aU)*d2 a 2 (e-x))) (eA _ _) (by gcongr;exact eA _ _)) (by gcongr)) (by ring))
lemma GK(a t:d)(e:b):d2 a t e=W a e (-(a:A))*∑v∈aG (2*a+1),gS a t v*(W a e 1)^v:=by unfold d2;rw[VN,cX];apply bI rfl;intro v bD;simp only[CX]at bD;simp only[bD,dite_true];rw[show(v:A)-(a:A)=-(a:A)+(v:A)by ring,oW,show W a e (v:A)=(W a e 1)^v by simpa using GJ a e 1 v];simp[gS];ring
lemma oX(a t:d)(u:0<a)(eg:t ≤ 2)(e delta:b)(dB:0<delta)(c6:delta ≤ f (W a e 1-1)):f (d2 a t e) ≤ 6/delta:=by rw[GK,bl,hH,Y6];exact Ge a t u eg (W a e 1) (hH a e 1) delta dB c6
lemma GM(a:d)(e:b)(h:A)(as:p)(n:A):dU h as (W a e) n=(W a e h-as)*W a e n:=by rw[dU,oW];ring
@[simp]lemma GN(a:d)(e:b)(h n:A):dU h (W a e h) (W a e) n=0:=by rw[GM];ring
lemma GO(a:d)(e:b)(h n:A):dU h (W a e h) (dU h (W a e h) (cp a e)) n=0:=by unfold dU cp;simp_rw[oW];push_cast;ring
lemma GP(a:d)(e:b)(h n:A)(E z:p):cM h (W a e h) (λv ↦ E*W a e v+z*cp a e v) n=0:=by rw[Gt,yl,yl];have GQ:cM h (W a e h) (W a e) n=0:=by{unfold cM;rw[show dU h (W a e h) (W a e)=0 by funext v;exact GN a e h v];simp[dU]};have G1:cM h (W a e h) (cp a e) n=0:=GO a e h n;rw[GQ,G1];ring
lemma yu(a:d)(e:b)(h:A)(as:p)(n:A)(E z:p):cM h as (λv ↦ E*W a e v+z*cp a e v) n=(E*(W a e h-as)^2+z*((2:p)*((h:b)/a)*W a e h*(W a e h-as)))*W a e n+(z*(W a e h-as)^2)*cp a e n:=by unfold cM dU cp;simp_rw[oW];push_cast;ring
def cG(a:d)(e:b)(h:A)(G:List p):p:=(G.map (λas ↦ (W a e h-as)^2)).prod
@[simp]lemma WS(a:d)(e:b)(h:A):cG a e h []=1:=rfl
@[simp]lemma nt(a:d)(e:b)(h:A)(as:p)(G:List p):cG a e h (as::G)=(W a e h-as)^2*cG a e h G:=rfl
lemma yv(a:d)(e:b)(h:A)(t:d):f (cG a e h (cC t 1))=f (W a e h-1)^(2*t):=by induction t with|zero=>simp|succ t bk=>rw[C0,nt,bl,kq,bk,show 2*(t+1)=2+2*t by omega,pow_add]
lemma yw(a:d)(e:b)(h:A)(G:List p)(ak:b)(de:0 ≤ ak)(c6:∀as∈G,f (W a e h-as) ≤ ak):f (cG a e h G) ≤ ak^(2*G.length):=by induction G with|nil=>simp|cons as G bk=>rw[nt,bl,kq,nc,show 2*(G.length+1)=2+2*G.length by omega,pow_add];exact ea (eP (bg _) (c6 as (by simp)) 2) (bk (λjb wp ↦ c6 jb (by simp[wp]))) (bg _) (fX de 2)
lemma GR(a:d)(e:b)(h:A)(G:List p)(gF:∀as∈G,f as=1):f (cG a e h G) ≤ (4:b)^G.length:=by induction G with|nil=>simp|cons as G bk=>have c6:f (W a e h-as) ≤ 2:=_B (f (W a e h)+f as) (gb _ _) (by rw[hH,gF as (by simp)];norm_num);rw[nt,bl,kq,nc,show(4:b)^(G.length+1)=4*4^G.length by rw[km];ring];exact ea (by nlinarith[bg (W a e h-as)]) (bk (λak de ↦ gF ak (by simp[de]))) (bg _) (by norm_num)
def dF(a:d)(e:b)(h:A)(E z:p):List p → p|[]=>E|as::G=>dF a e h E z G*(W a e h-as)^2+(z*cG a e h G)*((2:p)*((h:b)/a)*W a e h*(W a e h-as))
lemma yx(a:d)(e:b)(h:A)(E z:p)(G:List p):dm h G (λv ↦ E*W a e v+z*cp a e v)=λv ↦ dF a e h E z G*W a e v+(z*cG a e h G)*cp a e v:=by induction G with|nil=>funext v;simp[dF]|cons as G bk=>simp only[oT];rw[bk];funext v;rw[yu];simp only[dF,nt];ring
lemma GS(a:d)(u:0<a)(e:b)(h:A)(E z:p)(G:List p)(gF:∀as∈G,f as=1):f (dF a e h E z G-E*cG a e h G) ≤ (G.length:b)*(4:b)^G.length*f z*|(h:b)|/a:=by induction G with|nil=>simp[dF]|cons as G bk=>have bO:=gF as (by simp);have gw:∀ak∈G,f ak=1:=λak de ↦ gF ak (by simp[de]);have yy:=bk gw;let dg:=W a e h-as;let eu:p:=(2:p)*(((h:b)/a:b):p)*W a e h*dg;have c6:f dg ≤ 2:=_B (f (W a e h)+f as) (gb _ _) (by rw[hH,bO];norm_num);have oY:f dg^2 ≤ 4:=by{nlinarith[bg dg]};have cJ:=GR a e h G gw;have bw:(0:b)<a:=by{exact_mod_cast u};have yz:f eu ≤ 4*|(h:b)|/a:=by{have bM:f eu=2*(|(h:b)|/(a:b))*f dg:=by{dsimp[eu];simp only[bl,hH,Y4,cw,bx,dQ,b6 bw];norm_num};rw[bM];exact(_B (2*(|(h:b)|/(a:b))*2) (by gcongr) (by ring))};have dE:dF a e h E z (as::G)-E*cG a e h (as::G)=(dF a e h E z G-E*cG a e h G)*dg^2+(z*cG a e h G)*eu:=by{simp only[dF,nt,dg,eu];push_cast;ring};rw[dE];exact(_B (((G.length:b)*(4:b)^G.length*f z*|(h:b)|/a)*4+(f z*(4:b)^G.length)*(4*|(h:b)|/a)) (_C (f (dF a e h E z G-E*cG a e h G)*f dg^2+(f z*f (cG a e h G))*f eu) (_B (f ((dF a e h E z G-E*cG a e h G)*dg^2)+f ((z*cG a e h G)*eu)) (eA _ _) (by rw[bl,kq,bl,bl])) (by gcongr)) (by simp only[nc,kr,nd,km];ring))
lemma GT (a:d)(u:0<a)(e:b)(h:A)(E z:p)(G:List p)(ak:b)(de:0 ≤ ak)(c6:∀as∈G,f (W a e h-as) ≤ ak):f (dF a e h E z G-E*cG a e h G) ≤ 2*(G.length:b)*f z*|(h:b)|/a*ak^(2*G.length-1):=by induction G with|nil=>simp[dF]|cons as G bk=>have bO:=c6 as (by simp);have gw:∀jb∈G,f (W a e h-jb) ≤ ak:=λjb wp ↦ c6 jb (by simp[wp]);have yy:=bk gw;let dg:=W a e h-as;let eu:p:=(2:p)*(((h:b)/a:b):p)*W a e h*dg;have cJ:=yw a e h G ak de gw;have bw:(0:b)<a:=by{exact_mod_cast u};have yz:f eu ≤ 2*(|(h:b)|/a)*ak:=by{have bM:f eu=2*(|(h:b)|/a)*f dg:=by{dsimp[eu];simp only[bl,hH,Y4,cw,bx,dQ,b6 bw];norm_num};rw[bM];exact aF bO (aA (by norm_num) (by positivity))};have dE:dF a e h E z (as::G)-E*cG a e h (as::G)=(dF a e h E z G-E*cG a e h G)*dg^2+(z*cG a e h G)*eu:=by{simp only[dF,nt,dg,eu];push_cast;ring};rw[dE];exact(_B ((2*(G.length:b)*f z*|(h:b)|/a*ak^(2*G.length-1))*ak^2+(f z*ak^(2*G.length))*(2*(|(h:b)|/a)*ak)) (_C (f (dF a e h E z G-E*cG a e h G)*f dg^2+(f z*f (cG a e h G))*f eu) (_B (f ((dF a e h E z G-E*cG a e h G)*dg^2)+f ((z*cG a e h G)*eu)) (eA _ _) (by rw[bl,kq,bl,bl])) (by gcongr)) (by by_cases nB:G.length=0;{simp[nB];ring};{have GV:ak^(2*G.length-1)*ak^2=ak^(2*G.length+1):=by{rw[←pow_add];congr 1;omega};have GW:ak^(2*G.length)*ak=ak^(2*G.length+1):=km _ _;simp only[nc,kr,nd,show 2*(G.length+1)-1=2*G.length+1 by omega];linear_combination (2*(G.length:b)*f z*|(h:b)|/a)*GV+(2*f z*|(h:b)|/a)*GW}))
lemma GX(a:d)(u:0<a)(e:b)(h n:A)(E z:p)(G:List p)(ak:b)(de:0 ≤ ak)(c6:∀as∈G,f (W a e h-as) ≤ ak):f (dm h G (λv ↦ E*W a e v+z*cp a e v) n) ≤ f E*ak^(2*G.length)+(2*(G.length:b)*f z*|(h:b)|/a*ak^(2*G.length-1))+f z*ak^(2*G.length)*|(n:b)|/a:=by let X:=cG a e h G;let N:=dF a e h E z G;have gg:=yw a e h G ak de c6;have lt:=GT a u e h E z G ak de c6;have dy:f N ≤ f E*ak^(2*G.length)+2*(G.length:b)*f z*|(h:b)|/a*ak^(2*G.length-1):=_C (f E*f X+f (N-E*X)) (_B (f (E*X)+f (N-E*X)) (_A (f (E*X+(N-E*X))) (by congr 1;ring) (eA _ _)) (by rw[bl])) (by gcongr);rw[congrFun (yx a e h E z G) n];exact(_B ((f E*ak^(2*G.length)+2*(G.length:b)*f z*|(h:b)|/a*ak^(2*G.length-1))+(f z*ak^(2*G.length))*(|(n:b)|/a)) (_C (f N+(f z*f X)*(|(n:b)|/a)) (_B (f (N*W a e n)+f ((z*X)*cp a e n)) (eA _ _) (by rw[bl,hH,Y4,bl,bl,Gk a u])) (by gcongr)) (by ring))
def eS(a:d)(n:s (2*a+1)):A:=(n:A)-a
lemma oZ(a:d)(n:s (2*a+1)):(eS a n:b)=aS a n:=by simp[eS,aS]
def a6(c:aE):p:=(c 0:p)-(c 1:p)*ab
def dh(c:aE):p:=(c 3:p)+(c 2:p)*ab
lemma G8(c:aE):f (a6 c) ≤ |c 0|+|c 1|:=by unfold a6;exact(_B (f ((c 0:p))+f ((c 1:p)*ab)) (gb _ _) (by simp[bx]))
lemma G9(c:aE):f (dh c) ≤ |c 2|+|c 3|:=by unfold dh;exact(_B (f ((c 3:p))+f ((c 2:p)*ab)) (eA _ _) (by simp[bx,gI]))
lemma Ha(c:aE):f (a6 c)+f (dh c) ≤ ∑C:s 4,|c C|:=by rw[lf];linarith[G8 c,G9 c]
def jB{I:Type*}[b9 I](a:d)(d9:I → b)(E z:I → p)(n:A):p:=∑k:I,(E k*W a (d9 k) n+z k*cp a (d9 k) n)
lemma Hb{I:Type*}[b9 I](a:d)(u:0<a)(d9:I → b)(E z:I → p)(h n:A)(G:List p)(ak:b)(de:0 ≤ ak)(c6:∀k,∀as∈G,f (W a (d9 k) h-as) ≤ ak):f (dm h G (jB a d9 E z) n) ≤ ∑k:I,(f (E k)*ak^(2*G.length)+(2*(G.length:b)*f (z k)*|(h:b)|/a*ak^(2*G.length-1))+f (z k)*ak^(2*G.length)*|(n:b)|/a):=by unfold jB;rw[Gz];exact(sc _ _).trans (ce λk _ ↦ GX a u (d9 k) h n (E k) (z k) G ak de (c6 k))
def mu(a:d)(i:b)(c:aE)(n:A):p:=a6 c*W a i n+dh c*cp a i n
def ev(a:d)(i:b)(c:aE)(n:A):p:=(mu a i c n+conj (mu a i c n))/2
lemma yC (a:d)(i:b)(c:aE)(n:A):ev a i c n=((mu a i c n).re:p):=by apply lc<;>simp[ev]
lemma Hd(a:d)(i:b)(c:aE)(n:A):conj (mu a i c n)=conj (a6 c)*W a (-i) n+conj (dh c)*cp a (-i) n:=by unfold mu;simp only[map_add,on,tz,Gr]
def ar(i:b)(g:Bool):b:=if g then i else-i
lemma Hf(a aT:d)(u:0<a)(c0:0<aT)(i:b):∃h:d,1 ≤ h∧h ≤ aT^2∧∀g:Bool,f (W a (ar i g) (h:A)-1)<2*r/aT:=by let bS:Bool → b:=λg ↦ ar i g/(2*r*a);rcases FE bS aT c0 with⟨h,sW,hhQ,happrox⟩;refine⟨h,sW,(by simpa[wK]using hhQ),λg ↦ (by rw[ty a u];have e3:(h:b)*ar i g/(2*r*a)=(h:b)*bS g:=by{simp only[bS];ring};simp only[qu];rw[e3];exact(_B (2*r*((1:b)/aT)) (_D (2*r*aY ((h:b)*bS g)) (FV _) (lg (happrox g) (by positivity))) (by ring)))⟩
def bi(c:aE)(g:Bool):p:=if g then a6 c/2 else conj (a6 c)/2
def aW(c:aE)(g:Bool):p:=if g then dh c/2 else conj (dh c)/2
lemma Hg(c:aE):∑g:Bool,(f (bi c g)+f (aW c g))=f (a6 c)+f (dh c):=by simp[bi,aW];ring
lemma yD(c:aE):∑g:Bool,(f (bi c g)+f (aW c g)) ≤ ∑C:s 4,|c C|:=by rw[Hg];exact Ha c
lemma tF(a:d)(i:b)(c:aE)(n:A):ev a i c n=jB a (ar i) (bi c) (aW c) n:=by unfold ev jB ar bi aW;rw[Hd];simp only[Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,mu];ring
lemma Hh(a:d)(i:b)(c:aE)(n:s (2*a+1)):ev a i c (eS a n)=ls a (ar i) (bi c) (aW c) n:=by rw[tF];unfold jB ls kG cp;apply bI rfl;intro g _;simp only[eS,C2,qu];push_cast;ring
lemma Hi(a:d)(u:0<a)(i:b)(c:aE)(h n:A)(G:List p)(ak:b)(de:0 ≤ ak)(c6:∀g:Bool,∀as∈G,f (W a (ar i g) h-as) ≤ ak):f (dm h G (ev a i c) n) ≤ ∑g:Bool,(f (bi c g)*ak^(2*G.length)+(2*(G.length:b)*f (aW c g)*|(h:b)|/a*ak^(2*G.length-1))+f (aW c g)*ak^(2*G.length)*|(n:b)|/a):=by rw[show ev a i c=jB a (ar i) (bi c) (aW c) by funext v;exact tF a i c v];exact Hb a u (ar i) (bi c) (aW c) h n G ak de c6
lemma Hj(a:d)(u:0<a)(i:b)(c:aE)(h n:A)(t:d)(ak:b)(de:0 ≤ ak)(c6:∀g:Bool,f (W a (ar i g) h-1) ≤ ak):|bh h (2*t) (λv ↦ (ev a i c v).re) n| ≤ ∑g:Bool,(f (bi c g)*ak^(2*t)+(2*(t:b)*f (aW c g)*|(h:b)|/a*ak^(2*t-1))+f (aW c g)*ak^(2*t)*|(n:b)|/a):=by rw[←yn];exact(ju _).trans (by simpa using Hi a u i c h n (cC t 1) ak de (λg as bO ↦ (by rcases List.mem_replicate.mp bO with⟨_,rfl⟩;exact c6 g)))
lemma Hk(a:d)(u:0<a)(i:b)(c:aE)(h n:A)(t:d)(ak:b)(de:0 ≤ ak)(cE:|(n:b)| ≤ a)(c6:∀g:Bool,f (W a (ar i g) h-1) ≤ ak):|bh h (2*t) (λv ↦ (ev a i c v).re) n| ≤ (∑C:s 4,|c C|)*(ak^(2*t)+2*(t:b)*|(h:b)|/a*ak^(2*t-1)):=by let aw:=ak^(2*t);let aU:=2*(t:b)*|(h:b)|/a*ak^(2*t-1);have bw:(0:b)<a:=by{exact_mod_cast u};have jY:0 ≤ aw:=by{dsimp[aw];positivity};have lu:0 ≤ aU:=by{dsimp[aU];positivity};have er:∀g:Bool,f (bi c g)*aw+(2*(t:b)*f (aW c g)*|(h:b)|/a*ak^(2*t-1))+f (aW c g)*aw*|(n:b)|/a ≤ (f (bi c g)+f (aW c g))*(aw+aU):=by{intro g;have tG:f (aW c g)*aw*|(n:b)|/(a:b) ≤ f (aW c g)*aw:=_P (dj (aF cE (aA (bg _) jY)) bw.le) (by field_simp);have Hl:2*(t:b)*f (aW c g)*|(h:b)|/(a:b)*ak^(2*t-1)=f (aW c g)*aU:=by{dsimp[aU];ring};rw[Hl];nlinarith[bg (bi c g),bg (aW c g)]};exact(_Q (_B (∑g:Bool,(f (bi c g)+f (aW c g))*(aw+aU)) (_C (∑g:Bool,(f (bi c g)*aw+(2*(t:b)*f (aW c g)*|(h:b)|/a*ak^(2*t-1))+f (aW c g)*aw*|(n:b)|/a)) (by simpa[aw]using Hj a u i c h n t ak de c6) (ce λg _ ↦ er g)) (by rw[h2])) (bX (yD c) (fJ jY lu)))
lemma yF1(a:d)(i:b)(c:aE)(v t h0:d):let α:=W a (-i) (h0:A);let E':=dF a i (v:A) (bi c true) (aW c true) (cC t 1);let z':=aW c true*cG a i (v:A) (cC t 1);cM (h0:A) α (dm (v:A) (cC t 1) (ev a i c))=λn ↦ (E'*(W a i (h0:A)-α)^2+z'*((2:p)*(((h0:b)/a:b):p)*W a i (h0:A)*(W a i (h0:A)-α)))*W a i n+(z'*(W a i (h0:A)-α)^2)*cp a i n:=by intro α E' z';have h1:ev a i c=λn ↦ (bi c true*W a i n+aW c true*cp a i n)+(bi c false*W a (-i) n+aW c false*cp a (-i) n):=by{funext n;rw[tF];simp[jB,ar]};rw[Gx,h1];have h2:cM (h0:A) α (λn ↦ (bi c true*W a i n+aW c true*cp a i n)+(bi c false*W a (-i) n+aW c false*cp a (-i) n))=cM (h0:A) α (λn ↦ bi c true*W a i n+aW c true*cp a i n):=by{funext n;rw[Gt,GP a (-i) (h0:A) n,gL]};rw[h2,←Gx,yx];funext n;simpa[E',z']using yu a i (h0:A) α n E' z'
lemma yH(a:d)(u:0<a)(aJ i:b)(a1:bz a aJ i)(g o:Bool)(eD:g≠o):aJ/a ≤ aY ((ar i g-ar i o)/(2*r*a)):=by have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have h1:=a1 1 (by omega) (by omega);simp only[nd,Y6]at h1;cases g<;>cases o<;>simp_all[ar];{rw[show(-i-i)/(2*r*a)=-(i/(r*a))by field_simp[c3,eb];ring,th];exact h1.le};{rw[show(i+i)/(2*r*a)=i/(r*a)by field_simp[c3,eb];ring];exact h1.le}
lemma Hr(a t:d)(u:0<a)(eg:t ≤ 2)(i:b)(g o:Bool)(a7:b)(cT:0<a7)(dw:a7 ≤ aY ((ar i g-ar i o)/(2*r*a))):f (d2 a t (ar i g-ar i o)) ≤ 6/(4*a7):=by have iL:4*a7 ≤ f (W a (ar i g) 1-W a (ar i o) 1):=_Q (by simpa only[Int.cast_one,Y6]using aF dw ((by norm_num):(0:b) ≤ 4)) (ye a u (ar i o) (ar i g) 1);rw[←GI a (ar i o) (ar i g) 1]at iL;exact oX a t u eg (ar i g-ar i o) (4*a7) (ec (by norm_num) cT) iL
lemma yI(a t:d)(u:0<a)(eg:t ≤ 2)(aJ i:b)(a1:bz a aJ i)(g o:Bool)(eD:g≠o)(cT:0<aJ/a):f (d2 a t (ar i g-ar i o)) ≤ 6/(4*(aJ/a)):=Hr a t u eg i g o (aJ/a) cT (yH a u aJ i a1 g o eD)
def eT (v:d)(a7:b):b:=4*min (1/64) ((v:b)*a7/8000)
lemma Hs1(a:d)(u:0<a)(i:b)(v:d)(bD:800 ≤ v)(a7:b)(cT:0<a7)(dw:a7 ≤ aY ((i- -i)/(2*r*a))):∃h0:d,1 ≤ h0∧h0<v∧eT v a7 ≤ f (W a i (h0:A)-W a (-i) (h0:A)):=by let j:b:=(i- -i)/(2*r*a);rcases FP v j bD (cT.trans_le dw)with⟨h,hk,ef⟩;refine⟨h,(sd.mp hk).1,(sd.mp hk).2,?_⟩;have hq:eT v a7 ≤ 4*qU v j:=by{unfold eT qU;gcongr};have hj:((h:A):b)*(i- -i)/(2*r*a)=(h:b)*j:=by{dsimp[j];push_cast;ring};exact hq.trans ((aF ef (by norm_num)).trans (by have hy:=ye a u (-i) i (h:A);rwa[hj]at hy))
lemma q0{I:Type*}[b9 I](y:I → p):(∑F,y F).re=∑F,(y F).re:=su Ds y ed
lemma Hv{I:Type*}[b9 I](a:d)(d9:I → b)(E z:I → p)(n:s (2*a+1)):a3 (ls a d9 E z n)=∑g:I,∑o:I,(kG a (d9 g) (E g) (z g) n*conj (kG a (d9 o) (E o) (z o) n)).re:=by have bZ:ls a d9 E z n*conj (ls a d9 E z n)=∑g:I,∑o:I,kG a (d9 g) (E g) (z g) n*conj (kG a (d9 o) (E o) (z o) n):=by{unfold ls;rw[su,h2];apply bI rfl;intro g _;rw[cX]};rw[Complex.mul_conj]at bZ;simpa only[hy,q0]using co xn bZ
lemma Hw{I:Type*}[b9 I](a:d)(d9:I → b)(E z:I → p):∑n:s (2*a+1),a3 (ls a d9 E z n)=∑g:I,∑o:I,(c5 a (d9 o) (d9 g) (E g) (z g) (E o) (z o)).re:=by simp_rw[Hv];rw[qe];apply bI rfl;intro g _;rw[qe];apply bI rfl;intro o _;unfold c5;exact(q0 _).symm
lemma Hx(br:d):6*(∑v∈aG br,(v:b)^2)=(br:b)*((br:b)-1)*(2*(br:b)-1):=by induction br with|zero=>simp|succ br bk=>rw[wV,mul_add,bk];push_cast;ring
lemma yJ(br:d):2*(∑v∈aG br,(v:b))=(br:b)*((br:b)-1):=by induction br with|zero=>simp|succ br bk=>rw[wV,mul_add,bk];push_cast;ring
lemma Hy(a:d)(u:0<a):∑v∈aG (2*a+1),(((v:b)-a)/a)=0:=by have bc:=yJ (2*a+1);have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};rw[←m7];simp_rw[qi,iA];simp only[h4,Finset.card_range];push_cast at bc ⊢;field_simp;nlinarith
lemma Hz(a:d)(u:0<a):∑v∈aG (2*a+1),(((v:b)-a)/a)^2=(2*a+1:b)*(a+1)/(3*a):=by have bc:=yJ (2*a+1);have dT:=Hx (2*a+1);have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};simp_rw[g8,sub_sq];rw[←m7];rw[show∑v∈aG (2*a+1),((v:b)^2-2*(v:b)*a+(a:b)^2)=(∑v∈aG (2*a+1),(v:b)^2)-2*(a:b)*(∑v∈aG (2*a+1),(v:b))+(2*a+1:b)*(a:b)^2 by rw[gH,qi];simp only[iA,Finset.card_range,h4];rw[show(∑v∈aG (2*a+1),2*(v:b)*a)=2*(a:b)*(∑v∈aG (2*a+1),(v:b))by rw[cX];apply bI rfl;intro v _;ring];push_cast;ring];push_cast at bc dT ⊢;field_simp;nlinarith
lemma tJ(a t:d):d2 a t 0=((∑v∈aG (2*a+1),((((v:b)-a)/a)^t:b)):b):=by unfold d2 W;rw[VN];push_cast;apply bI rfl;intro v bD;simp only[CX]at bD;simp[bD]
lemma yK(a:d)(u:0<a)(e:b)(E z:p):(c5 a e e E z E z).re=(2*a+1:b)*a3 E+((2*a+1:b)*(a+1)/(3*a))*a3 z:=by rw[yt];simp only[na];rw[tJ,tJ,tJ,show(∑v∈aG (2*a+1),((((v:b)-a)/a)^0:b))=(2*a+1:b)by simp,show(∑v∈aG (2*a+1),((((v:b)-a)/a)^1:b))=0 by simpa using Hy a u,Hz a u];simp only[la,dC,CQ,CR,hy,iz,Y3,g7,gL,gq];ring
lemma o0(c:aE):a3 (a6 c)+a3 (dh c)=bn c:=by unfold a6 dh bn;rw[lf];simp[gq,dC,fW];ring
lemma HA(c:aE):∑g:Bool,a3 (bi c g)=a3 (a6 c)/2:=by simp[bi,gq];ring
lemma HB(c:aE):∑g:Bool,a3 (aW c g)=a3 (dh c)/2:=by simp[aW,gq];ring
lemma yL(a:d)(u:0<a)(i:b)(c:aE):∑g:Bool,(c5 a (ar i g) (ar i g) (bi c g) (aW c g) (bi c g) (aW c g)).re=((2*a+1:b)/2)*a3 (a6 c)+((2*a+1:b)*(a+1)/(6*a))*a3 (dh c):=by simp_rw[yK a u];rw[gH,←cX,←cX,HA,HB];ring
lemma HC (a:d)(u:0<a)(i:b)(c:aE):((2*a+1:b)/6)*bn c ≤ ∑g:Bool,(c5 a (ar i g) (ar i g) (bi c g) (aW c g) (bi c g) (aW c g)).re:=by rw[yL a u i c,←o0];have bw:(0:b)<a:=by{exact_mod_cast u};have gx:(2*a+1:b)/6 ≤ (2*a+1:b)/2:=by{linarith[show(0:b) ≤ 2*a+1 by positivity]};have dD:(2*a+1:b)/6 ≤ (2*a+1:b)*(a+1)/(6*a):=(div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith);rw[mul_add];exact bE (bX gx (ko _)) (bX dD (ko _))
lemma yM{I:Type*}[b9 I][Y1 I](aQ:I → b)(gT:∀g,0 ≤ aQ g):(∑g:I,∑o∈(ed.erase g),aQ g*aQ o) ≤ (∑g:I,aQ g)^2:=by exact(_B (∑g:I,∑o:I,aQ g*aQ o) (ce λg _ ↦ i4 (Finset.erase_subset g ed) (λo _ _ ↦ aA (gT g) (gT o))) (by simp_rw[←cX,←h2];ring))
lemma yN{I:Type*}[b9 I][Y1 I](y:I → I → b):(∑g:I,∑o:I,y g o)=(∑g:I,y g g)+∑g:I,∑o∈(ed.erase g),y g o:=by rw[←gH];apply bI rfl;intro g _;rw[gI];exact(Finset.sum_erase_add (s:=ed) (f:=λo ↦ y g o) (h1 g)).symm
lemma HD{I:Type*}[b9 I](y:I → I → b)(aQ:I → b)(bJ:b)(eK:0 ≤ bJ)(gT:∀g,0 ≤ aQ g)(dG:∀g o,g≠o → -bJ*aQ g*aQ o ≤ y g o):(∑g:I,y g g)-bJ*(∑g:I,aQ g)^2 ≤ ∑g:I,∑o:I,y g o:=by (classical let o1:=∑g:I,∑o∈(ed.erase g),aQ g*aQ o;have hD:-bJ*(∑g:I,aQ g)^2 ≤ -bJ*o1:=mul_le_mul_of_nonpos_left (yM aQ gT) (Y8.mpr eK);have cb:-bJ*o1=∑g:I,∑o∈(ed.erase g),-bJ*aQ g*aQ o:=by{dsimp[o1];rw[cX];apply bI rfl;intro g _;rw[cX];apply bI rfl;intro o _;ring};have hc:(∑g:I,∑o∈(ed.erase g),-bJ*aQ g*aQ o) ≤ ∑g:I,∑o∈(ed.erase g),y g o:=ce λg _ ↦ ce λo aC ↦ dG g o (VO aC).symm;rw[yN];linarith)
lemma yO(c:aE):(∑g:Bool,(f (bi c g)+f (aW c g)))^2 ≤ 16*bn c:=by have W0:(∑g:Bool,(f (bi c g)+f (aW c g))) ≤ 4*f (fB c):=(yD c).trans (tw c);have dT:(∑g:Bool,(f (bi c g)+f (aW c g)))^2 ≤ (4*f (fB c))^2:=eP (k7 λg _ ↦ fJ (bg _) (bg _)) W0 2;exact(_P dT (by rw[oS];ring))
lemma HE(a:d)(u:0<a)(aJ i:b)(a1:bz a aJ i)(gl:0<aJ/a)(c:aE)(g o:Bool)(eD:g≠o):-(6/(4*(aJ/a)))*(f (bi c g)+f (aW c g))*(f (bi c o)+f (aW c o)) ≤ (c5 a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o)).re:=by have bY:=ns a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o) (6/(4*(aJ/a))) (by positivity) (λt ↦ yI a t u (by omega) aJ i a1 g o eD gl);exact(_Q (_O (by ring) (i7 bY)) (abs_le.mp (ju _)).1)
lemma HF(c:aE):a3 (dh c) ≤ bn c:=by linarith[o0 c,ko (a6 c)]
lemma HG(c:aE)(C:s 4):(c C)^2 ≤ bn c:=qs (s:=ed) (λK _ ↦ a5 (c K)) (h1 C)
lemma HH(c:aE)(aq:bn c=1):(∑C:s 4,|c C|) ≤ 4:=by exact(_B (∑_c:s 4,(1:b)) (ce λC _ ↦ (by have eH:=HG c C;rw[aq]at eH;nlinarith[fI (c C),cB (c C)])) (by simp))
lemma HL(c:aE):bn c/2 ≤ a3 (a6 c)∨bn c/2 ≤ a3 (dh c):=by by_contra h;push Not at h;linarith[o0 c]
lemma HM(c:aE):f (bi c true)^2=a3 (a6 c)/4:=by rw[nf];simp[bi,gq];ring
lemma yP(c:aE):f (aW c true)^2=a3 (dh c)/4:=by rw[nf];simp[aW,gq];ring
lemma HN(c:aE)(aq:bn c=1):f (aW c true) ≤ 1/2:=by have dD:=HF c;rw[aq]at dD;nlinarith[yP c,bg (aW c true)]
lemma HO(c:aE)(aq:bn c=1)(fQ:bn c/2 ≤ a3 (a6 c)):O (1/8) ≤ f (bi c true):=by have dT:1/8 ≤ f (bi c true)^2:=by{rw[HM];rw[aq]at fQ;linarith};have:=fA ((by norm_num):(0:b) ≤ 1/8);nlinarith[e2 (1/8:b),bg (bi c true)]
lemma HP(a:d)(i:b)(c:aE)(n:s (2*a+1)):bL a i c n=(mu a i c (eS a n)).re:=by unfold bL ep mu a6 dh;rw[lf];simp[oZ,cp,dC,fW];ring_nf
lemma yQ(a:d)(i:b)(c:aE)(n:s (2*a+1)):(bL a i c n:p)=ev a i c (eS a n):=by rw[yC,HP]
def cN(a:d)(i:b)(c:aE)(e:b)(n:A):b:=e*(ev a i c n).re/r
lemma yR(a:d)(i:b)(c:aE)(e:b)(n:s (2*a+1)):cN a i c e (eS a n)=e*bL a i c n/r:=by unfold cN;rw[←yQ];simp
lemma HQ(a ap:d)(i:b)(c:aE)(e g:b)(gU:0<ap)(dP:ap*((kC a i c e g).card+1) ≤ 2*a+1):∃x:d,x+ap ≤ 2*a+1∧∀k:d,k<ap → |be (cN a i c e (((x+k:d):A)-(a:A)))| ≤ g:=by rcases FX a ap i c e g gU dP with⟨x,aH,cq⟩;refine⟨x,aH,λk a0 ↦ (by let n:s (2*a+1):=⟨x+k,st (wX a0 x) aH⟩;have oO:eS a n=((x+k:d):A)-a:=by{simp[eS,n]};rw[←oO,yR];exact cq k a0 n rfl)⟩
lemma HR(a ap:d)(i:b)(c:aE)(e g aw:b)(gU:0<ap)(aP:0<g)(hG:dz a i c e ≤ aw)(dP:(ap:b)*(aw/g^2+1) ≤ 2*a+1):∃x:d,x+ap ≤ 2*a+1∧∀k:d,k<ap → |be (cN a i c e (((x+k:d):A)-(a:A)))| ≤ g:=by have fY:((kC a i c e g).card:b) ≤ aw/g^2:=(fz (ks aP)).2 ((FW a i c e g aP.le).trans hG);have HT:ap*((kC a i c e g).card+1) ≤ 2*a+1:=by{have h1:((ap*((kC a i c e g).card+1):d):b) ≤ ((2*a+1:d):b):=by{push_cast;exact(aF (bE fY ez) (cu ap)).trans dP};exact_mod_cast h1};exact HQ a ap i c e g gU HT
lemma HU(a ap x:d)(i:b)(c:aE)(e:b)(aH:x+ap ≤ 2*a+1):∑k∈aG ap,be (cN a i c e (((x+k:d):A)-(a:A)))^2 ≤ dz a i c e:=by let eU:s ap → s (2*a+1):=λk ↦ ⟨x+k,(by omega)⟩;have HV:ox eU:=λk Q wr ↦ ol (by simpa[eU]using co Fin.val wr);have er:∀k:s ap,be (cN a i c e (((x+(k:d):d):A)-(a:A)))^2=aY (e*bL a i c (eU k)/r)^2:=λk ↦ (by have HW:eS a (eU k)=(((x+(k:d):d):A)-(a:A)):=by{simp[eS,eU]};have dH:=yR a i c e (eU k);rw[HW]at dH;rw[←dH];simp[aY,fI]);have HX:∑k:s ap,be (cN a i c e (((x+(k:d):d):A)-(a:A)))^2 ≤ ∑n:s (2*a+1),aY (e*bL a i c n/r)^2:=_A (∑n∈(ed:Finset (s ap)).image eU,aY (e*bL a i c n/r)^2) (_A (∑k:s ap,aY (e*bL a i c (eU k)/r)^2) (bI rfl λk _ ↦ er k) (by rw[qh];intro k _ Q _ wr;exact HV wr)) (i4 (CY _) λ_ _ _ ↦ by positivity);rw[←Fin.sum_univ_eq_sum_range];simpa[dz]using HX
lemma HY(a:d)(u:0<a)(i:b)(c:aE)(e:b)(h n:A)(t:d)(ak:b)(de:0 ≤ ak)(cE:|(n:b)| ≤ a)(c6:∀g:Bool,f (W a (ar i g) h-1) ≤ ak):|bh h (2*t) (cN a i c e) n| ≤ (|e|/r)*((∑C:s 4,|c C|)*(ak^(2*t)+2*(t:b)*|(h:b)|/a*ak^(2*t-1))):=by have mr:cN a i c e=λv ↦ (e/r)*(ev a i c v).re:=by{funext v;unfold cN;ring};rw[mr,xV,du,dQ,b6 ct];exact aF (Hk a u i c h n t ak de cE c6) (by positivity)
lemma HZ(a:d)(u:0<a)(i:b)(c:aE)(e:b)(ai t:d)(ak:b)(de:0 ≤ ak)(c6:∀o:Bool,f (W a (ar i o) (ai:A)-1) ≤ ak)(x ap:d)(aH:x+ap ≤ 2*a+1)(g:b)(cq:∀k:d,k<ap → |be (cN a i c e (((x+k:d):A)-(a:A)))| ≤ g)(Q:d)(ff:Q+2*t*ai<ap)(bN:(|e|/r)*((∑C:s 4,|c C|)*(ak^(2*t)+2*(t:b)*(ai:b)/a*ak^(2*t-1)))+(2:b)^(2*t)*g<1):bh (ai:A) (2*t) (cN a i c e) (((x+Q:d):A)-(a:A))=bh (ai:A) (2*t) (λj ↦ be (cN a i c e j)) (((x+Q:d):A)-(a:A)):=by let n:A:=((x+Q:d):A)-(a:A);have cE:|(n:b)| ≤ a:=by{rw[gJ];have W2:(x:b)+(Q:b) ≤ 2*(a:b):=by{exact_mod_cast(show x+Q ≤ 2*a by omega)};simp only[n,C2,qu,kr,CZ];constructor<;>linarith[(cu x:(0:b) ≤ x),(cu Q:(0:b) ≤ Q)]};have tM:|bh (ai:A) (2*t) (λj ↦ be (cN a i c e j)) n| ≤ (2:b)^(2*t)*g:=Fs (ai:A) (2*t) _ g n λk a0 ↦ (by rw[show n+(k:A)*(ai:A)=(((x+(Q+k*ai):d):A)-(a:A))by dsimp[n];ring];exact cq (Q+k*ai) (by have:=om ai a0;omega));have q1:=HY a u i c e (ai:A) n t ak de cE c6;have hai0:(0:b) ≤ ((ai:A):b):=by{exact_mod_cast Nat.zero_le ai};rw[bv hai0]at q1;exact FA (ai:A) (2*t) (cN a i c e) n _ _ q1 tM bN
lemma H4(a:d)(u:0<a)(i:b)(c:aE)(e:b)(ai ad t:d)(ak:b)(de:0 ≤ ak)(c6:∀o:Bool,f (W a (ar i o) (ai:A)-1) ≤ ak)(x ap:d)(aH:x+ap ≤ 2*a+1)(g:b)(cq:∀k:d,k<ap → |be (cN a i c e (((x+k:d):A)-(a:A)))| ≤ g)(Q:d)(ff:Q+2*t*(ad+1)*ai<ap)(bN:(|e|/r)*((∑C:s 4,|c C|)*(ak^(2*t)+2*(t:b)*(ai:b)/a*ak^(2*t-1)))+(2:b)^(2*t)*g<1):bh (((ad:d)*ai:d):A) (2*t) (cN a i c e) (((x+Q:d):A)-(a:A))=bh (((ad:d)*ai:d):A) (2*t) (λj ↦ be (cN a i c e j)) (((x+Q:d):A)-(a:A)):=by let n:A:=((x+Q:d):A)-(a:A);have qW:=Fr (ai:A) ad (2*t) (cN a i c e) n λaQ gT ↦ (by have H5:(Q+aQ*ai)+2*t*ai<ap:=by{have:=om ai gT;have mb:2*t*(ad+1)*ai=(2*t)*ad*ai+2*t*ai:=by{ring};omega};convert HZ a u i c e ai t ak de c6 x ap aH g cq (Q+aQ*ai) H5 bN using 1<;>dsimp[n]<;>ring_nf);convert qW using 1<;>dsimp[n]
lemma H6(a:d)(i:b)(c:aE)(e:b)(aR:e≠0)(h n:A)(t:d)(m1:bh h (2*t) (cN a i c e) n=bh h (2*t) (λv ↦ be (cN a i c e v)) n):f (dm h (cC t 1) (ev a i c) n)=r/|e| *|bh h (2*t) (λv ↦ be (cN a i c e v)) n|:=by have o3:=congrFun (Gw h t (ev a i c) λv ↦ (by simp[yC])) n;have mr:cN a i c e=λv ↦ (e/r)*(ev a i c v).re:=by{funext v;unfold cN;ring};have dH:bh h (2*t) (cN a i c e) n=(e/r)*bh h (2*t) (λv ↦ (ev a i c v).re) n:=by{rw[mr];exact xV h (2*t) (e/r) _ n};have ie:=co abs m1;rw[dH,du,dQ,b6 ct]at ie;have lv:0< |e|:=abs_pos.2 aR;have o4:|bh h (2*t) (λv ↦ (ev a i c v).re) n|=r/|e| *|bh h (2*t) (λv ↦ be (cN a i c e v)) n|:=_A (|bh h (2*t) (λv ↦ be (cN a i c e v)) n|/(|e|/r)) ((eq_div_iff (m8 (gr lv ct))).2 (by rw[dq];exact ie)) (by field_simp);rw[o3];simpa using o4
lemma H8(a:d)(i:b)(c:aE)(e:b)(aR:e≠0)(ai ad t:d)(x ap:d)(aH:x+ap ≤ 2*a+1)(dP:2*t*(ad+1)*ai<ap)(m1:∀Q:d,Q+2*t*(ad+1)*ai<ap → bh (((ad:d)*ai:d):A) (2*t) (cN a i c e) (((x+Q:d):A)-(a:A))=bh (((ad:d)*ai:d):A) (2*t) (λj ↦ be (cN a i c e j)) (((x+Q:d):A)-(a:A))):∑Q∈aG (ap-2*t*(ad+1)*ai),f (dm ((ad*ai:d):A) (cC t 1) (ev a i c) (((x+Q:d):A)-(a:A)))^2 ≤ (r/|e|)^2*(4:b)^(2*t)*dz a i c e:=by let y:A → b:=λj ↦ be (cN a i c e j);let n:A:=(x:A)-(a:A);let v:d:=ad*ai;let dI:d:=ap-2*t*(ad+1)*ai;let ah:d:=ap-2*t*v;have ei:(2*t)*(ad*ai) ≤ (2*t)*((ad+1)*ai):=wW (2*t) (om ai (Nat.le_succ ad));have H9:2*t*v ≤ ap:=ei.trans (by simpa[v,wZ]using Nat.le_of_lt dP);have W4:dI ≤ ah:=Nat.sub_le_sub_left (by simpa[wZ]using ei) ap;have e6:∀Q∈aG dI,f (dm (v:A) (cC t 1) (ev a i c) (((x+Q:d):A)-(a:A)))^2=(r/|e|)^2*(bh (v:A) (2*t) y (n+Q))^2:=by{intro Q ff;have Ia:Q+2*t*(ad+1)*ai<ap:=by{have:=Finset.mem_range.mp ff;dsimp[dI]at this;omega};have bM:=H6 a i c e aR (v:A) (((x+Q:d):A)-(a:A)) t (by simpa[v]using m1 Q Ia);have oO:(((x+Q:d):A)-(a:A))=n+Q:=by{dsimp[n];ring};rw[oO]at bM ⊢;dsimp[y];rw[bM,Y7,fI]};exact(_C ((r/|e|)^2*((4:b)^(2*t)*∑k∈aG ap,(y (n+k))^2)) (_C ((r/|e|)^2*∑Q∈aG ah,(bh (v:A) (2*t) y (n+Q))^2) (_A ((r/|e|)^2*∑Q∈aG dI,(bh (v:A) (2*t) y (n+Q))^2) (by dsimp[dI,v];rw[cX];exact bI rfl e6) (by gcongr)) (by gcongr;simpa[ah]using Ft v (2*t) ap y n H9)) (by have bc:∑k∈aG ap,(y (n+k))^2 ≤ dz a i c e:=by{convert HU a ap x i c e aH using 1;simp[y,n];ring_nf};simpa only[dt]using aF bc (aA (a5 _) (fX (by norm_num) _))))
lemma Ir(a:d)(i:b)(c:aE)(n:s (2*a+1)):(bL a i c n)^2=a3 (ev a i c (eS a n)):=by rw[←yQ];simp[gq,jU]
lemma tQ(a:d)(i:b)(c:aE):∑n:s (2*a+1),(bL a i c n)^2=∑g:Bool,∑o:Bool,(c5 a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o)).re:=_O (_A (∑n:s (2*a+1),a3 (ev a i c (eS a n))) (bI rfl λn _ ↦ Ir a i c n) (bI rfl λn _ ↦ by rw[Hh])) (Hw a (ar i) (bi c) (aW c))
lemma Is (a:d)(u:0<a)(aJ i:b)(a1:bz a aJ i)(gl:0<aJ/a)(c:aE):(((2*a+1:b)/6)-(6/(4*(aJ/a)))*16)*bn c ≤ ∑n:s (2*a+1),(bL a i c n)^2:=by let y:Bool → Bool → b:=λg o ↦ (c5 a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o)).re;let aQ:Bool → b:=λg ↦ f (bi c g)+f (aW c g);let bJ:b:=6/(4*(aJ/a));have eK:0 ≤ bJ:=by{dsimp[bJ];positivity};have kx:=HD y aQ bJ eK (λ_ ↦ fJ (bg _) (bg _)) (λg o eD ↦ by simpa[bJ,aQ,y]using HE a u aJ i a1 gl c g o eD);have yT:=sub_le_sub (HC a u i c) (aF (yO c) eK);rw[tQ];exact(_Q (_O (by ring) yT) kx)
def nv(a an t:d)(U aO:b):b:=(an:b)*((an:b)/a)^2*((1/8:b)*(U^(2*t))^2*(aO^2)^2)
def nw(an t:d)(U aO:b):b:=(an:b)*((O (1/8:b)*U^(2*t)*aO^2)/2)^2
def nx(e aw:b)(t:d):b:=72*((r/|e|)^2*(4:b)^(2*t)*aw)
def ny(e aw b0:b)(t:d):b:=(2+4*(b0+1)^2)*36*((r/|e|)^2*(4:b)^(2*t)*aw)
def cO:d:=2000
def fv:b:=1/16
def cc:b:=99/100
def d4:b:=1/1000
def gz:b:=3/1000
def bP:b:=20
def gA:b:=1/2000000
def hJ:b:=1/1000
def dV:b:=1/40
def dW:b:=15/16-gA
def f2:b:=15/16-hJ
def w(a:d)(bV:b):b:=(a:b)^bV
lemma bj(a:d)(bV:b):0 ≤ w a bV:=by unfold w;positivity
lemma cn{a:d}(u:0<a)(bV:b):0<w a bV:=by unfold w;positivity
lemma cH{a:d}(u:0<a)(bV b7:b):w a (bV+b7)=w a bV*w a b7:=ng (by exact_mod_cast u) bV b7
lemma o5{a:d}(u:0<a)(bV b7:b):w a (bV*b7)=(w a bV)^b7:=Real.rpow_mul (by exact_mod_cast u.le) bV b7
lemma dK{a:d}(u:0<a)(bV:b)(t:d):(w a bV)^t=w a (bV*t):=by simpa only[lh]using(o5 u bV (t:b)).symm
lemma yW{a:d}(u:0<a)(N bV:b)(t:d):(N/w a bV)^t=N^t*w a (-(bV*t)):=by rw[g8,dK u];unfold w;rw[iC (by exact_mod_cast u.le)];ring
lemma gj{bV:b}(kQ:0<bV):aa (λa:d ↦ w a bV) J J:=(tendsto_rpow_atTop kQ).comp gK
lemma iO(N bV b7:b)(Ug:bV<b7):∀ᶠa:d in J,N*w a bV ≤ w a b7:=by filter_upwards[ba,(gj (sub_pos.mpr Ug)).eventually (Zi N)]with a u UB;exact(_P (_P (_O (by ring) (aF UB (bj a bV))) ((cH u bV (b7-bV)).symm)) (by ring_nf))
lemma tV(a:d)(bV:b):((⌊w a bV⌋₊:d):b) ≤ w a bV:=jS (bj a bV)
lemma tW{bV:b}(kQ:0<bV):∀ᶠa:d in J,w a bV/2 ≤ ((⌊w a bV⌋₊:d):b):=by filter_upwards[(gj kQ).eventually (Zi (2:b))]with a u;linarith[l3 (w a bV)]
lemma IE(N:b)(a:d)(bV:b):N*w a bV ≤ ((⌈N*w a bV⌉₊:d):b):=Nat.le_ceil _
lemma IF(N bV:b)(dy:0<N)(kQ:0<bV):∀ᶠa:d in J,((⌈N*w a bV⌉₊:d):b) ≤ 2*N*w a bV:=by filter_upwards[((gj kQ).const_mul_atTop dy).eventually (Zi (1:b))]with a u;exact(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
def am(a:d):b:=w a fv
def dn(a:d):b:=w a (-gA)
def c7(a:d):b:=w a d4
def ig(a:d):b:=w a (-gz)
def bK(a:d):d:=⌊w a dV⌋₊
def eL(a:d):d:=⌈4000*w a dW⌉₊
def dr(a:d):d:=⌊w a f2⌋₊
def je(a:d):d:=⌊w a cc⌋₊
def d5(a:d):d:=⌊w a cc/10⌋₊
def gk(a:d):b:=20*w a (1-cc)
lemma II:aa c7 J J:=gj ((by norm_num[d4]):(0:b)<d4)
lemma IP:∀ᶠa:d in J,0<a∧0<bK a∧800 ≤ eL a∧800 ≤ dr a∧0<je a∧0<d5 a∧0<dn a∧dn a<1/16∧0< ig a∧0<c7 a∧0 ≤ gk a:=by have c0:=(tendsto_nat_floor_atTop.comp (gj ((by norm_num[dV]):(0:b)<dV))).eventually (Zj 0);have ej:=(tendsto_nat_ceil_atTop.comp ((gj ((by norm_num[dW,gA]):(0:b)<dW)).const_mul_atTop ((by norm_num):(0:b)<4000))).eventually (Zi 800);have bD:=(tendsto_nat_floor_atTop.comp (gj ((by norm_num[f2,hJ]):(0:b)<f2))).eventually (Zi 800);have gU:=(tendsto_nat_floor_atTop.comp (gj ((by norm_num[cc]):(0:b)<cc))).eventually (Zj 0);have e9:=(tendsto_nat_floor_atTop.comp (by simpa[dR]using Tendsto.atTop_mul_const ((by norm_num):(0:b)<1/10) (gj ((by norm_num[cc]):(0:b)<cc)))).eventually (Zj 0);have gB:=((tendsto_rpow_neg_atTop ((by norm_num[gA]):(0:b)<gA)).comp gK).eventually (b1 ((by norm_num):(0:b)<1/16));filter_upwards[ba,c0,ej,bD,gU,e9,gB]with a u UC UD vW UE UF UG;exact⟨u,UC,UD,vW,UE,UF,cn u _,UG,cn u _,cn u _,aA (by norm_num) (bj a _)⟩
lemma y1:∀ᶠa:d in J,w a cc/20 ≤ (d5 a:b):=by filter_upwards[(gj ((by norm_num[cc]):(0:b)<cc)).eventually (Zi (20:b))]with a u;have:=l3 (w a cc/10);change w a cc/20 ≤ ((⌊w a cc/10⌋₊:d):b);linarith
lemma y2:∀ᶠa:d in J,(eL a:b) ≤ 8000*w a dW:=by filter_upwards[IF 4000 dW (by norm_num) (by norm_num[dW,gA])]with a u;change((⌈4000*w a dW⌉₊:d):b) ≤ 8000*w a dW;norm_num at u ⊢;exact u
lemma tX{a:d}(u:0<a):((bK a^2:d):b) ≤ w a (1/20):=by have cZ:((bK a^2:d):b) ≤ (w a dV)^2:=by{push_cast;exact eP (by positivity) (tV a dV) 2};exact cZ.trans_eq (by rw[dK u];congr 1;norm_num[dV])
lemma IV{a:d}(u:0<a):bK a^2 ≤ ee (am a)+1:=by have h7:((bK a^2:d):b) ≤ am a:=(tX u).trans (op (by exact_mod_cast u) (by norm_num[fv]));exact(Nat.le_floor h7).trans (Nat.le_succ _)
lemma y3(v:d){a7:b}(cT:0 ≤ a7):0 ≤ eT v a7:=aA (by norm_num) (le_min (by norm_num) (cj (aA (cu _) cT) (by norm_num)))
lemma IZ{a:d}(u:0<a):4000*dn a/eL a ≤ am a/a:=by have bw:(0:b)<a:=by{exact_mod_cast u};have y5:4000*w a dW ≤ (eL a:b):=IE 4000 a dW;exact(_B (w a (fv-1)) (_B (w a (-gA-dW)) (_B (4000*w a (-gA)/(4000*w a dW)) (oq (aA (by norm_num) (bj a _)) (ec (by norm_num) (cn u dW)) y5) (by rw[show 4000*w a (-gA)/(4000*w a dW)=w a (-gA)/w a dW by field_simp];exact(kt bw (-gA) dW).symm)) (by congr 1;norm_num[dW,fv,gA])) (by unfold am w;simpa using kt bw fv 1))
lemma I0:∀ᶠa:d in J,2*d5 a+2*dr a+2*cO*(eL a*bK a^2) ≤ je a:=by filter_upwards[ba,tW ((by norm_num[cc]):(0:b)<cc),y2,iO 40 f2 cc (by norm_num[f2,hJ,cc]),iO 640000000 (dW+1/20) cc (by norm_num[dW,gA,cc])]with a u UH ws UI UJ;let X:=w a cc;have e9:(d5 a:b) ≤ X/10:=jS (cj (bj a cc) (by norm_num));have kL:(dr a:b) ≤ w a f2:=tV a f2;have o8:(bK a:b)^2 ≤ w a (1/20):=by{simpa only[k8]using tX u};have tY:(eL a:b)*(bK a:b)^2 ≤ 8000*w a (dW+1/20):=_B ((8000*w a dW)*w a (1/20)) (ea ws o8 (fX (cu _) _) (aA (by norm_num) (bj a dW))) (by rw[cH u];ring);have h7:((2*d5 a+2*dr a+2*cO*(eL a*bK a^2):d):b) ≤ (je a:b):=by{unfold je cO;push_cast;linarith[UH]};exact_mod_cast h7
lemma I9:∀ᶠa:d in J,(a:b) ≤ gk a*d5 a:=by filter_upwards[ba,y1]with a u r6;exact(_A ((20*w a (1-cc))*(w a cc/20)) (_A (w a 1) (by simp[w]) (by symm;rw[show(1:b)=(1-cc)+cc by ring,cH u];ring)) (by unfold gk;exact aF r6 (aA (by norm_num) (bj a _))))
lemma Jc:∀ᶠa:d in J,(je a:b)*(c7 a/ig a^2+1) ≤ 2*a+1:=by filter_upwards[ba,iO 2 (cc+d4+2*gz) 1 (by norm_num[cc,d4,gz]),iO 2 cc 1 (by norm_num[cc])]with a u Y8 Y9;have bw:(0:b)<a:=by{exact_mod_cast u};have Jb:c7 a/ig a^2=w a (d4+2*gz):=by{unfold c7 ig;rw[dK u,show(-gz)*(2:d)=-(2*gz)by push_cast;ring];exact(_A (w a (d4-(-(2*gz)))) ((kt bw d4 (-(2*gz))).symm) (by congr 1;ring))};have gU:(je a:b) ≤ w a cc:=tV a cc;have Jg:0 ≤ c7 a/ig a^2+1:=fJ (cj (bj a _) (a5 (ig a))) (by norm_num);have bd:w a cc*w a (d4+2*gz)=w a (cc+d4+2*gz):=by{rw[←cH u];congr 1;ring};have:=_P (bX gU Jg) (by rw[Jb,mul_add,Y4,bd]);simp only[w,sF]at Y8 Y9 ⊢;unfold w at this;linarith[(cu a:(0:b) ≤ a)]
lemma tZ{a:d}(u:0<a):am a/a=w a (fv-1):=by unfold am w;simpa using(kt (by exact_mod_cast u) fv 1).symm
lemma Jh:∀ᶠa:d in J,(6/(4*(am a/a)))*16 ≤ (2*a+1:b)/12:=by filter_upwards[ba,iO 288 (15/16) 1 (by norm_num)]with a u UK;have cT:am a/a=w a (-15/16):=by{rw[tZ u];norm_num[fv]};have ck:1/(am a/a)=w a (15/16):=by{rw[cT];unfold w;rw[show(-15/16:b)=-(15/16)by ring,iC (by exact_mod_cast u.le)];field_simp};have t0:(6/(4*(am a/a)))*16=24*w a (15/16):=by{rw[←ck];field_simp[(cn u (-15/16)).ne',cT];ring};rw[t0];simp only[w,sF]at UK ⊢;linarith
theorem nz:∀ᶠa:d in J,∀i:b,bz a (am a) i → j3 a i (1/12):=by filter_upwards[ba,Jh]with a u t0;intro i a1 c;have gl:0<am a/a:=gr (cn u _) (by exact_mod_cast u);have ih:(1/12:b)*(2*a+1:b) ≤ (2*a+1:b)/6-(6/(4*(am a/a)))*16:=by{linarith};exact(bX ih (yb c)).trans (Is a u (am a) i a1 gl c)
def d6(a:d):b:=r*O (2*a+1:b)/32
lemma y7(a:d)(c:aE)(aq:f (fB c) ≤ d6 a):|av (O (2*a+1:b))| *(∑C:s 4,|c C|)/r<1/2:=by have bG:0<O (2*a+1:b):=by{positivity};have cm:=dj (aF ((tw c).trans (aF aq (by norm_num))) (cB (av (O (2*a+1:b))))) ct.le;rw[b6 (inv_pos.mpr bG)]at cm ⊢;unfold d6 at cm;have bM:av (O (2*a+1:b))*(4*(r*O (2*a+1:b)/32))/r=1/8:=by{field_simp[bG.ne',eb];norm_num};linarith
lemma y9:∀ᶠa:d in J,w a (-hJ)/4000 ≤ eT (dr a) (am a/a):=by filter_upwards[ba,tW ((by norm_num[f2,hJ]):(0:b)<f2)]with a u hi;have cT:am a/a=w a (fv-1):=tZ u;have gl:0<am a/a:=by{rw[cT];exact cn u _};have nu:w a (-hJ)/2 ≤ (dr a:b)*(am a/a):=by{have bZ:=bX hi gl.le;rw[cT,show w a f2/2*w a (fv-1)=(w a f2*w a (fv-1))/2 by ring,←cH u,show f2+(fv-1)=-hJ by norm_num[f2,fv,hJ]]at bZ;change _ ≤ (dr a:b)*(am a/a);rwa[←cT]at bZ};have Xa:w a (-hJ) ≤ 1:=by{simpa[w]using op (by exact_mod_cast u:(1:b) ≤ a) (by norm_num[hJ]:(-hJ:b) ≤ 0)};unfold eT;have:=le_min (show w a (-hJ)/16000 ≤ 1/64 by linarith[bj a (-hJ)]) (show w a (-hJ)/16000 ≤ (dr a:b)*(am a/a)/8000 by linarith);linarith
lemma Jk:∀ᶠa:d in J,∀e:b,|e| ≤ w a bP → (|e|/r)*(4*((2*r/bK a)^(2*cO)+2*(cO:b)*((bK a^2:d):b)/a*(2*r/bK a)^(2*cO-1)))+(2:b)^(2*cO)*ig a<1:=by let j4:b:=(4/r)*(4*r)^(2*cO);let ly:b:=(4/r)*(2*(cO:b)*(4*r)^(2*cO-1));let nA:b:=(2:b)^(2*cO);filter_upwards[ba,tW ((by norm_num[dV]):(0:b)<dV),iO (4*j4) (bP-2*(cO:b)*dV) 0 (by norm_num[bP,cO,dV]),iO (4*ly) (bP+1/20-1-(2*(cO:b)-1)*dV) 0 (by norm_num[bP,cO,dV]),iO (4*nA) (-gz) 0 (by norm_num[gz])]with a u CE wt wu wv;intro e aR;have bw:(0:b)<a:=by{exact_mod_cast u};have o8:(bK a:b)^2 ≤ w a (1/20):=by{simpa only[k8]using tX u};have zb:2*r/(bK a:b) ≤ 4*r/w a dV:=_B (2*r/(w a dV/2)) (oq (by positivity) (gr (cn u dV) (by norm_num)) CE) (by ring);have Jr:(2*r/(bK a:b))^(2*cO) ≤ (4*r)^(2*cO)*w a (-(dV*((2*cO:d):b))):=_P (eP (by positivity) zb (2*cO)) (yW u (4*r) dV (2*cO));have Js:(2*r/(bK a:b))^(2*cO-1) ≤ (4*r)^(2*cO-1)*w a (-(dV*((2*cO-1:d):b))):=_P (eP (by positivity) zb (2*cO-1)) (yW u (4*r) dV (2*cO-1));have zc:|e|/r ≤ w a bP/r:=dj aR ct.le;have h4r:0 ≤ (4*r:b)^(2*cO):=fX (by positivity) _;have h4r1:0 ≤ (4*r:b)^(2*cO-1):=fX (by positivity) _;have d3:(|e|/r)*4*(2*r/(bK a:b))^(2*cO) ≤ j4*w a (bP-2*(cO:b)*dV):=by{have h1:=ea (bX zc (by norm_num:0 ≤ (4:b))) Jr (fX (by positivity) _) (aA (cj (bj a _) ct.le) (by norm_num));exact h1.trans_eq (by rw[show bP-2*(cO:b)*dV=bP+(-(dV*((2*cO:d):b)))by push_cast;ring,cH u];dsimp[j4];ring)};have Jt:(|e|/r)*4*(2*(cO:b)*((bK a^2:d):b)/a*(2*r/(bK a:b))^(2*cO-1)) ≤ ly*w a (bP+1/20-1-(2*(cO:b)-1)*dV):=by{have ha2:2*(cO:b)*((bK a^2:d):b)/a ≤ 2*(cO:b)*(w a (1/20)/a):=by{rw[show 2*(cO:b)*((bK a^2:d):b)/a=2*(cO:b)*((bK a:b)^2/a)by push_cast;ring];exact aF (dj o8 bw.le) (by positivity)};have h1:=ea (bX zc (by norm_num:0 ≤ (4:b))) (ea ha2 Js (fX (by positivity) _) (aA (by positivity) (cj (bj a _) bw.le))) (aA (by positivity) (fX (by positivity) _)) (aA (cj (bj a _) ct.le) (by norm_num));exact h1.trans_eq (by have eC:w a (1/20)/(a:b)=w a (1/20-1):=by{simpa[w]using(kt bw (1/20) 1).symm};have hcast:((2*cO-1:d):b)=2*(cO:b)-1:=by{have:1 ≤ 2*cO:=by{unfold cO;omega};rw[Nat.cast_sub this];push_cast;ring};rw[eC,hcast,show bP+1/20-1-(2*(cO:b)-1)*dV=bP+(1/20-1)+(-(dV*(2*(cO:b)-1)))by ring,cH u,cH u];dsimp[ly];ring)};have hwt:j4*w a (bP-2*(cO:b)*dV) ≤ 1/4:=by{simp only[w,C3]at wt;unfold w;linarith};have hwu:ly*w a (bP+1/20-1-(2*(cO:b)-1)*dV) ≤ 1/4:=by{simp only[w,C3]at wu;unfold w;linarith};have hwv:nA*ig a ≤ 1/4:=by{simp only[w,C3]at wv;unfold ig w;linarith};linarith
lemma JD:∀ᶠa:d in J,8*((1/2:b)*(2:b)^(2*cO))*(dr a:b)/a+((cO:b)*(4:b)^cO*(1/2:b)*((eL a*bK a^2:d):b)/a)*eT (dr a) (am a/a)^2 ≤ (O (1/8:b)*dn a^(2*cO)*eT (dr a) (am a/a)^2)/2:=by let bq:b:=O (1/8:b);let E:b:=4*(2:b)^(2*cO);let z:b:=(cO:b)*(4:b)^cO*(1/2:b);let aU:b:=bq/(4*4000^2);have lA:0<bq:=by{positivity};have lu:0<aU:=by{positivity};have hE0:0 ≤ E:=aA (by norm_num) (fX (by norm_num) _);have hz0:0 ≤ z:=aA (aA (cu _) (fX (by norm_num) _)) (by norm_num);filter_upwards[ba,y2,y9,iO (E/aU) (f2-1) (-(2*(cO:b)*gA)-2*hJ) (by norm_num[f2,cO,gA,hJ]),iO (8000*z/(bq/4)) (dW+1/20-1) (-(2*(cO:b)*gA)) (by norm_num[dW,cO,gA])]with a u ws ww UL UM;have bw:(0:b)<a:=by{exact_mod_cast u};let aO:=eT (dr a) (am a/a);have q3:dn a^(2*cO)=w a (-(2*(cO:b)*gA)):=by{unfold dn;rw[dK u];congr 1;push_cast;ring};have JI:(dr a:b)/a ≤ w a (f2-1):=_P (dj (tV a f2) bw.le) (by simpa[w]using(kt bw f2 1).symm);have JK:(w a (-hJ)/4000)^2 ≤ aO^2:=eP (cj (bj a _) (by norm_num)) ww 2;have JL:(w a (-hJ)/4000)^2=w a (-2*hJ)/4000^2:=by{rw[g8,dK u];congr 2;push_cast;ring};have dl:E*((dr a:b)/a) ≤ (bq/4)*dn a^(2*cO)*aO^2:=by{have JJ:E*((dr a:b)/a) ≤ aU*w a (-(2*(cO:b)*gA)-2*hJ):=(aF JI hE0).trans (by have h:=aF UL lu.le;rwa[show aU*(E/aU*w a (f2-1))=E*w a (f2-1)by field_simp[lu.ne']]at h);exact(_C ((bq/4)*dn a^(2*cO)*(w a (-hJ)/4000)^2) (_B ((bq/4)*w a (-(2*(cO:b)*gA))*(w a (-2*hJ)/4000^2)) (JJ.trans_eq (by rw[show-(2*(cO:b)*gA)-2*hJ=-(2*(cO:b)*gA)+(-2*hJ)by ring,cH u];dsimp[aU];field_simp)) (by rw[q3,JL])) (aF JK (aA (by positivity) (fX (bj a _) _))))};have tY:((eL a*bK a^2:d):b)/a ≤ 8000*w a (dW+1/20-1):=by{have o8:(bK a:b)^2 ≤ w a (1/20):=by{simpa only[k8]using tX u};have cJ:(eL a:b)*(bK a:b)^2 ≤ 8000*w a (dW+1/20):=_B ((8000*w a dW)*w a (1/20)) (ea ws o8 (by positivity) (aA (by norm_num) (bj a _))) (by rw[cH u];ring);push_cast;exact(_P (dj cJ bw.le) (by have eC:w a (dW+1/20)/(a:b)=w a (dW+1/20-1):=by{simpa[w]using(kt bw (dW+1/20) 1).symm};rw[←eC];ring))};have JM:z*(((eL a*bK a^2:d):b)/a) ≤ (bq/4)*dn a^(2*cO):=by{have h1:=aF tY hz0;have h2:=aF UM (by positivity:0 ≤ bq/4);rw[show(bq/4)*(8000*z/(bq/4)*w a (dW+1/20-1))=8000*z*w a (dW+1/20-1)by field_simp[lA.ne']]at h2;rw[q3];linarith};have eE:=bX JM (a5 aO);have hdl:8*((1/2:b)*(2:b)^(2*cO))*(dr a:b)/a=E*((dr a:b)/a):=by{dsimp[E];ring};have heE:((cO:b)*(4:b)^cO*(1/2:b)*((eL a*bK a^2:d):b)/a)*aO^2=z*(((eL a*bK a^2:d):b)/a)*aO^2:=by{dsimp[z];ring};rw[hdl,heE];dsimp[bq,aO]at dl eE ⊢;linarith
lemma JN:∀ᶠa:d in J,∀e:b,w a (-1/8) ≤ |e| → ny e (c7 a) (gk a) cO<nw (d5 a) cO (dn a) (eT (dr a) (am a/a))∧nx e (c7 a) cO<nv a (d5 a) cO (dn a) (eT (dr a) (am a/a)):=by let jg:b:=2*(1-cc)+1/4+d4;let j5:b:=1/4+d4;let ii:b:=cc-4*(cO:b)*gA-4*hJ;let ij:b:=3*cc-2-4*(cO:b)*gA-4*hJ;let bq:b:=O (1/8:b);let j6:b:=18*20^2*36*r^2*(4:b)^(2*cO);let lB:b:=72*r^2*(4:b)^(2*cO);let hL:b:=(1/20)*(bq/(2*4000^2))^2;let hM:b:=(1/20^3)*(1/8)*(1/4000^4);have JO:0<hL:=by{positivity};have JP:0<hM:=by{positivity};filter_upwards[ba,y1,y9,iO (2*j6/hL) jg ii (by norm_num[jg,ii,cc,d4,cO,gA,hJ]),iO (2*lB/hM) j5 ij (by norm_num[j5,ij,cc,d4,cO,gA,hJ])]with a u r6 ww UN UO;intro e aR;have bw:(0:b)<a:=by{exact_mod_cast u};have o6:(1:b) ≤ a:=by{exact_mod_cast u};let aO:=eT (dr a) (am a/a);have q3:dn a^(2*cO)=w a (-(2*(cO:b)*gA)):=by{unfold dn;rw[dK u];congr 1;push_cast;ring};have JU:(w a (-hJ)/4000)^2 ≤ aO^2:=eP (cj (bj a _) (by norm_num)) ww 2;have ei:(1/4000^2)*w a (-(2*(cO:b)*gA)-2*hJ) ≤ dn a^(2*cO)*aO^2:=by{have JL:(w a (-hJ)/4000)^2=w a (-2*hJ)/4000^2:=by{rw[g8,dK u];congr 2;push_cast;ring};exact(_A (dn a^(2*cO)*(w a (-hJ)/4000)^2) (by rw[q3,JL,show-(2*(cO:b)*gA)-2*hJ=-(2*(cO:b)*gA)+(-2*hJ)by ring,cH u];ring) (aF JU (fX (bj a _) _)))};have ze:(1/4000^4)*w a (-(4*(cO:b)*gA)-4*hJ) ≤ (dn a^(2*cO))^2*(aO^2)^2:=by{have eH:=eP (aA (by positivity) (bj a _)) ei 2;exact(_P (_O (by rw[Y7,dK u];congr 2<;>push_cast<;>ring) eH) (by ring))};have e4:(r/|e|)^2 ≤ r^2*w a (1/4):=by{have hD:w a (-1/8)=1/w a (1/8):=by{unfold w;rw[show(-1/8:b)=-(1/8)by ring,iC bw.le,←jv]};have ck:1/|e| ≤ w a (1/8):=by{have:=l7 (cn u (-1/8)) aR;rw[hD]at this;simpa[jv,(cn u (1/8)).ne']using this};exact(_B ((r*w a (1/8))^2) (eP (by positivity) (by simpa[dR,jv]using aF ck ct.le) 2) (by rw[Y7,dK u];congr 2;push_cast;ring))};have Xc:1 ≤ gk a:=by{unfold gk w;nlinarith[or o6 (by norm_num[cc]:(0:b) ≤ 1-cc)]};have JW:gk a^2=20^2*w a (2*(1-cc)):=by{unfold gk;rw[Y7,dK u];congr 2;ring};have JX:ny e (c7 a) (gk a) cO ≤ j6*w a jg:=by{unfold ny;have Xd:2+4*(gk a+1)^2 ≤ 18*gk a^2:=by{nlinarith[a5 (gk a-1)]};have h4c:0 ≤ (4:b)^(2*cO):=fX (by norm_num) _;exact(_B ((18*gk a^2)*36*((r^2*w a (1/4))*(4:b)^(2*cO)*c7 a)) (by gcongr;exact aA (aA (a5 _) h4c) (bj a _);exact bj a _) (by rw[JW];unfold c7;have bd:w a (2*(1-cc))*w a (1/4)*w a d4=w a jg:=by{dsimp[jg];rw[←cH u,←cH u]};dsimp[j6];rw[←bd];ring))};have JY:hL*w a ii ≤ nw (d5 a) cO (dn a) aO:=by{unfold nw;exact(_B ((d5 a:b)*((bq/2)^2*((dn a^(2*cO))^2*(aO^2)^2))) (_A ((w a cc/20)*((bq/2)^2*((1/4000^4)*w a (-(4*(cO:b)*gA)-4*hJ)))) (by have bd:w a cc*w a (-(4*(cO:b)*gA)-4*hJ)=w a ii:=by{rw[←cH u];congr 1;dsimp[ii];ring};rw[←bd];dsimp[hL];ring) (ea r6 (aF ze (a5 (bq/2))) (aA (a5 _) (aA (by positivity) (bj a _))) (cu _))) (by ring))};have JZ:nx e (c7 a) cO ≤ lB*w a j5:=by{unfold nx;have h4c:0 ≤ (4:b)^(2*cO):=fX (by norm_num) _;exact(_B (72*((r^2*w a (1/4))*(4:b)^(2*cO)*c7 a)) (by gcongr;exact bj a _) (by unfold c7;dsimp[lB,j5];rw[cH u];ring))};have J0:w a (3*cc-2)/20^3 ≤ (d5 a:b)*((d5 a:b)/a)^2:=by{have f3:=dj (eP (cj (bj a cc) (by norm_num)) r6 3) (a5 (a:b));exact(_P (_O (by have eC:w a (cc*(3:d))/(a:b)^2=w a (3*cc-2):=by{unfold w;rw[show(a:b)^(2:d)=(a:b)^(2:b)by exact(lh (a:b) 2).symm,←kt bw];congr 1;push_cast;ring};rw[←eC,g8,dK u];ring) f3) (by field_simp))};have J3:hM*w a ij ≤ nv a (d5 a) cO (dn a) aO:=by{unfold nv;exact(_B (((d5 a:b)*((d5 a:b)/a)^2)*((1/8)*((dn a^(2*cO))^2*(aO^2)^2))) (_A ((w a (3*cc-2)/20^3)*((1/8)*((1/4000^4)*w a (-(4*(cO:b)*gA)-4*hJ)))) (by have bd:w a (3*cc-2)*w a (-(4*(cO:b)*gA)-4*hJ)=w a ij:=by{rw[←cH u];congr 1;dsimp[ij];ring};rw[←bd];dsimp[hM];ring) (ea J0 (aF ze (by norm_num)) (aA (by norm_num) (aA (by positivity) (bj a _))) (aA (cu _) (a5 _)))) (by ring))};dsimp[aO]at JY J3;constructor;{have h1:=aF UN (by positivity:0 ≤ hL/2);rw[show hL/2*(2*j6/hL*w a jg)=j6*w a jg by field_simp[JO.ne']]at h1;have:=w0 (by linarith:hL/2<hL) (cn u ii);linarith};{have h1:=aF UO (by positivity:0 ≤ hM/2);rw[show hM/2*(2*lB/hM*w a j5)=lB*w a j5 by field_simp[JP.ne']]at h1;have:=w0 (by linarith:hM/2<hM) (cn u ij);linarith}
set_option maxHeartbeats 400000 in
theorem J4(a aT az v t ap an:d)(u:0<a)(c0:0<aT)(ej:800 ≤ az)(bD:800 ≤ v)(gU:0<ap)(e9:0<an)(aJ U g e aw b0 i:b)(c:aE)(aq:bn c=1)(a1:bz a aJ i)(cT:0<aJ/a)(Uh:aT^2 ≤ ee aJ+1)(n4:0 ≤ U)(n5:U<1/16)(ef:4000*U/az ≤ aJ/a)(aP:0<g)(aR:e≠0)(mC:(ap:b)*(aw/g^2+1) ≤ 2*a+1)(dP:2*an+2*v+2*t*(az*aT^2) ≤ ap)(iX:0 ≤ b0)(wg:(a:b) ≤ b0*an)(m1:(|e|/r)*(4*((2*r/aT)^(2*t)+2*(t:b)*((aT^2:d):b)/a*(2*r/aT)^(2*t-1)))+(2:b)^(2*t)*g<1)(lt:8*((1/2:b)*(2:b)^(2*t))*(v:b)/a+((t:b)*(4:b)^t*(1/2:b)*((az*aT^2:d):b)/a)*eT v (aJ/a)^2 ≤ (O (1/8:b)*U^(2*t)*eT v (aJ/a)^2)/2)(ms:ny e aw b0 t<nw an t U (eT v (aJ/a)))(nr:nx e aw t<nv a an t U (eT v (aJ/a))):aw<dz a i c e:=by
  by_contra fw;have hG:dz a i c e ≤ aw:=qv fw
  let delta:=eT v (aJ/a);let a4:=2*r/aT
  have j7:0 ≤ delta:=y3 v cT.le;have zf:0 ≤ a4:=by positivity
  rcases HR a ap i c e g aw gU aP hG mC with⟨x,aH,cq⟩
  have cE:|((((x:d):A)-(a:A)):b)| ≤ b0*an:=by{have hx:(x:b) ≤ 2*(a:b):=by{exact_mod_cast(show x ≤ 2*a by omega)};exact(show|((((x:d):A)-(a:A)):b)| ≤ (a:b)by simp only[qu];rw[gJ];constructor<;>linarith).trans wg}
  rcases Hf a aT u c0 i with⟨ai,wa,hq₀Q,hdir⟩
  have ik:∀o:Bool,f (W a (ar i o) (ai:A)-1) ≤ a4:=λo ↦ (hdir o).le
  rcases Hs1 a u i v bD (aJ/a) cT (by simpa[ar]using yH a u aJ i a1 true false (by decide))with⟨h0,_,hh0v,hdelta⟩
  let α:=W a (-i) (h0:A);let β:=W a i (h0:A)-α
  have hβ1:delta ≤ f β:=hdelta
  have hβ2:f β ≤ 2:=_B (f (W a i (h0:A))+f α) (gb _ _) (by simp[α];norm_num)
  have Ka:=HH c aq
  have zh:(|e|/r)*((∑C:s 4,|c C|)*(a4^(2*t)+2*(t:b)*(ai:b)/a*a4^(2*t-1)))+(2:b)^(2*t)*g<1:=by
    apply C4 _ m1;have Xf:(ai:b) ≤ (aT^2:d):=by exact_mod_cast hq₀Q
    have hF:(∑C:s 4,|c C|)*(a4^(2*t)+2*(t:b)*(ai:b)/a*a4^(2*t-1)) ≤ 4*((2*r/aT)^(2*t)+2*(t:b)*((aT^2:d):b)/a*(2*r/aT)^(2*t-1)):=ea Ka (bE ez (by gcongr)) (by positivity) (by positivity)
    exact bE (aF hF (by positivity)) ez
  have ti:∀ad∈dk 1 az,f (W a i ((ad*ai:d):A)-1) ≤ U:=by
    intro ad kK;have zi:(ad+1)*ai ≤ az*aT^2:=Nat.mul_le_mul (sd.mp kK).2 hq₀Q
    have dH:2*t*((ad+1)*ai) ≤ 2*t*(az*aT^2):=wW (2*t) zi
    have zj:2*an+2*h0+2*t*(ad+1)*ai ≤ ap:=by rw[wZ];omega
    by_contra wx;have il:U ≤ f (W a i ((ad*ai:d):A)-1):=jW wx
    let n:A:=(x:A)-(a:A);let wv:d:=ad*ai;let y:=dm (wv:A) (cC t 1) (ev a i c)
    have hsum:∑Q∈aG (ap-2*t*(ad+1)*ai),f (y (n+Q))^2 ≤ (r/|e|)^2*(4:b)^(2*t)*aw:=by
      have h8:=H8 a i c e aR ai ad t x ap aH (by omega) (λQ ff ↦ H4 a u i c e ai ad t a4 zf ik x ap aH g cq Q ff zh)
      exact(show ∑Q∈aG (ap-2*t*(ad+1)*ai),f (y (n+Q))^2 ≤ (r/|e|)^2*(4:b)^(2*t)*dz a i c e by convert h8 using 1;exact bI rfl λQ _ ↦ by dsimp[y,n,wv];congr 3;ring).trans (by gcongr)
    have hyq:∑Q∈aG (2*an),f (cM (h0:A) α y (n+Q))^2 ≤ 36*((r/|e|)^2*(4:b)^(2*t)*aw):=by
      have h1:=yq1 h0 α (hH _ _ _) y n (2*an+2*h0) (by omega)
      rw[show 2*an+2*h0-2*h0=2*an by omega]at h1
      exact h1.trans (aF ((i4 (sp (by omega)) λ_ _ _ ↦ a5 _).trans hsum) (by norm_num))
    let E':=dF a i (wv:A) (bi c true) (aW c true) (cC t 1)
    let z':=aW c true*cG a i (wv:A) (cC t 1)
    let N':=E'*β^2+z'*((2:p)*(((h0:b)/a:b):p)*W a i (h0:A)*β)
    have hyF:cM (h0:A) α y=λk ↦ N'*W a i k+(z'*β^2)*cp a i k:=yF1 a i c wv t h0
    have hyq':∑Q∈aG (2*an),f (N'*W a i (n+Q)+(z'*β^2)*cp a i (n+Q))^2 ≤ 36*((r/|e|)^2*(4:b)^(2*t)*aw):=by convert hyq using 1;exact bI rfl λQ _ ↦ by rw[hyF]
    have hX:f (cG a i (wv:A) (cC t 1))=f (W a i (wv:A)-1)^(2*t):=yv a i (wv:A) t
    rcases HL c with gx|dD
    · have d3:=HO c aq gx;have eJ:=HN c aq
      have Kd:f (W a i (wv:A)-1) ≤ 2:=_B (f (W a i (wv:A))+f (1:p)) (gb _ _) (by norm_num[hH])
      have hGS:f (E'-bi c true*cG a i (wv:A) (cC t 1)) ≤ (t:b)*(4:b)^t*f (aW c true)*(wv:b)/a:=by
        simpa[E',List.length_replicate,bv (show(0:b) ≤ (wv:b)by positivity)]using GS a u i (wv:A) (bi c true) (aW c true) (cC t 1) (λas bO ↦ (by rcases List.mem_replicate.mp bO with⟨_,rfl⟩;simp))
      have hE'b:f (bi c true)*f (W a i (wv:A)-1)^(2*t)*delta^2 ≤ f (E'*β^2)+f (E'-bi c true*cG a i (wv:A) (cC t 1))*delta^2:=by
        have h1:f (bi c true*cG a i (wv:A) (cC t 1)) ≤ f E'+f (E'-bi c true*cG a i (wv:A) (cC t 1)):=_A (f (E'-(E'-bi c true*cG a i (wv:A) (cC t 1)))) (by congr 1;ring) (gb _ _)
        rw[bl,hX]at h1;have h2:=bX h1 (a5 delta);have h3:delta^2 ≤ f β^2:=eP j7 hβ1 2
        rw[bl,kq];nlinarith[bg E',bg (E'-bi c true*cG a i (wv:A) (cC t 1))]
      have hterm:f (z'*((2:p)*(((h0:b)/a:b):p)*W a i (h0:A)*β)) ≤ 8*((1/2:b)*(2:b)^(2*t))*(v:b)/a:=by
        have hzv:f z' ≤ 1/2*(2:b)^(2*t):=by rw[bl,hX];exact ea eJ (eP (bg _) Kd (2*t)) (by positivity) (by positivity)
        have hbw:(0:b)<a:=by exact_mod_cast u
        have hhh:(h0:b) ≤ (v:b):=by exact_mod_cast hh0v.le
        have hfac:f ((2:p)*(((h0:b)/a:b):p)*W a i (h0:A)*β) ≤ 4*(v:b)/a:=by
          simp only[bl,hH,Y4,cw,bx,dQ,b6 hbw,bv (show(0:b) ≤ (h0:b)by positivity)];norm_num
          exact(show 2*((h0:b)/a)*f β=2*((h0:b)/a*f β)by ring).trans_le ((aF (ea (dj hhh hbw.le) hβ2 (bg β) (by positivity)) (by norm_num)).trans_eq (by ring))
        rw[bl];refine(ea hzv hfac (bg _) (by positivity)).trans ?_
        have hpos:0 ≤ ((2:b)^(2*t))*(v:b)/a:=by positivity
        have hmul:(1/2:b)*(2:b)^(2*t)*(4*(v:b)/a)=2*((2:b)^(2*t)*(v:b)/a):=by ring
        have hmul2:8*((1/2:b)*(2:b)^(2*t))*(v:b)/a=4*((2:b)^(2*t)*(v:b)/a):=by ring
        linarith
      have hwv:(wv:b) ≤ ((az*aT^2:d):b):=by exact_mod_cast((om ai (Nat.le_succ ad)).trans zi)
      have hE'N:f (E'*β^2) ≤ f N'+f (z'*((2:p)*(((h0:b)/a:b):p)*W a i (h0:A)*β)):=_A (f (N'-z'*((2:p)*(((h0:b)/a:b):p)*W a i (h0:A)*β))) (by dsimp[N'];congr 1;ring) (gb _ _)
      have hlow:O (1/8:b)*U^(2*t)*delta^2 ≤ f N'+8*((1/2:b)*(2:b)^(2*t))*(v:b)/a+((t:b)*(4:b)^t*(1/2:b)*((az*aT^2:d):b)/a)*delta^2:=by
        have hU:O (1/8:b)*U^(2*t)*delta^2 ≤ f (bi c true)*f (W a i (wv:A)-1)^(2*t)*delta^2:=bX (ea d3 (eP n4 il (2*t)) (fX n4 _) (bg _)) (a5 delta)
        have hGS2:f (E'-bi c true*cG a i (wv:A) (cC t 1))*delta^2 ≤ ((t:b)*(4:b)^t*(1/2:b)*((az*aT^2:d):b)/a)*delta^2:=bX (hGS.trans (dj (ea (aF eJ (by positivity)) hwv (cu _) (by positivity)) (cu a))) (a5 delta)
        linarith
      have hN':(O (1/8:b)*U^(2*t)*delta^2)/2 ≤ f N':=by linarith
      have hGm:=Gm a u i N' (z'*β^2) n an e9 b0 iX (by simpa[n]using cE)
      have hnw:nw an t U delta ≤ ny e aw b0 t:=by
        unfold nw ny;refine(aF (eP (by positivity) hN' 2) (cu an)).trans (hGm.trans ?_)
        exact(aF hyq' (by positivity)).trans_eq (by ring)
      exact(qw ms hnw).elim
    · have hU:U^(2*t) ≤ f (W a i (wv:A)-1)^(2*t):=eP n4 il (2*t)
      have hz2:(1/8:b)*(U^(2*t))^2*(delta^2)^2 ≤ f (z'*β^2)^2:=by
        rw[bl,bl,hX,kq,Y7,Y7];have haW:1/8 ≤ f (aW c true)^2:=by rw[yP];rw[aq]at dD;linarith
        have hU2:(U^(2*t))^2 ≤ (f (W a i (wv:A)-1)^(2*t))^2:=eP (fX n4 _) hU 2
        have hd2:(delta^2)^2 ≤ (f β^2)^2:=eP (a5 delta) (eP j7 hβ1 2) 2
        exact ea (ea haW hU2 (a5 _) (by positivity)) hd2 (a5 _) (by positivity)
      have hyg:=yg a u i N' (z'*β^2) n an
      have hnv:nv a an t U delta ≤ nx e aw t:=by
        unfold nv nx
        have h1:(an:b)*((an:b)/a)^2*((1/8:b)*(U^(2*t))^2*(delta^2)^2) ≤ (an:b)*(((an:b)*f (z'*β^2)/a)^2):=by
          rw[show(an:b)*(((an:b)*f (z'*β^2)/a)^2)=(an:b)*((an:b)/a)^2*f (z'*β^2)^2 by ring];exact aF hz2 (by positivity)
        exact h1.trans (hyg.trans ((aF hyq' (by norm_num)).trans_eq (by ring)))
      exact(qw nr hnv).elim
  rcases a1.Gj u wa (hq₀Q.trans Uh) az ej U n4 n5 ef with⟨ad,kK,wx⟩
  exact(ld (ti ad kK)) wx
theorem Kg:∀ᶠa:d in J,∀(i:b)(c:aE)(e:b),bn c=1 → bz a (am a) i → w a (-1/8) ≤ |e| → |e| ≤ w a bP → c7 a<dz a i c e:=by filter_upwards[IP,I0,I9,Jc,Jk,JD,JN]with a UP dP wg mC m1 lt UQ;rcases UP with⟨u,c0,ej,bD,gU,e9,gB,n5,aP,_,iX⟩;intro i c e aq a1 mK r7;have aR:e≠0:=λh ↦ (qw (cn u (-1/8))) (by simpa[h]using mK);exact J4 a (bK a) (eL a) (dr a) cO (je a) (d5 a) u c0 ej bD gU e9 (am a) (dn a) (ig a) e (c7 a) (gk a) i c aq a1 (gr (cn u _) (by exact_mod_cast u)) (IV u) gB.le n5 (IZ u) aP aR mC dP iX wg (m1 e r7) lt (UQ e mK).1 (UQ e mK).2
theorem Kh:∀ᶠa:d in J,∀(i:b)(c:aE),0<bn c → bz a (am a) i → w a (-1/8) ≤ |mq a c| → |mq a c| ≤ w a bP → f (b4 a i c) ≤ B (-c7 a):=by filter_upwards[Kg]with a hG;intro i c aq a1 mK r7;exact F7 a i c aq (c7 a) (hG i (kD c) (mq a c) (F4 c aq) a1 mK r7).le
lemma Ki(c V:aE):mi c V=⟪fB c,fB V⟫:=by simp[mi,fB,VP,dotProduct,dq]
lemma lC:dS b P=4:=by simp[P]
def bT (a:d)(U:R (2*a))(i:b):P:=fB (dx a U i)
lemma zl(a:d)(i:b)(c:P):b4 a i (bu c)=df.dv.fd (R (2*a)) (λU ↦ al (((⟪c,bT a U i⟫:b):p)*ab)):=by unfold b4 bT;apply co (df.dv.fd (R (2*a)));funext U;congr 2;rw[Ki];simp
lemma Kj(aB:b)(ew:0<aB)(aQ:P):(∫c:P,al (-((aB^2/2:b):p)*f c^2+ab*(⟪aQ,c⟫:p)))=((r:p)/((aB^2/2:b):p))^((dS b P:p)/2)*al (-((f aQ^2/(2*aB^2):b):p)):=by have h:=VQ (V:=P) (b:=((aB^2/2:b):p)) (by change 0<aB^2/2;positivity) ab aQ;rw[h];congr 2;rw[C5];push_cast;field_simp[ew.ne'];ring
def hd(a:d)(i aB:b)(q:P):p:=df.dv.fd (R (2*a)) (λU ↦ al (-((f (bT a U i-q)^2/(2*aB^2):b):p)))
lemma zm(a:d)(i aB:b)(q c:P)(U:R (2*a)):al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,bT a U i⟫:b):p)*ab)=al (-((aB^2/2:b):p)*f c^2+ab*(⟪bT a U i-q,c⟫:p)):=by rw[←iy,←iy];congr 1;rw[inner_sub_left];simp only[real_inner_comm c];push_cast;ring
lemma zn(a:d)(i aB:b)(ew:0<aB)(q:P)(U:R (2*a)):Z2 (λc:P ↦ al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,bT a U i⟫:b):p)*ab)):=by have h:=os (V:=P) (b:=((aB^2/2:b):p)) (by change 0<aB^2/2;positivity) ab (bT a U i-q);exact h.congr (Z0 λc ↦ (zm a i aB q c U).symm)
lemma Kk(a:d)(i aB:b)(ew:0<aB)(q:P)(U:R (2*a)):(∫c:P,al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,bT a U i⟫:b):p)*ab))=((r:p)/((aB^2/2:b):p))^((dS b P:p)/2)*al (-((f (bT a U i-q)^2/(2*aB^2):b):p)):=by apply sw (Z5 (Z0 λc ↦ zm a i aB q c U));exact Kj aB ew (bT a U i-q)
theorem Kl(a:d)(i aB:b)(ew:0<aB)(q:P):(∫c:P,al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*b4 a i (bu c))=((r:p)/((aB^2/2:b):p))^((dS b P:p)/2)*hd a i aB q:=by (rw[show(λc:P ↦ al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*b4 a i (bu c))=(λc ↦ (∑U:R (2*a),al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,bT a U i⟫:b):p)*ab))/(eB (R (2*a)):p))by funext c;rw[zl];unfold df.dv.fd;have bc:(∑U:R (2*a),al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,bT a U i⟫:b):p)*ab))=(al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab))*∑U:R (2*a),al (((⟪c,bT a U i⟫:b):p)*ab):=by{rw[cX]};rw[bc];ring]);rw[integral_div,integral_finsetSum];{simp_rw[Kk a i aB ew q];unfold hd df.dv.fd;have bc:(∑U:R (2*a),((r:p)/((aB^2/2:b):p))^((dS b P:p)/2)*al (-((f (bT a U i-q)^2/(2*aB^2):b):p)))=((r:p)/((aB^2/2:b):p))^((dS b P:p)/2)*∑U:R (2*a),al (-((f (bT a U i-q)^2/(2*aB^2):b):p)):=by{rw[cX]};rw[bc];ring};{intro U _;exact zn a i aB ew q U}
def ek(aB:b)(q c:P):p:=al (((-(aB^2/2)*f c^2:b):p))*al (-((⟪c,q⟫:b):p)*ab)
lemma lD(aB:b)(q c:P):f (ek aB q c)=B (-(aB^2/2)*f c^2):=by unfold ek;rw[bl,gp,gp];have dl:(((-(aB^2/2)*f c^2:b):p)).re=-(aB^2/2)*f c^2:=rfl;have eE:(-((⟪c,q⟫:b):p)*ab).re=0:=by{simp};rw[dl,eE,qx,Y4]
lemma q4(aB:b)(q:P):l8 (ek aB q):=by unfold ek;fun_prop
lemma t6(aB:b)(q c:P):ek aB q c=al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab):=by unfold ek;congr 2;push_cast;ring
def el(aB:b)(q:P)(n6:P → p):p:=∫c,ek aB q c*n6 c
lemma Km(a:d)(i aB:b)(ew:0<aB)(q:P):el aB q (λc ↦ b4 a i (bu c))=((r:p)/((aB^2/2:b):p))^((dS b P:p)/2)*hd a i aB q:=by unfold el;apply sw (Z5 (Z0 λc ↦ (by rw[t6])));exact Kl a i aB ew q
lemma zo(a:d)(i aB:b)(ew:0<aB)(q:P):Z2 (λc ↦ ek aB q c*b4 a i (bu c)):=by (rw[show(λc:P ↦ ek aB q c*b4 a i (bu c))=(λc ↦ (∑U:R (2*a),al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,bT a U i⟫:b):p)*ab))/(eB (R (2*a)):p))by funext c;rw[t6,zl];unfold df.dv.fd;have bc:(∑U:R (2*a),al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,bT a U i⟫:b):p)*ab))=(al (-((aB^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab))*∑U:R (2*a),al (((⟪c,bT a U i⟫:b):p)*ab):=by{rw[cX]};rw[bc];ring]);exact(integrable_finsetSum (ed:Finset (R (2*a))) (λU _ ↦ zn a i aB ew q U)).div_const _
lemma Kn(aB:b)(q:P)(n6 r5:P → p)(Ui:Z2 (λc ↦ ek aB q c*n6 c))(Uj:Z2 (λc ↦ ek aB q c*r5 c)):f (el aB q n6-el aB q r5) ≤ ∫c:P,B (-(aB^2/2)*f c^2)*f (n6 c-r5 c):=by unfold el;rw[←integral_sub Ui Uj];have h:=norm_integral_le_integral_norm (μ:=volume) (λc:P ↦ ek aB q c*(n6 c-r5 c));convert h using 1;{apply co norm;apply Z5;filter_upwards[]with c;ring};{apply Z5;filter_upwards[]with c;rw[bl,lD]}
lemma zp(aB:b)(ew:0<aB):Z2 (λc:P ↦ B (-(aB^2/2)*f c^2)):=by have h:=(os (V:=P) (b:=((aB^2/2:b):p)) (by change 0<aB^2/2;positivity) 0 (0:P)).norm;apply h.congr;filter_upwards[]with c;rw[gp];have bt:(-((aB^2/2:b):p)*(f c:p)^2+0*(⟪(0:P),c⟫:p))=((-(aB^2/2)*f c^2:b):p):=by{push_cast;ring};rw[bt];rfl
def bQ(a:d)(i:b)(c:P):p:=(B (-(fr a i (bu c))/2):p)
lemma Ko(a:d)(i:b)(c:P):f (bQ a i c) ≤ 1:=by unfold bQ;rw[cw,bx,b6 (cv _)];rw[iD];exact div_nonpos_of_nonpos_of_nonneg (Y8.mpr (E1 a i _)) (by norm_num)
lemma t7(a:d)(i:b):l8 (bQ a i):=by unfold bQ fr bL bu;fun_prop
lemma zq(a:d)(i aB:b)(ew:0<aB)(q:P):Z2 (λc ↦ ek aB q c*bQ a i c):=by apply(zp aB ew).mono';{exact((q4 aB q).mul (t7 a i)).aestronglyMeasurable};{filter_upwards[]with c;rw[bl,lD];exact VC (jR _) (Ko a i c)}
theorem zr(a:d)(i aB:b)(ew:0<aB)(q:P):f (((r:p)/((aB^2/2:b):p))^((dS b P:p)/2)*hd a i aB q-el aB q (bQ a i)) ≤ ∫c:P,B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c):=by rw[←Km a i aB ew q];exact Kn aB q _ _ (zo a i aB ew q) (zq a i aB ew q)
lemma Kp(a:d)(i:b)(c:P)(aq:4*f c ≤ O (2*a+1:b)):f (b4 a i (bu c)-bQ a i c) ≤ (4*f c)^4/(2*a+1:b):=by have fi:=tw (bu c);rw[x9]at fi;have kN:=E7 a i (bu c) (fi.trans aq);have cZ:(∑C:s 4,|bu c C|)^4 ≤ (4*f c)^4:=eP (by positivity) fi 4;simpa[bQ]using kN.trans (dj cZ (by positivity))
lemma pc(a:d)(i:b)(cd:j3 a i (1/12))(c:P):f (bQ a i c) ≤ B (-(f c^2/24)):=by unfold bQ;rw[cw,bx,b6 (cv _)];apply Z1.mpr;have eo:=tx a i (1/12) cd (bu c);rw[jA]at eo;nlinarith
lemma Kq(a:d)(i:b)(cd:j3 a i (1/12))(c:P)(aq:f c ≤ d6 a):f (b4 a i (bu c)-bQ a i c) ≤ B (-(f c^2/(12*r^2)))+B (-(f c^2/24)):=by exact(_C (f (b4 a i (bu c))+f (bQ a i c)) (gb _ _) (bE (by have bN:=y7 a (bu c) (by simpa using aq);have h:=Ga a i cd (bu c) bN;simpa[jA]using h) (pc a i cd c)))
lemma zs (a:d)(c:P):mq a (bu c)=f c/O (2*a+1:b):=by unfold mq;rw[jA,Real.sqrt_sq (bg c)]
theorem Kr:∀ᶠa:d in J,∀(i:b)(c:P),0<f c → bz a (am a) i → O (2*a+1:b)*w a (-1/8) ≤ f c → f c ≤ O (2*a+1:b)*w a bP → f (b4 a i (bu c)) ≤ B (-c7 a):=by filter_upwards[Kh]with a hV;intro i c aq a1 c4 bH;have bG:0<O (2*a+1:b):=by{positivity};have Ks:0<bn (bu c):=by{rw[jA];positivity};apply hV i (bu c) Ks a1;{rw[zs,bv (cj (bg c) bG.le)];exact(fz bG).2 (by simpa[dq]using c4)};{rw[zs,bv (cj (bg c) bG.le)];exact(fm bG).2 (by simpa[dq]using bH)}
lemma kO(C:b)(cy:0<C):Z2 (λc:P ↦ B (-C*f c^2)):=by have h:=(os (V:=P) (b:=(C:p)) (by simpa using cy) 0 (0:P)).norm;apply h.congr;filter_upwards[]with c;rw[gp];have bt:(-(C:p)*(f c:p)^2+0*(⟪(0:P),c⟫:p))=((-C*f c^2:b):p):=by{push_cast;ring};rw[bt];rfl
lemma Kw(az:b)(ej:0 ≤ az):volume.real (gd (0:P) az)=az^4*(r^2/2):=by let j:P:=WithLp.toLp 2 (λ_:s 4 ↦ 1);have bF:j≠0:=by{intro h;have:=co (λV:P ↦ V 0) h;simp[j]at this};let:Nontrivial P:=⟨⟨j,0,bF⟩⟩;have pd:dS b P=2*2:=lC;rw[l9,InnerProductSpace.volume_ball_of_dim_even pd,sx,w1,kw ej,kw (by positivity),lC];norm_num
lemma Kx(a:d)(i aB az:b)(ej:0 ≤ az)(kN:4*az ≤ O (2*a+1:b)):(∫c:P in gd 0 az,B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ ((4*az)^4/(2*a+1:b))*(az^4*(r^2/2)):=by let E:b:=(4*az)^4/(2*a+1:b);have d3:0 ≤ E:=by{dsimp[E];positivity};have jF:Z7 (λ_:P ↦ E) (gd 0 az):=sM;exact(_B (∫_:P in gd 0 az,E) (by apply sN;{intro c _;positivity};{intro c aq;have bY:f c ≤ az:=(mem_ball_zero_iff.mp aq).le;have e6:=Kp a i c ((aF bY (by positivity)).trans kN);have pe:f (b4 a i (bu c)-bQ a i c) ≤ E:=by{apply e6.trans;dsimp[E];gcongr};have j8:B (-(aB^2/2)*f c^2) ≤ 1:=by{rw[iD];exact li (Y8.mpr (by positivity)) (a5 (f c))};exact(ea j8 pe (bg _) (by positivity)).trans_eq (Y6 E)};{exact jF}) (by rw[Z8,Kw az ej];simp;ring))
def gY:b:=1/32
def fE(a:d):b:=w a gY
def io(a:d):b:=((4*fE a)^4/(2*a+1:b))*(fE a^4*(r^2/2))
lemma zt(a:d)(u:0<a):io a ≤ (256*(r^2/2))*w a (-3/4):=by let az:b:=fE a;let he:b:=r^2/2;let N:b:=256*he;have bw:(0:b)<a:=by{exact_mod_cast u};have Kz:az^4=w a (1/8):=by{unfold az fE gY;rw[dK u];norm_num};have f3:(4*az)^4*(az^4*he)=N*w a (1/4):=by{rw[Y7,Kz];have:(w a (1/8)*w a (1/8))=w a (1/4):=by{rw[←cH u];norm_num};dsimp[N];linear_combination 256*he*this};have cS:(a:b) ≤ 2*a+1:=by{linarith[(cu a:(0:b) ≤ a)]};have eC:((4*az)^4*(az^4*he))/(2*a+1:b) ≤ ((4*az)^4*(az^4*he))/a:=oq (by positivity) bw cS;have fN:N*w a (1/4)/a=N*w a (-3/4):=by{have mx:=cH u (-3/4) 1;have hK:w a 1=(a:b):=by{simp[w]};rw[show(-3/4:b)+1=1/4 by norm_num]at mx;rw[mx,hK];field_simp};unfold io;change(((4*az)^4/(2*a+1:b))*(az^4*he)) ≤ N*w a (-3/4);rw[show(((4*az)^4/(2*a+1:b))*(az^4*he))=(((4*az)^4*(az^4*he))/(2*a+1:b))by ring];exact(_P (_P eC (by rw[f3])) fN)
lemma gm{bV:b}(kQ:0<bV):aa (λa:d ↦ w a (-bV)) J (𝓝 0):=by have h:=Zl.comp (gj kQ);apply h.congr';filter_upwards[ba]with a u;unfold w;rw[iC (by exact_mod_cast u.le)];simp[sy]
lemma KD:∀ᶠa:d in J,4*fE a ≤ O (2*a+1:b):=by filter_upwards[iO 4 gY (1/2) (by norm_num[gY])]with a u;have pg:w a (1/2)=O (a:b):=by{unfold w;rw[ni]};have KE:O (a:b) ≤ O (2*a+1:b):=sz (by linarith[(cu a:(0:b) ≤ a)]);simpa[fE]using u.trans (by rw[pg];exact KE)
lemma KF(a:d)(i:b)(cd:j3 a i (1/12))(aB az aT:b)(c0:aT ≤ d6 a):(∫c:P in{c|az ≤ f c∧f c ≤ aT},B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ (∫c:P in{c|az ≤ f c},B (-(1/(12*r^2))*f c^2))+(∫c:P in{c|az ≤ f c},B (-(1/24)*f c^2)):=by let bq:Set P:={c|az ≤ f c∧f c ≤ aT};let bB:Set P:={c|az ≤ f c};let jG:P → b:=λc ↦ B (-(1/(12*r^2))*f c^2);let jH:P → b:=λc ↦ B (-(1/24)*f c^2);have uc:Z2 jG:=by{simpa[jG]using kO _ (by positivity)};have ud:Z2 jH:=by{simpa[jH]using kO _ (by norm_num)};have zw:bq⊆bB:=λ_ aq ↦ aq.1;have KG:(∫c in bq,jG c) ≤ ∫c in bB,jG c:=lk uc.integrableOn (Z0 λ_ ↦ jR _) (Z0 λc aq ↦ zw aq);have KH:(∫c in bq,jH c) ≤ ∫c in bB,jH c:=lk ud.integrableOn (Z0 λ_ ↦ jR _) (Z0 λc aq ↦ zw aq);change(∫c:P in bq,B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ (∫c in bB,jG c)+∫c in bB,jH c;exact(_Q (_P (by apply sN;{intro c _;positivity};{intro c aq;have e6:=Kq a i cd c (aq.2.trans c0);have pe:f (b4 a i (bu c)-bQ a i c) ≤ jG c+jH c:=by{simpa[jG,jH,dR,dq,i6,dt]using e6};have j8:B (-(aB^2/2)*f c^2) ≤ 1:=by{rw[iD];exact li (Y8.mpr (by positivity)) (a5 (f c))};exact(ea j8 pe (bg _) (by positivity)).trans_eq (Y6 (jG c+jH c))};{exact(uc.add ud).integrableOn}) (integral_add uc.integrableOn ud.integrableOn)) (bE KG KH))
def fS(a:d):b:=O (2*a+1:b)*w a (-1/8)
def eV(a:d):b:=O (2*a+1:b)*w a bP
def aI(a:d):b:=w a (-2)
lemma zx(a:d)(u:0<a):w a (3/8) ≤ fS a:=by have bG:O (a:b) ≤ O (2*a+1:b):=sz (by linarith[(cu a:(0:b) ≤ a)]);have bM:w a (3/8)=O (a:b)*w a (-1/8):=_A (w a (1/2)*w a (-1/8)) (_A (w a (1/2+(-1/8))) (by congr 1;ring) (cH u _ _)) (by unfold w;rw[ni]);rw[bM];exact bX bG (bj a _)
lemma KK:∀ᶠa:d in J,fS a ≤ d6 a:=by filter_upwards[(gm ((by norm_num):(0:b)<1/8)).eventually (b1 (by positivity:(0:b)<r/32))]with a u;have oM:w a (-1/8) ≤ r/32:=by{simpa[neg_div]using u.le};unfold fS d6;exact(_P (aF oM (e2 _)) (by ring))
lemma KL(az:b)(ej:0 ≤ az):volume.real (h6 (0:P) az)=az^4*(r^2/2):=by let j:P:=WithLp.toLp 2 (λ_:s 4 ↦ 1);have bF:j≠0:=by{intro h;have:=co (λV:P ↦ V 0) h;simp[j]at this};let:Nontrivial P:=⟨⟨j,0,bF⟩⟩;have pd:dS b P=2*2:=lC;rw[l9,w2 pd,sx,w1,kw ej,kw (by positivity),lC];norm_num
lemma KM(a:d)(i:b)(cd:j3 a i (1/12))(aB E z aw:b)(d3:0<E)(eJ:0 ≤ z)(pj:∀c:P,0<f c → E ≤ f c → f c ≤ z → f (b4 a i (bu c)) ≤ B (-aw)):(∫c:P in{c|E ≤ f c∧f c ≤ z},B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ B (-aw)*(z^4*(r^2/2))+(∫c:P in{c|E ≤ f c},B (-(1/24)*f c^2)):=by let bq:Set P:={c|E ≤ f c∧f c ≤ z};let bB:Set P:={c|E ≤ f c};let N:Set P:=h6 0 z;let g:b:=B (-aw);let aj:P → b:=λc ↦ B (-(1/24)*f c^2);have cR:Z2 aj:=by{simpa[aj]using kO (1/24) (by norm_num)};have zy:bq⊆N:=λc aq ↦ (by simpa[N,mem_closedBall_zero_iff]using aq.2);have KN:bq⊆bB:=λ_ aq ↦ aq.1;have zz:Z7 (λ_:P ↦ g) N:=sM measure_closedBall_lt_top.ne;have zA:Z7 (λ_:P ↦ g) bq:=zz.mono_set zy;have zB:Z7 aj bq:=cR.integrableOn;have KO:(∫_:P in bq,g) ≤ ∫_ in N,g:=lk zz (Z0 λ_ ↦ jR _) (Z0 λc aq ↦ zy aq);have KP:(∫c:P in bq,aj c) ≤ ∫c in bB,aj c:=lk cR.integrableOn (Z0 λ_ ↦ jR _) (Z0 λc aq ↦ KN aq);change(∫c:P in bq,B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ g*(z^4*(r^2/2))+∫c in bB,aj c;exact(_P (_Q (_P (by apply sN;{intro c _;positivity};{intro c aq;have ue:0<f c:=d3.trans_le aq.1;have e6:=(gb (b4 a i (bu c)) (bQ a i c)).trans (bE (pj c ue aq.1 aq.2) (pc a i cd c));have pe:f (b4 a i (bu c)-bQ a i c) ≤ g+aj c:=by{simpa[g,aj,dR,dq,i6,dt]using e6};have j8:B (-(aB^2/2)*f c^2) ≤ 1:=by{rw[iD];exact li (Y8.mpr (by positivity)) (a5 (f c))};exact(ea j8 pe (bg _) (by positivity)).trans_eq (Y6 (g+aj c))};{exact zA.add zB}) (integral_add zA zB)) (bE KO KP)) (by rw[Z8,KL z eJ];simp;ring))
def iQ(a:d):b:=B (-c7 a)*(eV a^4*(r^2/2))+(∫c:P in{c|fS a ≤ f c},B (-(1/24)*f c^2))
theorem KQ:∀ᶠa:d in J,∀(i aB:b),bz a (am a) i → (∫c:P in{c|fS a ≤ f c∧f c ≤ eV a},B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ iQ a:=by filter_upwards[ba,Kr,nz]with a u hV cd;intro i aB a1;have d3:0<fS a:=by{unfold fS;exact ec (jT.2 (by positivity)) (cn u _)};have eJ:0 ≤ eV a:=by{unfold eV;exact aA (e2 _) (bj a _)};apply KM a i (cd i a1) aB (fS a) (eV a) (c7 a) d3 eJ;intro c aq c4 bH;exact hV i c aq a1 (by simpa[fS]using c4) (by simpa[eV]using bH)
lemma zC (a:d)(u:0<a):eV a ≤ 2*w a (bP+1):=by have bw:(1:b) ≤ a:=by{exact_mod_cast u};have bG:O (2*a+1:b) ≤ 2*(a:b):=by{rw[w3];constructor;{positivity};{have mj:(O (2*a+1:b))^2=(2*a+1:b):=fA (by positivity);nlinarith}};unfold eV;exact(_P (bX bG (bj a bP)) (by rw[cH u];simp[w];ring))
lemma zD(H:b):aa (λa:d ↦ w a H*B (-c7 a)) J (𝓝 0):=by have kQ:0<d4:=by{norm_num[d4]};have ch:=(VR (H/d4) 1 zero_lt_one).comp II;apply ch.congr';filter_upwards[ba]with a u;have cZ:(c7 a)^(H/d4)=w a H:=by{unfold c7;rw[←o5 u];congr 1;field_simp[kQ.ne']};simp only[sy];rw[cZ];congr 2;ring
lemma zE(a:d)(i:b)(c:aE):f (b4 a i c) ≤ 1:=by rw[oN];exact df.dv.DD _ _ _
lemma KT (a:d)(i:b)(cd:j3 a i (1/12))(aB z:b)(ew:0<aB)(eJ:0 ≤ z):(∫c:P in{c|z ≤ f c},B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ 2*B (-(aB^2/4)*z^2)*(r/(aB^2/4))^2:=by let C:b:=aB^2/4;let N:b:=2*B (-C*z^2);let aj:P → b:=λc ↦ N*B (-C*f c^2);have cy:0<C:=by{dsimp[C];positivity};have cR:Z2 aj:=(kO C cy).const_mul N;exact(_B (∫c:P,aj c) (_C (∫c:P in{c|z ≤ f c},aj c) (by apply sN;{intro c _;positivity};{intro c aq;have pj:=zE a i (bu c);have Xj:=pc a i cd c;have Xk:B (-(f c^2/24)) ≤ 1:=by{rw[iD];exact Y8.mpr (by positivity)};have hN:f (b4 a i (bu c)-bQ a i c) ≤ 2:=(gb _ _).trans (by nlinarith);change z ≤ f c at aq;have nD:z^2 ≤ f c^2:=by{nlinarith[bg c]};have bt:B (-C*f c^2) ≤ B (-C*z^2):=Z1.mpr (by nlinarith[aF nD cy.le]);have lF:B (-(aB^2/2)*f c^2)=B (-C*f c^2)*B (-C*f c^2):=by{rw[←e1];congr 1;dsimp[C];ring};rw[lF];change(B (-C*f c^2)*B (-C*f c^2))*f (b4 a i (bu c)-bQ a i c) ≤ aj c;unfold aj N;exact(_B ((B (-C*z^2)*B (-C*f c^2))*2) (by gcongr) (by ring))};{exact cR.integrableOn}) (oz cR (Z0 λ_ ↦ by unfold aj N;positivity))) (by unfold aj;rw[Z3,sA cy,lC];norm_num;dsimp[N,C];ring_nf))
def ip(a:d):b:=2*B (-(aI a^2/4)*eV a^2)*(r/(aI a^2/4))^2
theorem KU:∀ᶠa:d in J,∀i:b,bz a (am a) i → (∫c:P in{c|eV a ≤ f c},B (-(aI a^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ ip a:=by filter_upwards[ba,nz]with a u cd;intro i a1;exact KT a i (cd i a1) (aI a) (eV a) (by unfold aI;exact cn u _) (by unfold eV;exact aA (e2 _) (bj a _))
lemma zF(a:d)(u:0<a):aI a^2=w a (-4):=by unfold aI;convert dK u (-2) 2 using 1;ring_nf
lemma KV(a:d)(u:0<a):eV a^2=(2*a+1:b)*w a (2*bP):=by unfold eV;rw[Y7,fA (by positivity),dK u];congr 2;ring
lemma KW(a:d)(u:0<a):(1/4:b)*w a (2*bP-3) ≤ (aI a^2/4)*eV a^2:=by rw[zF a u,KV a u];have Xl:(a:b) ≤ 2*a+1:=by{linarith[(cu a:(0:b) ≤ a)]};have ih:0 ≤ w a (-4)/4:=cj (bj _ _) (by norm_num);have nC:0 ≤ w a (2*bP):=bj _ _;have hO:(w a (-4)/4)*((a:b)*w a (2*bP)) ≤ (w a (-4)/4)*((2*a+1:b)*w a (2*bP)):=by{gcongr};exact(_O (by rw[show(a:b)=w a 1 by simp[w],←cH u 1 (2*bP),show w a (-4)/4*w a (1+2*bP)=(1/4)*(w a (-4)*w a (1+2*bP))by ring,←cH u (-4) (1+2*bP)];congr 2;ring) hO)
lemma KX(a:d)(u:0<a):r/(aI a^2/4)=4*r*w a 4:=by rw[zF a u];unfold w;rw[iC (by exact_mod_cast u.le)];have bw:(a:b)≠0:=by{exact_mod_cast u.ne'};field_simp
lemma kR(H v C:b)(bD:0<v)(cy:0<C):aa (λa:d ↦ w a H*B (-C*w a v)) J (𝓝 0):=by have ch:=(VR (H/v) C cy).comp (gj bD);apply ch.congr';filter_upwards[ba]with a u;have cZ:(w a v)^(H/v)=w a H:=by{rw[←o5 u];congr 1;field_simp[bD.ne']};simp only[sy];rw[cZ]
def pk(a:d):b:=(2*(4*r)^2)*(w a 8*B (-(1/4)*w a (2*bP-3)))
lemma zH(a:d)(u:0<a):ip a ≤ pk a:=by let v:b:=2*bP-3;let E:b:=(aI a^2/4)*eV a^2;let X:b:=(1/4)*w a v;have bt:B (-E) ≤ B (-X):=Z1.mpr (i7 (by simpa[X,E,v]using KW a u));have cZ:(r/(aI a^2/4))^2=(4*r)^2*w a 8:=by{rw[KX a u,Y7,dK u];norm_num};unfold ip pk;rw[cZ,show-(aI a^2/4)*eV a^2=-E by dsimp[E];ring,show-(1/4)*w a (2*bP-3)=-X by dsimp[X,v];ring];have jF:0 ≤ 2*(4*r)^2*w a 8:=aA (by positivity) (bj _ _);exact(_P (_O (by ring) (aF bt jF)) (by ring))
lemma uh(a:d)(i aB:b)(ew:0<aB):Z2 (λc:P ↦ B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)):=by have h:=((zo a i aB ew (0:P)).sub (zq a i aB ew (0:P))).norm;apply h.congr;filter_upwards[]with c;change f (ek aB 0 c*b4 a i (bu c)-ek aB 0 c*bQ a i c)=_;rw[←sB,bl,lD]
lemma ui{bV:Type*}[MeasureSpace bV]{y:bV → b}(dG:Z2 y)(fD:∀j,0 ≤ y j){x e:Set bV}(aH:Z9 x)(aR:Z9 e):(∫j in x∪e,y j) ≤ (∫j in x,y j)+∫j in e,y j:=by rw[←Z4 (aH.union aR),←Z4 aH,←Z4 aR,←integral_add (dG.indicator aH) (dG.indicator aR)];apply integral_mono (dG.indicator (aH.union aR)) ((dG.indicator aH).add (dG.indicator aR));intro j;by_cases hxs:j∈x<;>by_cases vU:j∈e<;>simp[Set.indicator,hxs,vU,fD j]
lemma K1(a:d)(i aB az E z:b)(ew:0<aB):(∫c:P,B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ (∫c:P in gd 0 az,B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c))+(∫c:P in{c|az ≤ f c∧f c ≤ E},B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c))+(∫c:P in{c|E ≤ f c∧f c ≤ z},B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c))+(∫c:P in{c|z ≤ f c},B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)):=by let y:P → b:=λc ↦ B (-(aB^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c);let kS:Set P:=gd 0 az;let lG:Set P:={c|az ≤ f c∧f c ≤ E};let lH:Set P:={c|E ≤ f c∧f c ≤ z};let lI:Set P:={c|z ≤ f c};have dG:Z2 y:=by{simpa[y]using uh a i aB ew};have fD:∀c,0 ≤ y c:=λ_ ↦ (by unfold y;positivity);have uj:Z9 kS:=C7;have uk:Z9 lG:=(ku kv Zh.measurable).inter (ku Zh.measurable kv);have zI:Z9 lH:=(ku kv Zh.measurable).inter (ku Zh.measurable kv);have K2:Z9 lI:=ku kv Zh.measurable;have K3:kS∪lG∪lH∪lI=Set.univ:=by{ext c;constructor;{intro _;trivial};{intro _;by_cases ej:f c<az;{exact qy _ (qy _ (qy _ (by simpa[kS,mem_ball_zero_iff]using ej)))};{have K4:az ≤ f c:=qv ej;by_cases d3:f c ≤ E;{exact qy _ (qy _ (C8 _ ⟨K4,d3⟩))};{have K6:E ≤ f c:=(gM d3).le;by_cases eJ:f c ≤ z;{exact qy _ (C8 _ ⟨K6,eJ⟩)};{exact C8 _ (gM eJ).le}}}}};have K9:=ui dG fD uj uk;have La:=ui dG fD (uj.union uk) zI;have Lb:=ui dG fD ((uj.union uk).union zI) K2;change(∫c:P,y c) ≤ (∫c in kS,y c)+(∫c in lG,y c)+(∫c in lH,y c)+∫c in lI,y c;rw[←setIntegral_univ,←K3];exact(_Q (_Q Lb (bE La ez)) (bE (bE K9 ez) ez))
def ka(a:d):b:=(∫c:P in{c|fE a ≤ f c},B (-(1/(12*r^2))*f c^2))+(∫c:P in{c|fE a ≤ f c},B (-(1/24)*f c^2))
def hP(a:d):b:=io a+ka a+iQ a+ip a
theorem zJ:∀ᶠa:d in J,∀i:b,bz a (am a) i → (∫c:P,B (-(aI a^2/2)*f c^2)*f (b4 a i (bu c)-bQ a i c)) ≤ hP a:=by filter_upwards[ba,KD,KK,nz,KQ,KU]with a u UT UU cd hV ds;intro i a1;have ew:0<aI a:=by{unfold aI;exact cn u _};exact(_Q (K1 a i (aI a) (fE a) (fS a) (eV a) ew) (bE (bE (bE (Kx a i (aI a) (fE a) (bj a _) UT) (KF a i (cd i a1) (aI a) (fE a) (fS a) UU)) (hV i (aI a) a1)) (ds i a1)))
theorem Lf:∀ᶠa:d in J,∀(i:b)(q:P),bz a (am a) i → f (((r:p)/((aI a^2/2:b):p))^((dS b P:p)/2)*hd a i (aI a) q-el (aI a) q (bQ a i)) ≤ hP a:=by filter_upwards[ba,zJ]with a u hN;intro i q a1;exact(zr a i (aI a) (by unfold aI;exact cn u _) q).trans (hN i a1)
lemma zL(D:b)(a9:0<D):((r:p)/((D^2/2:b):p))^((dS b P:p)/2)=(((2*r/D^2)^2:b):p):=by rw[lC];norm_num;field_simp[a9.ne']
def kb(a:d)(i D:b)(q:P):b:=cD (λl:R (2*a) ↦ B (-(f (bT a l i-q)^2/(2*D^2))))
lemma zM(a:d)(i D:b)(q:P):hd a i D q=(kb a i D q:p):=by unfold hd kb df.dv.fd cD;push_cast;congr 1
def gn(c:aE):b:=(1/2)*a3 (a6 c)+(1/6)*a3 (dh c)
def kT (a:d)(c:aE):b:=(1/2)*a3 (a6 c)+((a+1:b)/(6*a))*a3 (dh c)
lemma Lk(a:d)(u:0<a)(aJ i:b)(a1:bz a aJ i)(gl:0<aJ/a)(c:aE)(g o:Bool)(eD:g≠o):|(c5 a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o)).re| ≤ (6/(4*(aJ/a)))*(f (bi c g)+f (aW c g))*(f (bi c o)+f (aW c o)):=by exact(ju _).trans (ns a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o) (6/(4*(aJ/a))) (by positivity) (λt ↦ yI a t u (by omega) aJ i a1 g o eD gl))
lemma Ll(a:d)(u:0<a)(aJ i:b)(a1:bz a aJ i)(gl:0<aJ/a)(c:aE):|∑g:Bool,∑o∈(ed.erase g),(c5 a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o)).re| ≤ (6/(4*(aJ/a)))*16*bn c:=by let y:Bool → Bool → b:=λg o ↦ (c5 a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o)).re;let aQ:Bool → b:=λg ↦ f (bi c g)+f (aW c g);let bJ:b:=6/(4*(aJ/a));have eK:0 ≤ bJ:=by{dsimp[bJ];positivity};have ie:|∑g:Bool,∑o∈(ed.erase g),y g o| ≤ ∑g:Bool,∑o∈(ed.erase g),|y g o|:=(sg _ _).trans (ce λg _ ↦ sg _ _);have Lm:(∑g:Bool,∑o∈(ed.erase g),|y g o|) ≤ ∑g:Bool,∑o∈(ed.erase g),bJ*aQ g*aQ o:=ce λg _ ↦ ce λo aC ↦ (by simpa[y,aQ,bJ]using Lk a u aJ i a1 gl c g o (VO aC).symm);have cb:(∑g:Bool,∑o∈(ed.erase g),bJ*aQ g*aQ o)=bJ*(∑g:Bool,∑o∈(ed.erase g),aQ g*aQ o):=by{rw[cX];apply bI rfl;intro g _;rw[cX];apply bI rfl;intro o _;ring};exact(_P (_Q (_Q (_P (_Q ie Lm) cb) (aF (yM aQ λ_ ↦ fJ (bg _) (bg _)) eK)) (aF (yO c) eK)) (by ring))
lemma Ln(a:d)(u:0<a)(aJ i:b)(a1:bz a aJ i)(gl:0<aJ/a)(c:aE):|fr a i c-kT a c| ≤ ((6/(4*(aJ/a)))*16*bn c)/(2*a+1:b):=by let y:Bool → Bool → b:=λg o ↦ (c5 a (ar i o) (ar i g) (bi c g) (aW c g) (bi c o) (aW c o)).re;let um:b:=∑g:Bool,∑o∈(ed.erase g),y g o;have mb:(∑g:Bool,∑o:Bool,y g o)=(∑g:Bool,y g g)+um:=yN y;have un:fr a i c=kT a c+um/(2*a+1:b):=by{unfold fr;rw[tQ];change(∑g:Bool,∑o:Bool,y g o)/(2*a+1:b)=_;rw[mb,show∑g:Bool,y g g=((2*a+1:b)/2)*a3 (a6 c)+((2*a+1:b)*(a+1)/(6*a))*a3 (dh c)by simpa[y]using yL a u i c,add_div];unfold kT;have bw:(0:b)<a:=by{exact_mod_cast u};field_simp};rw[un,C9,dQ,b6 (by positivity:(0:b)<2*a+1)];exact dj (by simpa[um,y]using Ll a u aJ i a1 gl c) (by positivity)
lemma Lo(a:d)(u:0<a)(c:aE):|kT a c-gn c| ≤ bn c/(6*a):=by have Lp:a3 (dh c) ≤ bn c:=HF c;have bw:(0:b)<a:=by{exact_mod_cast u};unfold kT gn;have bM:(1/2:b)*a3 (a6 c)+((a+1:b)/(6*a))*a3 (dh c)-((1/2)*a3 (a6 c)+(1/6)*a3 (dh c))=a3 (dh c)/(6*a):=by{field_simp;ring};rw[bM,bv (cj (ko _) (by positivity))];exact dj Lp (by positivity)
lemma zN(a:d)(u:0<a)(aJ i:b)(a1:bz a aJ i)(gl:0<aJ/a)(c:aE):|fr a i c-gn c| ≤ ((6/(4*(aJ/a)))*16/(2*a+1:b)+1/(6*a))*bn c:=by exact(_P (_Q (by rw[show fr a i c-gn c=(fr a i c-kT a c)+(kT a c-gn c)by ring];exact gc _ _) (bE (Ln a u aJ i a1 gl c) (Lo a u c))) (by ring))
def fj(a:d):b:=(6/(4*(am a/a)))*16/(2*a+1:b)+1/(6*a)
lemma up(a:d):0 ≤ fj a:=by rcases a.eq_zero_or_pos with rfl|u;{simp[fj,am,w]};{unfold fj;have ef:0<am a:=cn u _;have bw:(0:b)<a:=by{exact_mod_cast u};positivity}
lemma zO(a:d)(u:0<a):fj a ≤ 24*w a (-1/16)+1/(6*a):=by let a7:b:=am a/a;have cT:a7=w a (-15/16):=by{dsimp[a7];rw[tZ u];norm_num[fv]};have gl:0<a7:=by{rw[cT];exact cn u _};have bw:(0:b)<a:=by{exact_mod_cast u};have hc:(6/(4*a7))*16/(2*a+1:b) ≤ (6/(4*a7))*16/a:=oq (by positivity) bw (by linarith[(cu a:(0:b) ≤ a)]);have nu:a7*(a:b)=w a (1/16):=by{rw[cT,show(a:b)=w a 1 by simp[w],←cH u];norm_num};have dE:(6/(4*a7))*16/a=24*w a (-1/16):=by{rw[show w a (-1/16)=av (w a (1/16))by unfold w;rw[show(-1/16:b)=-(1/16)by ring,iC bw.le],←nu];field_simp[gl.ne',bw.ne'];ring};change(6/(4*a7))*16/(2*a+1:b)+1/(6*(a:b)) ≤ 24*w a (-1/16)+1/(6*(a:b));exact bE (hc.trans_eq dE) ez
lemma uq(c:aE):(1/6)*bn c ≤ gn c:=by rw[←o0 c];unfold gn;linarith[ko (a6 c)]
def dY(c:P):p:=(B (-(gn (bu c))/2):p)
lemma Ls:l8 dY:=by unfold dY gn a6 dh bu;fun_prop
lemma zP(c:P):f (dY c) ≤ B (-(f c^2/12)):=by unfold dY;rw[cw,bx,b6 (cv _)];apply Z1.mpr;have eo:=uq (bu c);rw[jA]at eo;nlinarith
lemma zQ{g o C:b}(pm:C ≤ g)(pn:C ≤ o):|B (-g/2)-B (-o/2)| ≤ |g-o|/2*B (-C/2):=by have f1:=(convex_Iic (-C/2)).norm_image_sub_le_of_norm_deriv_le (f:=B) (C:=B (-C/2)) (λj _ ↦ Real.differentiableAt_exp) (λj bF ↦ (by rw[Real.deriv_exp,bx,b6 (cv j)];exact Z1.mpr bF)) (show-g/2∈Set.Iic (-C/2)by exact dj (i7 pm) (by norm_num)) (show-o/2∈Set.Iic (-C/2)by exact dj (i7 pn) (by norm_num));exact(_P (_O (qz _ _) f1) (by rw[bx,show-o/2- -g/2=(g-o)/2 by ring,dQ,b6 (by norm_num:(0:b)<2)];ring))
lemma po:Z2 (λc:P ↦ B (-(f c^2/48))):=by have h:=zp (O (1/24)) (by positivity);convert h using 1;funext c;rw[fA (by norm_num:(0:b) ≤ 1/24)];congr 1;ring
lemma Lu(j:b)(_p5:0 ≤ j):j^2*B (-(j^2/24)) ≤ 48*B (-(j^2/48)):=by let q:b:=j^2/48;have Xm:q ≤ B q:=by{linarith[w4 q]};exact(_B (48*B q*B (-2*q)) (_A (48*q*B (-2*q)) (by dsimp[q];congr 2<;>ring) (by gcongr)) (by rw[dt,←e1];congr 2;ring))
lemma ur:Z2 (λc:P ↦ f c^2*B (-(f c^2/24))):=by apply(po.const_mul 48).mono';{fun_prop};{filter_upwards[]with c;rw[bx,bv (aA (a5 _) (cv _).le)];exact Lu (f c) (bg c)}
lemma q5(D:b)(q:P):Z2 (λc ↦ ek D q c*dY c):=by apply po.mono';{exact((q4 D q).mul Ls).aestronglyMeasurable};{filter_upwards[]with c;rw[bl,lD];exact(_C (1*B (-(f c^2/12))) (by gcongr;{rw[iD];exact li (Y8.mpr (cj (a5 _) (by norm_num))) (a5 _)};{exact zP c}) (by rw[Y6];apply Z1.mpr;nlinarith[a5 (f c)]))}
def fk(D:b)(C:s 4):b:=D^2/2+if C=0∨C=1 then 1/4 else 1/12
lemma Lw(c:aE):gn c/2=∑C:s 4,fk 0 C*(c C)^2:=by unfold gn fk a6 dh a3;simp only[lf];ring_nf;simp only[sL,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk,Complex.sub_re,hy,dC,sk,Y3,iz,sl,Y4,na,g7,Complex.sub_im,fW,gL,zero_sub,even_two,Even.neg_pow,jv,la,Y5,lb,oj,Y6,zero_ne_one,or_false,↓reduceIte,one_ne_zero,or_true,Fin.reduceEq,or_self];ring
lemma Lx(D:b)(C:s 4):0<fk D C:=by unfold fk;split_ifs<;>positivity
def pq(D:b)(q:P):p:=∏C:s 4,((r:p)/fk D C)^(1/2:p)*al (((-ab*(q C:p))^2)/(4*fk D C))
lemma Ly(D:b)(q c:P):ek D q c*dY c=al (-∑C:s 4,(fk D C:p)*(c C:p)^2+∑C:s 4,(-ab*(q C:p))*(c C:p)):=by rw[t6];unfold dY;rw[Da,←iy,←iy];congr 1;push_cast;have c0:=co (λj:b ↦ (j:p)) (Lw (bu c));push_cast at c0;rw[show-(gn (bu c):p)/2=-∑C:s 4,(fk 0 C:p)*(c C:p)^2 by exact(_O (by ring) (co Neg.neg c0))];have bY:=co (λj:b ↦ (j:p)) (qr c);push_cast at bY;have Lz:(D:p)^2/2*(f c:p)^2+∑C:s 4,(fk 0 C:p)*(c C:p)^2=∑C:s 4,(fk D C:p)*(c C:p)^2:=by{rw[bY,cX,←gH];apply bI rfl;intro C _;unfold fk;push_cast;ring};have LA:-((⟪c,q⟫:b):p)*ab=∑C:s 4,(-ab*(q C:p))*(c C:p):=by{rw[PiLp.inner_apply];simp only[Real.inner_apply];push_cast;rw[neg_mul,h2,←oh];apply bI rfl;intro C _;ring};rw[LA];linear_combination-Lz
lemma q6(D:b)(q:P):el D q dY=pq D q:=by unfold el;rw[show(λc:P ↦ ek D q c*dY c)=(λc ↦ al (-∑C:s 4,(fk D C:p)*(c C:p)^2+∑C:s 4,(-ab*(q C:p))*(c C:p)))by funext c;exact Ly D q c,←(PiLp.volume_preserving_toLp (s 4)).integral_comp (Dt 2 _).measurableEmbedding];exact GaussianFourier.integral_cexp_neg_sum_mul_add (λC ↦ by change 0<fk D C;exact Lx D C) (λC:s 4 ↦ -ab*(q C:p))
lemma q7{o j:b}(aC:0<o):((r:p)/(o:p))^(1/2:p)*al (((-ab*(j:p))^2)/(4*(o:p)))=((O (r/o)*B (-j^2/(4*o)):b):p):=by have ch:0 ≤ r/o:=(gr ct aC).le;have cZ:((r:p)/(o:p))^(1/2:p)=(O (r/o):p):=by{rw[show(r:p)/(o:p)=((r/o:b):p)by push_cast;rfl,show(1/2:p)=((1/2:b):p)by norm_num,←Complex.ofReal_cpow ch];congr 1;rw[ni]};rw[cZ,show((-ab*(j:p))^2)/(4*(o:p))=((-j^2/(4*o):b):p)by push_cast;rw[show(-ab*(j:p))^2=-((j:p)^2)by rw[Y7,neg_sq,C5];ring],←Da];push_cast;rfl
def aX(q:P):b:=(3/r^2)*B (-(q 0^2+q 1^2)-3*(q 2^2+q 3^2))
lemma zR(q:P):pq 0 q=((2*r:p)^4*aX q):=by unfold pq aX;simp only[Fin.prod_univ_four];have kE:fk 0 (0:s 4)=(1/4:b):=by{simp[fk]};have kF:fk 0 (1:s 4)=(1/4:b):=by{simp[fk]};have lr:fk 0 (2:s 4)=(1/12:b):=by{simp[fk,show(2:s 4)≠0 by decide,show(2:s 4)≠1 by decide]};have uv:fk 0 (3:s 4)=(1/12:b):=by{simp[fk,show(3:s 4)≠0 by decide,show(3:s 4)≠1 by decide]};rw[kE,kF,lr,uv,q7 (by norm_num:(0:b)<1/4),q7 (by norm_num:(0:b)<1/4),q7 (by norm_num:(0:b)<1/12),q7 (by norm_num:(0:b)<1/12)];norm_cast;let E:b:=O (r/(1/4));let z:b:=O (r/(1/12));have d3:E*E=4*r:=by{dsimp[E];rw[sf (by positivity)];ring};have eJ:z*z=12*r:=by{dsimp[z];rw[sf (by positivity)];ring};change(E*B (-q 0^2/(4*(1/4)))*(E*B (-q 1^2/(4*(1/4)))))*(z*B (-q 2^2/(4*(1/12))))*(z*B (-q 3^2/(4*(1/12))))=_;rw[show(E*B (-q 0^2/(4*(1/4)))*(E*B (-q 1^2/(4*(1/4)))))*(z*B (-q 2^2/(4*(1/12))))*(z*B (-q 3^2/(4*(1/12))))=(E*E)*(z*z)*(B (-q 0^2/(4*(1/4)))*B (-q 1^2/(4*(1/4)))*B (-q 2^2/(4*(1/12)))*B (-q 3^2/(4*(1/12))))by ring,d3,eJ,←e1,←e1,←e1];have e4:r≠0:=eb;have hB:B (-q 0^2/(4*(1/4))+-q 1^2/(4*(1/4))+-q 2^2/(4*(1/12))+-q 3^2/(4*(1/12)))=B (-(q 0^2+q 1^2)-3*(q 2^2+q 3^2)):=by{congr 1;ring};rw[hB];field_simp;ring
def hf(D:b):b:=∫c:P,|B (-(D^2/2)*f c^2)-1| *B (-(f c^2/12))
lemma uw:Z2 (λc:P ↦ B (-(f c^2/12))):=by apply po.mono';{fun_prop};{filter_upwards[]with c;rw[bx,b6 (cv _)];apply Z1.mpr;nlinarith[a5 (f c)]}
lemma ux(D j:b):|B (-(D^2/2)*j^2)-1| ≤ 1:=by have bt:B (-(D^2/2)*j^2) ≤ 1:=by{rw[iD];exact li (Y8.mpr (cj (a5 _) (by norm_num))) (a5 _)};rw[nb (Zd.mpr bt)];linarith[cv (-(D^2/2)*j^2)]
lemma zS(D:b)(q:P):f (el D q dY-el 0 q dY) ≤ hf D:=by unfold el;rw[←integral_sub (q5 D q) (q5 0 q)];apply norm_integral_le_of_norm_le;{apply uw.mono';{fun_prop};{filter_upwards[]with c;rw[bx,bv (aA (cB _) (cv _).le)];simpa using bX (ux D (f c)) (cv _).le}};{filter_upwards[]with c;rw[show ek D q c*dY c-ek 0 q c*dY c=(ek D q c-ek 0 q c)*dY c by ring,bl];unfold ek;norm_num;let E:p:=al (-((D:p)^2/2*(f c:p)^2));let z:p:=al (-(((⟪c,q⟫:b):p)*ab));change f (E*z-z)*f (dY c) ≤ _;rw[show E*z-z=(E-1)*z by ring,bl];have fO:(-(((⟪c,q⟫:b):p)*ab)).re=0:=by{simp};dsimp[z];rw[gp,fO,qx,Y4];dsimp[E];rw[show al (-((D:p)^2/2*(f c:p)^2))-1=((B (-(D^2/2*f c^2))-1:b):p)by rw[show-((D:p)^2/2*(f c:p)^2)=((-(D^2/2*f c^2):b):p)by push_cast;rfl,←Da];push_cast;rfl,cw,bx];exact aF (zP c) (cB _)}
def bU(a:d)(i D:b)(q:P):b:=((2*r/D^2)^2*kb a i D q)/(2*r)^4
def cU(D:b)(j:P):b:=((2*r/D^2)^2/(2*r)^4)*B (-(f j^2/(2*D^2)))
lemma ra(D:b)(j:P):0 ≤ cU D j:=by unfold cU;positivity
lemma uz(D:b)(a9:0<D):Z2 (cU D):=by unfold cU;apply Z2.const_mul;convert kO (1/(2*D^2)) (by positivity)using 1;funext j;congr 1;ring
lemma pr(D:b)(a9:0<D)(j:P):Z2 (λq:P ↦ cU D (j-q)):=by have h:=(uz D a9).comp_sub_right j;apply h.congr;filter_upwards[]with q;unfold cU;rw[show j-q=-(q-j)by abel,jt]
lemma zT (D:b)(a9:0<D):∫j:P,cU D j=1:=by unfold cU;rw[Z3];have nF:=sA (V:=P) (b:=1/(2*D^2)) (by positivity);rw[show(λj:P ↦ B (-(f j^2/(2*D^2))))=(λj ↦ B (-(1/(2*D^2))*f j^2))by funext j;congr 1;ring,nF,lC];norm_num;have uu:D≠0:=a9.ne';have e4:r≠0:=eb;field_simp
lemma zU(a:d)(i D:b)(q:P):bU a i D q=cD (λl:R (2*a) ↦ cU D (bT a l i-q)):=by unfold bU kb;rw[dR];exact(_A (cD (λl:R (2*a) ↦ (av ((2*r)^4)*(2*r/D^2)^2)*B (-(f (bT a l i-q)^2/(2*D^2))))) (_A ((av ((2*r)^4)*(2*r/D^2)^2)*cD (λl:R (2*a) ↦ B (-(f (bT a l i-q)^2/(2*D^2))))) (by ring) ((oG _ _).symm)) (by apply co cD;funext l;unfold cU;ring))
def g0(D:b)(j:P):b:=((2*r/D^2)^2/(2*r)^4)*B (-(f j^2/(4*D^2)))
lemma zV(D:b)(j:P):0 ≤ g0 D j:=by unfold g0;positivity
lemma zW(D:b)(a9:0<D):Z2 (g0 D):=by unfold g0;apply Z2.const_mul;convert kO (1/(4*D^2)) (by positivity)using 1;funext j;congr 1;ring
lemma zX(D:b)(a9:0<D):∫j:P,g0 D j=4:=by unfold g0;rw[Z3];have nF:=sA (V:=P) (b:=1/(4*D^2)) (by positivity);rw[show(λj:P ↦ B (-(f j^2/(4*D^2))))=(λj ↦ B (-(1/(4*D^2))*f j^2))by funext j;congr 1;ring,nF,lC];norm_num;have uu:D≠0:=a9.ne';have e4:r≠0:=eb;field_simp;ring
lemma zY(D k:b)(a9:0<D)(a0:0 ≤ k)(j:P)(bF:k ≤ f j):cU D j ≤ B (-(k^2/(4*D^2)))*g0 D j:=by unfold cU g0;have iM:0 ≤ (2*r/D^2)^2/(2*r)^4:=by{positivity};have nD:k^2 ≤ f j^2:=by{nlinarith[bg j]};have bt:B (-(f j^2/(2*D^2))) ≤ B (-(k^2/(4*D^2)))*B (-(f j^2/(4*D^2))):=by{rw[←e1];apply Z1.mpr;have hD:=i7 (dj nD (by positivity:(0:b) ≤ 4*D^2));exact(_O (by field_simp;ring) (bE hD ez))};exact(_P (aF bt iM) (by ring))
lemma LJ(D k:b)(a9:0<D)(a0:0 ≤ k):(∫j:P in{j|k ≤ f j},cU D j) ≤ 4*B (-(k^2/(4*D^2))):=by let ex:Set P:={j|k ≤ f j};let aj:P → b:=λj ↦ B (-(k^2/(4*D^2)))*g0 D j;have cR:Z2 aj:=(zW D a9).const_mul _;exact(_B (∫j:P,aj j) (_C (∫j:P in ex,aj j) (oA (uz D a9).integrableOn cR.integrableOn (ku kv Zh.measurable) λj bF ↦ zY D k a9 a0 j bF) (oz cR (Z0 λj ↦ aA (cv _).le (zV D j)))) (by dsimp[aj];rw[Z3,zX D a9];ring))
lemma LK(D:b)(_YU:0<D)(j:P)(k:b):(∫q:P in gd j k,cU D (j-q))=∫V:P in gd 0 k,cU D V:=by let y:P → b:=λV ↦ (gd (0:P) k).indicator (cU D) V;have ph:=Db (μ:=volume) y j;rw[←Z4 Metric.isOpen_ball.measurableSet,←Z4 Metric.isOpen_ball.measurableSet,←ph];apply Z5;filter_upwards[]with q;dsimp[y];by_cases cY:q∈gd j k;{rw[jX cY];have qV:q-j∈gd (0:P) k:=by{simpa only[w6,nj,qB,g7]using cY};rw[jX qV];unfold cU;rw[show j-q=-(q-j)by abel,jt]};{rw[i8 cY];have qV:q-j∉gd (0:P) k:=by{simpa only[w6,nj,qB,g7]using cY};rw[i8 qV]}
lemma LL(D k:b)(a9:0<D)(a0:0 ≤ k):1-4*B (-(k^2/(4*D^2))) ≤ ∫j:P in gd 0 k,cU D j:=by have lF:=integral_add_compl (s:=gd (0:P) k) Metric.isOpen_ball.measurableSet (uz D a9);rw[zT D a9,show((gd (0:P) k)ᶜ)={j|k ≤ f j}by ext j;simp[w6]]at lF;linarith[LJ D k a9 a0]
open Classical in lemma LN{a2:Type*}[b9 a2][Y2 a2](X:a2 → Prop)(C:b):Y X*C=cD (λomega ↦ if X omega then C else 0):=by rw[←kz];exact (_A (cD (λomega ↦ C*(if X omega then(1:b)else 0))) (_A (C*cD (λomega ↦ if X omega then(1:b)else 0)) (dq _ _) ((oG _ _).symm)) (by apply co cD;funext omega;by_cases h:X omega<;>simp[h]))
def ps (m:d):b:=1/(10000*((m:b)+1)^2)
lemma LW(m:d):0<ps m:=by unfold ps;positivity
def cV(g o:p):p:=g*conj o/f o
def zZ(a:d)(c Z L M:b)(H:p×p):Prop:=H.2≠0∧L ≤ f (H.2)∧f (H.2) ≤ M∧|(cV H.1 H.2).re| ≤ Z*f (H.2)∧|(cV H.1 H.2).im| ≤ c/a
def hQ(H:p×p):b:=(3/r^2)*B (-(a3 H.1)-3*a3 H.2)
def nG(o:p)(aC:o≠0):Circle:=⟨conj o/(f o:p),(by apply mem_sphere_zero_iff_norm.mpr;rw[js,iB,cw,bx,b6 (norm_pos_iff.mpr aC)];exact div_self (norm_ne_zero_iff.mpr aC))⟩
lemma z0(g o:p)(aC:o≠0):rotation (nG o aC) g=cV g o:=by rw[rotation_apply];unfold nG cV;push_cast;ring
lemma z1(g o:p)(aC:o≠0):f (cV g o)=f g:=by rw[←z0 g o aC];exact Dc _ _
def kc(a:d)(c Z i0:b):Set p:={v| |v.re| ≤ Z*i0∧|v.im| ≤ c/a}
lemma uB(a:d)(c Z i0:b):kc a c Z i0=Complex.measurableEquivRealProd⁻¹'(bp (-(Z*i0)) (Z*i0)×ˢbp (-(c/a)) (c/a)):=by ext v;simp only[kc,nh,Dd,Complex.measurableEquivRealProd_apply,Set.mem_prod,Set.mem_Icc,gJ]
lemma uC (a:d)(c Z i0:b):Z9 (kc a c Z i0):=by rw[uB];exact(measurableSet_Icc.prod De).preimage Complex.measurableEquivRealProd.measurable
lemma LX(a:d)(u:0<a)(c Z i0:b)(aq:0 ≤ c)(bo:0 ≤ Z)(dD:0 ≤ i0):volume.real (kc a c Z i0)=4*Z*i0*(c/a):=by have bw:(0:b)<a:=by{exact_mod_cast u};rw[uB];rw[l9];rw[Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Icc.prod De).nullMeasurableSet];change(volume.prod volume).real (bp (-(Z*i0)) (Z*i0)×ˢbp (-(c/a)) (c/a))=_;rw[l9,Measure.prod_prod,w7,w7];rw[sx,kw,kw];{ring};{have h:=cj aq bw.le;linarith};{have h:=aA bo dD;linarith}
def eM(a:d)(c Z:b)(o:p):Set p:={g|cV g o∈kc a c Z (f o)}
lemma uD(a:d)(c Z:b)(o:p)(aC:o≠0):eM a c Z o=(rotation (nG o aC))⁻¹' kc a c Z (f o):=by ext g;simp only[eM,nh,Dd,z0]
lemma rb(a:d)(c Z:b)(o:p)(aC:o≠0):Z9 (eM a c Z o):=by rw[uD a c Z o aC];exact(uC a c Z (f o)).preimage (rotation (nG o aC)).continuous.measurable
lemma LY(a:d)(c Z:b)(o:p):Z9 (eM a c Z o):=by unfold eM cV kc;measurability
lemma uE(a:d)(u:0<a)(c Z:b)(o:p)(aC:o≠0)(aq:0 ≤ c)(bo:0 ≤ Z):volume.real (eM a c Z o)=4*Z*f o*(c/a):=by rw[uD a c Z o aC];rw[l9];rw[(sD (rotation (nG o aC))).measure_preimage (uC a c Z (f o)).nullMeasurableSet];rw[←l9];exact LX a u c Z (f o) aq bo (bg o)
lemma rd:Z2 (λg:p ↦ B (-a3 g)):=by have h:=(os (V:=p) (b:=(1:p)) (by norm_num) 0 (0:p)).norm;apply h.congr;filter_upwards[]with g;rw[gp];simp only[neg_mul,Y6,inner_zero_left,Df,Y3,gL,Complex.neg_re,Real.exp_eq_exp,neg_inj];simpa only[←Complex.ofReal_pow,hy]using(jV g).symm
lemma z2(a:d)(c Z:b)(o:p)(aC:o≠0):volume (eM a c Z o)≠⊤:=by rw[uD a c Z o aC];rw[(sD (rotation (nG o aC))).measure_preimage (uC a c Z (f o)).nullMeasurableSet];rw[uB];rw[Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Icc.prod De).nullMeasurableSet];change(volume.prod volume) (bp (-(Z*f o)) (Z*f o)×ˢbp (-(c/a)) (c/a))≠⊤;rw[Measure.prod_prod,w7,w7];exact ENNReal.mul_ne_top VS VS
lemma L3(a:d)(u:0<a)(c Z:b)(o:p)(aC:o≠0)(aq:0 ≤ c)(bo:0 ≤ Z):(∫g:p in eM a c Z o,B (-a3 g)) ≤ 4*Z*f o*(c/a):=by let x:=eM a c Z o;have aH:=rb a c Z o aC;have kU:volume x≠⊤:=z2 a c Z o aC;have uF:Z7 (λg:p ↦ B (-a3 g)) x:=rd.integrableOn;exact (_P (_B (∫_a:p in x,(1:b)) (by apply oA uF (sM kU) aH;intro g iY;rw[iD];exact Y8.mpr (ko g)) (by rw[Z8];simp[x])) (uE a u c Z o aC aq bo))
def eW(L M:b):Set p:={o|L ≤ f o∧f o ≤ M}
def fF(a:d)(c Z L M:b):Set (p×p):={H|H.2∈eW L M∧H.1∈eM a c Z H.2}
lemma kd(L M:b):Z9 (eW L M):=by unfold eW;exact(ku kv Zh.measurable).inter (ku Zh.measurable kv)
lemma uG(a:d)(c Z L M:b):Z9 (fF a c Z L M):=by unfold fF eW eM;unfold cV kc;measurability
lemma z3:Z2 (λo:p ↦ B (-3*a3 o)):=by have h:=(os (V:=p) (b:=(3:p)) (by norm_num) 0 (0:p)).norm;apply h.congr;filter_upwards[]with o;rw[gp];simp only[neg_mul,inner_zero_left,Df,Y3,gL,Complex.neg_re,dC,Complex.re_ofNat,Complex.im_ofNat,Y5,g7,Real.exp_eq_exp,neg_inj,mul_eq_mul_left_iff,OfNat.ofNat_ne_zero,or_false];simpa only[←Complex.ofReal_pow,hy]using(jV o).symm
lemma z4:Z2 (hQ:p×p → b):=by have bd:=rd.mul_prod z3;apply bd.const_mul (3/r^2)|>.congr;filter_upwards[]with H;unfold hQ;rw[←e1];ring_nf
lemma z5(a:d)(c Z L M:b):(∫H:p×p in fF a c Z L M,hQ H)=(3/r^2)*∫o:p in eW L M,B (-3*a3 o)*(∫g:p in eM a c Z o,B (-a3 g)):=by let x:=fF a c Z L M;have aH:Z9 x:=uG a c Z L M;have lJ:Z2 (x.indicator hQ):=z4.indicator aH;rw[←Z4 aH];rw[Dg];rw[integral_prod_symm _ lJ];rw[←Z3];rw[←Z4 (kd L M)];apply Z5;filter_upwards[volume.ae_ne (0:p)]with o aC;by_cases hbAnn:o∈eW L M;{rw[jX hbAnn];(rw[show(∫g:p,x.indicator hQ (g,o))=(3/r^2)*B (-3*a3 o)*(∫g:p in eM a c Z o,B (-a3 g))by rw[←Z3];rw[←Z4 (rb a c Z o aC)];apply Z5;filter_upwards[]with g;by_cases aP:g∈eM a c Z o;{rw[jX aP];have bd:(g,o)∈x:=(⟨hbAnn,aP⟩);rw[jX bd];unfold hQ;simp only[];(rw[show-a3 g-3*a3 o=(-3*a3 o)+(-a3 g)by ring,e1]);ring_nf};{rw[i8 aP];have bd:(g,o)∉x:=by{intro bd;exact aP bd.2};rw[i8 bd]}]);ring};{rw[i8 hbAnn];have c8:(∫g:p,x.indicator hQ (g,o))=0:=by{apply integral_eq_zero_of_ae;filter_upwards[]with g;have bd:(g,o)∉x:=by{intro bd;exact hbAnn bd.1};simp[i8 bd]};rw[c8]}
def cl(L M:b):b:=∫o:p in eW L M,f o*B (-3*a3 o)
lemma kV:Z2 (λo:p ↦ f o*B (-3*a3 o)):=by have bY:Z2 (λo:p ↦ f o*B (-3*f o^2)):=by{apply(integrable_fun_norm_addHaar (volume:Measure p) (f:=λq:b ↦ q*B (-3*q^2))).2;simpa only[Dh,Nat.reduceSubDiff,pow_one,smul_eq_mul,Real.rpow_two,jU,dt]using(integrableOn_rpow_mul_exp_neg_mul_sq (b:=3) (by norm_num) (s:=2) (by norm_num))};simpa only[jV]using bY
def uH(a:d)(c Z:b):Set (p×p):={H|H.1∈eM a c Z H.2}
lemma L4(a:d)(c Z:b):Z9 (uH a c Z):=by unfold uH eM cV kc;measurability
lemma z6(a:d)(c Z:b):Z2 (λo:p ↦ B (-3*a3 o)*(∫g:p in eM a c Z o,B (-a3 g))):=by let x:=uH a c Z;let y:p×p → b:=λH ↦ B (-a3 H.1)*B (-3*a3 H.2);have dG:Z2 y:=rd.mul_prod z3;have aH:Z9 x:=L4 a c Z;have jC:Z2 (λo:p ↦ ∫g:p,x.indicator y (g,o)):=(dG.indicator aH).integral_prod_right;apply jC.congr;filter_upwards[]with o;(rw[show(∫g:p,x.indicator y (g,o))=B (-3*a3 o)*(∫g:p in eM a c Z o,B (-a3 g))by rw[←Z3];rw[←Z4 (LY a c Z o)];apply Z5;filter_upwards[]with g;by_cases aP:g∈eM a c Z o;{rw[jX aP];have bd:(g,o)∈x:=aP;rw[jX bd];dsimp[y];ring};{rw[i8 aP];have bd:(g,o)∉x:=aP;rw[i8 bd]}])
lemma z7(a:d)(u:0<a)(c Z L M:b)(aq:0 ≤ c)(bo:0 ≤ Z)(bW:0<L):(∫H:p×p in fF a c Z L M,hQ H) ≤ (3/r^2)*(4*Z*(c/a))*cl L M:=by rw[z5];(rw[show(3/r^2)*(4*Z*(c/a))*cl L M=(3/r^2)*((4*Z*(c/a))*cl L M)by ring]);have jF:0 ≤ 3/r^2:=by{positivity};apply aF _ jF;unfold cl;rw[←Z3];apply oA;{exact(z6 a c Z).integrableOn};{exact kV.integrableOn.const_mul _};{exact kd L M};{intro o aC;have h8:o≠0:=by{intro UY;subst o;simp only[eW,nh,ot]at aC;linarith};have gx:=L3 a u c Z o h8 aq bo;have bt:0 ≤ B (-3*a3 o):=(cv _).le;exact (_P (aF gx bt) (by ring))}
lemma nI:aa ac J (nhds 0):=by have ck:aa (λa:d ↦ av ((a:b))) J (nhds 0):=Zl.comp gK;have cS:=(ou:aa (λ_:d ↦ (1:b)) J (nhds 1)).add (ck.pow 2);have fN:=ck.div cS ((by norm_num):(1:b)+0^2≠0);have h:=fN.const_mul r;have mw:aa (λa:d ↦ r*(av ((a:b))/(1+av ((a:b))^2))) J (nhds 0):=by{simpa using h};refine mw.congr' ?_;filter_upwards[ba]with a u;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};change r*(av ((a:b))/(1+av ((a:b))^2))=ac a;unfold ac af;push_cast;field_simp
def pv : EuclideanSpace b (s 4) ≃ₗ[b] WithLp 2 (p × p) where
 toFun j := WithLp.toLp 2 ((⟨j 0, j 1⟩ : p), (⟨j 2, j 3⟩ : p))
 invFun H := WithLp.toLp 2 ![(iF H).1.re, (iF H).1.im, (iF H).2.re, (iF H).2.im]
 left_inv
  j := by
  apply qD
  intro C
  fin_cases C <;> rfl
 right_inv
  H := by
  apply qE 2
  apply nk <;> apply lc <;> rfl
 map_add' j
  q := by
  apply qE 2
  apply nk <;> apply lc <;> rfl
 map_smul' C
  j := by
  apply qE 2
  apply nk <;> apply lc <;> simp
@[simp]lemma Mf(j:EuclideanSpace b (s 4)):(pv j).fst=(⟨j 0,j 1⟩:p):=rfl
@[simp]lemma Mg(j:EuclideanSpace b (s 4)):(pv j).snd=(⟨j 2,j 3⟩:p):=rfl
def z8 : EuclideanSpace b (s 4) ≃ₗᵢ[b] WithLp 2 (p × p) where
 toLinearEquiv := pv
 norm_map'
  j := by
  rw [← w8 (bg _) (bg _)]
  rw [w9, Di]
  change ‖(pv j).fst‖ ^ 2 + ‖(pv j).snd‖ ^ 2 = ∑ F : s 4, ‖j F‖ ^ 2
  rw [Mf, Mg]
  rw [nf, nf]
  simp only [gq]
  rw [lf]
  simp only [bx, fI]
  ring
@[simp]lemma Xq(j:EuclideanSpace b (s 4)):iF (z8 j)=((⟨j 0,j 1⟩:p),(⟨j 2,j 3⟩:p)):=rfl
def cz(q:P):p×p:=iF (z8 q)
@[simp]lemma Mi(q:P):cz q=((⟨q 0,q 1⟩:p),(⟨q 2,q 3⟩:p)):=rfl
lemma mA:MeasurePreserving (cz:P → p×p):=(VT p p).comp (sD z8)
def Aa:P≃ᵐ(p×p):=z8.toHomeomorph.toMeasurableEquiv.trans (Dt 2 (p×p)).symm
lemma Ac:MeasurableEmbedding (cz:P → p×p):=Aa.measurableEmbedding
lemma Ad(q:P):aX q=hQ (cz q):=by unfold aX hQ;rw[Mi,gq,gq];ring_nf
def cI(a:d)(c Z L M:b):Set P:=cz⁻¹' fF a c Z L M
lemma Af(a:d)(c Z L M:b):(∫q in cI a c Z L M,aX q)=∫H:p×p in fF a c Z L M,hQ H:=by unfold cI;rw[setIntegral_congr_fun ((uG a c Z L M).preimage mA.measurable) λq _ ↦ Ad q];exact mA.setIntegral_preimage_emb Ac _ _
lemma Ag(g o:p)(aC:o≠0):(cV g o).re=(g*conj o).re/f o:=by have bY:f o≠0:=norm_ne_zero_iff.mpr aC;unfold cV;rw[Complex.div_re];simp[jV];field_simp
lemma Ah(g o:p)(aC:o≠0):(cV g o).im=(g*conj o).im/f o:=by have bY:f o≠0:=norm_ne_zero_iff.mpr aC;unfold cV;rw[Complex.div_im];simp[jV];field_simp
lemma rh(a:d)(u:0<a)(c Z L M:b)(V:aE):zZ a c Z L M (np V,j2 V)↔s9 a c Z V∧L ≤ f (j2 V)∧f (j2 V) ≤ M:=by let g:=np V;let o:=j2 V;have bw:(0:b)<a:=by{exact_mod_cast u};constructor;{rintro⟨aC,eo,hx,eh,fO⟩;change o≠0 at aC;change L ≤ f o at eo;change f o ≤ M at hx;change|(cV g o).re| ≤ Z*f o at eh;change|(cV g o).im| ≤ c/a at fO;have j0:0<f o:=norm_pos_iff.mpr aC;refine⟨⟨aC,?_,?_⟩,eo,hx⟩;{unfold qP iI;change|-((g*conj o).re)/a3 o| ≤ Z;rw[dQ,m9,jV,bv (a5 (f o))];rw[Ag g o aC,dQ,b6 j0]at eh;exact(fm (ks j0)).2 (_P (_O (by field_simp) (bX eh j0.le)) (by ring))};{unfold qQ;change|a*((g*conj o).im/f o)| ≤ c;rw[←Ah g o aC,du,b6 bw];exact(_P (aF fO bw.le) (by field_simp))}};{rintro⟨⟨aC,hc,fH⟩,eo,hx⟩;change o≠0 at aC;change L ≤ f o at eo;change f o ≤ M at hx;have j0:0<f o:=norm_pos_iff.mpr aC;refine⟨aC,eo,hx,?_,?_⟩;{unfold qP iI at hc;change|-((g*conj o).re)/a3 o| ≤ Z at hc;rw[dQ,m9,jV,bv (a5 (f o))]at hc;rw[Ag g o aC,dQ,b6 j0];have:=(fm (ks j0)).1 hc;apply(fm j0).2;nlinarith};{unfold qQ at fH;change|a*((g*conj o).im/f o)| ≤ c at fH;rw[du,b6 bw]at fH;rw[Ah g o aC];exact(fz bw).2 (by simpa[dq]using fH)}}
lemma ri(a:d)(c Z L M:b)(bW:0<L)(H:p×p):H∈fF a c Z L M↔zZ a c Z L M H:=by constructor;{intro bd;rcases bd with⟨⟨eo,hx⟩,gx⟩;have dD:H.2≠0:=by{intro c8;simpa[c8]using(bW.trans_le eo).ne'};exact⟨dD,eo,hx,gx.1,gx.2⟩};{rintro⟨m4,eo,hx,eh,fO⟩;exact⟨⟨eo,hx⟩,eh,fO⟩}
lemma Mt{aw b2:Type*}[NormedAddCommGroup aw][NormedAddCommGroup b2](H:WithLp 2 (aw×b2)):f ((iF H).1) ≤ f H:=by rw[←eO (bg _) (bg _)];rw[w9];exact l4 (a5 _)
lemma Mu{aw b2:Type*}[NormedAddCommGroup aw][NormedAddCommGroup b2](H:WithLp 2 (aw×b2)):f ((iF H).2) ≤ f H:=by rw[←eO (bg _) (bg _)];rw[w9];exact le_add_of_nonneg_left (a5 _)
lemma Ai(j q:P):f ((cz j).1-(cz q).1) ≤ f (j-q):=_B (f (z8 (j-q))) (_A (f ((iF (z8 (j-q))).1)) (by congr 1) (Mt _)) (Dc _ _)
lemma Aj(j q:P):f ((cz j).2-(cz q).2) ≤ f (j-q):=_B (f (z8 (j-q))) (_A (f ((iF (z8 (j-q))).2)) (by congr 1) (Mu _)) (Dc _ _)
def fT (o:p):p:=conj o/(f o:p)
lemma Mv(o:p)(aC:o≠0):f (fT o)=1:=by unfold fT;rw[js,iB,cw,bx,b6 (norm_pos_iff.mpr aC),div_self (norm_ne_zero_iff.mpr aC)]
lemma Mw(o C:p)(a4:b)(gZ:0<a4)(aC:a4 ≤ f o)(cy:a4 ≤ f C):f (fT o-fT C) ≤ (2/a4)*f (o-C):=by have mz:0<f o:=gZ.trans_le aC;have Ak:0<f C:=gZ.trans_le cy;have mb:fT o-fT C=(conj o-conj C)/(f o:p)+conj C*(((f C:b)-f o)/(f o*f C):b):=by{unfold fT;push_cast;field_simp[mz.ne',Ak.ne'];ring};rw[mb];exact (_C (f (o-C)/f o+f (o-C)/f o) (_C (f (o-C)/f o+|f C-f o|/f o) (_B (f ((conj o-conj C)/(f o:p))+f (conj C*(((f C:b)-f o)/(f o*f C):b))) (eA _ _) (by rw[js,qC (conj o) (conj C),←map_sub,iB,cw,bx,b6 mz,bl,iB,cw,bx];rw[dQ,b6 (ec mz Ak)];field_simp;rw[qC])) (by gcongr;simpa[qz]using abs_norm_sub_norm_le o C)) (by have ck:1/f o ≤ 1/a4:=l7 gZ aC;have bZ:f (o-C)*av (f o) ≤ f (o-C)*av a4:=by{simpa[jv]using(aF ck (bg (o-C)))};rw[dR,dR];exact (_B (2*(f (o-C)*av a4)) (_A (2*(f (o-C)*av (f o))) (by ring) (aF bZ (by norm_num))) (by ring))))
lemma Mx(g o cs db:p)(a4:b)(gZ:0<a4)(aC:a4 ≤ f o)(jO:a4 ≤ f db):f (cV g o-cV cs db) ≤ f (g-cs)+f cs*((2/a4)*f (o-db)):=by have h8:o≠0:=norm_ne_zero_iff.mp (m8 (gZ.trans_le aC));have Xt:db≠0:=norm_ne_zero_iff.mp (m8 (gZ.trans_le jO));(rw[show cV g o=g*fT o by unfold cV fT;ring,show cV cs db=cs*fT db by unfold cV fT;ring]);(rw[show g*fT o-cs*fT db=(g-cs)*fT o+cs*(fT o-fT db)by ring]);exact (_Q (_B (f ((g-cs)*fT o)+f (cs*(fT o-fT db))) (eA _ _) (by rw[bl,bl,Mv o h8,Y4])) (bE ez (aF (Mw o db a4 gZ aC jO) (bg cs))))
def hR(a:d)(c Z L M b5:b):b:=b5+(Z*M+c/a+b5)*(2/(L-b5))*b5
def hg(a:d)(c Z L M b5:b):b:=Z+(Z*b5+hR a c Z L M b5)/(L-b5)
def jI(a:d)(c Z L M b5:b):b:=c+a*hR a c Z L M b5
lemma Al(a:d)(u:0<a)(c Z L M:b)(_m2:0 ≤ c)(bo:0 ≤ Z)(bW:0<L){H:p×p}(bd:H∈fF a c Z L M):f (H.1) ≤ Z*M+c/a:=by rcases bd with⟨⟨UZ,hx⟩,eh,fO⟩;have bw:(0:b)<a:=by{exact_mod_cast u};have aC:H.2≠0:=by{intro aC;have:L ≤ f (H.2):=UZ;simpa[aC]using(bW.trans_le this).ne'};rw[←z1 H.1 H.2 aC];exact (_Q (_Q (Dk _) (bE eh fO)) (bE (aF hx bo) ez))
lemma My(V aQ:p):|V.re| ≤ |aQ.re|+f (V-aQ):=by exact (_C (|aQ.re|+|(V-aQ).re|) (_A (|aQ.re+(V-aQ).re|) (by congr 1;simp) (gc _ _)) (bE ez (ju _)))
lemma Mz(V aQ:p):|V.im| ≤ |aQ.im|+f (V-aQ):=by exact (_C (|aQ.im|+|(V-aQ).im|) (_A (|aQ.im+(V-aQ).im|) (by congr 1;simp) (gc _ _)) (bE ez (xb _)))
lemma MA(a:d)(u:0<a)(c Z L M b5:b)(aq:0 ≤ c)(bo:0 ≤ Z)(a0:0 ≤ b5)(ic:b5<L){H v:p×p}(bd:H∈fF a c Z L M)(gx:f (v.1-H.1) ≤ b5)(dD:f (v.2-H.2) ≤ b5):v∈fF a (jI a c Z L M b5) (hg a c Z L M b5) (L-b5) (M+b5):=by let hh:=L-b5;let aw:=hR a c Z L M b5;have Am:0<hh:=sub_pos.mpr ic;rcases bd with⟨⟨eo,hx⟩,eh,fO⟩;have hi:hh ≤ f (v.2):=by{have Xu:=Dl H.2 v.2;rw[qC]at dD;dsimp[hh];linarith};have kL:f (v.2) ≤ M+b5:=by{exact (_C (f (H.2)+f (v.2-H.2)) (by simpa using eA H.2 (v.2-H.2)) (by linarith))};have MB:hh ≤ f (H.2):=by{linarith};have An:=Al a u c Z L M aq bo (C4 a0 ic) (show H∈fF a c Z L M from⟨⟨eo,hx⟩,eh,fO⟩);have Xv:f (v.1) ≤ Z*M+c/a+b5:=by{exact (_C (f (H.1)+f (v.1-H.1)) (by simpa using eA H.1 (v.1-H.1)) (by linarith))};have Xw:0 ≤ Z*M+c/a:=(bg H.1).trans An;have Ao:0 ≤ 2/hh:=by{positivity};have MC:0 ≤ aw:=by{dsimp[aw,hR];positivity};have Ap:f (cV v.1 v.2-cV H.1 H.2) ≤ aw:=by{have h:=Mx v.1 v.2 H.1 H.2 hh Am hi MB;dsimp[aw,hR];exact (_B (b5+(Z*M+c/a+b5)*((2/hh)*b5)) (_Q h (by apply bE gx;apply ea;{exact An.trans (l4 a0)};{exact aF dD Ao};{exact aA Ao (bg _)};{positivity})) (by dsimp[hh];ring))};refine⟨⟨hi,kL⟩,?_,?_⟩;{have es:=(My (cV v.1 v.2) (cV H.1 H.2)).trans (bE eh Ap);dsimp[hg];have gt:0 ≤ f (v.2):=bg _;have cb:Z*b5+aw ≤ ((Z*b5+aw)/hh)*f (v.2):=by{have yh:0 ≤ Z*b5+aw:=fJ (aA bo a0) MC;exact (_O (by field_simp) (aF hi (cj yh Am.le)))};exact (_P (_Q (_Q es (by have bY:=Dl H.2 v.2;rw[qC]at dD;(nlinarith[aF (show f (H.2) ≤ f (v.2)+b5 by linarith) bo]))) (bE (le_refl (Z*f (v.2))) cb)) (by dsimp[aw,hh];ring))};{have es:=(Mz (cV v.1 v.2) (cV H.1 H.2)).trans (bE fO Ap);dsimp[jI];have bw:(0:b)<a:=by{exact_mod_cast u};exact (_P es (by dsimp[aw];field_simp))}
lemma uL(a:d)(u:0<a)(c Z L M b5:b)(aq:0 ≤ c)(bo:0 ≤ Z)(a0:0 ≤ b5)(ic:b5<L):fK b5 (cI a c Z L M)⊆cI a (jI a c Z L M b5) (hg a c Z L M b5) (L-b5) (M+b5):=by intro q cY;rw[sG]at cY;rcases cY with⟨j,bF,dw⟩;exact MA a u c Z L M b5 aq bo a0 ic bF ((Ai q j).trans (by simpa[qB]using dw.le)) ((Aj q j).trans (by simpa[qB]using dw.le))
def bs (a:d):b:=w a (-(7/4))
lemma mB(a:d):0 ≤ bs a:=bj a _
lemma kg:aa bs J (nhds 0):=by change aa (λa:d ↦ w a (-(7/4:b))) J (nhds 0);(exact gm (show(0:b)<7/4 by norm_num))
lemma rj:aa (λa:d ↦ (a:b)*bs a) J (nhds 0):=by (have h:=gm (show(0:b)<3/4 by norm_num));apply h.congr';filter_upwards[ba]with a u;(rw[show(a:b)=w a 1 by simp[w]]);rw[bs,←cH u];congr 1;ring
lemma nK:aa (λa:d ↦ (a:b)*ac a) J (nhds r):=by have h:=xR.const_mul r;convert h using 1;{funext a;unfold ac af;push_cast;ring};{ring_nf}
lemma MD(a:d)(u:0<a){k5 k6 n8 n9 oa ob oc od:b}(aq:k5 ≤ k6)(bo:n8 ≤ n9)(c4:ob ≤ oa)(bH:oc ≤ od):fF a k5 n8 oa oc⊆fF a k6 n9 ob od:=by intro H bd;rcases bd with⟨⟨wy,p0⟩,U0,U1⟩;refine⟨⟨c4.trans wy,p0.trans bH⟩,?_,?_⟩;{exact U0.trans (bX bo (bg _))};{exact U1.trans (dj aq (by exact_mod_cast u.le))}
lemma uM(a:d)(u:0<a){k5 k6 n8 n9 oa ob oc od:b}(aq:k5 ≤ k6)(bo:n8 ≤ n9)(c4:ob ≤ oa)(bH:oc ≤ od):cI a k5 n8 oa oc⊆cI a k6 n9 ob od:=λ_ cY ↦ MD a u aq bo c4 bH cY
lemma MH(a:d)(u:0<a)(c Z L M:b)(aq:0 ≤ c)(bo:0 ≤ Z)(bW:0<L):fF a c Z L M⊆h6 (0:p) (Z*M+c/a)×ˢh6 (0:p) M:=by intro H bd;have aP:=Al a u c Z L M aq bo bW bd;exact⟨(by simpa[xd,nj]using aP),(by have aC:=bd.1.2;simpa[xd,nj]using aC)⟩
lemma Au(a:d)(u:0<a)(c Z L M:b)(aq:0 ≤ c)(bo:0 ≤ Z)(bW:0<L):volume (fF a c Z L M)≠⊤:=by have uO:xm (h6 (0:p) (Z*M+c/a)×ˢh6 (0:p) M):=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _);exact((measure_mono (MH a u c Z L M aq bo bW)).trans_lt uO.measure_lt_top).ne
lemma MI(a:d)(u:0<a)(c Z L M:b)(aq:0 ≤ c)(bo:0 ≤ Z)(bW:0<L):volume.real (fF a c Z L M)=4*Z*(c/a)*∫o:p in eW L M,f o:=by let x:=fF a c Z L M;have aH:=uG a c Z L M;have lN:=Au a u c Z L M aq bo bW;have lJ:Z2 (x.indicator λ_:p×p ↦ (1:b)):=(sM lN).integrable_indicator aH;rw[←setIntegral_one_eq_measureReal,←Z4 aH];rw[Dg];rw[integral_prod_symm _ lJ];rw[←Z4 (kd L M)];apply sw (Z5 (Z0 λo ↦ ?_));{rw[←Z3]};{by_cases hbAnn:o∈eW L M;{rw[jX hbAnn];have aC:o≠0:=by{intro h8;have:=hbAnn.1;simpa[h8]using(bW.trans_le this).ne'};(rw[show(∫g:p,x.indicator (λ_:p×p ↦ (1:b)) (g,o))=∫g:p in eM a c Z o,(1:b)by rw[←Z4 (rb a c Z o aC)];apply Z5;filter_upwards[]with g;by_cases aP:g∈eM a c Z o;{rw[jX aP];rw[jX (show(g,o)∈x from⟨hbAnn,aP⟩)]};{rw[i8 aP];(rw[i8 (show(g,o)∉x by intro eD;exact aP eD.2)])}]);rw[setIntegral_one_eq_measureReal,uE a u c Z o aC aq bo];ring};{rw[i8 hbAnn];rw[Y3];apply integral_eq_zero_of_ae;filter_upwards[]with g;(simp only[i8 (show(g,o)∉x by intro eD;exact hbAnn eD.1),Pi.zero_apply])}}
lemma Av(a:d)(u:0<a)(c Z L M:b)(aq:0 ≤ c)(bo:0 ≤ Z)(bW:0<L):volume.real (cI a c Z L M)=4*Z*(c/a)*∫o:p in eW L M,f o:=by unfold cI;rw[l9,mA.measure_preimage (uG a c Z L M).nullMeasurableSet,←l9];exact MI a u c Z L M aq bo bW
lemma Aw(a:d)(u:0<a)(c Z L M:b)(aq:0 ≤ c)(bo:0 ≤ Z)(bW:0<L):volume (cI a c Z L M)≠⊤:=by unfold cI;rw[mA.measure_preimage (uG a c Z L M).nullMeasurableSet];exact Au a u c Z L M aq bo bW
lemma MK:Z2 (aX:P → b):=((mA.integrable_comp_emb Ac).2 z4).congr (Z0 λq ↦ (Ad q).symm)
lemma Ax:l8 (aX:P → b):=by unfold aX;fun_prop
lemma ML(D:b):l8 (cU D):=by unfold cU;fun_prop
def dZ(a:d):b:=4*B (-(bs a^2/(4*aI a^2)))
lemma MM(a:d)(u:0<a):bs a^2/(4*aI a^2)=(1/4:b)*w a (1/2):=by unfold bs aI;rw[dK u,dK u];(rw[show(-(7/4:b))*(2:d)=1/2+((-2:b)*(2:d))by norm_num]);rw[cH u];(rw[show(-2:b)*(2:d)=-(2*(2:b))by norm_num]);have fp:w a ((-2:b)*(2:d))≠0:=(cn u _).ne';have MN:w a (-(2*(2:b)))≠0:=(cn u _).ne';field_simp[fp,MN];exact mul_div_cancel_right₀ _ (cn u _).ne'
lemma MO:aa (λa:d ↦ (af a:b)/w a 2) J (nhds 1):=by have h:=xR.inv₀ one_ne_zero;simpa only[inv_one]using h.congr' (by filter_upwards[ba]with a u;unfold af w;push_cast;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};field_simp;exact lh (a:b) 2)
lemma px:aa (λa:d ↦ (af a:b)*dZ a) J (nhds 0):=by have ei:=kR 2 (1/2) (1/4) (by norm_num) (by norm_num);have h:=(MO.mul ei).const_mul (4:b);simp only[Y3]at h;apply h.congr';filter_upwards[ba]with a u;unfold dZ;rw[MM a u];field_simp[(cn u 2).ne']
lemma Az{j:b}(fo:0 ≤ j)(YV:j ≤ 1/2):aY j=j:=by have ib:j∈Set.Ioc (-1/2) (1/2):=by{constructor<;>linarith};rw[aY,xZ j j ib ⟨0,(by norm_num)⟩];exact bv fo
def mE(a:d)(l:R (2*a))(e:b):p:=av ((O (2*a+1:b):p))*∑n:s (2*a+1),(aM (l n):p)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((e/a:b):p)*ab)
lemma AA(a:d)(l:R (2*a))(e:b):Y0 (ca a l) (mE a l e) e:=by unfold ca mE;apply qn;have er:∀n:s (2*a+1),Y0 (λx:b ↦ (aM (l n):p)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((x/a:b):p)*ab)) ((aM (l n):p)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((e/a:b):p)*ab)) e:=by{intro n;have fq:Y0 (λx:b ↦ (aS a n:p)*((x/a:b):p)*ab) (((aS a n/a:b):p)*ab) e:=by{have h:=(((kp e).div_const (a:b)).ofReal_comp.const_mul (aS a n:p)).mul_const ab;simpa[dR]using h};simpa only[dt,i6,dq]using(qn ((aM (l n):p)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)) fq.cexp)};exact CU (u:=ed) (λn _ ↦ er n)
lemma AB(a:d)(l:R (2*a))(e:b):f (mE a l e) ≤ O (2*a+1:b):=by by_cases u:a=0;{subst a;simp[mE,aS]};have eq:0<a:=ok u;have bG:0<O (2*a+1:b):=by{positivity};have er:∀n:s (2*a+1),f ((aM (l n):p)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((e/a:b):p)*ab)) ≤ 1:=by{intro n;have oL:|aM (l n)|=1:=by{cases l n<;>simp[aM]};have bt:f (al ((aS a n:p)*((e/a:b):p)*ab))=1:=by{rw[gp];simp[dC]};rw[bl,bl,bl,bl,bt,cw,bx,oL];simp only[bl,cw,bx,qo,Y6,Y4];have ff:=qM a eq n;nlinarith[cB (aS a n/(a:b))]};unfold mE;rw[bl,norm_inv,cw,bx,b6 bG];exact (_B (av (O (2*a+1:b))*∑_j:s (2*a+1),(1:b)) (by gcongr;exact(sc _ _).trans (ce λn _ ↦ er n)) (by rw[iA,h3,g6];simp only[h4];have eH:=fA ((by positivity):(0:b) ≤ 2*a+1);norm_num at eH ⊢;field_simp[bG.ne'];nlinarith))
def f5(a:d)(e:b)(n:s (2*a+1)):p:=av ((O (2*a+1:b):p))*(((aS a n/a:b):p)*ab)*(((aS a n/a:b):p)*ab)*al ((aS a n:p)*((e/a:b):p)*ab)
lemma AC (a:d)(l:R (2*a))(e:b):ca a l e=∑n:s (2*a+1),(aM (l n):p)*f5 a e n:=by unfold ca f5;rw[cX];apply bI rfl;intro n hY;ring
lemma MX(a:d)(l:R (2*a))(e:b):(ca a l e).re=∑n:s (2*a+1),(f5 a e n).re*aM (l n):=by rw[AC];rw[q0];apply bI rfl;intro n hY;simp only[dC,hy,iz,Y5,g7];ring
lemma MY(a:d)(l:R (2*a))(e:b):(ca a l e).im=∑n:s (2*a+1),(f5 a e n).im*aM (l n):=by rw[AC];change Complex.imCLM (∑n:s (2*a+1),(aM (l n):p)*f5 a e n)=_;rw[su];apply bI rfl;intro n hY;change((aM (l n):p)*f5 a e n).im=_;simp only[fW,hy,iz,Y5,gL];ring
lemma AD(a:d)(u:0<a)(e:b)(n:s (2*a+1)):f (f5 a e n) ≤ av (O (2*a+1:b)):=by have bG:0<O (2*a+1:b):=by{positivity};unfold f5;rw[bl,bl,bl,norm_inv,cw,bx,b6 bG,gp];have bt:(((aS a n:p)*((e/a:b):p)*ab).re)=0:=by{simp[dC]};rw[bt,qx,Y4];simp only[cw,bx,bl,qo,Y4];have ff:=qM a u n;have eH:|aS a n/(a:b)|^2 ≤ 1:=by{nlinarith[cB (aS a n/(a:b))]};nlinarith[inv_nonneg.mpr bG.le]
lemma MZ(a:d)(u:0<a)(e:b):∑n:s (2*a+1),(f5 a e n).re^2 ≤ 1:=by have bG:0<O (2*a+1:b):=by{positivity};have er:∀n:s (2*a+1),(f5 a e n).re^2 ≤ av (O (2*a+1:b))^2:=by{intro n;have eh:=ju (f5 a e n);have bY:=AD a u e n;have eH:=(eO (cB (f5 a e n).re) (inv_nonneg.mpr bG.le)).2 (eh.trans bY);simpa only[fI]using eH};exact (_B (∑_j:s (2*a+1),av (O (2*a+1:b))^2) (ce λn _ ↦ er n) (by rw[iA,h3,g6];simp only[h4];push_cast;rw[qp,fA (by positivity)];field_simp))
lemma M0(a:d)(u:0<a)(e:b):∑n:s (2*a+1),(f5 a e n).im^2 ≤ 1:=by have bG:0<O (2*a+1:b):=by{positivity};have er:∀n:s (2*a+1),(f5 a e n).im^2 ≤ av (O (2*a+1:b))^2:=by{intro n;have fO:=xb (f5 a e n);have bY:=AD a u e n;have eH:=(eO (cB (f5 a e n).im) (inv_nonneg.mpr bG.le)).2 (fO.trans bY);simpa only[fI]using eH};exact (_B (∑_j:s (2*a+1),av (O (2*a+1:b))^2) (ce λn _ ↦ er n) (by rw[iA,h3,g6];simp only[h4];push_cast;rw[qp,fA (by positivity)];field_simp))
lemma rm(K:d)(g:s K → b)(e:b)(aR:0<e)(bc:∑F,g F^2 ≤ 1):Y (λl:s K → Bool ↦ e ≤ |∑F,g F*aM (l F)|) ≤ 2*B (-e^2/2):=by let bq:b:=∑F,g F^2;have M1:0 ≤ bq:=by{dsimp[bq];exact k7 λF _ ↦ a5 (g F)};by_cases hSz:bq=0;{have aP:∀F,g F=0:=by{intro F;have fZ:g F^2 ≤ bq:=by{dsimp[bq];exact qs (λn _ ↦ a5 (g n)) (h1 F)};rw[hSz]at fZ;nlinarith[a5 (g F)]};simp only[aP,Y5,Finset.sum_const_zero,sn];have fw:¬e ≤ 0:=not_le.mpr aR;rw[Y];simp only[fw,filter_const,↓reduceIte,Finset.card_empty,Nat.cast_zero,l5];positivity};{have Xx:0<bq:=sr M1 (Ne.symm hSz);have Xy:bq ≤ 1:=by{simpa[bq]using bc};have ch:=Eu K g e aR.le;have sZ:-e^2/(2*bq) ≤ -e^2/2:=by{have pp:e^2/2 ≤ e^2/(2*bq):=(oq (a5 e) (by positivity) (by nlinarith));simpa only[neg_div]using i7 pp};exact ch.trans (aF (Z1.mpr (by simpa[bq]using sZ)) (by norm_num))}
lemma M2(a:d)(u:0<a)(e bB:b)(jm:0<bB):Y (λl:R (2*a) ↦ bB ≤ f (ca a l e)) ≤ 4*B (-(bB/2)^2/2):=by have eh:=rm (2*a+1) (λn ↦ (f5 a e n).re) (bB/2) (iE jm) (MZ a u e);have fO:=rm (2*a+1) (λn ↦ (f5 a e n).im) (bB/2) (iE jm) (M0 a u e);exact (_B (2*B (-(bB/2)^2/2)+2*B (-(bB/2)^2/2)) (_C (Y (λl:R (2*a) ↦ bB/2 ≤ |(ca a l e).re|)+Y (λl:R (2*a) ↦ bB/2 ≤ |(ca a l e).im|)) (_C (Y (λl:R (2*a) ↦ bB/2 ≤ |(ca a l e).re|∨bB/2 ≤ |(ca a l e).im|)) (by apply hb;intro l cf;by_contra hboth;push Not at hboth;have bY:=Dk (ca a l e);linarith) (hE _ _)) (by apply bE;{simpa only[MX]using eh};{simpa only[MY]using fO})) (by ring))
lemma kW{a2 I:Type*}[b9 a2][Y2 a2][b9 I](X:I → a2 → Prop):Y (λl ↦ ∃F,X F l) ≤ ∑F,Y (X F):=by (classical have tf:∀x:Finset I,Y (λl:a2 ↦ ∃F∈x,X F l) ≤ ∑F∈x,Y (X F):=by{intro x;(induction x using wS with|empty=>simp[Y]|@insert F x fZ bk=>exact (_B (Y (X F)+∑n∈x,Y (X n)) (_C (Y (X F)+Y (λl:a2 ↦ ∃n∈x,X n l)) (_A (Y (λl:a2 ↦ X F l∨∃n∈x,X n l)) (by apply co Y;funext l;apply propext;simp) (hE _ _)) (by gcongr)) (by rw[wT fZ])))};simpa using tf ed)
def mF(a:d):b:=w a (1/8)
lemma uR(a:d)(u:0<a)(e:b)(aR:e∈i9 (-(r*a)) (r*a)):∃g:s (af a),0 ≤ e-ay a g∧e-ay a g<2*ac a:=by let bJ:d:=af a;let j:b:=(e+r*a)*bJ/(2*r*a);have aV:(0:b)<a:=by{exact_mod_cast u};have eK:(0:b)<bJ:=by{exact_mod_cast eI a};have cS:0<2*r*(a:b):=by{positivity};have fo:0 ≤ j:=by{dsimp[j];exact cj (aA (by linarith[aR.1]) eK.le) cS.le};have M3:j<bJ:=by{rw[kn cS];have Xz:e+r*a<2*r*a:=by{linarith[aR.2]};nlinarith};let g:s bJ:=⟨ee j,(CL fo).2 M3⟩;refine⟨g,?_,?_⟩;{have e5:=jS fo;have pz:e-ay a g=(2*r*a/bJ)*(j-ee j):=by{dsimp[g,j,bJ];unfold ay;have mG:(af a:b)≠0:=by{positivity};field_simp[mG,aV.ne',eb];ring};rw[pz];exact aA (by positivity) (Y9.mpr e5)};{have e5:=l3 j;have pz:e-ay a g=(2*r*a/bJ)*(j-ee j):=by{dsimp[g,j,bJ];unfold ay;have mG:(af a:b)≠0:=by{positivity};field_simp[mG,aV.ne',eb];ring};rw[pz];have cb:0<2*r*(a:b)/bJ:=by{positivity};have f1:j-(ee j:b)<1:=by{linarith};exact (_P (lg f1 cb) (by unfold ac;dsimp[bJ];ring))}
lemma uS(a:d)(e:b)(n:A):W a (e+2*r*a) n=W a e n:=by by_cases u:a=0;{subst a;simp};have aV:(a:b)≠0:=by{exact_mod_cast u};rw[ys];have mH:W a (2*r*a) n=1:=by{unfold W;have e3:((((n:b)*(2*r*a))/a:b):p)*ab=(((n:b)*(2*r):b):p)*ab:=by{push_cast;field_simp[aV]};rw[e3,Vy];have oR:=Real.sin_int_mul_two_pi_sub (0:b) n;simp only[g7,Real.sin_zero,neg_zero]at oR;rw[Real.cos_int_mul_two_pi,oR];norm_num};rw[mH,Y4]
lemma M4(a:d)(l:R (2*a))(e:b):ca a l (e+2*r*a)=ca a l e:=by unfold ca;congr 1;apply bI rfl;intro n hY;congr 1;have fs:al ((aS a n:p)*(((e+2*r*a)/a:b):p)*ab)=W a (e+2*r*a) (eS a n):=by{unfold W;rw[oZ];congr 1;simp only[dR,Complex.ofReal_mul,Complex.ofReal_add];ring};have gQ:al ((aS a n:p)*((e/a:b):p)*ab)=W a e (eS a n):=by{unfold W;rw[oZ];congr 1;simp only[dR,Complex.ofReal_mul];ring};rw[fs,gQ,uS]
lemma M5(a:d)(l:R (2*a))(j q:b):f (ca a l q-ca a l j) ≤ O (2*a+1:b)*|q-j|:=by by_cases cL:j ≤ q;{have cm:=h5 (f:=ca a l) (f':=mE a l) (a:=j) (b:=q) (C:=O (2*a+1:b)) (λe iZ ↦ (AA a l e).hasDerivWithinAt) (λe iZ ↦ AB a l e) q (Zm.mpr cL);simpa[bv (Y9.mpr cL)]using cm};{have hk:q ≤ j:=jW cL;have cm:=h5 (f:=ca a l) (f':=mE a l) (a:=q) (b:=j) (C:=O (2*a+1:b)) (λe iZ ↦ (AA a l e).hasDerivWithinAt) (λe iZ ↦ AB a l e) j (Zm.mpr hk);rw[←jt,neg_sub];simpa[nb (Zd.mpr hk)]using cm}
def b3(a:d):b:=mF a+2*O (2*a+1:b)*ac a
lemma M9(a:d)(g o:s (af a)):ay a o-ay a g=2*ac a*((o:b)-(g:b)):=by unfold ay ac;ring
lemma Na(a:d)(g o:s (af a))(eD:o.val=g.val+1):ay a o-ay a g=2*ac a:=by rw[M9];have h7:(o:b)-(g:b)=1:=by{have XA:(o:b)=(g:b)+1:=by{exact_mod_cast eD};linarith};rw[h7,Y4]
lemma Nh{a2:Type*}[b9 a2][Y2 a2](X aT:a2 → Prop)(Ul:∀j,aT j → X j):Y (λj ↦ X j∧¬aT j)=Y X-Y aT:=by (classical rw[←kz,←kz,←kz];unfold cD;rw[←sub_div,←qi];congr 1;apply bI rfl;intro j p5;by_cases c0:aT j;{have gg:=Ul j c0;simp[c0,gg]};{by_cases gg:X j<;>simp[c0,gg]})
end T
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
open Asymptotics
abbrev fU:=s 2 → b
abbrev bR:=EuclideanSpace b (s 2)
def dd(c:fU):bR:=WithLp.toLp 2 c
def pA(j:bR):fU:=λC ↦ j C
@[simp]lemma dd_pA(j:bR):dd (pA j)=j:=by ext C;rfl
def bb(c:fU):aE:=λC ↦ if h:C.val<2 then c (Fin.castLT C h)else 0
@[simp]lemma XB(c:fU)(C:s 2):bb c (oy (by omega) C)=c C:=by change(if h:C.val<2 then c ⟨C.val,h⟩else 0)=c C;rw[dif_pos C.isLt]
lemma AE(c:fU):bn (bb c)=f (dd c)^2:=by rw[qr];unfold bn dd;rw[xf,lf];simp[bb]
def c9(a:d)(l:R (2*a))(i:b):bR:=dd (λC ↦ dx a l i (oy (by omega) C))
def hS(a:d)(i cr:b):Prop:=∀c:fU,cr*(2*a+1:b)*f (dd c)^2 ≤ ∑n:s (2*a+1),(bL a i (bb c) n)^2
lemma Ni(c:fU)(V:aE):mi (bb c) V=∑C:s 2,c C*V (oy (by omega) C):=by unfold mi bb;rw[xf,lf];simp
lemma Nj(c:fU)(V:aE):(∑C:s 2,c C*V (oy (by omega) C))=⟪dd c,dd (λC ↦ V (oy (by omega) C))⟫:=by simp[dd,VP,dotProduct,dq]
lemma AF(a:d)(i:b)(c:bR):df.dv.fd (R (2*a)) (λl ↦ al (((⟪c,c9 a l i⟫:b):p)*ab))=b4 a i (bb (pA c)):=by unfold b4;apply co (df.dv.fd (R (2*a)));funext l;congr 2;rw[Ni,Nj];simp[c9,dd_pA]
lemma Nk(a:d)(i cr:b)(cd:hS a i cr)(c:bR)(aq:f c ≤ d6 a):f (df.dv.fd (R (2*a)) (λl ↦ al (((⟪c,c9 a l i⟫:b):p)*ab))) ≤ B (-(cr/r^2*f c^2)):=by rw[AF];let Q:fU:=pA c;let V:aE:=bb Q;have bY:bn V=f c^2:=by{dsimp[V,Q];rw[AE,dd_pA]};have bN:|av (O (2*a+1:b))| *(∑C:s 4,|V C|)/r<1/2:=by{apply y7 a V;have Nl:f (fB V)=f c:=by{rw[←w8 (bg _) (bg _),←oS,bY]};exact Nl.trans_le aq};have es:f (b4 a i V) ≤ B (-((av (O (2*a+1:b))/r)^2*(cr*(2*a+1:b)*bn V))):=by{rw[oN];apply tv;rw[x8 a i V (av (O (2*a+1:b))) bN];have ms:cr*(2*a+1:b)*bn V ≤ ∑n:s (2*a+1),(bL a i V n)^2:=by{dsimp[V];rw[AE];exact cd Q};exact aF ms (a5 _)};convert es using 1;have iK:(0:b)<2*a+1:=by{positivity};have bG:O (2*a+1:b)^2=(2*a+1:b):=fA iK.le;congr 2;rw[bY,g8,qp,bG];field_simp[eb]
def hT (a:d)(i:b)(c:bR):p:=df.dv.fd (R (2*a)) (λl ↦ al (((⟪c,c9 a l i⟫:b):p)*ab))
lemma Nm(a:d)(i:b)(c:bR):hT a i c=b4 a i (bb (pA c)):=AF a i c
lemma Nn(a:d)(i:b)(c:bR):f (hT a i c) ≤ 1:=by rw[Nm];exact zE _ _ _
lemma uY:dS b bR=2:=by simp[bR]
lemma No(D:b)(a9:0<D)(aQ:bR):(∫c:bR,al (-((D^2/2:b):p)*f c^2+ab*(⟪aQ,c⟫:p)))=((r:p)/((D^2/2:b):p))^((dS b bR:p)/2)*al (-((f aQ^2/(2*D^2):b):p)):=by have h:=VQ (V:=bR) (b:=((D^2/2:b):p)) (by change 0<D^2/2;positivity) ab aQ;rw[h];congr 2;rw[C5];push_cast;field_simp[a9.ne'];ring
def pB(a:d)(i D:b)(q:bR):p:=df.dv.fd (R (2*a)) (λl ↦ al (-((f (c9 a l i-q)^2/(2*D^2):b):p)))
lemma AG(a:d)(i D:b)(q c:bR)(l:R (2*a)):al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,c9 a l i⟫:b):p)*ab)=al (-((D^2/2:b):p)*f c^2+ab*(⟪c9 a l i-q,c⟫:p)):=by rw[←iy,←iy];congr 1;rw[inner_sub_left];simp only[real_inner_comm c];push_cast;ring
lemma AH(a:d)(i D:b)(a9:0<D)(q:bR)(l:R (2*a)):Z2 (λc:bR ↦ al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,c9 a l i⟫:b):p)*ab)):=by have h:=os (V:=bR) (b:=((D^2/2:b):p)) (by change 0<D^2/2;positivity) ab (c9 a l i-q);exact h.congr (Z0 λc ↦ (AG a i D q c l).symm)
lemma Np(a:d)(i D:b)(a9:0<D)(q:bR)(l:R (2*a)):(∫c:bR,al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,c9 a l i⟫:b):p)*ab))=((r:p)/((D^2/2:b):p))^((dS b bR:p)/2)*al (-((f (c9 a l i-q)^2/(2*D^2):b):p)):=by apply sw (Z5 (Z0 λc ↦ AG a i D q c l));exact No D a9 (c9 a l i-q)
theorem Nq(a:d)(i D:b)(a9:0<D)(q:bR):(∫c:bR,al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*hT a i c)=((r:p)/((D^2/2:b):p))^((dS b bR:p)/2)*pB a i D q:=by (rw[show(λc:bR ↦ al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*hT a i c)=(λc ↦ (∑l:R (2*a),al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,c9 a l i⟫:b):p)*ab))/(eB (R (2*a)):p))by funext c;unfold hT df.dv.fd;have bc:(∑l:R (2*a),al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,c9 a l i⟫:b):p)*ab))=(al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab))*∑l:R (2*a),al (((⟪c,c9 a l i⟫:b):p)*ab):=by{rw[cX]};rw[bc];ring]);rw[integral_div,integral_finsetSum];{simp_rw[Np a i D a9 q];unfold pB df.dv.fd;have bc:(∑l:R (2*a),((r:p)/((D^2/2:b):p))^((dS b bR:p)/2)*al (-((f (c9 a l i-q)^2/(2*D^2):b):p)))=((r:p)/((D^2/2:b):p))^((dS b bR:p)/2)*∑l:R (2*a),al (-((f (c9 a l i-q)^2/(2*D^2):b):p)):=by{rw[cX]};rw[bc];ring};{intro l _;exact AH a i D a9 q l}
def lO(D:b)(q c:bR):p:=al (((-(D^2/2)*f c^2:b):p))*al (-((⟪c,q⟫:b):p)*ab)
lemma AI(D:b)(q c:bR):f (lO D q c)=B (-(D^2/2)*f c^2):=by unfold lO;rw[bl,gp,gp];have dl:(((-(D^2/2)*f c^2:b):p)).re=-(D^2/2)*f c^2:=rfl;have eE:(-((⟪c,q⟫:b):p)*ab).re=0:=by{simp};rw[dl,eE,qx,Y4]
lemma AJ(D:b)(q c:bR):lO D q c=al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab):=by unfold lO;congr 2;push_cast;ring
lemma Nr(a:d)(i D:b)(a9:0<D)(q:bR):Z2 (λc ↦ lO D q c*hT a i c):=by (rw[show(λc:bR ↦ lO D q c*hT a i c)=(λc ↦ (∑l:R (2*a),al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,c9 a l i⟫:b):p)*ab))/(eB (R (2*a)):p))by funext c;rw[AJ];unfold hT df.dv.fd;have bc:(∑l:R (2*a),al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab)*al (((⟪c,c9 a l i⟫:b):p)*ab))=(al (-((D^2/2:b):p)*f c^2)*al (-((⟪c,q⟫:b):p)*ab))*∑l:R (2*a),al (((⟪c,c9 a l i⟫:b):p)*ab):=by{rw[cX]};rw[bc];ring]);exact(integrable_finsetSum (ed:Finset (R (2*a))) (λl _ ↦ AH a i D a9 q l)).div_const _
lemma Nt(D:b)(a9:0<D):((r:p)/((D^2/2:b):p))^((dS b bR:p)/2)=((2*r/D^2:b):p):=by rw[uY];norm_num;field_simp[a9.ne']
def lP(a:d)(i D:b)(q:bR):b:=cD (λl:R (2*a) ↦ B (-(f (c9 a l i-q)^2/(2*D^2))))
lemma Nu(a:d)(i D:b)(q:bR):pB a i D q=(lP a i D q:p):=by unfold pB lP df.dv.fd cD;push_cast;congr 1
lemma Nv(a:d)(i D delta:b)(a9:0<D)(dB:0 ≤ delta)(q:bR):Y (λl:R (2*a) ↦ f (c9 a l i-q) ≤ delta)*B (-(delta^2/(2*D^2))) ≤ lP a i D q:=by rw[←kz];change _ ≤ cD (λl:R (2*a) ↦ B (-(f (c9 a l i-q)^2/(2*D^2))));rw[dq,←oG];apply sY;intro l;by_cases cf:f (c9 a l i-q) ≤ delta;{rw[if_pos cf,Y4];apply Z1.mpr;have eH:f (c9 a l i-q)^2 ≤ delta^2:=by{nlinarith[bg (c9 a l i-q)]};exact i7 (dj eH (by positivity))};{rw[if_neg cf,Y3];positivity}
lemma AK(C:b)(cy:0<C):Z2 (λc:bR ↦ B (-C*f c^2)):=by have h:=(os (V:=bR) (b:=(C:p)) (by simpa using cy) 0 (0:bR)).norm;apply h.congr;filter_upwards[]with c;rw[gp];have bt:(-(C:p)*(f c:p)^2+0*(⟪(0:bR),c⟫:p))=((-C*f c^2:b):p):=by{push_cast;ring};rw[bt];rfl
lemma Nw(a:d)(i D:b)(a9:0<D)(q:bR):(2*r/D^2)*lP a i D q ≤ ∫c:bR,B (-(D^2/2)*f c^2)*f (hT a i c):=by have h:=norm_integral_le_integral_norm (μ:=volume) (λc:bR ↦ lO D q c*hT a i c);rw[show(∫c:bR,lO D q c*hT a i c)=((r:p)/((D^2/2:b):p))^((dS b bR:p)/2)*pB a i D q by apply sw (Z5 (Z0 λc ↦ (by rw[AJ])));exact Nq a i D a9 q,Nt D a9,Nu]at h;have Nx:0 ≤ lP a i D q:=by{unfold lP cD;positivity};simpa only[bl,cw,bx,b6 (by positivity:0<2*r/D^2),bv Nx,AI]using h
lemma Ny(a:d)(i D z:b)(a9:0<D)(eJ:0 ≤ z):(∫c:bR in{c|z ≤ f c},B (-(D^2/2)*f c^2)*f (hT a i c)) ≤ B (-(D^2/4)*z^2)*(r/(D^2/4)):=by let C:b:=D^2/4;let N:b:=B (-C*z^2);let aj:bR → b:=λc ↦ N*B (-C*f c^2);have cy:0<C:=by{dsimp[C];positivity};have cR:Z2 aj:=(AK C cy).const_mul N;exact(_B (∫c:bR,aj c) (_C (∫c:bR in{c|z ≤ f c},aj c) (by apply sN;{intro c _;positivity};{intro c aq;have pj:=Nn a i c;change z ≤ f c at aq;have nD:z^2 ≤ f c^2:=by{nlinarith[bg c]};have bt:B (-C*f c^2) ≤ B (-C*z^2):=Z1.mpr (by nlinarith[aF nD cy.le]);have lF:B (-(D^2/2)*f c^2)=B (-C*f c^2)*B (-C*f c^2):=by{rw[←e1];congr 1;dsimp[C];ring};rw[lF];unfold aj N;exact(_B ((B (-C*z^2)*B (-C*f c^2))*1) (by gcongr) (by ring))};{exact cR.integrableOn}) (oz cR (Z0 λ_ ↦ by unfold aj N;positivity))) (by unfold aj;rw[Z3,sA cy,uY];norm_num;dsimp[N,C];ring_nf))
lemma Nz(a:d)(i cr D:b)(iV:0<cr)(a9:0<D)(cd:hS a i cr):(∫c:bR,B (-(D^2/2)*f c^2)*f (hT a i c)) ≤ r/(cr/r^2)+B (-(D^2/4)*d6 a^2)*(r/(D^2/4)):=by let y:bR → b:=λc ↦ B (-(D^2/2)*f c^2)*f (hT a i c);let z:Set bR:=gd 0 (d6 a);let aj:bR → b:=λc ↦ B (-(cr/r^2)*f c^2);have cy:0<cr/r^2:=by{positivity};have cR:Z2 aj:=by{simpa[aj]using AK _ cy};have dG:Z2 y:=by{have h:=(Nr a i D a9 (0:bR)).norm;apply h.congr;filter_upwards[]with c;dsimp[y];rw[bl,AI]};have uZ:(∫c in z,y c) ≤ ∫c,aj c:=_C (∫c in z,aj c) (oA dG.integrableOn cR.integrableOn C7 λc aq ↦ (by have j8:B (-(D^2/2)*f c^2) ≤ 1:=by{rw[iD];exact li (Y8.mpr (by positivity)) (a5 _)};exact(_B (1*B (-(cr/r^2*f c^2))) (ea j8 (Nk a i cr cd c (mem_ball_zero_iff.mp aq).le) (bg _) qm) (by dsimp[aj];ring_nf)))) (oz cR (Z0 λ_ ↦ by dsimp[aj];positivity));have ds:(∫c in zᶜ,y c) ≤ B (-(D^2/4)*d6 a^2)*(r/(D^2/4)):=by{rw[show(zᶜ)={c:bR|d6 a ≤ f c}by ext c;simp[z]];exact Ny a i D (d6 a) a9 (by unfold d6;positivity)};rw[←integral_add_compl (s:=z) C7 dG];exact(_P (bE uZ ds) (by rw[show(∫c:bR,aj c)=r/(cr/r^2)by dsimp[aj];rw[sA cy,uY];norm_num]))
lemma NC (a:d)(i cr D delta:b)(iV:0<cr)(a9:0<D)(dB:0 ≤ delta)(cd:hS a i cr)(q:bR):Y (λl:R (2*a) ↦ f (c9 a l i-q) ≤ delta) ≤ (r/(cr/r^2)+B (-(D^2/4)*d6 a^2)*(r/(D^2/4)))/((2*r/D^2)*B (-(delta^2/(2*D^2)))):=by have dH:=aF (Nv a i D delta a9 dB q) (by positivity:0 ≤ 2*r/D^2);have bH:=(Nw a i D a9 q).trans (Nz a i cr D iV a9 cd);apply(fz (by positivity:0<(2*r/D^2)*B (-(delta^2/(2*D^2))))).2;exact(_Q (_O (by ring) dH) bH)
lemma NE(c:fU):dh (bb c)=0:=by unfold dh bb;norm_num
lemma NF(m:d):ps m ≤ (1/10000:b):=by unfold ps;have y8:(1:b) ≤ (m:b)+1:=by{exact_mod_cast C6 (Nat.zero_le m)};have dT:(1:b) ≤ ((m:b)+1)^2:=by{nlinarith};exact l7 (by norm_num) (by nlinarith)
lemma AL(a:d):(a:b)*ac a ≤ r:=by by_cases u:a=0;{subst a;simp[ac,ct.le]};have eq:0<a:=ok u;have bw:(0:b)<a:=by{exact_mod_cast eq};have eK:(a:b)^2 ≤ af a:=by{unfold af;push_cast;linarith};unfold ac;(rw[show(a:b)*(r*a/af a)=r*((a:b)^2/af a)by ring]);have cQ:(a:b)^2/af a ≤ 1:=by{rw[i5 ((by exact_mod_cast eI a):(0:b)<af a)];exact eK};nlinarith[ct]
def hU(t:d):b:=ps t/4
def go(t a:d):b:=w a (hU t)
def nN(t a:d)(l:R (2*a)):Prop:=∃g:s (af a),go t a ≤ f (ca a l (ay a g))
def dL(t a:d):b:=go t a+2*O (2*a+1:b)*ac a
lemma NG(t:d):0<hU t:=by unfold hU;exact gr (LW t) (by norm_num)
lemma NH(t a:d)(u:0<a):0<go t a:=by unfold go;exact cn u _
lemma NI(t a:d)(u:0<a):Y (nN t a) ≤ (af a:b)*(4*B (-(go t a/2)^2/2)):=by have nO:=NH t a u;exact (_B (∑_a:s (af a),4*B (-(go t a/2)^2/2)) (_C (∑g:s (af a),Y (λl:R (2*a) ↦ go t a ≤ f (ca a l (ay a g)))) (kW _) (by apply ce;intro g iY;exact M2 a u (ay a g) (go t a) nO)) (by rw[iA,h3,g6];simp only[h4]))
theorem NJ(t K:d):aa (λa:d ↦ (af a:b)^(K+1)*(4*B (-(go t a/2)^2/2))) J (𝓝 0):=by let N:b:=4*2^(K+1);have bD:0<2*hU t:=(ec (by norm_num) (NG t));have ei:=(kR (2*(K+1)) (2*hU t) (1/8) bD (by norm_num)).const_mul N;refine en (g:=λa:d ↦ N*(w a (2*(K+1))*B (-(1/8)*w a (2*hU t)))) (Z0 λa ↦ (by positivity)) ?_ ?_;{filter_upwards[ba]with a u;have u0:(af a:b) ≤ 2*w a 2:=by{simp only[af,w];norm_num;(nlinarith[show(1:b) ≤ a by exact_mod_cast u])};have NK:(af a:b)^(K+1) ≤ (2*w a 2)^(K+1):=(eP (by positivity) u0 _);have NL:w a 2^(K+1)=w a (2*(K+1)):=by{convert dK u 2 (K+1)using 1;norm_num};have NM:(af a:b)^(K+1) ≤ 2^(K+1)*w a (2*(K+1)):=by{exact (_P NK (by rw[Y7,NL]))};have u1:go t a^2=w a (2*hU t):=by{unfold go;simpa[dq]using dK u (hU t) 2};have bt:-(go t a/2)^2/2=-(1/8)*w a (2*hU t):=by{rw[g8,u1];ring};rw[bt];have fD:0 ≤ 4*B (-(1/8)*w a (2*hU t)):=by{positivity};exact (_P (bX NM fD) (by dsimp[N];ring))};{simpa[N]using ei}
theorem NN(t K:d):aa (λa:d ↦ (af a:b)^K*Y (nN t a)) J (𝓝 0):=by apply en (Z0 λa ↦ aA (by positivity) (iH _));{filter_upwards[ba]with a u;have mJ:=NI t a u;have hj:0 ≤ (af a:b)^K:=by{positivity};have:=aF mJ hj;convert this using 1};{convert NJ t K using 1;funext a;ring}
lemma NO(t a:d)(u:0<a)(l:R (2*a))(cq:¬nN t a l)(e:b)(aR:e∈bp (-(r*a)) (r*a)):f (ca a l e) ≤ dL t a:=by by_cases lZ:e=r*a;{subst e;let g:s (af a):=⟨0,eI a⟩;have aP:f (ca a l (ay a g))<go t a:=(gM λqd ↦ cq ⟨g,qd⟩);have e6:ay a g=-(r*a):=by{simp[g,ay]};have mH:=M4 a l (-(r*a));have e3:-(r*a)+2*r*a=r*a:=by{ring};rw[e3]at mH;rw[e6]at aP;rw[mH];unfold dL;have bo:0 ≤ ac a:=by{unfold ac;positivity};exact aP.le.trans (l4 (aA (aA (by norm_num) (e2 _)) bo))};{have u2:e∈i9 (-(r*a)) (r*a):=⟨aR.1,sr aR.2 lZ⟩;rcases uR a u e u2 with⟨g,hdiff0,f1⟩;have aP:f (ca a l (ay a g))<go t a:=(gM λqd ↦ cq ⟨g,qd⟩);have gh:=M5 a l (ay a g) e;rw[bv hdiff0]at gh;have gN:f (ca a l e) ≤ f (ca a l e-ca a l (ay a g))+f (ca a l (ay a g)):=by{have bM:ca a l e=(ca a l e-ca a l (ay a g))+ca a l (ay a g):=by{abel};exact (_O (co norm bM) (eA _ _))};unfold dL;have bG:0 ≤ O (2*a+1:b):=e2 _;exact (_P (_Q (_Q gN (by gcongr)) (bE (aF f1.le bG) aP.le)) (by ring))}
lemma NP:aa (λa:d ↦ O (2*a+1:b)*ac a) J (𝓝 0):=by have h:=tb.mul nK;simp only[Y5]at h;apply h.congr';filter_upwards[ba]with a u;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};field_simp
end T
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
open Asymptotics
lemma NR(a:d)(l:R (2*a))(e:b):gP a l (-e)=conj (gP a l e):=by unfold gP kA;rw[on];congr 1;{simp};{rw[su];apply bI rfl;intro n hY;rw[on];congr 1;{simp};{rw[←wY];congr 1;apply lc<;>simp[dC,fW];ring}}
lemma bz.AN{a:d}(u:0<a){aJ e:b}(a1:bz a aJ e)(aR:e∈bp (0:b) (r*a)):r*aJ<e∧e<r*a-r*aJ:=by have aV:(0:b)<a:=by{exact_mod_cast u};have AO:0<r*(a:b):=ec ct aV;have dw:=a1 1 (by omega) (by omega);norm_num only[nd,Y6]at dw;have et:=mm (e/(r*a)) (0:A);have hK:=mm (e/(r*a)) (1:A);have kY:0 ≤ e/(r*a):=cj aR.1 AO.le;have XC:e/(r*a) ≤ 1:=(i5 AO).2 aR.2;constructor;{have jd:aJ/a<e/(r*a):=(dw.trans_le (by simpa[bv kY]using et));field_simp[aV.ne',eb]at jd;nlinarith[ct]};{have ie:|e/(r*a)-1|=1-e/(r*a):=by{rw[nb];{ring};{linarith}};have jd:aJ/a<1-e/(r*a):=(dw.trans_le (by simpa[ie]using hK));have dH:=(w0 jd aV);have fN:(1-e/(r*a))*a=a-e/r:=by{field_simp[aV.ne',eb]};rw[fN]at dH;have e4:=lg dH ct;field_simp[eb]at e4;nlinarith}
lemma NS(a:d)(g:s (af a)):g∈ge a↔af a-f0 a ≤ g.val:=by (classical constructor;{intro aP;rw[ge]at aP;rcases Finset.mem_image.mp aP with⟨o,m4,rfl⟩;simp[lq]};{intro aP;rw[ge];let pC:=g.val-(af a-f0 a);have bo:f0 a ≤ af a:=wU _ _;have NT:pC<f0 a:=by{dsimp[pC];omega};let o:s (f0 a):=⟨pC,NT⟩;apply Finset.mem_image.mpr;refine⟨o,h1 _,?_⟩;apply ol;change af a-f0 a+pC=g.val;dsimp[pC];omega})
lemma AP(a:d)(u:0<a)(g:s (af a))(aP:0 ≤ ay a g):g∈ge a:=by rw[NS];have aV:(0:b)<a:=by{exact_mod_cast u};have eK:(0:b)<af a:=by{exact_mod_cast eI a};have cb:0<r*(a:b):=ec ct aV;have u3:ay a g=r*a*(2*(g:b)/af a-1):=by{unfold ay;ring};rw[u3]at aP;have cQ:0 ≤ 2*(g:b)/af a-1:=by{by_contra fw;have hD:2*(g:b)/af a-1<0:=gM fw;have:=mul_neg_of_pos_of_neg cb hD;linarith};have h7:(af a:b) ≤ 2*(g:b):=by{rw[Y9,fz eK]at cQ;simpa using cQ};have XD:af a ≤ 2*g.val:=by{exact_mod_cast h7};unfold f0;omega
lemma u4(a:d)(u:0<a)(aJ e:b)(Um:2*ac a<r*aJ)(a1:bz a aJ e)(aR:e∈bp (0:b) (r*a)):∃g:s (af a),g∈ge a∧|e-ay a g| ≤ ac a:=by have f7:=a1.AN u aR;have aV:(0:b)<a:=by{exact_mod_cast u};have NU:0 ≤ ac a:=by{unfold ac;positivity};have NV:0<r*aJ:=(aA (by norm_num) NU).trans_lt Um;have u2:e∈i9 (-(r*a)) (r*a):=⟨(by nlinarith[ct]),f7.2.trans_le (sub_le_self _ NV.le)⟩;rcases uR a u e u2 with⟨g,hdiff0,f1⟩;let j:=ay a g;let h:=ac a;have AQ:0<j:=by{dsimp[j];linarith};have jh:g∈ge a:=AP a u g AQ.le;by_cases nM:e-j ≤ h;{refine⟨g,jh,?_⟩;rw[bv];{exact nM};{simpa[j]using hdiff0}};{have mI:0<h:=by{dsimp[h];unfold ac;exact gr (ec ct aV) (by exact_mod_cast eI a)};have NW:g.val+1<af a:=by{by_contra fw;have NX:g.val+1=af a:=by{omega};have XE:j=r*a-2*h:=by{have XF:(g.val:b)+1=(af a:b):=by{exact_mod_cast NX};have NY:(g:b)=(af a:b)-1:=by{linarith};dsimp[j,h];unfold ay ac;have mG:(af a:b)≠0:=by{exact_mod_cast(eI a).ne'};rw[NY];field_simp[mG];ring};have XG:e<r*a-2*h:=by{linarith};linarith};let o:s (af a):=⟨g.val+1,NW⟩;have AR:ay a o=j+2*h:=by{have gh:=Na a g o (by change g.val+1=g.val+1;rfl);dsimp[j,h];linarith};have mz:0 ≤ ay a o:=by{rw[AR];exact fJ AQ.le (aA (by norm_num) mI.le)};have NZ:o∈ge a:=AP a u o mz;refine⟨o,NZ,?_⟩;rw[AR];have qT:0 ≤ j+2*h-e:=by{have:h<e-j:=gM nM;linarith};rw[qz,bv qT];linarith}
lemma u5:∀ᶠa:d in J,2*ac a<r*(2*am a):=by have bo:∀ᶠa:d in J,ac a<r/2:=nI.eventually (b1 (iE ct));have pD:aa am J J:=by{unfold am fv;exact gj (by norm_num)};have gX:∀ᶠa:d in J,1 ≤ am a:=pD.eventually (Zi 1);filter_upwards[bo,gX]with a eF wB;have fs:2*ac a<r:=by{linarith};have gQ:r ≤ r*(2*am a):=by{nlinarith[ct]};exact fs.trans_le gQ
lemma bz.u6{a:d}(u:0<a){aJ e j h:b}(gX:1 ≤ aJ)(eF:0 ≤ h)(YX:2*h ≤ r)(a1:bz a (2*aJ) e)(YY:|e-j| ≤ h):bz a aJ j:=by intro H jK U5;have aV:(0:b)<a:=by{exact_mod_cast u};have rn:0 ≤ aJ:=gX.trans' (by norm_num);have AS:(H:b) ≤ aJ+1:=by{have N0:(H:b) ≤ (ee aJ+1:d):=by{exact_mod_cast U5};have e5:(ee aJ:b) ≤ aJ:=jS rn;push_cast at N0;linarith};have N1:(H:b) ≤ 2*aJ:=by{linarith};have N2:H ≤ ee (2*aJ)+1:=by{have e5:(H:b)<ee (2*aJ)+1:=by{have N3:(2*aJ:b)<ee (2*aJ)+1:=l3 (2*aJ);exact N1.trans_lt N3};have XH:H<ee (2*aJ)+1:=by{exact_mod_cast e5};omega};have N4:=a1 H jK N2;have N5:aY (H*(e-j)/(r*a)) ≤ aJ/a:=by{exact (_C ((aJ+1)*h/(r*a)) (_C ((H:b)*|e-j|/(r*a)) (_B (|H*(e-j)/(r*a)-(0:A)|) (mm _ 0) (by rw[Int.cast_zero,g7,dQ,du,bv (cu H),du,b6 ct,b6 aV])) (by gcongr)) (by have N6:(aJ+1)*h ≤ aJ*r:=by{exact (_C ((aJ+1)*(r/2)) (by gcongr;linarith) (by nlinarith[ct]))};exact (_P (dj N6 (ec ct aV).le) (by field_simp[eb,aV.ne']))))};have mx:=xT (H*j/(r*a)) (H*(e-j)/(r*a));have u3:H*j/(r*a)+H*(e-j)/(r*a)=H*e/(r*a):=by{ring};rw[u3]at mx;by_contra fw;have il:aY (H*j/(r*a)) ≤ aJ/a:=qv fw;have bH:aY (H*e/(r*a)) ≤ 2*aJ/a:=by{exact (_P (_Q mx (bE il N5)) (by ring))};exact(ld bH) N4
lemma N7:∀ᶠa:d in J,∀e:b,bz a (2*am a) e → ∀g:s (af a),|e-ay a g| ≤ ac a → bz a (am a) (ay a g):=by have pD:aa am J J:=by{unfold am fv;exact gj (by norm_num)};have gX:∀ᶠa:d in J,1 ≤ am a:=pD.eventually (Zi 1);have eF:∀ᶠa:d in J,2*ac a ≤ r:=(nI.eventually (b1 (iE ct))).mono λ_ u ↦ (by linarith);filter_upwards[ba,gX,eF]with a u wB wC;intro e aR g U6;exact aR.u6 u wB (by unfold ac;positivity) wC U6
end T
end
section
open scoped BigOperators ENNReal NNReal Topology Real ComplexConjugate
open MeasureTheory Filter Set
namespace T
def iq(g4 g5:b):Set P:=cz⁻¹' (h6 (0:p) g4×ˢh6 (0:p) g5)
lemma N8(g4 g5:b)(ms:0 ≤ g4)(nr:0 ≤ g5):volume.real (iq g4 g5)=(r*g4^2)*(r*g5^2):=by have lA:Z9 (h6 (0:p) g4×ˢh6 (0:p) g5):=Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet;unfold iq;rw[l9,mA.measure_preimage lA.nullMeasurableSet,Dg,Measure.prod_prod,w2 (E:=p) (k:=1) (by simp),w2 (E:=p) (k:=1) (by simp)];simp only[Dh,sx,kw ms,kw nr,jU,Nat.factorial_one,nd,div_one,pow_one];rw[kw ct.le];ring
lemma N9(g4 g5:b):volume (iq g4 g5)≠⊤:=by have lA:Z9 (h6 (0:p) g4×ˢh6 (0:p) g5):=Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet;unfold iq;rw[mA.measure_preimage lA.nullMeasurableSet];exact((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top.ne
lemma Oa(g4 g5 p7:b):fK p7 (iq g4 g5)⊆iq (g4+p7) (g5+p7):=by intro q cY;rw[sG]at cY;rcases cY with⟨j,bF,cL⟩;simp only[iq,nh,Dd,Set.mem_prod,xd,nj]at bF ⊢;constructor;{exact(_C (f (cz j).1+f ((cz q).1-(cz j).1)) (by have:=eA (cz j).1 ((cz q).1-(cz j).1);simpa[C9,gI]using this) (by gcongr;{exact bF.1};{exact(Ai q j).trans cL.le}))};{exact(_C (f (cz j).2+f ((cz q).2-(cz j).2)) (by have:=eA (cz j).2 ((cz q).2-(cz j).2);simpa[C9,gI]using this) (by gcongr;{exact bF.2};{exact(Aj q j).trans cL.le}))}
lemma AU(q:P):aX q ≤ 3:=by unfold aX;have bt:B (-(q 0^2+q 1^2)-3*(q 2^2+q 3^2)) ≤ 1:=by{rw[iD];nlinarith[a5 (q 0),a5 (q 1),a5 (q 2),a5 (q 3)]};exact(_Q (aF bt (by positivity)) (by have e4:1 ≤ r^2:=by{nlinarith[ow]};rw[Y4];exact(fm (ks ct)).2 (by nlinarith)))
def gC (a:d)(bB:b)(l:R (2*a)):Prop:=∃g:s (af a),bB ≤ f (dJ a l (ay a g))
lemma AW(a:d)(i:b)(C:s 4):∑n:s (2*a+1),(ep a i n C/O (2*a+1:b))^2 ≤ 1:=by have iK:(0:b)<2*a+1:=by{positivity};simp_rw[g8,fA iK.le];rw[←m7,i5 iK];exact EP a i C
lemma Oc(a:d)(e bB:b)(jm:0<bB):Y (λl:R (2*a) ↦ bB ≤ f (dJ a l e)) ≤ 4*B (-(bB/2)^2/2):=by let u8:s (2*a+1) → b:=λn ↦ ep a e n 2/O (2*a+1:b);let u9:s (2*a+1) → b:=λn ↦ ep a e n 3/O (2*a+1:b);have eh:=rm (2*a+1) u8 (bB/2) (iE jm) (AW a e 2);have fO:=rm (2*a+1) u9 (bB/2) (iE jm) (AW a e 3);have Od:∀l:R (2*a),∑n,u8 n*aM (l n)=(dJ a l e).re:=by{intro l;rw[←xM a l e];simp only[u8,gO];rw[m7];apply bI rfl;intro n _;ring};have Oe:∀l:R (2*a),∑n,u9 n*aM (l n)=(dJ a l e).im:=by{intro l;rw[←xN a l e];simp only[u9,gO];rw[m7];apply bI rfl;intro n _;ring};exact(_B (2*B (-(bB/2)^2/2)+2*B (-(bB/2)^2/2)) (_C (Y (λl:R (2*a) ↦ bB/2 ≤ |(dJ a l e).re|)+Y (λl:R (2*a) ↦ bB/2 ≤ |(dJ a l e).im|)) (_C (Y (λl:R (2*a) ↦ bB/2 ≤ |(dJ a l e).re|∨bB/2 ≤ |(dJ a l e).im|)) (hb λl cf ↦ by by_contra hboth;push Not at hboth;linarith[Dk (dJ a l e)]) (hE _ _)) (bE (by simpa only[Od]using eh) (by simpa only[Oe]using fO))) (by ring))
lemma Of(a:d)(bB:b)(jm:0<bB):Y (gC a bB) ≤ (af a:b)*(4*B (-(bB/2)^2/2)):=by exact (_B (∑_a:s (af a),4*B (-(bB/2)^2/2)) (_C (∑g:s (af a),Y (λl:R (2*a) ↦ bB ≤ f (dJ a l (ay a g)))) (kW _) (ce λg iY ↦ Oc a (ay a g) bB jm)) (by rw[iA,h3,g6];simp only[h4]))
end T
end
section
open scoped BigOperators ENNReal NNReal Topology Real ComplexConjugate
open MeasureTheory Filter Set
namespace T
def ir:b:=∫c:P,f c^2*B (-(f c^2/24))
lemma Og:0 ≤ ir:=Z6 λ_ ↦ aA (a5 _) (cv _).le
def eX(a:d):b:=(hP a+fj a/2*ir+hf (aI a))/(2*r)^4
lemma pF(a:d):0 ≤ eX a:=by unfold eX;have va:0 ≤ hP a:=by{have kN:0 ≤ io a:=by{unfold io;exact aA (cj (fX (aA (by norm_num) (bj a _)) _) (by positivity)) (aA (fX (bj a _) _) (by positivity))};have pl:0 ≤ ka a:=fJ (Z6 λ_ ↦ (cv _).le) (Z6 λ_ ↦ (cv _).le);have hV:0 ≤ iQ a:=fJ (aA (cv _).le (aA (fX (aA (e2 _) (bj a _)) _) (by positivity))) (Z6 λ_ ↦ (cv _).le);have ds:0 ≤ ip a:=by{unfold ip;positivity};exact fJ (fJ (fJ kN pl) hV) ds};have Oh:0 ≤ hf (aI a):=Z6 λ_ ↦ aA (cB _) (cv _).le;exact cj (fJ (fJ va (aA (cj (up a) (by norm_num)) Og)) Oh) (by positivity)
theorem Oi:∀ᶠa:d in J,∀i:b,bz a (am a) i → ∀q:P,f (el (aI a) q (bQ a i)-el (aI a) q dY) ≤ fj a/2*ir:=by filter_upwards[ba,nz]with a u cd;intro i a1 q;have cT:0<am a/a:=gr (cn u _) (by exact_mod_cast u);have un:∀c:P,|fr a i (bu c)-gn (bu c)| ≤ fj a*f c^2:=λc ↦ (by simpa[fj,jA]using zN a u (am a) i a1 cT (bu c));have e6:∀c:P,f (bQ a i c-dY c) ≤ fj a/2*f c^2*B (-(f c^2/24)):=by{intro c;let g:=fr a i (bu c);let o:=gn (bu c);let C:=(1/12:b)*f c^2;have pm:C ≤ g:=by{dsimp[g,C];simpa[jA]using tx a i (1/12) (cd i a1) (bu c)};have pn:C ≤ o:=by{dsimp[o,C];have eo:=uq (bu c);rw[jA]at eo;nlinarith[a5 (f c)]};change f ((B (-g/2):p)-(B (-o/2):p)) ≤ _;rw[show(B (-g/2):p)-(B (-o/2):p)=((B (-g/2)-B (-o/2):b):p)by push_cast;rfl,cw,bx];exact(_B ((fj a*f c^2)/2*B (-C/2)) (_Q (zQ pm pn) (by gcongr;simpa[g,o]using un c)) (by dsimp[C];congr 2<;>ring))};have Oj:Z2 (λc:P ↦ ek (aI a) q c*bQ a i c):=by{apply po.mono';{exact((q4 (aI a) q).mul (t7 a i)).aestronglyMeasurable};{filter_upwards[]with c;rw[bl,lD];exact(_C (1*B (-(f c^2/24))) (by gcongr;{rw[iD];exact li (Y8.mpr (cj (a5 _) (by norm_num))) (a5 _)};{exact pc a i (cd i a1) c}) (by rw[Y6];apply Z1.mpr;nlinarith[a5 (f c)]))}};unfold el;rw[←integral_sub Oj (q5 (aI a) q)];exact(_B (∫c:P,fj a/2*(f c^2*B (-(f c^2/24)))) (norm_integral_le_of_norm_le (ur.const_mul (fj a/2)) (Z0 λc ↦ (by rw[←sB,bl,lD];have j8:B (-(aI a^2/2)*f c^2) ≤ 1:=by{rw[iD];exact li (Y8.mpr (cj (a5 _) (by norm_num))) (a5 _)};exact(_P (_Q (bX j8 (bg _)) (aF (e6 c) qm)) (by ring))))) (by rw[Z3];rfl))
theorem vb:∀ᶠa:d in J,∀(i:b)(q:P),bz a (am a) i → |bU a i (aI a) q-aX q| ≤ eX a:=by filter_upwards[ba,Lf,Oi]with a u U7 cd;intro i q a1;have a9:0<aI a:=by{unfold aI;exact cn u _};let D:=aI a;let E:p:=((r:p)/((D^2/2:b):p))^((dS b P:p)/2)*hd a i D q;let z:p:=el D q (bQ a i);let N:p:=el D q dY;let aU:p:=(2*r:p)^4*aX q;have ro:f (E-aU) ≤ hP a+fj a/2*ir+hf D:=_Q (by rw[show E-aU=(E-z)+(z-N)+(N-aU)by abel];exact(eA _ _).trans (bE (eA _ _) ez)) (bE (bE (U7 i q a1) (cd i a1 q)) (by dsimp[N,aU];rw[←zR,←q6 0 q];exact zS D q));let aJ:b:=(2*r)^4;have gX:0<aJ:=by{positivity};dsimp[E,aU,D]at ro;rw[zL D a9,zM]at ro;norm_cast at ro;change|(((2*r/D^2)^2*kb a i D q)/aJ)-aX q| ≤ _;rw[show((2*r/D^2)^2*kb a i D q)/aJ-aX q=(((2*r/D^2)^2*kb a i D q)-aJ*aX q)/aJ by field_simp,dQ,b6 gX];unfold eX;rw[qj gX];simpa only[aJ,D,cw,bx]using ro
lemma AX(C az:b)(cy:0<C)(ej:0 ≤ az):(∫c:P in{c|az ≤ f c},B (-C*f c^2)) ≤ B (-(C/2)*az^2)*∫c:P,B (-(C/2)*f c^2):=by let bq:Set P:={c|az ≤ f c};let aj:P → b:=λc ↦ B (-(C/2)*f c^2);have cR:Z2 aj:=by{simpa[aj]using kO (C/2) (by positivity)};exact(_B (∫c:P,B (-(C/2)*az^2)*aj c) (_C (∫c:P in bq,B (-(C/2)*az^2)*aj c) (oA (kO C cy).integrableOn (cR.const_mul _).integrableOn (ku kv Zh.measurable) λc aq ↦ (by have dT:az^2 ≤ f c^2:=(eO ej (bg c)).2 aq;rw[show-C*f c^2=(-(C/2)*f c^2)+(-(C/2)*f c^2)by ring,e1];exact bX (Z1.mpr (by nlinarith)) (cv _).le)) (oz (cR.const_mul _) (Z0 λ_ ↦ by dsimp[aj];positivity))) (by rw[Z3]))
lemma AY(H C:b)(cy:0<C):aa (λa:d ↦ w a H*(∫c:P in{c|fE a ≤ f c},B (-C*f c^2))) J (𝓝 0):=by let I:b:=∫c:P,B (-(C/2)*f c^2);let v:b:=2*gY;have ei:=(kR H v (C/2) (by norm_num[v,gY]) (by positivity)).const_mul I;apply en (g:=λa ↦ I*(w a H*B (-(C/2)*w a v))) (Z0 λa ↦ aA (bj a H) (Z6 λ_ ↦ (cv _).le)) _ (by simpa using ei);filter_upwards[ba]with a u;have bZ:=aF (AX C (fE a) cy (bj a _)) (bj a H);have dT:fE a^2=w a v:=by{unfold fE v;rw[dK u];congr 1;ring};rw[dT]at bZ;simpa[I,dt,dq,i6]using bZ
lemma Om(H:b):aa (λa:d ↦ w a H*ka a) J (𝓝 0):=by have kF:=AY H (1/(12*r^2)) (by positivity);have lr:=AY H (1/24) (by norm_num);simpa[ka,mul_add]using kF.add lr
lemma On(D:b):hf D ≤ D^2/2*ir:=by unfold hf ir;rw[←Z3];apply integral_mono;{apply uw.mono';{fun_prop};{filter_upwards[]with c;rw[bx,bv (aA (cB _) (cv _).le)];exact qA (jR _) (ux D (f c))}};{exact ur.const_mul (D^2/2)};{intro c;let g:b:=D^2/2*f c^2;have aP:0 ≤ g:=by{dsimp[g];positivity};have Oo:B (-g) ≤ 1:=Real.exp_le_one_iff.mpr (Y8.mpr aP);have ie:|B (-g)-1| ≤ g:=by{rw[nb (Zd.mpr Oo)];linarith[w4 (-g)]};have nF:B (-(f c^2/12)) ≤ B (-(f c^2/24)):=Z1.mpr (by nlinarith[a5 (f c)]);exact(_P (_Q (_A (|B (-g)-1| *B (-(f c^2/12))) (by dsimp[g];congr 3;ring_nf) (bX ie (cv _).le)) (aF nF aP)) (by dsimp[g];ring))}
lemma Op(H:b)(bd:H<3/4):aa (λa:d ↦ w a H*io a) J (𝓝 0):=by let N:b:=256*(r^2/2);apply en (g:=λa:d ↦ N*w a (-(3/4-H))) (Z0 λa ↦ aA (bj a H) (by unfold io;exact aA (cj (fX (aA (by norm_num) (bj a _)) _) (by positivity)) (aA (fX (bj a _) _) (by positivity)))) _ (by simpa using(gm (show 0<3/4-H by linarith)).const_mul N);filter_upwards[ba]with a u;have bZ:=aF (zt a u) (bj a H);have cZ:w a H*w a (-3/4)=w a (-(3/4-H)):=by{rw[←cH u];congr 1;ring};exact(_B (N*(w a H*w a (-3/4))) (_P bZ (by dsimp[N];ring)) (by rw[cZ]))
lemma Oq(H:b)(bd:H<1/16):aa (λa:d ↦ w a H*fj a) J (𝓝 0):=by let N:b:=24;have dl:aa (λa:d ↦ N*w a (-(1/16-H))) J (𝓝 0):=by{simpa using(gm (show 0<1/16-H by linarith)).const_mul N};have eE:aa (λa:d ↦ (1/6:b)*w a (-(1-H))) J (𝓝 0):=by{simpa using(gm (show 0<1-H by linarith)).const_mul (1/6:b)};let dX:d → b:=λa ↦ N*w a (-(1/16-H))+(1/6:b)*w a (-(1-H));apply en (g:=dX) (Z0 λa ↦ aA (bj a H) (up a)) _ (by simpa[dX]using dl.add eE);filter_upwards[ba]with a u;have bZ:=aF (zO a u) (bj a H);have Ou:w a H*w a (-1/16)=w a (-(1/16-H)):=by{rw[←cH u];congr 1;ring};have vc:w a H/(6*(a:b))=(1/6:b)*w a (-(1-H)):=by{rw[show(a:b)=w a 1 by simp[w],show w a (-(1-H))=w a (H-1)by congr 1;ring,show w a (H-1)=w a H*w a (-1)by rw[←cH u];congr 1,show w a (-1)=av (w a 1)by unfold w;rw[iC (by exact_mod_cast u.le)]];field_simp[(cn u 1).ne']};change w a H*fj a ≤ dX a;exact(_B (24*(w a H*w a (-1/16))+w a H/(6*(a:b))) (_P bZ (by ring)) (by rw[Ou,vc]))
lemma Ow(H:b)(bd:H<4):aa (λa:d ↦ w a H*hf (aI a)) J (𝓝 0):=by apply en (g:=λa:d ↦ (ir/2)*w a (-(4-H))) (Z0 λa ↦ aA (bj a H) (Z6 λ_ ↦ aA (cB _) (cv _).le)) _ (by simpa using(gm (show 0<4-H by linarith)).const_mul (ir/2));filter_upwards[ba]with a u;have bZ:=aF (On (aI a)) (bj a H);have cZ:w a H*w a (-4)=w a (-(4-H)):=by{rw[←cH u];congr 1;ring};rw[zF a u,show w a H*(w a (-4)/2*ir)=(ir/2)*(w a H*w a (-4))by ring,cZ]at bZ;exact bZ
lemma Oy(H:b):aa (λa:d ↦ w a H*(B (-c7 a)*((2*w a (bP+1))^4*(r^2/2)))) J (𝓝 0):=by let k:b:=(bP+1)*4;let N:b:=16*(r^2/2);have ei:aa (λa:d ↦ N*(w a (H+k)*B (-c7 a))) J (𝓝 0):=by{simpa using(zD (H+k)).const_mul N};apply ei.congr';filter_upwards[ba]with a u;have a0:w a (bP+1)^4=w a k:=by{simpa[k]using dK u (bP+1) 4};rw[Y7,a0,←(cH u H k).symm];dsimp[N];ring
lemma Oz(H C:b)(cy:0<C):aa (λa:d ↦ w a H*(∫c:P in{c|fS a ≤ f c},B (-C*f c^2))) J (𝓝 0):=by let I:b:=∫c:P,B (-(C/2)*f c^2);have ei:=(kR H (3/4) (C/2) (by norm_num) (by positivity)).const_mul I;let dX:d → b:=λa ↦ I*(w a H*B (-(C/2)*w a (3/4)));apply en (g:=dX) (Z0 λa ↦ aA (bj a H) (Z6 λ_ ↦ (cv _).le)) _ (by simpa[dX]using ei);filter_upwards[ba]with a u;have AZ:0 ≤ fS a:=aA (e2 _) (bj a _);have bZ:=aF (AX C (fS a) cy AZ) (bj a H);have XK:w a (3/4) ≤ fS a^2:=by{rw[show w a (3/4)=w a (3/8)^2 by rw[dK u];norm_num];exact(eO (bj a _) AZ).2 (zx a u)};have bt:B (-(C/2)*fS a^2) ≤ B (-(C/2)*w a (3/4)):=Z1.mpr (by nlinarith);have ut:0 ≤ I:=Z6 λ_ ↦ (cv _).le;have rp:=bj a H;exact(_B (w a H*(B (-(C/2)*w a (3/4))*I)) (_Q bZ (by gcongr)) (by dsimp[dX];ring))
lemma OB(H:b):aa (λa:d ↦ w a H*iQ a) J (𝓝 0):=by let dX:d → b:=λa ↦ w a H*(B (-c7 a)*((2*w a (bP+1))^4*(r^2/2)))+w a H*(∫c:P in{c|fS a ≤ f c},B (-(1/24)*f c^2));apply en (g:=dX) (Z0 λa ↦ aA (bj a H) (by unfold iQ;exact fJ (aA (cv _).le (aA (fX (aA (e2 _) (bj a _)) _) (by positivity))) (Z6 λ_ ↦ (cv _).le))) _ (by simpa[dX]using(Oy H).add (Oz H (1/24) (by norm_num)));filter_upwards[ba]with a u;have ug:=eP (aA (e2 _) (bj a _)) (zC a u) 4;unfold iQ;dsimp[dX];rw[mul_add];exact bE (aF (aF (bX ug (by positivity)) (cv _).le) (bj a H)) ez
lemma OC (H:b):aa (λa:d ↦ w a H*ip a) J (𝓝 0):=by let v:b:=2*bP-3;let N:b:=2*(4*r)^2;let k:b:=H+8;have ei:=(kR k v (1/4) (by norm_num[v,bP]) (by norm_num)).const_mul N;let dX:d → b:=λa ↦ N*(w a k*B (-(1/4)*w a v));apply en (g:=dX) (Z0 λa ↦ aA (bj a H) (by unfold ip;positivity)) _ (by simpa[dX]using ei);filter_upwards[ba]with a u;have bZ:=aF (zH a u) (bj a H);have vd:w a H*w a 8=w a k:=(cH u H 8).symm;exact(_P bZ (by unfold pk;dsimp[dX,N,v,k];rw[←vd];ring))
lemma OD(H:b)(bd:H<3/4):aa (λa:d ↦ w a H*hP a) J (𝓝 0):=by simpa[hP,mul_add]using(((Op H bd).add (Om H)).add (OB H)).add (OC H)
lemma OE(H:b)(bd:H<1/16):aa (λa:d ↦ w a H*eX a) J (nhds 0):=by have bc:=((OD H (by linarith)).add ((Oq H bd).const_mul (ir/2))).add (Ow H (by linarith));have OF:aa (λa:d ↦ av ((2*r)^4)*(w a H*hP a+ir/2*(w a H*fj a)+w a H*hf (aI a))) J (nhds 0):=by{simpa using bc.const_mul (av ((2*r)^4))};apply OF.congr';filter_upwards[]with a;unfold eX;ring
def aK(a:d):b:=w a (1/128)
lemma jJ(a:d):0 ≤ aK a:=bj a _
lemma A0:aa aK J J:=by change aa (λa:d ↦ w a (1/128)) J J;exact gj ((by norm_num):(0:b)<1/128)
lemma OG:aa (λa:d ↦ w a (3/128)*eX a) J (nhds 0):=OE (3/128) (by norm_num)
end T
end
section
open scoped BigOperators ENNReal NNReal Topology Real ComplexConjugate
open MeasureTheory Filter Set
namespace T
def rq(a:d)(c ah:b):b:=jI a (2*c) (2*ac a) (ah/2) (2*aK a) (bs a)
def rr(a:d)(c ah:b):b:=hg a (2*c) (2*ac a) (ah/2) (2*aK a) (bs a)
lemma OH:aa (λa:d ↦ aK a/(a:b)) J (nhds 0):=by (have h:=gm (show(0:b)<127/128 by norm_num));apply h.congr';filter_upwards[ba]with a u;unfold aK w;(rw[show(-(127/128:b))=1/128-1 by norm_num,kt ((by exact_mod_cast u):(0:b)<a),sF])
lemma A1:aa (λa:d ↦ ac a*aK a) J (nhds 0):=by have h:=nK.mul OH;have kE:aa (λa:d ↦ ((a:b)*ac a)*(aK a/(a:b))) J (nhds 0):=by{simpa using h};apply kE.congr';filter_upwards[ba]with a u;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};field_simp
lemma A2(c ah:b)(dc:0<ah):aa (λa:d ↦ (a:b)*hR a (2*c) (2*ac a) (ah/2) (2*aK a) (bs a)) J (nhds 0):=by have a0:=kg;have lL:=rj;have OI:=A1;have pu:aa (λa:d ↦ (2*c)/(a:b)) J (nhds 0):=by{have ck:aa (λa:d ↦ av ((a:b))) J (nhds 0):=Zl.comp gK;simpa[dR]using ck.const_mul (2*c)};have ch:aa (λa:d ↦ (2*ac a)*(2*aK a)+(2*c)/(a:b)+bs a) J (nhds 0):=by{have dl:aa (λa:d ↦ (2*ac a)*(2*aK a)) J (nhds 0):=by{convert OI.const_mul 4 using 1<;>ring_nf};simpa using(dl.add pu).add a0};have cS:aa (λa:d ↦ ah/2-bs a) J (nhds (ah/2)):=by{simpa using tendsto_const_nhds.sub a0};have ih:aa (λa:d ↦ 2/(ah/2-bs a)) J (nhds (2/(ah/2))):=(tendsto_const_nhds.div cS (by positivity));have cJ:=(ch.mul ih).mul lL;have bc:=lL.add cJ;simp only[Y5,lb]at bc;apply bc.congr';filter_upwards[]with a;unfold hR;ring
lemma OJ(c ah:b)(dc:0<ah):aa (λa:d ↦ rq a c ah) J (nhds (2*c)):=by have jF:aa (λ_:d ↦ 2*c) J (nhds (2*c)):=ou;have h:=jF.add (A2 c ah dc);simpa[rq,jI]using h
lemma OK(c ah:b)(dc:0<ah):aa (λa:d ↦ rr a c ah/ac a) J (nhds 2):=by have a0:=kg;have lL:=rj;have pw:=nK;have jY:=A2 c ah dc;have f3:aa (λa:d ↦ (2*((a:b)*ac a))*bs a+(a:b)*hR a (2*c) (2*ac a) (ah/2) (2*aK a) (bs a)) J (nhds 0):=by{have dl:=(pw.const_mul 2).mul a0;simpa using dl.add jY};have cS:aa (λa:d ↦ (ah/2-bs a)*((a:b)*ac a)) J (nhds ((ah/2)*r)):=by{simpa using(tendsto_const_nhds.sub a0).mul pw};have fN:=f3.div cS ((by positivity):(ah/2)*r≠0);simp only[l5]at fN;have jF:aa (λ_:d ↦ (2:b)) J (nhds 2):=ou;have mx:=jF.add fN;have OL:aa (λa:d ↦ 2+(2*((a:b)*ac a)*bs a+(a:b)*hR a (2*c) (2*ac a) (ah/2) (2*aK a) (bs a))/((ah/2-bs a)*((a:b)*ac a))) J (nhds 2):=by{simpa using mx};apply OL.congr';filter_upwards[ba,a0.eventually (b1 (iE dc))]with a u wz;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have eF:ac a≠0:=by{unfold ac;exact(gr (ec ct (by exact_mod_cast u)) (by exact_mod_cast eI a)).ne'};have A3:ah/2-bs a≠0:=(sub_pos.mpr wz).ne';unfold rr hg;field_simp[c3,eF,A3]
lemma OM(c ah:b)(aq:0<c)(dc:0<ah):∀ᶠa:d in J,0 ≤ rq a c ah∧rq a c ah<3*c∧0 ≤ rr a c ah∧rr a c ah<3*ac a∧ah/4<ah/2-bs a∧2*aK a+bs a<3*aK a:=by have eF:=OJ c ah dc;have gT:=OK c ah dc;have a0:=kg;have ON:=eF.eventually (b1 ((by linarith):2*c<3*c));have OO:=eF.eventually (sH ((by linarith):0<2*c));have OP:=gT.eventually (b1 ((by norm_num):(2:b)<3));have OQ:=gT.eventually (sH ((by norm_num):(0:b)<2));have OR:=a0.eventually (b1 ((by linarith):(0:b)<ah/4));have OS:∀ᶠa:d in J,bs a<aK a:=by{filter_upwards[Zi (2:d)]with a u;unfold bs aK w;exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast u) (by norm_num)};filter_upwards[ba,ON,OO,OP,OQ,OR,OS]with a u U8 U9 Va Vb Za Zb;have bo:0<ac a:=by{unfold ac;exact gr (ec ct (by exact_mod_cast u)) (by exact_mod_cast eI a)};refine⟨U9.le,U8,?_,(kn bo).mp Va,by linarith,by linarith⟩;have gx:=ec Vb bo;rw[div_mul_cancel₀ _ bo.ne']at gx;exact gx.le
def f8:b:=∫o:p,f o*B (-3*a3 o)
lemma OT:0 ≤ f8:=Z6 λ_ ↦ aA (bg _) (cv _).le
lemma OU(ae dI:b):cl ae dI ≤ f8:=oz kV (Z0 λo ↦ aA (bg o) (cv _).le)
lemma OW(dI:b)(n2:0 ≤ dI):volume.real (h6 (0:p) dI)=r*dI ^2:=by have pd:dS b p=2*1:=by{simp};rw[l9];rw[w2 pd];rw[sx,w1,kw n2,kw (by positivity)];simp[Dh];ring
lemma OX(ae dI:b)(n2:0 ≤ dI):(∫o:p in eW ae dI,f o) ≤ r*dI ^3:=by let x:=eW ae dI;let z:=h6 (0:p) dI;have gh:x⊆z:=by{intro o aC;simpa[x,z,xd,nj]using aC.2};have A4:volume z<⊤:=(isCompact_closedBall (0:p) dI).measure_lt_top;have lN:volume x<⊤:=(measure_mono gh).trans_lt A4;have cm:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=x) (f:=λo:p ↦ f o) (C:=dI) lN (λo aC ↦ (by have:=aC.2;simpa[bx,bv (bg o)]using this));have OY:0 ≤ ∫o:p in x,f o:=setIntegral_nonneg (kd ae dI) (λ_ _ ↦ bg _);have OZ:volume.real x ≤ volume.real z:=measureReal_mono gh A4.ne;exact (_P (_Q (by simpa[x,bx,bv OY]using cm) (aF OZ n2)) (by rw[OW dI n2];ring))
lemma O0(a:d)(u:0<a)(c ah:b)(aq:0 ≤ c)(dc:0<ah):(af a:b)*(∫q in cI a (3*c) (3*ac a) (ah/4) (3*aK a),aX q) ≤ (36/r)*(3*c)*f8:=by have lQ:(∫q in cI a (3*c) (3*ac a) (ah/4) (3*aK a),aX q) ≤ (3/r^2)*(4*(3*ac a)*((3*c)/a))*cl (ah/4) (3*aK a):=by{rw[Af];exact z7 a u (3*c) (3*ac a) (ah/4) (3*aK a) (by linarith) (by unfold ac;positivity) (by positivity)};have O1:=lQ.trans (aF (OU (ah/4) (3*aK a)) (by unfold ac;positivity));exact(_P (aF O1 (cu _)) (by have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have mG:(af a:b)≠0:=by{exact_mod_cast(xa (eI a))};unfold ac;field_simp[eb];ring))
lemma O2(a:d)(u:0<a)(c ah:b)(aq:0 ≤ c)(dc:0<ah):(af a:b)*volume.real (cI a (3*c) (3*ac a) (ah/4) (3*aK a)) ≤ 324*r^2*(3*c)*aK a^3:=by have bY:=OX (ah/4) (3*aK a) (aA (by norm_num) (jJ a));have vf:volume.real (cI a (3*c) (3*ac a) (ah/4) (3*aK a)) ≤ (4*(3*ac a)*((3*c)/a))*(r*(3*aK a)^3):=by{rw[Av a u (3*c) (3*ac a) (ah/4) (3*aK a) (by linarith) (by unfold ac;positivity) (by positivity)];exact aF bY (by unfold ac;positivity)};exact(_P (aF vf (cu _)) (by have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have mG:(af a:b)≠0:=by{exact_mod_cast(xa (eI a))};unfold ac;field_simp[eb];ring))
end T
end
section
open scoped BigOperators ENNReal NNReal Topology Real ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
def fl(a:d)(k:s (a/100)):d:=a/100+k
def ji(a:d)(k:s (a/100))(o:Bool):s (2*a+1):=by let v:=fl a k;have eC:=xg a 100;have bD:v<a:=by{dsimp[v,fl];have a0:=k.isLt;omega};exact if o then⟨a+v,(by omega)⟩else⟨a-v,(by omega)⟩
lemma A5{a:d}(u:100 ≤ a)(k:s (a/100)):0<fl a k:=by unfold fl;have:0<a/100:=Nat.div_pos u (by norm_num);omega
lemma A6{a:d}(u:100 ≤ a):ox (λH:s (a/100)×Bool ↦ ji a H.1 H.2):=by intro H v hpq;rcases H with⟨k,o⟩;rcases v with⟨x,C⟩;have XM:=A5 u k;have XN:=A5 u x;simp only[ji]at hpq;split at hpq<;>split at hpq;(all_goals simp only[Fin.mk.injEq]at hpq);{have:k.val=x.val:=by{simp only[fl]at hpq;omega};apply nk;{exact ol this};{simp_all}};{simp only[fl]at hpq;omega};{simp only[fl]at hpq;omega};{have:k.val=x.val:=by{simp only[fl]at hpq;have XO:fl a k<a:=by{have eC:=xg a 100;have a0:=k.isLt;simp only[fl];omega};have XP:fl a x<a:=by{have eC:=xg a 100;have aH:=x.isLt;simp only[fl];omega};omega};apply nk;{exact ol this};{simp_all}}
lemma A7(a:d)(k:s (a/100)):aS a (ji a k true)=fl a k:=by unfold aS ji;simp
lemma A8(a:d)(k:s (a/100)):aS a (ji a k false)=-fl a k:=by unfold aS ji;simp only[Bool.false_eq_true,↓reduceIte];have eC:=xg a 100;have a0:=k.isLt;have bD:fl a k ≤ a:=by{simp only[fl];omega};rw[oi bD];ring
lemma A9 (g o j e : b) (d1 : 0 ≤ e) (_YZ : e ≤ 10) (Un : e / 200 ≤ j) (Uo : j ≤ 1 / 2) : e ^ 2 / 500000 * (g ^ 2 + o ^ 2) ≤ (g * cx j + o * eQ j) ^ 2 + (g * cx (-j) + o * eQ (-j)) ^ 2 := by
 have fo : 0 ≤ j := og (cj d1 (by norm_num)) Un
 have O3 : |j| ≤ r / 2 := by
  rw [bv fo]
  exact Uo.trans (by nlinarith [ow])
 have Ba := VM O3
 have e4 : r ≤ 4 := xh
 have oR : j / 2 ≤ |eQ j| := by
  rw [bv fo] at Ba
  have ih : 1 / 2 ≤ 2 / r := by
   rw [fz ct]
   nlinarith
  calc
   j / 2 = (1 / 2) * j := by ring
   _ ≤ (2 / r) * j := (bX ih fo)
   _ ≤ |eQ j| := Ba
 have XQ : e ^ 2 / 160000 ≤ eQ j ^ 2 := by
  have dT := eO (by positivity : 0 ≤ e / 400) (cB (eQ j)) |>.2 (by linarith)
  calc
   e ^ 2 / 160000 = (e / 400) ^ 2 := by ring
   _ ≤ |eQ j| ^ 2 := dT
   _ = eQ j ^ 2 := fI _
 have Bb := Real.abs_sin_le_abs (x := j)
 rw [bv fo] at Bb
 have XR : eQ j ^ 2 ≤ 1 / 4 := by
  have eH := (eO (cB (eQ j)) fo).2 Bb
  calc
   eQ j ^ 2 = |eQ j| ^ 2 := (fI _).symm
   _ ≤ j ^ 2 := eH
   _ ≤ 1 / 4 := by nlinarith
 have XS : 3 / 4 ≤ cx j ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq j]
 have nQ : e ^ 2 / 500000 ≤ 3 / 2 := by nlinarith [a5 e]
 have ha : 0 ≤ g ^ 2 := a5 g
 have h8 : 0 ≤ o ^ 2 := a5 o
 rw [Dn, Do]
 have O4 : (g * cx j + o * eQ j) ^ 2 + (g * cx j + o * -eQ j) ^ 2 = 2 * g ^ 2 * cx j ^ 2 + 2 * o ^ 2 * eQ j ^ 2 := by ring
 rw [O4]
 have aP : e ^ 2 / 500000 * g ^ 2 ≤ 2 * g ^ 2 * cx j ^ 2 := by
  have cy : e ^ 2 / 500000 ≤ 2 * cx j ^ 2 := by nlinarith
  nlinarith [bX cy ha]
 have aC : e ^ 2 / 500000 * o ^ 2 ≤ 2 * o ^ 2 * eQ j ^ 2 := by
  have aH : e ^ 2 / 500000 ≤ 2 * eQ j ^ 2 := by nlinarith
  nlinarith [bX aH h8]
 calc
  e ^ 2 / 500000 * (g ^ 2 + o ^ 2) = e ^ 2 / 500000 * g ^ 2 + e ^ 2 / 500000 * o ^ 2 := by ring
  _ ≤ _ := bE aP aC
lemma O5(a:d)(u:1000 ≤ a)(e:b)(d1:0 ≤ e)(i2:e ≤ 10)(c:fU)(k:s (a/100)):e^2/500000*(c 0^2+c 1^2) ≤ bL a e (bb c) (ji a k true)^2+bL a e (bb c) (ji a k false)^2:=by let v:b:=fl a k;let j:b:=v*e/a;have c3:(0:b)<a:=by{positivity};have hi:(a:b)/200 ≤ v:=by{have e5:(a:b)/100-1<(a/100:d):=by{have h:=xi ((a:b)/100);have bM:⌊(a:b)/100⌋₊=a/100:=xj a 100;rw[bM]at h;simpa using h};dsimp[v,fl];push_cast;have aV:(1000:b) ≤ a:=by{exact_mod_cast u};nlinarith[(cu k:(0:b) ≤ k)]};have kL:v ≤ (a:b)/50:=by{dsimp[v,fl];have a0:(k:b)<(a/100:d):=by{exact_mod_cast k.isLt};have eC:((a/100:d):b) ≤ (a:b)/100:=Nat.cast_div_le;push_cast;nlinarith};have pE:e/200 ≤ j:=by{dsimp[j];rw[fz c3];nlinarith[bX hi d1]};have pH:j ≤ 1/2:=by{dsimp[j];rw[fm c3];nlinarith[ea kL i2 d1 (by positivity)]};have pI:=A9 (c 0) (c 1) j e d1 i2 pE pH;have mL:∀n:s (2*a+1),bL a e (bb c) n=c 0*cx (aS a n*(e/a))+c 1*eQ (aS a n*(e/a)):=λn ↦ (by unfold bL ep bb;rw[lf];simp);rw[mL,mL,A7,A8];dsimp[j,v]at pI ⊢;convert pI using 1;congr 3<;>ring_nf
lemma rs (c:fU):f (dd c)^2=c 0^2+c 1^2:=by rw[qr];unfold dd;rw[xf]
lemma O6(a:d)(u:1000 ≤ a)(e:b)(d1:0 ≤ e)(i2:e ≤ 10)(c:fU):(e^2/1000000000)*(2*a+1:b)*f (dd c)^2 ≤ ∑n:s (2*a+1),bL a e (bb c) n^2:=by let y:s (2*a+1) → b:=λn ↦ bL a e (bb c) n^2;let eU:s (a/100)×Bool → s (2*a+1):=λH ↦ ji a H.1 H.2;have mf:ox eU:=A6 (by omega);have gR:(∑H:s (a/100)×Bool,y (eU H)) ≤ ∑n:s (2*a+1),y n:=by{rw[←qh (s:=ed) (g:=eU) (f:=y) (λ_ _ _ _ h ↦ mf h)];exact i4 (by simp) λ_ _ _ ↦ a5 _};have vh:((a/100:d):b)*(e^2/500000*(c 0^2+c 1^2)) ≤ ∑H:s (a/100)×Bool,y (eU H):=by{rw[hz];simpa[wG,gI]using ce λk (_:k∈ed) ↦ O5 a u e d1 i2 c k};rw[rs];change _ ≤ ∑n:s (2*a+1),y n;refine(show(e^2/1000000000)*(2*a+1:b)*(c 0^2+c 1^2) ≤ ((a/100:d):b)*(e^2/500000*(c 0^2+c 1^2))by have e5:(a:b)/100-1<(a/100:d):=by{have h:=xi ((a:b)/100);have bM:⌊(a:b)/100⌋₊=a/100:=xj a 100;rw[bM]at h;simpa using h};have aV:(1000:b) ≤ a:=by{exact_mod_cast u};have ih:(e^2/1000000000)*(2*a+1:b) ≤ (a/100:d)*(e^2/500000):=by{nlinarith[a5 e]};exact(_P (bX ih (by positivity)) (by ring))).trans (vh.trans gR)
lemma O7(a:d)(u:1000 ≤ a)(e:b)(d1:0 ≤ e)(i2:e ≤ 10):hS a e (e^2/1000000000):=λc ↦ O6 a u e d1 i2 c
lemma hS_sym(a:d)(u:0<a)(e cr:b)(h:hS a e cr):hS a (r*a-e) cr:=by intro c;let c':fU:=![c 0,-c 1];have hn:f (dd c')^2=f (dd c)^2:=by{rw[rs,rs];simp[c']};have hp:∀n:s (2*a+1),bL a (r*a-e) (bb c) n^2=bL a e (bb c') n^2:=by{intro n;have ha:(a:b)≠0:=by{exact_mod_cast u.ne'};have harg:aS a n*((r*a-e)/a)=(eS a n:b)*r-aS a n*(e/a):=by{rw[←oZ];field_simp[ha]};have hb1:bL a (r*a-e) (bb c) n=c 0*cx (aS a n*((r*a-e)/a))+c 1*eQ (aS a n*((r*a-e)/a)):=by{unfold bL ep bb;rw[lf];simp};have hb2:bL a e (bb c') n=c 0*cx (aS a n*(e/a))-c 1*eQ (aS a n*(e/a)):=by{unfold bL ep bb;rw[lf];simp[c'];ring};rw[hb1,hb2,harg,Real.cos_sub,Real.sin_sub,Real.cos_int_mul_pi,Real.sin_int_mul_pi];have hsq:((-1:b)^(eS a n))^2=1:=by{rw[←sq_abs,abs_zpow];simp};have hmul:(c 0*((-1:b)^(eS a n)*cx (aS a n*(e/a))+0*eQ (aS a n*(e/a)))+c 1*(0*cx (aS a n*(e/a))-(-1:b)^(eS a n)*eQ (aS a n*(e/a))))=(-1:b)^(eS a n)*(c 0*cx (aS a n*(e/a))-c 1*eQ (aS a n*(e/a))):=by{ring};rw[hmul,Y7,hsq,Y6]};rw[←hn];simpa only[hp]using h c'
lemma Pb(a:d)(u:1000 ≤ a)(e:b)(d1:0 ≤ e)(i2:e ≤ 10):hS a (r*a-e) (e^2/1000000000):=hS_sym a (by omega) e _ (O7 a u e d1 i2)
lemma Bc(a:d)(u:0<a)(e:b)(c:fU):(∑n:s (2*a+1),bL a e (bb c) n^2)=(2*a+1:b)/2*f (dd c)^2+(c5 a (-e) e (a6 (bb c)/2) 0 (conj (a6 (bb c))/2) 0).re+(c5 a e (-e) (conj (a6 (bb c))/2) 0 (a6 (bb c)/2) 0).re:=by rw[tQ];simp[wG,ar,bi,aW,NE,yK a u,rs,a6,bb,gq];ring
lemma rt(a:d)(u:0<a)(e:b)(d1:0 ≤ e)(gG:e ≤ r*a/2):4*(e/(r*a)) ≤ f (W a (2*e) 1-1):=by rw[ty a u];have aV:(0:b)<a:=by{exact_mod_cast u};have kY:0 ≤ e/(r*a):=by{positivity};have u7:e/(r*a) ≤ 1/2:=by{rw[fm (ec ct aV)];nlinarith};have lw:=tu (e/(r*a));rw[Az kY u7]at lw;convert lw using 1;congr 3;field_simp[aV.ne',eb];ring
lemma ru(c:fU):f (a6 (bb c))^2=f (dd c)^2:=by rw[rs];simp[a6,bb,gq,nf];ring
lemma Pc(a:d)(u:0<a)(e:b)(aR:0<e)(gG:e ≤ r*a/2)(c:fU):|(c5 a (-e) e (a6 (bb c)/2) 0 (conj (a6 (bb c))/2) 0).re| ≤ (3*r*a/(8*e))*f (dd c)^2:=by let delta:b:=4*(e/(r*a));have dB:0<delta:=by{dsimp[delta];positivity};have iL:delta ≤ f (W a (2*e) 1-1):=by{simpa[delta]using rt a u e aR.le gG};have hI:∀t:s 3,f (d2 a t (e- -e)) ≤ 6/delta:=λt ↦ (by convert oX a t u (by omega) (2*e) delta dB iL using 1;ring_nf);have bY:=ns a (-e) e (a6 (bb c)/2) 0 (conj (a6 (bb c))/2) 0 (6/delta) (by positivity) hI;exact(_P (_Q (ju _) bY) (by rw[js,js,iB];simp only[ot,gL];norm_num[cw];rw[show(6/delta)*(f (a6 (bb c))/2)*(f (a6 (bb c))/2)=(6/delta)*(f (a6 (bb c))^2/4)by ring,ru];dsimp[delta];have aV:(0:b)<a:=by{exact_mod_cast u};field_simp[aR.ne',aV.ne',eb];ring))
lemma Pd(a:d)(u:0<a)(e:b)(aR:0<e)(gG:e ≤ r*a/2)(c:fU):|(c5 a e (-e) (conj (a6 (bb c))/2) 0 (a6 (bb c)/2) 0).re| ≤ (3*r*a/(8*e))*f (dd c)^2:=by let delta:b:=4*(e/(r*a));have dB:0<delta:=by{dsimp[delta];positivity};have iL:delta ≤ f (W a (-2*e) 1-1):=_B (f (conj (W a (2*e) 1-1))) (_P (by simpa[delta]using rt a u e aR.le gG) ((iB _).symm)) (by congr 2;simp[map_sub,tz]);have hI:∀t:s 3,f (d2 a t (-e-e)) ≤ 6/delta:=λt ↦ (by convert oX a t u (by omega) (-2*e) delta dB iL using 1;ring_nf);have bY:=ns a e (-e) (conj (a6 (bb c))/2) 0 (a6 (bb c)/2) 0 (6/delta) (by positivity) hI;exact(_P (_Q (ju _) bY) (by rw[js,js,iB];simp only[ot,gL];norm_num[cw];rw[show(6/delta)*(f (a6 (bb c))/2)*(f (a6 (bb c))/2)=(6/delta)*(f (a6 (bb c))^2/4)by ring,ru];dsimp[delta];have aV:(0:b)<a:=by{exact_mod_cast u};field_simp[aR.ne',aV.ne',eb];ring))
lemma Bd(a:d)(u:1000 ≤ a)(e:b)(aR:10 ≤ e)(gG:e ≤ r*a/2):hS a e (1/10):=by intro c;have eq:0<a:=by{omega};have lv:0<e:=by{linarith};have vk:=so (Pc a eq e lv gG c);have vl:=so (Pd a eq e lv gG c);have dy:3*r*(a:b)/(8*e) ≤ 3*a/20:=by{rw[fm (by positivity:0<8*e)];nlinarith[xh]};have Pe:=((i7 (bX dy (a5 _))).trans vk);have Pf:=((i7 (bX dy (a5 _))).trans vl);rw[Bc a eq e c];nlinarith[(cu a:(0:b) ≤ a)]
lemma Be(a:d)(u:1000 ≤ a)(e:b)(aR:10 ≤ e)(gG:e ≤ r*a/2):hS a (r*a-e) (1/10):=hS_sym a (by omega) e _ (Bd a u e aR gG)
end T
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
open Filter Finset Set MeasureTheory
open T
namespace T
def vm(a:d)(l:R (2*a)):R (2*a):=λn ↦ if Even (T.eS a n)then l n else ! l n
lemma Pl(a:d)(u:0<a)(n:s (2*a+1)):al ((T.aS a n:p)*(((r*a)/a:b):p)*ab)=((((T.eS a n).negOnePow:A):b):p):=by have aV:(a:b)≠0:=by{exact_mod_cast u.ne'};have cQ:r*(a:b)/a=r:=by{field_simp[aV]};rw[cQ];apply lc;{rw[xK];have e3:T.aS a n*r=(T.eS a n:b)*r:=by{rw[oZ]};rw[e3,Real.cos_int_mul_pi];change(-1:b)^(T.eS a n)=(((T.eS a n).negOnePow:A):b);exact((T.eS a n).cast_negOnePow b).symm};{rw[xL];have e3:T.aS a n*r=(T.eS a n:b)*r:=by{rw[oZ]};rw[e3,Real.sin_int_mul_pi];exact(iz (((T.eS a n).negOnePow:A):b)).symm}
lemma Bf(a:d)(u:0<a)(l:R (2*a))(n:s (2*a+1)):(T.aM (l n):p)*al ((T.aS a n:p)*(((r*a)/a:b):p)*ab)=T.aM (vm a l n):=by rw[Pl a u n];by_cases m6:Even (T.eS a n);{rw[Int.negOnePow_even _ m6];simp[vm,m6]};{have Pm:Odd (T.eS a n):=(Int.even_or_odd (T.eS a n)).resolve_left m6;rw[Int.negOnePow_odd _ Pm];simp[vm,m6,xy]}
lemma Pn(a:d)(l:R (2*a)):(gP a l 0).im=0:=by unfold gP kA;simp
lemma Po(a:d)(l:R (2*a)):(dJ a l 0).re=0:=by unfold dJ;simp
lemma Pp(a:d)(u:0<a)(l:R (2*a)):(gP a l (r*a)).im=0:=by unfold gP kA;rw[cX];simp_rw[Bf a u l];simp
lemma Pq(a:d)(u:0<a)(l:R (2*a)):(dJ a l (r*a)).re=0:=by unfold dJ;have er:∀n:s (2*a+1),((T.aM (l n):p)*(((T.aS a n/a:b):p)*ab)*al ((T.aS a n:p)*((((r*a)/a:b)):p)*ab)).re=0:=by{intro n;(rw[show(T.aM (l n):p)*(((T.aS a n/a:b):p)*ab)*al ((T.aS a n:p)*((((r*a)/a:b)):p)*ab)=(((T.aS a n/a:b):p)*ab)*((T.aM (l n):p)*al ((T.aS a n:p)*((((r*a)/a:b)):p)*ab))by ring,Bf a u l n]);simp};rw[dC];have Pr:(∑n:s (2*a+1),(T.aM (l n):p)*(((T.aS a n/a:b):p)*ab)*al ((T.aS a n:p)*((((r*a)/a:b)):p)*ab)).re=0:=by{exact (_A (∑_j:s (2*a+1),(0:b)) (_A (∑n:s (2*a+1),((T.aM (l n):p)*(((T.aS a n/a:b):p)*ab)*al ((T.aS a n:p)*((((r*a)/a:b)):p)*ab)).re) (by rw[sj]) (by apply bI rfl;intro n hY;exact er n)) (by simp))};rw[Pr];simp
def dM(a:d):b:=w a (-3/8)
lemma Ps:aa (λa:d ↦ mF a*dM a^2*O (2*a+1:b)) J (𝓝 0):=by have ck:aa (λa:d ↦ av ((a:b))) J (𝓝 0):=Zl.comp gK;have hF:aa (λa:d ↦ O (2+av ((a:b)))) J (𝓝 (O 2)):=by{have ch:aa (λa:d ↦ (2:b)+av ((a:b))) J (𝓝 2):=by{simpa using(ou (x:=(2:b))).add ck};exact ch.sqrt};(have gV:=gm (show(0:b)<1/8 by norm_num));have cJ:=hF.mul gV;simp only[Y3]at cJ;apply cJ.congr';filter_upwards[ba]with a u;have aV:(0:b)<a:=by{exact_mod_cast u};have bG:O (2*a+1:b)=O (2+av ((a:b)))*O a:=by{have cb:(2*a+1:b)=(2+av ((a:b)))*a:=by{field_simp[aV.ne']};rw[cb,se ((by positivity):(0:b) ≤ 2+av ((a:b)))]};have Pt:O (a:b)=w a (1/2):=by{unfold w;rw[ni]};rw[bG,Pt];unfold mF dM;rw[dK u];(rw[show(-3/8:b)*(2:d)=-3/4 by norm_num]);have bd:w a (1/8)*w a (-3/4)*w a (1/2)=w a (-1/8):=by{rw[←cH u,←cH u];norm_num};(rw[show-(1/8:b)=-1/8 by ring,←bd]);ring
lemma Pu:aa (λa:d ↦ (2*O (2*a+1:b)*ac a)*dM a^2*O (2*a+1:b)) J (𝓝 0):=by have ck:aa (λa:d ↦ av ((a:b))) J (𝓝 0):=Zl.comp gK;have cQ:aa (λa:d ↦ 2+av ((a:b))) J (𝓝 2):=by{simpa using tendsto_const_nhds.add ck};have bo:=nK;(have Pv:=gm (show(0:b)<3/4 by norm_num));have cJ:=((cQ.mul bo).mul Pv).const_mul 2;simp only[Y3]at cJ;apply cJ.congr';filter_upwards[ba]with a u;have aV:(0:b)<a:=by{exact_mod_cast u};have mj:O (2*a+1:b)^2=2*a+1:=fA (by positivity);unfold dM;rw[dK u];(rw[show(-3/8:b)*(2:d)=-3/4 by norm_num]);have bM:(2*O (2*a+1:b)*ac a)*w a (-3/4)*O (2*a+1:b)=2*(2+av ((a:b)))*((a:b)*ac a)*w a (-3/4):=by{exact (_A (2*(2*a+1:b)*ac a*w a (-3/4)) (_A (2*(O (2*a+1:b)^2)*ac a*w a (-3/4)) (by ring) (by rw[mj])) (by field_simp[aV.ne']))};rw[bM];ring_nf
lemma Pw:aa (λa:d ↦ b3 a*dM a^2*O (2*a+1:b)) J (𝓝 0):=by have bc:=Ps.add Pu;have k0:aa (λa:d ↦ mF a*dM a^2*O (2*a+1:b)+(2*O (2*a+1:b)*ac a)*dM a^2*O (2*a+1:b)) J (𝓝 0):=by{simpa using bc};apply k0.congr';exact Z0 λa ↦ (by unfold b3;ring)
end T
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
def fx(a:d):b:=w a (-1/4)
def cW(a S:d):b:=w a (((S:b)-48)/128)
def eN(a S:d):b:=cW a S*w a (-1/16)
def f9(a S:d):b:=w a (((S:b)-47)/128)
def ey(a S:d):d:=ee ((f9 a S-cW a S)/eN a S)+1
def cP(a S o:d):b:=cW a S+o*eN a S
lemma nR{a:d}(u:0<a)(S:d):0<cW a S:=by unfold cW;exact cn u _
lemma lR{a:d}(u:0<a)(S:d):0<eN a S:=by unfold eN;exact ec (nR u S) (cn u _)
lemma vn(a S:d):f9 a S=cW a (S+1):=by unfold f9 cW;congr 2;push_cast;ring
lemma Px{a S:d}(_p8:S<49){e:b}(wj:cW a S ≤ e)(wk:e<f9 a S)(u:0<a):∃o<ey a S,cP a S o ≤ e∧e-cP a S o<eN a S∧cW a S ≤ cP a S o:=by let j:b:=(e-cW a S)/eN a S;let o:d:=ee j;have gf:=lR u S;have fo:0 ≤ j:=cj (Y9.mpr wj) gf.le;have pJ:(o:b) ≤ j:=jS fo;have pt:j<o+1:=l3 j;have Py:o<ey a S:=by{unfold ey;have Pz:j<(f9 a S-cW a S)/eN a S:=by{dsimp[j];exact div_lt_div_of_pos_right (sub_lt_sub_right wk _) gf};have XT:o ≤ ee ((f9 a S-cW a S)/eN a S):=by{apply sI;exact Pz.le};omega};refine⟨o,Py,?_,?_,?_⟩;{dsimp[cP,j,o]at*;rw[fz gf]at pJ;linarith};{dsimp[cP,j,o]at*;rw[kn gf]at pt;linarith};{dsimp[cP];exact l4 (aA (cu _) gf.le)}
lemma PA {a : d} (_wb : 1 ≤ a) {e : b} (c4 : dM a ≤ e) (bH : e < f9 a 48) : ∃ S < 49, cW a S ≤ e ∧ e < f9 a S :=
 by
 have ch : cW a 0 = dM a := by
  unfold cW dM
  congr 1
  norm_num
 by_contra fw
 push Not at fw
 have vo : ∀ S ≤ 49, cW a S ≤ e := by
  intro S jr
  induction S with
  | zero => simpa [ch] using c4
  | succ t bk =>
   rw [← vn]
   exact fw t (by omega) (bk (by omega))
 have tG : f9 a 48 ≤ e := by
  rw [vn]
  exact vo 49 ez
 exact (ld tG) bH
lemma Bg{a:d}(u:0<a){e:b}(c4:dM a ≤ e)(bH:e<f9 a 48):∃S<49,∃o<ey a S,cP a S o ≤ e∧e-cP a S o<eN a S∧cW a S ≤ cP a S o:=by rcases PA u c4 bH with⟨S,jr,wj,wk⟩;rcases Px jr wj wk u with⟨o,aC,l2,dw,hql⟩;exact⟨S,jr,o,aC,l2,dw,hql⟩
lemma PB{a:d}(u:0<a)(S:d):f9 a S/eN a S=w a (9/128):=by unfold f9 eN cW;have aV:(0:b)<a:=by{exact_mod_cast u};unfold w;rw[div_mul_eq_div_mul_one_div,dR];simp only[jv];rw[←iC aV.le,←iC aV.le];rw[←ng aV,←ng aV];congr 2;ring
lemma PC{a:d}(u:0<a)(S:d):(ey a S:b) ≤ 2*w a (9/128):=by have gf:=lR u S;have c4:=(nR u S).le;have kY:0 ≤ (f9 a S-cW a S)/eN a S:=by{apply cj;{apply Y9.mpr;rw[vn];unfold cW;apply op;{(exact_mod_cast(show 1 ≤ a by omega))};{push_cast;linarith}};{exact gf.le}};have e5:=jS kY;have cQ:(f9 a S-cW a S)/eN a S ≤ f9 a S/eN a S:=(dj (sub_le_self _ c4) gf.le);have hK:1 ≤ w a (9/128):=by{unfold w;exact or (by (exact_mod_cast(show 1 ≤ a by omega))) (by norm_num)};unfold ey;push_cast;exact (_C (w a (9/128)+1) (_B (f9 a S/eN a S+1) (_C ((f9 a S-cW a S)/eN a S+1) (by simpa[gI]using oo e5 1) (by simpa[gI]using oo cQ 1)) (by rw[PB u])) (by linarith))
lemma Bh{a:d}(u:0<a):(∑S∈aG 49,(ey a S:b)) ≤ 98*w a (9/128):=by exact (_B (∑_ℓ∈aG 49,2*w a (9/128)) (by apply ce;intro S p8;exact PC u S) (by simp;ring))
def iR(a:d):d:=ee (4*am a)+1
def nS(a:d):d:=ee ((8*r*am a)/fx a)+1
def k1(a H:d)(V:A)(o:d):b:=r*a*V/H-4*r*am a+o*fx a
def is (a:d):Finset b:=(lj 1 (iR a)).biUnion λH ↦ (lj (-((iR a:d):A)-1) ((iR a:d)+1)).biUnion λV ↦ (aG (nS a)).image (k1 a H V)
lemma nT{a:d}(u:0<a):0<fx a:=by unfold fx;exact cn u _
lemma PD{a:d}(u:0<a){e:b}(aR:e∈bp (0:b) (r*a))(g1:¬bz a (4*am a) e):∃v∈is a,v ≤ e∧e-v<fx a:=by rw[bz]at g1;push Not at g1;rcases g1 with⟨H,jK,Vc,Vd⟩;have aV:(0:b)<a:=by{exact_mod_cast u};have vp:(0:b)<H:=by{exact_mod_cast jK};let q:b:=H*e/(r*a);rcases jy q with⟨V,c8⟩;have gh:q-(V:b)=be q:=by{exact (_A (((V:b)+be q)-V) (co (λaQ:b ↦ aQ-V) c8) (by ring))};have lM:|q-V|=aY q:=by{exact (_O (by rw[gh]) (Fy q))};have XU:0 ≤ q:=by{dsimp[q];exact cj (aA (cu H) aR.1) (ec ct aV).le};have XV:q ≤ H:=by{dsimp[q];rw[fm (ec ct aV)];nlinarith[aR.2,ct]};have Bi:aY q ≤ 1/2:=te q;have PE:(-1:b) ≤ V:=by{have ie:|q-V| ≤ 1/2:=lM.trans_le Bi;rw[gJ]at ie;linarith};have PF:(V:b) ≤ H+1:=by{have ie:|q-V| ≤ 1/2:=lM.trans_le Bi;rw[gJ]at ie;linarith};have Bj:H ≤ iR a:=by{simpa[iR]using Vc};have PG:V∈lj (-((iR a:d):A)-1) ((iR a:d)+1):=by{rw[Finset.mem_Icc];constructor;{have XW:(-1:A) ≤ V:=by{exact_mod_cast PE};omega};{have PH:V ≤ (H:A)+1:=by{exact_mod_cast PF};exact PH.trans (by exact_mod_cast sv Bj 1)}};let C:b:=r*a*V/H;have iS:|e-C| ≤ 4*r*am a:=by{have dE:e-C=(r*a/H)*(q-V):=by{dsimp[C,q];field_simp[vp.ne',aV.ne',eb]};rw[dE,du,b6 (gr (ec ct aV) vp)];have dw:aY q ≤ 4*am a/a:=by{simpa[q]using Vd};rw[lM];exact (_C (4*r*am a/H) (_B (r*a/H*(4*am a/a)) (by gcongr) (by field_simp[aV.ne'])) (by rw[fm vp];have d3:0 ≤ 4*r*am a:=(aA (aA (by norm_num) ct.le) (by unfold am;exact bj a _));have vc:(1:b) ≤ H:=by{exact_mod_cast jK};simpa only[Y4]using aF vc d3))};let j:b:=(e-(C-4*r*am a))/fx a;let o:d:=ee j;have f6:=nT u;have fo:0 ≤ j:=by{apply cj;{rw[gJ]at iS;linarith};{exact f6.le}};have pH:j ≤ (8*r*am a)/fx a:=by{apply(qj f6).2;rw[gJ]at iS;linarith};have pJ:(o:b) ≤ j:=jS fo;have PI:o<nS a:=by{have e5:o ≤ ee ((8*r*am a)/fx a):=(sI pH);unfold nS;omega};have PJ:j<o+1:=l3 j;let v:b:=k1 a H V o;refine⟨v,?_,?_,?_⟩;{unfold is;apply Finset.mem_biUnion.mpr;refine⟨H,Finset.mem_Icc.mpr ⟨jK,Bj⟩,?_⟩;apply Finset.mem_biUnion.mpr;refine⟨V,PG,?_⟩;exact Finset.mem_image.mpr ⟨o,Finset.mem_range.mpr PI,rfl⟩};{dsimp[v,k1,C,j,o]at*;rw[fz f6]at pJ;linarith};{dsimp[v,k1,C,j,o]at*;rw[kn f6]at PJ;linarith}
lemma PK{a:d}(u:0<a):am a/fx a=w a (5/16):=by unfold am fv fx w;have aV:(0:b)<a:=by{exact_mod_cast u};rw[dR,←iC aV.le,←ng aV];congr 2;norm_num
lemma Bk{a:d}(u:0<a):(iR a:b) ≤ 5*w a (1/16):=by have gX:1 ≤ am a:=by{unfold am fv w;exact or (by (exact_mod_cast(show 1 ≤ a by omega))) (by norm_num)};have rn:0 ≤ am a:=by{unfold am;exact bj a _};have e5:((ee (4*am a):d):b) ≤ 4*am a:=jS (aA (by norm_num) rn);unfold iR;push_cast;exact (_B (5*am a) (_C (4*am a+1) (by simpa[gI]using oo e5 1) (by linarith)) (by unfold am fv;rfl))
lemma PL{a:d}(u:0<a):((lj (-((iR a:d):A)-1) ((iR a:d)+1)).card:b) ≤ 13*w a (1/16):=by let X:=iR a;have fY:(lj (-((X:d):A)-1) ((X:d)+1)).card=2*X+3:=by{rw[Int.card_Icc];omega};rw[fY];push_cast;have gg:=Bk u;have cZ:1 ≤ w a (1/16):=by{unfold w;exact or (by (exact_mod_cast(show 1 ≤ a by omega))) (by norm_num)};dsimp[X]at*;nlinarith
lemma PM{a:d}(u:0<a):(nS a:b) ≤ 33*w a (5/16):=by have f6:=nT u;have kY:0 ≤ (8*r*am a)/fx a:=(cj (aA (aA (by norm_num) ct.le) (by unfold am;exact bj a _)) (nT u).le);have e5:=jS kY;have cQ:(8*r*am a)/fx a ≤ 32*w a (5/16):=by{rw[sb,PK u];exact bX (by nlinarith[xh]) (bj a _)};have cZ:1 ≤ w a (5/16):=by{unfold w;exact or (by (exact_mod_cast(show 1 ≤ a by omega))) (by norm_num)};unfold nS;push_cast;exact (_C (32*w a (5/16)+1) (_C ((8*r*am a)/fx a+1) (by simpa[gI]using oo e5 1) (by simpa[gI]using oo cQ 1)) (by linarith))
lemma PN{a:d}(u:0<a):((is a).card:b) ≤ 2145*w a (7/16):=by let X:=iR a;let fP:Finset A:=lj (-((X:d):A)-1) ((X:d)+1);let z:=nS a;have vq:(is a).card ≤ X*(fP.card*z):=by{unfold is;exact (_C ((lj 1 X).card*(fP.card*z)) (_B (∑_p∈lj 1 X,fP.card*z) (_Q (VV (M:=b)) (by apply ce;intro H Zc;exact (_B (∑_z∈fP,z) (_Q (VV (M:=b)) (by apply ce;intro V r8;simpa using(Finset.card_image_le (s:=aG z) (f:=k1 a H V)))) (by simp)))) (by simp)) (by gcongr;simp))};have pK:((is a).card:b) ≤ (X:b)*((fP.card:b)*(z:b)):=by{exact_mod_cast vq};have gg:=Bk u;have yr:=PL u;have eJ:=PM u;have rp:0 ≤ (X:b):=by{positivity};have qS:0 ≤ (fP.card:b):=by{positivity};have h8:0 ≤ (z:b):=by{positivity};have Bl:0 ≤ w a (1/16):=bj a _;have XX:0 ≤ w a (5/16):=bj a _;exact (_B ((5*w a (1/16))*((13*w a (1/16))*(33*w a (5/16)))) (_Q pK (ea gg (ea yr eJ h8 (aA (by norm_num) Bl)) (aA qS h8) (aA (by norm_num) Bl))) (by have PO:w a (1/16)*w a (1/16)*w a (5/16)=w a (7/16):=by{rw[←cH u,←cH u];congr 2;norm_num};rw[←PO];ring))
end T
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
def kh(a:d)(cr delta:b):b:=B (1/2)*(r^2/2)*(delta^2/cr)+2*B (1/2)*B (-(delta^2/4)*d6 a^2)
lemma hS.mono{a:d}{i:b}{wl Cu:b}(_Y0:0 ≤ wl)(iV:wl ≤ Cu)(cd:hS a i Cu):hS a i wl:=by intro Q;exact(bX (bX iV (by positivity)) (a5 (f (dd Q)))).trans (cd Q)
def fV(a S:d):b:=cW a S^2/1000000000
def dp(a S:d)(c:b):b:=c/a+2*aK a*eN a S
lemma PP{a:d}(u:0<a)(S:d):0<fV a S:=by unfold fV;exact gr (ks (nR u S)) (by norm_num)
lemma PQ{a:d}(u:0<a){c:b}(aq:0<c)(S:d):0<dp a S c:=by unfold dp;exact VW (gr aq (by exact_mod_cast u)) (aA (aA (by norm_num) (jJ a)) (lR u S).le)
lemma Bm{a S:d}{v:b}(bD:cW a S ≤ v):fV a S ≤ v^2/1000000000:=by unfold fV;apply dj _ (by norm_num);have nU:0 ≤ cW a S:=by{unfold cW;exact bj a _};have gt:0 ≤ v:=nU.trans bD;exact(eO nU gt).2 bD
lemma PR{a S:d}(u:1000 ≤ a){v:b}(hi:cW a S ≤ v)(bD:v∈bp (0:b) 11)(Bs:v ≤ r*a/2):hS a v (fV a S):=by by_cases hqTen:v ≤ 10;{exact(O7 a u v bD.1 hqTen).mono (by unfold fV;positivity) (Bm hi)};{have vr:=Bd a u v (jW hqTen) Bs;apply vr.mono (by unfold fV;positivity);unfold fV;have nU:0 ≤ cW a S:=by{unfold cW;exact bj a _};have vs:cW a S ≤ 11:=hi.trans bD.2;have dT:cW a S^2 ≤ 121:=by{have pL:=(eO nU ((by norm_num):(0:b) ≤ 11)).2 vs;norm_num at pL;exact pL};nlinarith}
lemma PS{a S:d}(u:1000 ≤ a){K:b}(rZ:cW a S ≤ K)(cg:K∈bp (0:b) 11)(vw:K ≤ r*a/2):hS a (r*a-K) (fV a S):=by by_cases rx:K ≤ 10;{exact(Pb a u K cg.1 rx).mono (by unfold fV;positivity) (Bm rZ)};{have vr:=Be a u K (jW rx) vw;apply vr.mono (by unfold fV;positivity);unfold fV;have nU:0 ≤ cW a S:=by{unfold cW;exact bj a _};have vs:cW a S ≤ 11:=rZ.trans cg.2;have dT:cW a S^2 ≤ 121:=by{have pL:=(eO nU ((by norm_num):(0:b) ≤ 11)).2 vs;norm_num at pL;exact pL};nlinarith}
lemma Bn{a:d}(u:0<a)(S:d):aK a*eN a S=w a (((S:b)-55)/128):=by unfold aK eN cW;rw[←cH u,←cH u];congr 2;ring
lemma PT{a:d}(u:0<a)(S:d):fV a S=w a ((2*(S:b)-96)/128)/1000000000:=by unfold fV cW;rw[dK u];congr 2;push_cast;ring
lemma PU{a:d}(u:0<a){c:b}(aq:0 ≤ c){S:d}(_p8:S<49):dp a S c ≤ (c+2)*w a (((S:b)-55)/128):=by have lS:(1:b) ≤ a:=by{(exact_mod_cast(show 1 ≤ a by omega))};have bt:(-1:b) ≤ ((S:b)-55)/128:=by{have PV:(0:b) ≤ S:=by{positivity};linarith};have gV:w a (-1) ≤ w a (((S:b)-55)/128):=by{unfold w;exact op lS bt};have ck:av ((a:b))=w a (-1):=by{unfold w;rw[iC (by exact_mod_cast u.le),sF]};unfold dp;rw[dR,ck];(rw[show 2*aK a*eN a S=2*(aK a*eN a S)by ring,Bn u]);exact (_B (c*w a (((S:b)-55)/128)+2*w a (((S:b)-55)/128)) (by gcongr) (by ring))
lemma PW{a:d}(u:0<a){c:b}(aq:0 ≤ c){S:d}(jr:S<49):dp a S c^2/fV a S ≤ (1000000000*(c+2)^2)*w a (-14/128):=by have dB:=PU u aq jr;have j7:0 ≤ dp a S c:=by{unfold dp;exact fJ (cj aq (cu a)) (aA (aA (by norm_num) (jJ a)) (lR u S).le)};have nC:0 ≤ w a (((S:b)-55)/128):=bj a _;have eH:=(eO j7 (aA (by linarith) nC)).2 dB;rw[PT u];have Bo:0<w a ((2*(S:b)-96)/128):=cn u _;(rw[show dp a S c^2/(w a ((2*(S:b)-96)/128)/1000000000)=dp a S c^2*1000000000/w a ((2*(S:b)-96)/128)by field_simp[Bo.ne']]);have cQ:w a (((S:b)-55)/128)^2/w a ((2*(S:b)-96)/128)=w a (-14/128):=by{rw[dK u];unfold w;have aV:(0:b)<a:=by{exact_mod_cast u};rw[←kt aV];congr 2;push_cast;ring};exact (_B (((c+2)*w a (((S:b)-55)/128))^2*1000000000/w a ((2*(S:b)-96)/128)) (dj (bX eH (by norm_num)) Bo.le) (by rw[Y7];exact (_A ((1000000000*(c+2)^2)*(w a (((S:b)-55)/128)^2/w a ((2*(S:b)-96)/128))) (by ring) (by rw[cQ]))))
lemma Bp(a:d):(a:b)/1024 ≤ d6 a^2:=by unfold d6;norm_num;have bG:O (2*a+1:b)^2=2*a+1:=fA (by positivity);rw[g8,Y7,bG];have e4:(1:b) ≤ r:=by{linarith[ow]};have PX:(1:b) ≤ r^2:=by{nlinarith};apply(div_le_div_iff₀ ((by norm_num):(0:b)<1024) ((by norm_num):(0:b)<32^2)).2;norm_num;nlinarith[bX PX ((by positivity):(0:b) ≤ 2*a+1)]
lemma PY{a:d}(u:0<a){c:b}(aq:0 ≤ c){S:d}(_p8:S<49):(1/1024:b)*w a (18/128) ≤ dp a S c^2/4*d6 a^2:=by let g:b:=((S:b)-55)/128;have ei:2*w a g ≤ dp a S c:=by{unfold dp;(rw[show 2*aK a*eN a S=2*(aK a*eN a S)by ring,Bn u]);dsimp[g];exact le_add_of_nonneg_left (cj aq (cu a))};have pM:0 ≤ 2*w a g:=(aA (by norm_num) (bj a _));have j7:0 ≤ dp a S c:=pM.trans ei;have eH:=(eO pM j7).2 ei;have vt:w a g^2 ≤ dp a S c^2/4:=by{nlinarith};have ej:=Bp a;have bZ:w a g^2*((a:b)/1024) ≤ (dp a S c^2/4)*d6 a^2:=(ea vt ej (by positivity) (by positivity));have gV:w a g^2*(a:b)=w a ((2*(S:b)+18)/128):=by{rw[dK u];(rw[show(a:b)=w a 1 by simp[w],←cH u]);dsimp[g];congr 2;ring};have bt:(18/128:b) ≤ (2*(S:b)+18)/128:=by{have PV:(0:b) ≤ S:=by{positivity};linarith};have XY:w a (18/128) ≤ w a ((2*(S:b)+18)/128):=by{unfold w;exact op (by (exact_mod_cast(show 1 ≤ a by omega))) bt};exact (_Q (_B ((1/1024)*w a ((2*(S:b)+18)/128)) (by gcongr) (by rw[←gV];ring)) bZ)
def fa(a:d)(c:b):b:=(B (1/2)*(r^2/2)*(1000000000*(c+2)^2))*w a (-14/128)+2*B (1/2)*B (-(1/1024:b)*w a (18/128))
def nV(a:d)(c:b):b:=98*w a (9/128)*fa a c
lemma Bq(c:b):aa (λa:d ↦ nV a c) J (𝓝 0):=by let N:b:=B (1/2)*(r^2/2)*(1000000000*(c+2)^2);(have vu:=gm (show(0:b)<5/128 by norm_num));have dl:aa (λa:d ↦ 98*N*w a (-(5/128))) J (𝓝 0):=by{simpa only[Y3]using vu.const_mul (98*N)};have vv:=kR (9/128) (18/128) (1/1024) (by norm_num) (by norm_num);have ds:aa (λa:d ↦ (196*B (1/2))*(w a (9/128)*B (-(1/1024:b)*w a (18/128)))) J (𝓝 0):=by{simpa only[Y3]using vv.const_mul (196*B (1/2))};have bc:=dl.add ds;have k0:aa (λa:d ↦ 98*N*w a (-(5/128))+(196*B (1/2))*(w a (9/128)*B (-(1/1024:b)*w a (18/128)))) J (𝓝 0):=by{simpa using bc};apply k0.congr';filter_upwards[ba]with a u;unfold nV fa;dsimp[N];have bd:w a (9/128)*w a (-14/128)=w a (-(5/128)):=by{rw[←cH u];congr 2;norm_num};rw[←bd];ring
def fb(a:d)(c:b):b:=c/a+2*aK a*fx a
lemma Br{a:d}(u:0<a):aK a*fx a=w a (-31/128):=by unfold aK fx;rw[←cH u];congr 2;norm_num
lemma PZ{a:d}(u:0<a){c:b}(aq:0<c):0<fb a c:=by unfold fb;exact VW (gr aq (by exact_mod_cast u)) (aA (aA (by norm_num) (jJ a)) (nT u).le)
lemma P0{a:d}(u:0<a){c:b}(aq:0 ≤ c):fb a c ≤ (c+2)*w a (-31/128):=by have lS:(1:b) ≤ a:=by{(exact_mod_cast(show 1 ≤ a by omega))};have bt:(-1:b) ≤ -31/128:=by{norm_num};have gV:w a (-1) ≤ w a (-31/128):=by{unfold w;exact op lS bt};have ck:av ((a:b))=w a (-1):=by{unfold w;rw[iC (by exact_mod_cast u.le),sF]};unfold fb;rw[dR,ck];(rw[show 2*aK a*fx a=2*(aK a*fx a)by ring,Br u]);exact (_B (c*w a (-31/128)+2*w a (-31/128)) (by gcongr) (by ring))
lemma P1{a:d}(u:1000 ≤ a){v:b}(bD:v∈bp (10:b) (r*a-10)):hS a v (1/10):=by by_cases bo:v ≤ r*a/2;{exact Bd a u v bD.1 bo};{have Bs:r*a/2 ≤ v:=jW bo;have rx:10 ≤ r*a-v:=by{linarith[bD.2]};have vw:r*a-v ≤ r*a/2:=by{linarith};have cd:=Be a u (r*a-v) rx vw;convert cd using 1;ring}
lemma P2{a:d}(u:0<a){c:b}(aq:0 ≤ c):fb a c^2/(1/10:b) ≤ (10*(c+2)^2)*w a (-62/128):=by have dB:=P0 u aq;have j7:0 ≤ fb a c:=by{unfold fb;exact fJ (cj aq (cu a)) (aA (aA (by norm_num) (jJ a)) (nT u).le)};have nC:0 ≤ w a (-31/128):=bj a _;have eH:=(eO j7 (aA (by linarith) nC)).2 dB;have gV:w a (-31/128)^2=w a (-62/128):=by{rw[jU,←cH u];congr 2;norm_num};exact (_B (10*((c+2)*w a (-31/128))^2) (_A (10*fb a c^2) (by ring) (by gcongr)) (by rw[Y7,gV];ring))
lemma P3{a:d}(u:0<a){c:b}(aq:0 ≤ c):(1/1024:b)*w a (66/128) ≤ fb a c^2/4*d6 a^2:=by have ei:2*w a (-31/128) ≤ fb a c:=by{unfold fb;(rw[show 2*aK a*fx a=2*(aK a*fx a)by ring,Br u]);exact le_add_of_nonneg_left (cj aq (cu a))};have pM:0 ≤ 2*w a (-31/128):=aA (by norm_num) (bj a _);have j7:0 ≤ fb a c:=pM.trans ei;have eH:=(eO pM j7).2 ei;have vt:w a (-31/128)^2 ≤ fb a c^2/4:=by{nlinarith};have ej:=Bp a;have bZ:w a (-31/128)^2*((a:b)/1024) ≤ (fb a c^2/4)*d6 a^2:=(ea vt ej (by positivity) (by positivity));have gV:w a (-31/128)^2*(a:b)=w a (66/128):=by{rw[jU,←cH u];(rw[show(a:b)=w a 1 by simp[w],←cH u]);congr 2;norm_num};exact (_O (by rw[←gV];ring) bZ)
def jj(a:d)(c:b):b:=(B (1/2)*(r^2/2)*(10*(c+2)^2))*w a (-62/128)+2*B (1/2)*B (-(1/1024:b)*w a (66/128))
def ry(a:d)(c:b):b:=2145*w a (56/128)*jj a c
lemma P4(c:b):aa (λa:d ↦ ry a c) J (𝓝 0):=by let N:b:=B (1/2)*(r^2/2)*(10*(c+2)^2);(have vu:=gm (show(0:b)<6/128 by norm_num));have dl:aa (λa:d ↦ 2145*N*w a (-(6/128))) J (𝓝 0):=by{simpa only[Y3]using vu.const_mul (2145*N)};have vv:=kR (56/128) (66/128) (1/1024) (by norm_num) (by norm_num);have ds:aa (λa:d ↦ (4290*B (1/2))*(w a (56/128)*B (-(1/1024:b)*w a (66/128)))) J (𝓝 0):=by{simpa only[Y3]using vv.const_mul (4290*B (1/2))};have bc:=dl.add ds;have k0:aa (λa:d ↦ 2145*N*w a (-(6/128))+(4290*B (1/2))*(w a (56/128)*B (-(1/1024:b)*w a (66/128)))) J (𝓝 0):=by{simpa using bc};apply k0.congr';filter_upwards[ba]with a u;unfold ry jj;dsimp[N];have bd:w a (56/128)*w a (-62/128)=w a (-(6/128)):=by{rw[←cH u];congr 2;norm_num};rw[←bd];ring
end T
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
lemma P5:∀ᶠa:d in J,11<f9 a 48:=by (have h:=(gj (show(0:b)<1/128 by norm_num)).eventually (Zj 11));filter_upwards[h]with a u;norm_num[f9]at u ⊢;exact u
lemma P6:∀ᶠa:d in J,fx a<1:=by (have h:=(gm (show(0:b)<1/4 by norm_num)).eventually (b1 ((by norm_num):(0:b)<1)));filter_upwards[h]with a u;change w a (-1/4)<1;(rw[show(-1/4:b)=-(1/4)by norm_num]);exact u
end T
end
/-- Select the degree by retaining or dropping the last independent sign.
Both choices use the same probability space and the same normalization. -/
class OMA.LastTerm (tag : outParam Unit) where
  active : Bool

variable {tag : Unit} [model : OMA.LastTerm tag]
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
namespace Odd
def cA(a:d)(l:R (2*a+1)):R (2*a):=λn ↦ l n.castSucc
def d0(a:d)(l:R (2*a+1)):Bool:=l (Fin.last (2*a+1))
def eY(a:d)(l:R (2*a))(o:Bool):R (2*a+1):=Fin.lastCases o l
@[simp]lemma Bt(a:d)(l:R (2*a))(o:Bool):cA a (eY a l o)=l:=by funext n;simp[cA,eY]
@[simp]lemma XZ(a:d)(l:R (2*a))(o:Bool):d0 a (eY a l o)=o:=by simp[d0,eY]
@[simp]lemma vx(a:d)(l:R (2*a+1)):eY a (cA a l) (d0 a l)=l:=by funext n;refine Fin.lastCases ?_ (λF ↦ ?_) n;{simp[eY,d0]};{simp[eY,cA]}
def Bu (a : d) : R (2 * a + 1) ≃ R (2 * a) × Bool where
 toFun l := (cA a l, d0 a l)
 invFun H := eY a H.1 H.2
 left_inv := vx a
 right_inv H := by ext <;> simp
def aL(a:d):b:=O (2*a+1:b)/O (2*a+2:b)
lemma hW(a:d):0<aL a:=(gr (by positivity) (by positivity))
lemma lT (a:d):aL a ≤ 1:=by unfold aL;rw[i5 ((by positivity):0<O (2*a+2:b))];exact sz (by norm_num)
lemma rz:aa aL J (𝓝 1):=by have ck:aa (λa:d ↦ av ((a:b))) J (𝓝 0):=Zl.comp gK;have cQ:aa (λa:d ↦ (2+av ((a:b)))/(2+2*av ((a:b)))) J (𝓝 1):=by{have f3:aa (λa:d ↦ 2+av ((a:b))) J (𝓝 2):=by{simpa using tendsto_const_nhds.add ck};have cS:aa (λa:d ↦ 2+2*av ((a:b))) J (𝓝 2):=by{simpa using tendsto_const_nhds.add (ck.const_mul 2)};have h:=f3.div cS (by norm_num);convert h using 1;{funext a;rfl};{norm_num}};have bG:aa (λa:d ↦ O ((2+av ((a:b)))/(2+2*av ((a:b))))) J (𝓝 1):=by{simpa only[Real.sqrt_one]using cQ.sqrt};apply bG.congr';filter_upwards[ba]with a u;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have t9:0 ≤ (2*a+1:b):=by{positivity};have A3:0 ≤ (2*a+2:b):=by{positivity};have X0:0<O (2*a+2:b):=by{positivity};(rw[show aL a=O ((2*a+1:b)/(2*a+2:b))by rw[aL,CS t9]]);congr 1;field_simp
def retainedSign (v : Bool) : ℝ := if model.active then aM v else 0

def selected (n : ℕ) (v : R (2*n+1)) : (Σ k, R k) :=
  if model.active then ⟨2*n+1, v⟩ else ⟨2*n, cA n v⟩

def minimum (n : ℕ) (v : R (2*n+1)) : ℝ :=
  ky (selected n v).2 / Real.sqrt (2*n+2 : ℝ)

def angularValue (n : ℕ) (v : R (2*n+1)) (t : ℝ) : ℂ :=
  (Real.sqrt (2*n+2 : ℝ) : ℂ)⁻¹ *
    Complex.exp (((-(n+1/2 : ℝ)*t : ℝ) : ℂ)*Complex.I) *
    eG (selected n v).2 (Complex.exp ((t : ℂ)*Complex.I))

lemma norm_angularValue (n : ℕ) (v : R (2*n+1)) (t : ℝ) :
    ‖angularValue n v t‖ =
      ‖eG (selected n v).2 (Complex.exp ((t : ℂ)*Complex.I))‖ / Real.sqrt (2*n+2 : ℝ) := by
  rw [angularValue, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, Y4, div_eq_inv_mul]

lemma minimum_attained (n : ℕ) (v : R (2*n+1)) :
    minimum n v ∈ (fun t : ℝ ↦ ‖angularValue n v t‖) '' Set.Icc (-Real.pi) Real.pi := by
  obtain ⟨z, hz, hm⟩ := Em (selected n v).2
  obtain ⟨t, ht, he⟩ := Complex.norm_eq_one_iff'.mp (by simpa [iG] using hz : ‖z‖ = 1)
  refine ⟨t, ⟨ht.1.le, ht.2⟩, ?_⟩
  change ‖angularValue n v t‖ = minimum n v
  rw [norm_angularValue, he, hm]
  rfl
def eval(a:d)(l:R (2*a+1))(e:b):p:=(aL a:p)*gP a (cA a l) e+(retainedSign (d0 a l)/O (2*a+2:b):b)*al ((((a+1:d):b)*(e/a):p)*ab)
def aZ(a:d)(l:R (2*a+1))(e:b):p:=(aL a:p)*dJ a (cA a l) e+(retainedSign (d0 a l)/O (2*a+2:b):b)*((((a+1:d):b)/a:p)*ab)*al ((((a+1:d):b)*(e/a):p)*ab)
def jk(a:d)(l:R (2*a+1))(e:b):p:=(aL a:p)*ca a (cA a l) e+(retainedSign (d0 a l)/O (2*a+2:b):b)*((((a+1:d):b)/a:p)*ab)^2*al ((((a+1:d):b)*(e/a):p)*ab)
lemma nW(a:d)(l:R (2*a+1))(e:b):Y0 (eval a l) (aZ a l e) e:=by unfold eval aZ;apply Y0.add;{exact(ES a (cA a l) e).const_mul (aL a:p)};{have fq:Y0 (λx:b ↦ ((((a+1:d):b)*(x/a):p)*ab)) ((((a+1:d):b)/a:p)*ab) e:=by{have h:=(((kp e).div_const (a:b)).ofReal_comp.const_mul (((a+1:d):b):p)).mul_const ab;simpa[dR]using h};simpa only[dq,i6,dt]using fq.cexp.const_mul ((retainedSign (d0 a l)/O (2*a+2:b):b):p)}
lemma nX(a:d)(l:R (2*a+1))(e:b):Y0 (aZ a l) (jk a l e) e:=by unfold aZ jk;apply Y0.add;{exact(ET a (cA a l) e).const_mul (aL a:p)};{have fq:Y0 (λx:b ↦ ((((a+1:d):b)*(x/a):p)*ab)) ((((a+1:d):b)/a:p)*ab) e:=by{have h:=(((kp e).div_const (a:b)).ofReal_comp.const_mul (((a+1:d):b):p)).mul_const ab;simpa[dR]using h};simpa only[jU,dq,i6,dt]using fq.cexp.const_mul (((retainedSign (d0 a l)/O (2*a+2:b):b):p)*((((a+1:d):b)/a:p)*ab))}
def dx(a:d)(l:R (2*a+1))(i:b):aE:=![(eval a l i).re,(eval a l i).im,(aZ a l i).re,(aZ a l i).im]
def bT (a:d)(l:R (2*a+1))(i:b):P:=fB (dx a l i)
def hl(a:d)(o:Bool)(i:b):aE:=let v:=((a+1:d):b)/a;let C:=retainedSign o/O (2*a+2:b);let V:p:=C*al ((((a+1:d):b)*(i/a):p)*ab);let aQ:p:=C*((v:p)*ab)*al ((((a+1:d):b)*(i/a):p)*ab);![V.re,V.im,aQ.re,aQ.im]
def gD(a:d)(o:Bool)(i:b):P:=fB (hl a o i)
lemma rA(o:Bool):|aM o|=1:=by cases o<;>simp[aM]
lemma P7{a:d}(u:0<a)(o:Bool)(i:b)(C:s 4):|hl a o i C| ≤ 2/O (2*a+2:b):=by
  cases flag : model.active
  · fin_cases C <;> simp [hl, retainedSign, flag] <;> positivity
  · simp only [hl, retainedSign, flag, if_true]
    have bw:(0:b)<a:=by{exact_mod_cast u};have bG:0<O (2*a+2:b):=by{positivity};have hK:(1:b) ≤ a:=by{exact_mod_cast u};have bD:((a+1:d):b)/a ≤ 2:=by{rw[fm bw];push_cast;linarith};let v:b:=((a+1:d):b)/a;let K:b:=aM o/O (2*a+2:b);let V:p:=K*al ((((a+1:d):b)*(i/a):p)*ab);let aQ:p:=K*((v:p)*ab)*al ((((a+1:d):b)*(i/a):p)*ab);have Bv:f V=1/O (2*a+2:b):=by{dsimp[V,K];rw[bl,cw,bx,dQ,rA,b6 bG,jv,gp];simp[dC]};have gt:0 ≤ v:=by{dsimp[v];positivity};have P8:|K|=1/O (2*a+2:b):=by{dsimp[K];rw[dQ,rA,b6 bG,jv]};have Bw:f aQ ≤ 2/O (2*a+2:b):=_B ((1/O (2*a+2:b))*2) (_A ((1/O (2*a+2:b))*v) (_A (|K| *v*1) (by dsimp[aQ];rw[bl,bl,bl,cw,bx,cw,bx,bv gt,qo];simp[gp,dC]) (by rw[P8];ring)) (aF bD (by positivity))) (by ring);fin_cases C;{apply(ju V).trans;rw[Bv];gcongr;norm_num};{apply(xb V).trans;rw[Bv];gcongr;norm_num};{exact(ju aQ).trans Bw};{exact(xb aQ).trans Bw}
lemma Bx{a:d}(u:0<a)(o:Bool)(i:b):f (gD a o i)^2 ≤ 4*(2/O (2*a+2:b))^2:=by change f (fB (hl a o i))^2 ≤ _;rw[←oS];unfold bn;exact(_B (∑_c:s 4,(2/O (2*a+2:b))^2) (ce λC _ ↦ (by have h:=P7 u o i C;have kE:0 ≤ 2/O (2*a+2:b):=by{positivity};nlinarith[fI (hl a o i C),cB (hl a o i C)])) (by simp only[iA,h3,g6,h4];norm_num))
lemma By(a:d)(l:R (2*a+1))(i:b):dx a l i=λC ↦ aL a*T.dx a (cA a l) i C+hl a (d0 a l) i C:=by funext C;fin_cases C;{have h:=co xn (lo a (cA a l) i);change T.dx a (cA a l) i 0=_ at h;change dx a l i 0=aL a*T.dx a (cA a l) i 0+hl a (d0 a l) i 0;rw[h];simp[Odd.dx,Odd.eval,hl,dC]};{have h:=co Complex.im (lo a (cA a l) i);change T.dx a (cA a l) i 1=_ at h;change dx a l i 1=aL a*T.dx a (cA a l) i 1+hl a (d0 a l) i 1;rw[h];simp[Odd.dx,Odd.eval,hl,fW]};{have h:=co xn (iJ a (cA a l) i);change T.dx a (cA a l) i 2=_ at h;change dx a l i 2=aL a*T.dx a (cA a l) i 2+hl a (d0 a l) i 2;rw[h];simp[Odd.dx,Odd.aZ,hl,dC]};{have h:=co Complex.im (iJ a (cA a l) i);change T.dx a (cA a l) i 3=_ at h;change dx a l i 3=aL a*T.dx a (cA a l) i 3+hl a (d0 a l) i 3;rw[h];simp[Odd.dx,Odd.aZ,hl,fW]}
lemma Qc(a:d)(l:R (2*a))(o:Bool)(i:b):bT a (eY a l o) i=aL a•T.bT a l i+gD a o i:=by ext C;simp only[Odd.bT,gD,T.bT,F0,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];rw[By];simp
lemma Qd(a:d)(l:R (2*a))(o:Bool)(V:p):eG (eY a l o) V=eG l V+(aM o:p)*V^(2*a+1):=by unfold eG;rw[Fin.sum_univ_castSucc];congr 1;{apply bI rfl;intro n hY;simp[eY]};{simp[eY]}
lemma selected_expansion (a : ℕ) (l : R (2*a+1)) (e : ℝ) : eG (selected a l).2 (al (((e/a:b):p)*ab))=eG (cA a l) (al (((e/a:b):p)*ab))+(retainedSign (d0 a l):p)*al (((e/a:b):p)*ab)^(2*a+1) := by
  rcases model with ⟨active⟩
  cases active
  · simp [selected, retainedSign]
  · change eG l _ = eG (cA a l) _ + (aM (d0 a l) : ℂ) * _
    simpa only [vx] using Qd a (cA a l) (d0 a l) _
lemma Qe(a:d)(l:R (2*a+1))(e:b):eval a l e=al ((((e/a)/2:b):p)*ab)*angularValue a l (e/a):=by unfold angularValue;rw[selected_expansion a l e];unfold eval gP;rw[Ev];unfold aL;have bd:0<O (2*a+1:b):=by{positivity};have cy:0<O (2*a+2:b):=by{positivity};have jD:((O (2*a+1:b)/O (2*a+2:b):b):p)*av ((O (2*a+1:b):p))=av ((O (2*a+2:b):p)):=by{have Qf:(O (2*a+1:b):p)≠0:=by{exact_mod_cast bd.ne'};have Qg:(O (2*a+2:b):p)≠0:=by{exact_mod_cast cy.ne'};push_cast;field_simp[Qf,Qg]};have it:(((retainedSign (d0 a l)/O (2*a+2:b):b)):p)=av ((O (2*a+2:b):p))*retainedSign (d0 a l):=by{push_cast;field_simp};have Qh:al ((((e/a)/2:b):p)*ab)*al (((-(a+1/2:b)*(e/a):b):p)*ab)=al (((-(a:b)*(e/a):b):p)*ab):=by{rw[←iy];congr 1;push_cast;ring};have Qi:al (((-(a:b)*(e/a):b):p)*ab)*al (((e/a:b):p)*ab)^(2*a+1)=al (((((a+1:d):b)*(e/a):b):p)*ab):=by{rw[←CO,←iy];congr 1;push_cast;ring};have Qj:al ((((a+1:d):b)*((e:p)/a))*ab)=al (((((a+1:d):b)*(e/a):b):p)*ab):=by{congr 1;push_cast;ring};(rw[show((O (2*a+1:b)/O (2*a+2:b):b):p)*(av ((O (2*a+1:b):p))*al (((-(a:b)*(e/a):b):p)*ab)*eG (cA a l) (al (((e/a:b):p)*ab)))=(((O (2*a+1:b)/O (2*a+2:b):b):p)*av ((O (2*a+1:b):p)))*al (((-(a:b)*(e/a):b):p)*ab)*eG (cA a l) (al (((e/a:b):p)*ab))by ring,jD,it,Qj]);rw[←Qi];(rw[show al ((((e/a)/2:b):p)*ab)*(av ((O (2*a+2:b):p))*al (((-(a+1/2:b)*(e/a):b):p)*ab)*(eG (cA a l) (al (((e/a:b):p)*ab))+(retainedSign (d0 a l):p)*al (((e/a:b):p)*ab)^(2*a+1)))=av ((O (2*a+2:b):p))*(al ((((e/a)/2:b):p)*ab)*al (((-(a+1/2:b)*(e/a):b):p)*ab))*eG (cA a l) (al (((e/a:b):p)*ab))+av ((O (2*a+2:b):p))*(retainedSign (d0 a l):p)*(al ((((e/a)/2:b):p)*ab)*al (((-(a+1/2:b)*(e/a):b):p)*ab))*al (((e/a:b):p)*ab)^(2*a+1)by ring,Qh]);ring
lemma rB(a:d)(l:R (2*a+1))(e:b):f (eval a l e)=f (angularValue a l (e/a)):=by rw[Qe,bl,wL,Y6]
def ex(a:d)(c:b):b:=Y (λl:R (2*a+1) ↦ c/(a:b)< minimum a l)

lemma Bz(a:d)(bm:R (2*a+1) → b):cD bm=(cD (λl:R (2*a) ↦ bm (eY a l false))+cD (λl:R (2*a) ↦ bm (eY a l true)))/2:=by unfold cD;have bc:∑l:R (2*a+1),bm l=∑H:R (2*a)×Bool,bm (eY a H.1 H.2):=by{simpa[Bu]using(Equiv.sum_comp (Bu a) (λH:R (2*a)×Bool ↦ bm (eY a H.1 H.2)))};rw[bc,hz];simp only[Fintype.sum_bool];rw[gH];simp only[s0];push_cast;(rw[show(2:b)^(2*a+1+1)=2*(2:b)^(2*a+1)by ring]);field_simp;ring
lemma vy(a:d)(X:R (2*a+1) → Prop):Y X=(Y (λl:R (2*a) ↦ X (eY a l false))+Y (λl:R (2*a) ↦ X (eY a l true)))/2:=by rw[←kz X,Bz];rw[kz,kz]
lemma pN(q:P):0 ≤ aX q:=by unfold T.aX;positivity
def bU(a:d)(i D:b)(q:P):b:=cD λl:R (2*a+1) ↦ cU D (bT a l i-q)
lemma Qq(g D:b)(aP:0<g)(a9:0<D)(j:P):cU (g*D) (g•j)=(av (g^2)^2)*cU D j:=by have ha:g≠0:=aP.ne';have o2:D≠0:=a9.ne';have bY:f (g•j)=g*f j:=by{rw[sJ,bx,b6 aP]};have ch:2*r/(g*D)^2=av (g^2)*(2*r/D^2):=by{field_simp[ha,o2]};have bt:-((g*f j)^2/(2*(g*D)^2))=-(f j^2/(2*D^2)):=by{field_simp[ha,o2]};unfold cU;rw[bY,ch,Y7,bt];ring
lemma Qr(g D:b)(aP:0<g)(a9:0<D)(j K q:P):cU (g*D) (g•j+K-q)=(av (g^2)^2)*cU D (j-av g•(q-K)):=by rw[show g•j+K-q=g•(j-av g•(q-K))by rw[smul_sub,smul_smul,mul_inv_cancel₀ aP.ne',one_smul];module];exact Qq g D aP a9 _
lemma BB(a:d)(_wb:0<a)(i D:b)(a9:0<D)(q:P):bU a i (aL a*D) q=(av (aL a^2)^2)*(T.bU a i D (av (aL a)•(q-gD a false i))+T.bU a i D (av (aL a)•(q-gD a true i)))/2:=by rw[bU,Bz];simp_rw[Qc,Qr (aL a) D (hW a) a9];rw[T.zU,T.zU,oG,oG];ring
def jl(a:d):b:=av (aL a^2)^2
lemma BC (a:d):0<jl a:=by unfold jl;exact pow_pos (inv_pos.mpr (ks (hW a))) _
lemma vz(a:d)(i D:b)(q:P):0 ≤ bU a i D q:=by unfold bU cD;exact cj (k7 λ_ _ ↦ ra D _) (by positivity)
lemma rF(a:d)(i D:b)(a9:0<D):Z2 (bU a i D):=by unfold bU cD;apply Z2.div_const;(classical have bc:∀x:Finset (R (2*a+1)),Z2 (λq:P ↦ ∑l∈x,cU D (bT a l i-q)):=by{intro x;induction x using wS with|empty=>simp|@insert l x cf bk=>simp only[wT cf];exact(pr D a9 (bT a l i)).add bk};simpa using bc ed)
lemma QI(a:d)(i D:b):l8 (bU a i D):=by unfold bU cD;exact(continuous_finsetSum _ λl _ ↦ (ML D).comp (continuous_const.sub continuous_id)).div_const _
lemma BF(a:d)(i D:b)(a9:0<D)(x:Set P):(∫q:P in x,bU a i D q)=cD (λl:R (2*a+1) ↦ ∫q:P in x,cU D (bT a l i-q)):=by unfold bU cD;rw[integral_div,integral_finsetSum];intro l _;exact(pr D a9 (bT a l i)).integrableOn
lemma BG(a:d)(i D delta:b)(x:Set P)(lN:volume x≠⊤)(_Y1:0 ≤ delta)(iS:∀q:P,|bU a i D q-aX q| ≤ delta):|(∫q in x,bU a i D q)-∫q in x,aX q| ≤ delta*volume.real x:=by let K:P → b:=λq ↦ bU a i D q-aX q;have cg:Z7 K x:=Measure.integrableOn_of_bounded lN ((QI a i D).sub Ax).aestronglyMeasurable (Z0 λq ↦ by rw[bx];exact iS q);have lQ:Z7 (aX:P → b) x:=MK.integrableOn;have a1:Z7 (bU a i D) x:=(cg.add lQ).congr (Z0 λq ↦ by dsimp[K];ring);rw[←integral_sub a1 lQ];simpa only[K,bx]using norm_setIntegral_le_of_norm_le_const (f:=K) (C:=delta) lN.lt_top λq _ ↦ by simpa only[K,bx]using iS q
lemma QL(a:d)(i D k:b)(a9:0<D)(x:Set P):Y (λl:R (2*a+1) ↦ bT a l i∈x)*(∫j:P in gd 0 k,cU D j) ≤ ∫q:P in fK k x,bU a i D q:=by rw[BF a i D a9,LN];apply sY;intro l;by_cases cf:bT a l i∈x;{rw[if_pos cf,←LK D a9 (bT a l i) k];exact lk (pr D a9 (bT a l i)).integrableOn (Z0 λq ↦ ra D (bT a l i-q)) (Z0 λq cY ↦ by change q∈fK k x;rw[sG];exact⟨bT a l i,cf,cY⟩)};{rw[if_neg cf];exact Z6 λ_ ↦ ra D _}
lemma vA(a:d)(i D k:b)(a9:0<D)(a0:0 ≤ k)(x:Set P):Y (λl:R (2*a+1) ↦ bT a l i∈x)*(1-4*B (-(k^2/(4*D^2)))) ≤ ∫q:P in fK k x,bU a i D q:=_Q (aF (LL D k a9 a0) (iH _)) (QL a i D k a9 x)
def dZ(a:d):b:=4*B (-(bs a^2/(4*(aL a*aI a)^2)))
lemma rG(a:d):0 ≤ dZ a:=by unfold dZ;positivity
lemma QN(a:d):dZ a ≤ T.dZ a:=by by_cases u:a=0;{subst a;simp[dZ,T.dZ,bs,aI,w]};unfold dZ T.dZ;have aP:0<aL a:=hW a;have aH:0<aI a:=cn (ok u) _;have dT:(aL a*aI a)^2 ≤ aI a^2:=(eO (aA aP.le aH.le) aH.le).2 (qA aH.le (lT a));exact aF (Z1.mpr (i7 (oq (a5 (bs a)) (by positivity) (by nlinarith)))) (by norm_num)
lemma px:aa (λa:d ↦ (af a:b)*dZ a) J (𝓝 0):=en (Z0 λa ↦ aA (cu _) (rG a)) (Z0 λa ↦ aF (QN a) (cu _)) T.px
def jn(a:d)(i au c L M:b):b:=Y (λl:R (2*a+1) ↦ bT a l i∈cI a c (au*ac a) L M)
def nZ(a:d)(l:R (2*a+1))(g:s (af a)):b:=iI (eval a l (ay a g)) (aZ a l (ay a g))
def mM(a:d)(l:R (2*a+1))(g:s (af a)):b:=a*((eval a l (ay a g)*conj (aZ a l (ay a g))).im/f (aZ a l (ay a g)))
def fy(a:d)(au c L M:b)(l:R (2*a+1))(g:s (af a)):Prop:=aZ a l (ay a g)≠0∧|nZ a l g| ≤ au*ac a∧|mM a l g| ≤ c∧L ≤ f (aZ a l (ay a g))∧f (aZ a l (ay a g)) ≤ M
lemma lo(a:d)(l:R (2*a+1))(i:b):np (dx a l i)=eval a l i:=rfl
lemma iJ(a:d)(l:R (2*a+1))(i:b):j2 (dx a l i)=aZ a l i:=rfl
lemma pU(a:d)(l:R (2*a+1))(i:b):cz (bT a l i)=(eval a l i,aZ a l i):=rfl
lemma rI(a:d)(c Z:b)(l:R (2*a+1))(i:b):s9 a c Z (dx a l i)↔aZ a l i≠0∧|iI (eval a l i) (aZ a l i)| ≤ Z∧|a*((eval a l i*conj (aZ a l i)).im/f (aZ a l i))| ≤ c:=by rw[s9,qP,qQ,lo,iJ]
def c9(a:d)(l:R (2*a+1))(i:b):bR:=dd (λC ↦ dx a l i (oy (by omega) C))
def vE(a:d)(o:Bool)(i:b):bR:=dd (λC ↦ hl a o i (oy (by omega) C))
lemma Rc(a:d)(l:R (2*a))(o:Bool)(i:b):c9 a (eY a l o) i=aL a•T.c9 a l i+vE a o i:=by ext C;fin_cases C<;>simp[c9,vE,T.c9,dd,By]
lemma Rd(a:d)(l:R (2*a+1))(i:b):f (c9 a l i)^2=f (eval a l i)^2:=by rw[qr];unfold c9 dd;rw[xf];change(dx a l i 0)^2+(dx a l i 1)^2=f (eval a l i)^2;rw[←jV];simp[dx,gq,jU]
def iu(t a:d)(l:R (2*a+1)):Prop:=nN t a (cA a l)
lemma Re(t a:d):Y (iu t a)=Y (nN t a):=by rw[vy];simp only[iu,Bt];ring
theorem Rf(t K:d):aa (λa:d ↦ (af a:b)^K*Y (iu t a)) J (𝓝 0):=by apply(NN t K).congr';exact Z0 λa ↦ (by simp only;rw[Re])
def iT (a:d):b:=(((a+1:d):b)/a)^2/O (2*a+2:b)
lemma rK(a:d):0 ≤ iT a:=by unfold iT;positivity
lemma BL(a:d)(o:Bool)(e:b):f (((retainedSign o/O (2*a+2:b):b):p)*(((((a+1:d):b)/a:p)*ab)^2)*al ((((a+1:d):b)*(e/a):p)*ab))= (if model.active then iT a else 0):=by
  cases flag : model.active
  · simp [retainedSign, flag]
  · simp only [retainedSign, flag, if_true]
    simp only[sh,kr,nd,Complex.ofReal_add,si,Complex.ofReal_one,Complex.norm_mul,Complex.norm_div,cw,bx,rA,e2,bv,jv,kq,RCLike.norm_natCast,qo,Y4,gp,dC,la,Complex.natCast_re,Complex.one_re,CV,hy,oj,Complex.natCast_im,Complex.one_im,gL,CW,iz,l5,Y3,g7,sk,fW,Y5,sl,na,qx,iT];(rw[show f (((a:d):p)+1)=(a:b)+1 by rw[←nd,←kr,Complex.norm_natCast];norm_num]);ring
def dL(t a:d):b:=T.dL t a+iT a
lemma rL(t a:d):0 ≤ dL t a:=by unfold dL T.dL;exact fJ (fJ (bj a _) (aA (aA (by norm_num) (e2 _)) (by unfold ac;positivity))) (rK a)
lemma BM(t a:d)(u:0<a)(l:R (2*a+1))(cq:¬iu t a l)(e:b)(aR:e∈bp (-(r*a)) (r*a)):f (jk a l e) ≤ dL t a:=by have jD:=NO t a u (cA a l) cq e aR;unfold jk dL;exact (_C (aL a*f (ca a (cA a l) e)+iT a) (_C (f ((aL a:p)*ca a (cA a l) e)+f (((retainedSign (d0 a l)/O (2*a+2:b):b):p)*(((((a+1:d):b)/a:p)*ab)^2)*al ((((a+1:d):b)*(e/a):p)*ab))) (eA _ _) (by rw[bl,cw,bx,b6 (hW a),BL]; split <;> linarith [rK a])) (by gcongr;exact(qA (bg _) (lT a)).trans jD))
lemma BN(t a:d)(u:0<a)(l:R (2*a+1))(cq:¬iu t a l)(j q:b)(bF:j∈bp (-(r*a)) (r*a))(cY:q∈bp (-(r*a)) (r*a)):f (eval a l q-(eval a l j+((q-j:b):p)*aZ a l j)) ≤ dL t a*(q-j)^2:=by by_cases cL:j ≤ q;{apply M7 (eval a l) (aZ a l) (jk a l) (dL t a) j q cL (nW a l) (nX a l);{exact rL t a};{intro e qc;apply BM t a u l cq;exact⟨bF.1.trans qc.1,qc.2.trans cY.2⟩}};{have hk:q ≤ j:=jW cL;apply M8 (eval a l) (aZ a l) (jk a l) (dL t a) j q hk (nW a l) (nX a l);{exact rL t a};{intro e qc;apply BM t a u l cq;exact⟨cY.1.trans qc.1,qc.2.trans bF.2⟩}}
lemma Rg{a:d}(u:0<a):iT a ≤ 4/O (2*a+2:b):=by have bw:(0:b)<a:=by{exact_mod_cast u};have gt:0 ≤ ((a+1:d):b)/a:=by{positivity};have bD:((a+1:d):b)/a ≤ 2:=by{rw[fm bw];push_cast;(linarith[show(1:b) ≤ a by exact_mod_cast u])};unfold iT;gcongr;nlinarith
lemma rM:aa iT J (𝓝 0):=by have tc:aa (λa:d ↦ O (2*a+2:b)) J J:=by{apply Real.tendsto_sqrt_atTop.comp;have mv:aa (λa:d ↦ (2:b)*a) J J:=(gK (R:=b)).const_mul_atTop (by norm_num);simpa only[k9,kr,qt]using qH J (2:b) mv};have ck:aa (λa:d ↦ av (O (2*a+2:b))) J (𝓝 0):=Zl.comp tc;have bH:=ck.const_mul 4;simp only[Y3]at bH;apply en (Z0 rK);{filter_upwards[ba]with a u;simpa[dR]using Rg u};{simpa[dq]using bH}
lemma Rh(a:d)(u:0<a)(l:R (2*a+1))(g:s (af a))(dD:aZ a l (ay a g)≠0):f (eval a l (ay a g)+(nZ a l g:p)*aZ a l (ay a g))=|mM a l g|/a:=by change f (eval a l (ay a g)+(iI (eval a l (ay a g)) (aZ a l (ay a g)):p)*aZ a l (ay a g))=_;rw[EJ _ _ dD];unfold mM;have bw:(0:b)<a:=by{exact_mod_cast u};have bY:0<f (aZ a l (ay a g)):=norm_pos_iff.mpr dD;rw[du,b6 bw,dQ,bv (bg _)];field_simp
def b3(a:d):b:=O (2*a+1:b)+iT a
lemma mN(a:d):0 ≤ b3 a:=fJ (e2 _) (rK a)
lemma rN(a:d)(l:R (2*a+1))(e:b):f (jk a l e) ≤ b3 a:=by have jD:=EU a (cA a l) e;unfold jk b3;exact (_C (aL a*f (ca a (cA a l) e)+iT a) (_C (f ((aL a:p)*ca a (cA a l) e)+f (((retainedSign (d0 a l)/O (2*a+2:b):b):p)*(((((a+1:d):b)/a:p)*ab)^2)*al ((((a+1:d):b)*(e/a):p)*ab))) (eA _ _) (by rw[bl,cw,bx,b6 (hW a),BL]; split <;> linarith [rK a])) (by gcongr;exact(qA (bg _) (lT a)).trans jD))
lemma vF(a:d)(l:R (2*a+1))(j q:b):f (eval a l q-(eval a l j+((q-j:b):p)*aZ a l j)) ≤ b3 a*(q-j)^2:=by by_cases cL:j ≤ q;{exact EV (eval a l) (aZ a l) (jk a l) (b3 a) j q cL (nW a l) (nX a l) (mN a) (rN a l)};{exact EW (eval a l) (aZ a l) (jk a l) (b3 a) j q (jW cL) (nW a l) (nX a l) (mN a) (rN a l)}
lemma BO(a:d)(u:0<a)(l:R (2*a+1))(e:b):minimum a l ≤ f (eval a l e):=by unfold minimum;have bG:0<O (2*a+2:b):=by{positivity};have oJ:al (((e/a:b):p)*ab)∈iG:=by{simp[iG,gp,dC]};have gW:=xB (selected a l).2 oJ;have bY:=rB a l e;rw[bY];exact (_P ((qj bG).2 gW) (by rw[norm_angularValue]))
lemma BP:aa (λa:d ↦ b3 a/(a:b)) J (𝓝 0):=by have ck:aa (λa:d ↦ av ((a:b))) J (𝓝 0):=Zl.comp gK;have it:=rM.mul ck;simp only[Y5]at it;have bc:=tb.add it;convert bc using 1;{funext a;unfold b3;simp only[dR];ring};{norm_num}
lemma rO:aa (λa:d ↦ b3 a*ac a) J (𝓝 0):=by have it:=rM.mul nI;simp only[Y5]at it;have bc:=NP.add it;convert bc using 1;{funext a;unfold b3;ring};{norm_num}
lemma vG(a:d)(l:R (2*a+1))(j q:b):f (aZ a l q-aZ a l j) ≤ b3 a*|q-j|:=by by_cases cL:j ≤ q;{have cm:=h5 (f:=aZ a l) (f':=jk a l) (a:=j) (b:=q) (C:=b3 a) (λe iZ ↦ (nX a l e).hasDerivWithinAt) (λe iZ ↦ rN a l e) q (Zm.mpr cL);simpa[bv (Y9.mpr cL)]using cm};{have hk:q ≤ j:=jW cL;have cm:=h5 (f:=aZ a l) (f':=jk a l) (a:=q) (b:=j) (C:=b3 a) (λe iZ ↦ (nX a l e).hasDerivWithinAt) (λe iZ ↦ rN a l e) j (Zm.mpr hk);rw[←jt,neg_sub];simpa[nb (Zd.mpr hk)]using cm}
lemma Ri(a:d)(l:R (2*a+1))(e:b):eval a l (-e)=conj (eval a l e):=by unfold eval;rw[NR];rw[map_add,on];congr 1;{simp};{rw[on];congr 1;{simp};{rw[←wY];congr 1;apply lc<;>simp[dC,fW];ring}}
@[simp]lemma Rj(a:d)(l:R (2*a+1))(e:b):f (eval a l (-e))=f (eval a l e):=by rw[Ri,iB]
lemma vH(a:d)(u:0<a)(l:R (2*a+1))(j:b):f (eval a l (a*j))=f (angularValue a l j):=by rw[rB];have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};congr 2;field_simp
lemma Rk(a:d)(u:0<a)(l:R (2*a+1)):∃e∈bp (0:b) (r*a),f (eval a l e)=minimum a l:=by rcases minimum_attained a l with⟨j,bF,gW⟩;let e:b:=a*|j|;refine⟨e,?_,?_⟩;{constructor;{exact aA (cu a) (cB j)};{have ie:|j| ≤ r:=by{rw[gJ];exact bF};dsimp[e];(nlinarith[show(0:b)<a by exact_mod_cast u])}};{(rw[show e=a*|j|by rfl,vH a u]);by_cases fo:0 ≤ j;{rw[bv fo];exact gW};{have Rl:j<0:=gM fo;rw[abs_of_neg Rl];have BQ:=Rj a l (a*j);(rw[vH a u,show-(a*j:b)=a*-j by ring,vH a u]at BQ);rw[BQ];exact gW}}
def jL(a:d)(l:R (2*a+1))(e:b):b:=f (eval a l e)^2
lemma BR(a:d)(l:R (2*a+1))(e:b):Y0 (jL a l) (2*(eval a l e*conj (aZ a l e)).re) e:=by have h:=(nW a l e).norm_sq;change Y0 (λx ↦ f (eval a l x)^2) _ e;convert h using 1;simp[Complex.inner,dC];ring
def mO(a:d)(c L M:b):b:=b3 a*ac a*(c/a+ac a*M)/L^2
def lU(a:d)(c L M:b):b:=1+mO a c L M/ac a
def jo(a:d)(c:b):b:=c+a*b3 a*ac a^2
def jM(a:d):b:=b3 a*ac a
lemma vI(c:b):aa (λa:d ↦ jo a c) J (𝓝 c):=by have cJ:=nK.mul rO;have no:aa (λa:d ↦ ((a:b)*ac a)*(b3 a*ac a)) J (𝓝 0):=by{simpa using cJ};have et:aa (λa:d ↦ (a:b)*b3 a*ac a^2) J (𝓝 0):=by{refine no.congr' (Z0 λa ↦ ?_);ring};simpa[jo]using tendsto_const_nhds.add et
lemma rP:aa jM J (𝓝 0):=rO
lemma Rt(a:d)(u:0<a)(l:R (2*a+1))(c L M e:b)(gW:f (eval a l e) ≤ c/a)(k3:(eval a l e*conj (aZ a l e)).re=0)(g:s (af a))(eZ:|e-ay a g| ≤ ac a)(jQ:0<L)(iU:L ≤ f (aZ a l (ay a g)))(lW:f (aZ a l (ay a g)) ≤ M):|nZ a l g-(e-ay a g)| ≤ mO a c L M:=by let j:=ay a g;let K:=e-j;let E:=eval a l j;let z:=aZ a l j;let X:=eval a l e;let ah:=aZ a l e;let az:=X-(E+(K:p)*z);let N:=b3 a;let h:=ac a;have kP:0 ≤ N:=mN a;have vJ:0 ≤ h:=by{dsimp[h,ac];positivity};have cg:|K| ≤ h:=by{simpa[K,j]using eZ};have ej:f az ≤ N*h^2:=by{have es:=vF a l j e;have dT:(e-j)^2 ≤ h^2:=by{have aH:=eP (cB K) cg 2;simpa[K,fI]using aH};exact (_Q (by simpa[az,X,E,K,z,N]using es) (aF dT kP))};have Ru:f (ah-z) ≤ N*h:=by{have es:=vG a l j e;exact (_C (N*|e-j|) (by simpa[N]using es) (aF (by simpa[K]using cg) kP))};have pX:z≠0:=by{apply norm_ne_zero_iff.mp;exact(jQ.trans_le (by simpa[z,j]using iU)).ne'};have Rv:0<f z:=norm_pos_iff.mpr pX;have Rw:|(X*conj z).re| ≤ (c/a)*(N*h):=by{have dE:(X*conj z).re=(X*conj (z-ah)).re:=by{have o3:X*conj z=X*conj ah+X*conj (z-ah):=by{rw[←mul_add,←map_add];congr 2;ring};(rw[o3,la,show(X*conj ah).re=0 by simpa[X,ah]using k3,lb])};rw[dE];exact (_C (f X*f (ah-z)) (_B (f (X*conj (z-ah))) (ju _) (by rw[bl,iB,qC])) (ea (by simpa[X]using gW) Ru (bg _) (by have:=(bg X).trans (by simpa[X]using gW);exact this)))};have Rx:|(az*conj z).re| ≤ (N*h^2)*M:=by{exact (_C (f az*f z) (_B (f (az*conj z)) (ju _) (by rw[bl,iB])) (ea ej (by simpa[z,j]using lW) (bg _) (aA kP (a5 h))))};have f3:|((E+(K:p)*z)*conj z).re| ≤ N*h*(c/a+h*M):=by{have dE:((E+(K:p)*z)*conj z).re=(X*conj z).re-(az*conj z).re:=by{have gg:X=E+(K:p)*z+az:=by{dsimp[az];ring};have o3:(E+(K:p)*z)*conj z=X*conj z-az*conj z:=by{rw[gg];ring};exact co xn o3};rw[dE];exact (_P (_Q (sm _ _) (bE Rw Rx)) (by ring))};have hc:nZ a l g-K=-(((E+(K:p)*z)*conj z).re)/a3 z:=by{change-(E*conj z).re/a3 z-K=_;have o4:(((K:p)*z)*conj z).re=K*a3 z:=by{rw[dt,Complex.mul_conj];simp};rw[add_mul,la,o4];have Ry:a3 z≠0:=λc8 ↦ pX (Complex.normSq_eq_zero.mp c8);field_simp[Ry];ring};rw[hc,dQ,m9,bv (ko z),jV];have cS:L^2 ≤ f z^2:=eP jQ.le (by simpa[z,j]using iU) 2;have Rz:0<f z^2:=ks Rv;exact (_Q (dj f3 Rz.le) (by apply oq;{exact(cB _).trans f3};{exact ks jQ};{exact cS}))
lemma RA(a:d)(u:0<a)(l:R (2*a+1))(c L e:b)(gW:f (eval a l e) ≤ c/a)(g:s (af a))(eZ:|e-ay a g| ≤ ac a)(jQ:0<L)(iU:L ≤ f (aZ a l (ay a g))):|mM a l g| ≤ jo a c:=by let j:=ay a g;let K:=e-j;let E:=eval a l j;let z:=aZ a l j;let X:=eval a l e;let N:=b3 a;let h:=ac a;have kP:0 ≤ N:=mN a;have vJ:0 ≤ h:=by{dsimp[h,ac];positivity};have cg:|K| ≤ h:=by{simpa[K,j]using eZ};have dT:K^2 ≤ h^2:=by{have aH:=eP (cB K) cg 2;simpa[fI]using aH};have pX:z≠0:=by{apply norm_ne_zero_iff.mp;exact(jQ.trans_le (by simpa[z,j]using iU)).ne'};have vK:=vF a l j e;have fq:f (E+(K:p)*z) ≤ c/a+N*h^2:=by{have gN:f (E+(K:p)*z) ≤ f X+f (X-(E+(K:p)*z)):=by{have dE:E+(K:p)*z=X-(X-(E+(K:p)*z)):=by{ring};exact (_O (co norm dE) (gb X (X-(E+(K:p)*z))))};exact (_Q (_Q gN (bE (by simpa[X]using gW) (by simpa[X,E,K,z,N]using vK))) (bE ez (aF dT kP)))};have RB:=EK E z pX K;have RC:=Rh a u l g (by simpa[z,j]using pX);have eC:|mM a l g|/a ≤ c/a+N*h^2:=by{rw[←RC];exact RB.trans (by simpa[E,z,K,j,nZ]using fq)};have aV:(0:b)<a:=by{exact_mod_cast u};exact (_P (_O (by field_simp) (aF eC aV.le)) (by unfold jo;dsimp[N,h];field_simp[aV.ne']))
lemma BS(a:d)(u:0<a)(l:R (2*a+1))(c L M e:b)(gW:f (eval a l e) ≤ c/a)(k3:(eval a l e*conj (aZ a l e)).re=0)(g:s (af a))(eZ:|e-ay a g| ≤ ac a)(jQ:0<L)(iU:L ≤ f (aZ a l (ay a g)))(lW:f (aZ a l (ay a g)) ≤ M):fy a (lU a c L M) (jo a c) L M l g:=by let x:=nZ a l g;let K:=e-ay a g;let h:=ac a;let d8:=mO a c L M;have xv:0<h:=by{dsimp[h];unfold ac;exact gr (ec ct (by exact_mod_cast u)) (by exact_mod_cast eI a)};have RD:|x-K| ≤ d8:=by{simpa[x,K,d8]using Rt a u l c L M e gW k3 g eZ jQ iU lW};have cg:|K| ≤ h:=by{simpa[K,h]using eZ};have aH:|x| ≤ (1+d8/h)*h:=by{exact (_P (_Q (_A (|(x-K)+K|) (by ring_nf) (gc _ _)) (bE RD cg)) (by field_simp[xv.ne'];ring))};have fH:=RA a u l c L e gW g eZ jQ iU;refine⟨?_,?_,fH,iU,lW⟩;{apply norm_ne_zero_iff.mp;exact(jQ.trans_le iU).ne'};{simpa[lU,x,h,d8]using aH}
lemma vL(a:d)(l:R (2*a+1))(e:b)(g:s (af a))(eZ:|e-ay a g| ≤ ac a):|f (aZ a l (ay a g))-f (aZ a l e)| ≤ jM a:=by have dD:=vG a l e (ay a g);exact (_Q (_Q (abs_norm_sub_norm_le _ _) dD) (by unfold jM;rw[qz];exact aF eZ (mN a)))
end Odd
end T
end
section
open scoped BigOperators ENNReal NNReal Topology Real ComplexConjugate
namespace T
open Filter Finset Set MeasureTheory
namespace Odd
def c2(g j:b):b:=B (-g*j^2)
lemma RV(g j:b)(aP:1 ≤ g):|j| *c2 g j ≤ 1:=by have Yj:0 ≤ g*j^2:=aA (og qm aP) (a5 j);have jE:|j| ≤ 1+g*j^2:=by{have aH:0 ≤ (|j|-1)^2:=a5 (|j|-1);nlinarith[fI j]};have bt:|j| ≤ B (g*j^2):=jE.trans (by simpa[gI]using w4 (g*j^2));have gx:0<B (g*j^2):=cv _;(rw[c2,show-g*j^2=-(g*j^2)by ring,Dq]);rw[←dR];exact(i5 gx).2 bt
lemma vR(g j:b):Y0 (c2 g) (-2*g*j*c2 g j) j:=by have kI:Y0 (λV:b ↦ -g*V^2) (-2*g*j) j:=by{simpa[id_eq,dt,dq,i6]using(((kp j).pow 2).const_mul (-g))};have h:=(Real.hasDerivAt_exp (-g*j^2)).comp j kI;change Y0 (λV:b ↦ B (-g*V^2)) (-2*g*j*B (-g*j^2)) j;simpa[sE,dt,dq,i6]using h
lemma BY(g j:b)(aP:1 ≤ g):|-2*g*j*c2 g j| ≤ 2*g:=by have ha:0 ≤ g:=zero_le_one.trans aP;have tB:0 ≤ c2 g j:=(cv _).le;rw[du,du,du,bv ha,bv tB];norm_num;have h:=RV g j aP;nlinarith
lemma rR(g:b)(aP:1 ≤ g)(j q:b):|c2 g j-c2 g q| ≤ 2*g*|j-q|:=by by_cases cL:j ≤ q;{have cm:=h5 (f:=c2 g) (f':=λV ↦ -2*g*V*c2 g V) (a:=j) (b:=q) (C:=2*g) (λV r8 ↦ (vR g V).hasDerivWithinAt) (λV r8 ↦ (by rw[bx];exact BY g V aP)) q (Zm.mpr cL);rw[bx]at cm;rw[qz];rw[nb (Zd.mpr cL)];simpa[dq]using cm};{have hk:q ≤ j:=jW cL;have cm:=h5 (f:=c2 g) (f':=λV ↦ -2*g*V*c2 g V) (a:=q) (b:=j) (C:=2*g) (λV r8 ↦ (vR g V).hasDerivWithinAt) (λV r8 ↦ (by rw[bx];exact BY g V aP)) j (Zm.mpr hk);rw[bx]at cm;rw[bv (Y9.mpr hk)];simpa[dq]using cm}
lemma hm(g j:b)(aP:0 ≤ g):c2 g j∈bp (0:b) 1:=by constructor;{exact(cv _).le};{unfold c2;rw[iD];simpa only[neg_mul]using Y8.mpr (aA aP (a5 j))}
lemma BZ{g o C K cs db ga i3:b}(_iY:g∈bp (0:b) 1)(aC:o∈bp (0:b) 1)(cy:C∈bp (0:b) 1)(cg:K∈bp (0:b) 1)(oe:cs∈bp (0:b) 1)(jO:db∈bp (0:b) 1)(wm:ga∈bp (0:b) 1)(_Y3:i3∈bp (0:b) 1):|g*o*C*K-cs*db*ga*i3| ≤ |g-cs|+|o-db|+|C-ga|+|K-i3|:=by have dE:g*o*C*K-cs*db*ga*i3=(g-cs)*o*C*K+cs*(o-db)*C*K+cs*db*(C-ga)*K+cs*db*ga*(K-i3):=by{ring};rw[dE];exact (_C (((|(g-cs)*o*C*K|+|cs*(o-db)*C*K|)+|cs*db*(C-ga)*K|)+|cs*db*ga*(K-i3)|) (_C ((|(g-cs)*o*C*K+cs*(o-db)*C*K|+|cs*db*(C-ga)*K|)+|cs*db*ga*(K-i3)|) (_C (|(g-cs)*o*C*K+cs*(o-db)*C*K+cs*db*(C-ga)*K|+|cs*db*ga*(K-i3)|) (gc _ _) (by gcongr;exact gc _ _)) (by gcongr;exact gc _ _)) (by simp only[du];have Yk:|g-cs| *|o| *|C| *|K| ≤ |g-cs|:=by{rw[bv aC.1,bv cy.1,bv cg.1];have cJ:o*C*K ≤ 1:=nl (nl aC.2 cy.1 cy.2) cg.1 cg.2;simpa only[dt,Y4]using aF cJ (cB (g-cs))};have Yl:|cs| *|o-db| *|C| *|K| ≤ |o-db|:=by{rw[bv oe.1,bv cy.1,bv cg.1];have cJ:cs*C*K ≤ 1:=nl (nl oe.2 cy.1 cy.2) cg.1 cg.2;have bZ:=bX cJ (cB (o-db));nlinarith};have Ym:|cs| *|db| *|C-ga| *|K| ≤ |C-ga|:=by{rw[bv oe.1,bv jO.1,bv cg.1];have cJ:cs*db*K ≤ 1:=nl (nl oe.2 jO.1 jO.2) cg.1 cg.2;have bZ:=bX cJ (cB (C-ga));nlinarith};have Yn:|cs| *|db| *|ga| *|K-i3| ≤ |K-i3|:=by{rw[bv oe.1,bv jO.1,bv wm.1];have cJ:cs*db*ga ≤ 1:=nl (nl oe.2 jO.1 jO.2) wm.1 wm.2;simpa only[dt,Y6]using bX cJ (cB (K-i3))};linarith))
lemma rS(j q:P)(C:s 4):|j C-q C| ≤ f (j-q):=by simpa using ya (bu (j-q)) C
lemma RW(j q:P):|aX j-aX q| ≤ 48*f (j-q):=by let hn:=c2 1 (j 0);let ho:=c2 1 (j 1);let hp:=c2 3 (j 2);let hq:=c2 3 (j 3);let hr:=c2 1 (q 0);let hs:=c2 1 (q 1);let ht:=c2 3 (q 2);let hu:=c2 3 (q 3);have vS:aX j=(3/r^2)*(hn*ho*hp*hq):=by{unfold T.aX;dsimp[hn,ho,hp,hq,c2];rw[←e1,←e1,←e1];congr 2;ring};have vT:aX q=(3/r^2)*(hr*hs*ht*hu):=by{unfold T.aX;dsimp[hr,hs,ht,hu,c2];rw[←e1,←e1,←e1];congr 2;ring};have cJ:=BZ (hm 1 (j 0) (by norm_num)) (hm 1 (j 1) (by norm_num)) (hm 3 (j 2) (by norm_num)) (hm 3 (j 3) (by norm_num)) (hm 1 (q 0) (by norm_num)) (hm 1 (q 1) (by norm_num)) (hm 3 (q 2) (by norm_num)) (hm 3 (q 3) (by norm_num));have kE:|hn-hr| ≤ 2*f (j-q):=(show|hn-hr| ≤ 2*|j 0-q 0| by simpa[hn,hr]using rR 1 (by norm_num) (j 0) (q 0)).trans (aF (rS j q 0) (by norm_num:(0:b) ≤ 2));have kF:|ho-hs| ≤ 2*f (j-q):=(show|ho-hs| ≤ 2*|j 1-q 1| by simpa[ho,hs]using rR 1 (by norm_num) (j 1) (q 1)).trans (aF (rS j q 1) (by norm_num:(0:b) ≤ 2));have lr:|hp-ht| ≤ 6*f (j-q):=(show|hp-ht| ≤ 6*|j 2-q 2| by have h:=rR 3 (by norm_num) (j 2) (q 2);norm_num at h;exact h).trans (aF (rS j q 2) (by norm_num:(0:b) ≤ 6));have uv:|hq-hu| ≤ 6*f (j-q):=(show|hq-hu| ≤ 6*|j 3-q 3| by have h:=rR 3 (by norm_num) (j 3) (q 3);norm_num at h;exact h).trans (aF (rS j q 3) (by norm_num:(0:b) ≤ 6));rw[vS,vT,←sB,du,bv (by positivity:0 ≤ 3/r^2)];have iM:3/r^2 ≤ 3:=by{have e4:1 ≤ r^2:=by{nlinarith[ow]};exact(fm (ks ct)).2 (by nlinarith)};exact(_B (3*(2*f (j-q)+2*f (j-q)+6*f (j-q)+6*f (j-q))) (_C (3*(|hn-hr|+|ho-hs|+|hp-ht|+|hq-hu|)) ((bX iM (cB _)).trans (aF cJ (by norm_num))) (by gcongr)) (by ring))
lemma R0(e:b)(_iZ:0 ≤ e):e*B (-e) ≤ 1:=by have cS:e ≤ B e:=(le_add_of_nonneg_left ((by norm_num):(0:b) ≤ 1)).trans (by simpa[gI]using w4 e);have bt:0<B e:=cv e;rw[Dq,←dR];exact(i5 bt).2 cS
lemma rT (aQ g j:b)(wn:1 ≤ aQ)(Y4:aQ ≤ 3)(jp:1 ≤ g)(lV:g ≤ 2):|c2 aQ (g*j)-c2 aQ j| ≤ 12*(g-1):=by let y:b → b:=λx ↦ c2 aQ (x*j);let bC:b → b:=λx ↦ (-2*aQ*(x*j)*c2 aQ (x*j))*j;have pW:∀x:b,Y0 y (bC x) x:=by{intro x;have n0:Y0 (λk:b ↦ k*j) j x:=by{simpa[id_eq]using(kp x).mul_const j};have h:=(vR aQ (x*j)).comp x n0;simpa[y,bC,sE,dt]using h};have cm:∀x∈i9 (1:b) g,f (bC x) ≤ 12:=by{intro x aH;have o2:0 ≤ x:=zero_le_one.trans aH.1;have Yo:0 ≤ j^2:=a5 j;let e:b:=aQ*x^2*j^2;have d1:0 ≤ e:=by{dsimp[e];positivity};have vU:j^2 ≤ e:=by{dsimp[e];have Yp:1 ≤ aQ*x^2:=by{have R1:1 ≤ x^2:=by{nlinarith[mul_self_le_mul_self qm aH.1]};exact(ea wn R1 (by norm_num) (zero_le_one.trans wn)).trans' (by norm_num)};nlinarith};have nF:j^2*B (-e) ≤ 1:=((bX vU (cv (-e)).le).trans (R0 e d1));have R2:0 ≤ aQ:=zero_le_one.trans wn;have Yq:0 ≤ c2 aQ (x*j):=(cv _).le;rw[bx];dsimp[bC,c2];rw[du,du,du,du,bv R2,du,bv o2,b6 (cv _)];have R3:-aQ*(x*j)^2=-e:=by{dsimp[e];ring};rw[R3];norm_num;(rw[show 2*aQ*(x*|j|)*B (-e)*|j|=2*aQ*x*(j^2*B (-e))by rw[←fI];ring]);exact (_B ((2:b)*3*2*1) (by gcongr;exact aH.2.le.trans lV) (by norm_num))};have j1:=h5 (f:=y) (f':=bC) (a:=1) (b:=g) (C:=12) (λx aH ↦ (pW x).hasDerivWithinAt) cm g (Zm.mpr jp);rw[bx]at j1;simpa[y,bv (Y9.mpr jp)]using j1
lemma R4(g:b)(jp:1 ≤ g)(lV:g ≤ 2)(q:P):|aX (g•q)-aX q| ≤ 144*(g-1):=by let hn:=c2 1 ((g•q) 0);let ho:=c2 1 ((g•q) 1);let hp:=c2 3 ((g•q) 2);let hq:=c2 3 ((g•q) 3);let hr:=c2 1 (q 0);let hs:=c2 1 (q 1);let ht:=c2 3 (q 2);let hu:=c2 3 (q 3);have vS:aX (g•q)=(3/r^2)*(hn*ho*hp*hq):=by{unfold T.aX;dsimp[hn,ho,hp,hq,c2];rw[←e1,←e1,←e1];congr 2;ring};have vT:aX q=(3/r^2)*(hr*hs*ht*hu):=by{unfold T.aX;dsimp[hr,hs,ht,hu,c2];rw[←e1,←e1,←e1];congr 2;ring};have cJ:=BZ (hm 1 ((g•q) 0) (by norm_num)) (hm 1 ((g•q) 1) (by norm_num)) (hm 3 ((g•q) 2) (by norm_num)) (hm 3 ((g•q) 3) (by norm_num)) (hm 1 (q 0) (by norm_num)) (hm 1 (q 1) (by norm_num)) (hm 3 (q 2) (by norm_num)) (hm 3 (q 3) (by norm_num));have kE:|hn-hr| ≤ 12*(g-1):=rT 1 g (q 0) (by norm_num) (by norm_num) jp lV;have kF:|ho-hs| ≤ 12*(g-1):=rT 1 g (q 1) (by norm_num) (by norm_num) jp lV;have lr:|hp-ht| ≤ 12*(g-1):=rT 3 g (q 2) (by norm_num) (by norm_num) jp lV;have uv:|hq-hu| ≤ 12*(g-1):=rT 3 g (q 3) (by norm_num) (by norm_num) jp lV;rw[vS,vT,←sB,du,bv (by positivity:0 ≤ 3/r^2)];have iM:3/r^2 ≤ 3:=by{have e4:1 ≤ r^2:=by{nlinarith[ow]};exact(fm (ks ct)).2 (by nlinarith)};exact(_B (3*(12*(g-1)+12*(g-1)+12*(g-1)+12*(g-1))) (_C (3*(|hn-hr|+|ho-hs|+|hp-ht|+|hq-hu|)) ((bX iM (cB _)).trans (aF cJ (by norm_num))) (by gcongr)) (by ring))
lemma B2(a:d):aL a^2=(2*a+1:b)/(2*a+2:b):=by unfold aL;rw[g8,fA (by positivity),fA (by positivity)]
lemma R5(a:d):av (aL a)^2=(2*a+2:b)/(2*a+1:b):=by rw[qp,B2];field_simp
lemma B3(a:d)(u:0<a):av (aL a)-1 ≤ 1/(a:b):=by let g:b:=av (aL a);let E:b:=2*a+1;have jp:1 ≤ g:=(Dp (hW a)).2 (lT a);have d3:0<E:=by{dsimp[E];positivity};have R6:g^2=(E+1)/E:=by{dsimp[g,E];convert R5 a using 1;ring};have dE:(g-1)*(g+1)=1/E:=by{(rw[show(g-1)*(g+1)=g^2-1 by ring,R6]);field_simp[d3.ne'];ring};have fD:0 ≤ g-1:=Y9.mpr jp;have dl:g-1 ≤ 1/E:=by{rw[←dE];nlinarith};have aV:(0:b)<a:=by{exact_mod_cast u};have R7:(a:b) ≤ E:=by{dsimp[E];nlinarith};exact dl.trans (l7 aV R7)
lemma vV(a:d):jl a=((2*a+2:b)/(2*a+1:b))^2:=by unfold jl;rw[B2];field_simp
lemma R8(a:d):jl a ≤ 4:=by rw[vV];have cQ:(2*a+2:b)/(2*a+1:b) ≤ 2:=by{rw[fm (by positivity)];nlinarith};exact(_B ((2:b)^2) ((eO (by positivity) (by norm_num)).2 cQ) (by norm_num))
lemma R9(a:d)(u:0<a):jl a-1 ≤ 3/(a:b):=by let E:b:=2*a+1;let v:b:=1/E;have d3:0<E:=by{dsimp[E];positivity};have aV:(0:b)<a:=by{exact_mod_cast u};have gt:0 ≤ v:=by{dsimp[v];positivity};have mR:v ≤ 1:=by{dsimp[v];rw[i5 d3];dsimp[E];nlinarith};have vW:v ≤ 1/(a:b):=l7 aV (by dsimp[E];nlinarith);rw[vV,show(2*a+2:b)/(2*a+1:b)=1+v by dsimp[v,E];field_simp;ring];have Yr:v^2 ≤ v:=by{nlinarith[aA gt (Y9.mpr mR)]};have Ys:3*v ≤ 3/(a:b):=_P (aF vW (by norm_num)) (by ring);nlinarith
lemma Sa(a:d)(u:0<a)(o:Bool)(hZ:b):f (gD a o hZ) ≤ 4/O a:=by have es:=Bx u o hZ;have aV:(0:b)<a:=by{exact_mod_cast u};have Sb:f (gD a o hZ)^2 ≤ 16/(2*a+2:b):=_B (4*(2/O (2*a+2:b))^2) es (by rw[g8,fA (by positivity)];ring);have il:16/(2*a+2:b) ≤ 16/(a:b):=by{gcongr;nlinarith};have eH:(4/O a)^2=16/(a:b):=by{rw[g8,fA aV.le];ring};apply(eO (bg _) (by positivity)).1;rw[eH];exact Sb.trans il
def eX(a:d):b:=4*T.eX a+3000/O a
lemma pF(a:d):0 ≤ eX a:=by unfold eX;exact fJ (aA (by norm_num) (T.pF a)) (cj (by norm_num) (e2 _))
lemma B4(a:d)(u:0<a)(o:Bool)(hZ:b)(q:P):|aX (av (aL a)•(q-gD a o hZ))-aX q| ≤ 528/O a:=by let g:b:=av (aL a);let K:P:=gD a o hZ;have jp:1 ≤ g:=(Dp (hW a)).2 (lT a);have Sc:=B3 a u;have aV:(0:b)<a:=by{exact_mod_cast u};have bG:0<O (a:b):=jT.2 aV;have Yt:1/(a:b) ≤ 1:=by{rw[i5 aV];exact_mod_cast u};have lV:g ≤ 2:=by{dsimp[g]at Sc ⊢;linarith};have cg:=Sa a u o hZ;have Sd:=RW (g•(q-K)) (g•q);have bY:f (g•(q-K)-g•q)=g*f K:=by{rw[show g•(q-K)-g•q=-(g•K)by module,jt,sJ,bx,bv (zero_le_one.trans jp)]};have ph:|aX (g•(q-K))-aX (g•q)| ≤ 384/O a:=_B (48*(2*(4/O a))) (_C (48*(g*f K)) (_P Sd (by rw[bY])) (by gcongr)) (by ring);have Se:=R4 g jp lV q;have ck:1/(a:b) ≤ 1/O a:=l7 bG (by rw[w3];exact⟨aV.le,by nlinarith[show(1:b) ≤ a by exact_mod_cast u]⟩);have Sf:|aX (g•q)-aX q| ≤ 144/O a:=_B (144*(1/O a)) (_C (144*(1/(a:b))) (_Q Se (by gcongr)) (by gcongr)) (by ring);exact(_P (_Q (by rw[show aX (g•(q-K))-aX q=(aX (g•(q-K))-aX (g•q))+(aX (g•q)-aX q)by ring];exact gc _ _) (bE ph Sf)) (by ring))
theorem vb:∀ᶠa:d in J,∀(hZ:b)(q:P),bz a (am a) hZ → |bU a hZ (aL a*aI a) q-aX q| ≤ eX a:=by filter_upwards[ba,T.vb]with a u rV;intro hZ q a1;let g:b:=av (aL a);let g2:P:=g•(q-gD a false hZ);let g3:P:=g•(q-gD a true hZ);let dN:b:=T.bU a hZ (aI a) g2;let dO:b:=T.bU a hZ (aI a) g3;let ae:b:=aX q;let d8:b:=T.eX a;let v:b:=528/O a;let aU:b:=jl a;have QD:|dN-ae| ≤ d8+v:=_C (|dN-aX g2|+|aX g2-ae|) (by rw[show dN-ae=(dN-aX g2)+(aX g2-ae)by ring];exact gc _ _) (bE (rV hZ g2 a1) (B4 a u false hZ q));have QE:|dO-ae| ≤ d8+v:=_C (|dO-aX g3|+|aX g3-ae|) (by rw[show dO-ae=(dO-aX g3)+(aX g3-ae)by ring];exact gc _ _) (bE (rV hZ g3 a1) (B4 a u true hZ q));have rU:|(dN+dO)/2-ae| ≤ d8+v:=by{rw[show(dN+dO)/2-ae=((dN-ae)+(dO-ae))/2 by ring,dQ,bv (by norm_num:(0:b) ≤ 2)];exact(_B (((d8+v)+(d8+v))/2) (_C ((|dN-ae|+|dO-ae|)/2) (by gcongr;exact gc _ _) (by gcongr)) (by ring))};have Sk:0 ≤ aU:=(BC a).le;have Sl:1 ≤ aU:=by{change 1 ≤ jl a;rw[vV];have cQ:(1:b) ≤ (2*a+2:b)/(2*a+1:b):=by{rw[fz (by positivity)];nlinarith};nlinarith[a5 ((2*a+2:b)/(2*a+1:b)-1)]};have Yu:aU ≤ 4:=R8 a;have Yv:aU-1 ≤ 3/(a:b):=R9 a u;have s6:0 ≤ ae:=pN q;have Yw:ae ≤ 3:=AU q;have aV:(0:b)<a:=by{exact_mod_cast u};have bG:0<O (a:b):=jT.2 aV;have ck:1/(a:b) ≤ 1/O a:=l7 bG (by rw[w3];exact⟨aV.le,by nlinarith[show(1:b) ≤ a by exact_mod_cast u]⟩);have mL:=BB a u hZ (aI a) (by unfold aI;exact cn u _) q;rw[show bU a hZ (aL a*aI a) q=aU*((dN+dO)/2)by rw[mL];dsimp[aU,dN,dO,g2,g3,g,jl];ring];change|aU*((dN+dO)/2)-ae| ≤ 4*d8+3000/O a;rw[show aU*((dN+dO)/2)-ae=aU*((dN+dO)/2-ae)+(aU-1)*ae by ring];exact(_C (4*(d8+v)+(3/(a:b))*3) (_C (aU*|(dN+dO)/2-ae|+(aU-1)*ae) (_B (|aU*((dN+dO)/2-ae)|+|(aU-1)*ae|) (gc _ _) (by rw[du,du,bv Sk,bv (Y9.mpr Sl),bv s6])) (by gcongr)) (by dsimp[v];have Sm:(3/(a:b))*3 ≤ 9/O a:=_B (9*(1/O a)) (_A (9*(1/(a:b))) (by ring) (by gcongr)) (by ring);have B5:4*(528/O a)+(3/(a:b))*3 ≤ 3000/O a:=_C (2121/O a) (_P (bE ez Sm) (by ring)) (dj (by norm_num) bG.le);nlinarith))
lemma Sn:aa (λa:d ↦ aK a^3*eX a) J (𝓝 0):=by have rV:aa (λa:d ↦ 4*(w a (3/128)*T.eX a)) J (𝓝 0):=by{simpa only[Y3]using OG.const_mul 4};have Sp:aa (λa:d ↦ 4*(aK a^3*T.eX a)) J (𝓝 0):=rV.congr' (by filter_upwards[ba]with a u;unfold aK;rw[dK u];norm_num);have gV:aa (λa:d ↦ 3000*w a (-(61/128))) J (𝓝 0):=by{simpa only[Y3]using(gm (show(0:b)<61/128 by norm_num)).const_mul 3000};have B6:aa (λa:d ↦ 3000*(aK a^3/O a)) J (𝓝 0):=gV.congr' (by filter_upwards[ba]with a u;have aV:(0:b)<a:=by{exact_mod_cast u};have bG:O (a:b)=w a (1/2):=by{unfold w;rw[ni]};unfold aK;rw[dK u,bG];norm_num only[k9];unfold w;rw[←kt aV];congr 1;norm_num);have bc:aa (λa:d ↦ 4*(aK a^3*T.eX a)+3000*(aK a^3/O a)) J (𝓝 0):=by{simpa only[lb]using Sp.add B6};exact bc.congr' (Z0 λa ↦ by unfold eX;ring)
end Odd
end T
end
section
open scoped BigOperators ENNReal NNReal Topology Real ComplexConjugate
namespace T
open Filter Finset Set MeasureTheory
namespace Odd
theorem RE(E z:b)(d3:0<E)(eJ:0<z):∀ᶠa:d in J,∀e:b,bz a (am a) e → (af a:b)*Y (λl:R (2*a+1) ↦ bT a l e∈iq (E/a) z) ≤ 256*r^2*E^2*z^2:=by have ds:aa dZ J (𝓝 0):=en (Z0 rG) (Z0 λa ↦ by have hK:(1:b) ≤ af a:=by{exact_mod_cast eI a};nlinarith[rG a]) px;have hvb:∀ᶠa:d in J,eX a<1:=by{filter_upwards[ba,Sn.eventually (b1 zero_lt_one)]with a u h;have h3:(1:b) ≤ aK a^3:=one_le_pow₀ (or (by exact_mod_cast u) (by norm_num));linarith[bX h3 (pF a)]};filter_upwards[ba,rj.eventually (b1 d3),kg.eventually (b1 eJ),ds.eventually (b1 (by norm_num:(0:b)<1/2)),hvb,vb]with a u Vl Vm wD heX wE;intro e a1;let k:b:=bs a;let x:=iq (E/a) z;let da:=iq (E/a+k) (z+k);let H:=Y (λl:R (2*a+1) ↦ bT a l e∈x);have aV:(0:b)<a:=by{exact_mod_cast u};have mn:0 ≤ k:=mB a;have BV:0 ≤ E/a+k:=by{positivity};have BW:0 ≤ z+k:=by{positivity};have kU:volume da≠⊤:=N9 _ _;have RG:∀q:P,bU a e (aL a*aI a) q ≤ 4:=λq ↦ (by have iS:=wE e q a1;rw[gJ]at iS;linarith[AU q]);have a9:0<aL a*aI a:=ec (hW a) (cn u _);have lJ:(∫q in da,bU a e (aL a*aI a) q) ≤ 4*volume.real da:=_B (∫_:P in da,(4:b)) (integral_mono_ae (rF a e (aL a*aI a) a9).integrableOn (sM kU) (Z0 RG)) (by rw[Z8];simp;ring);have vM:=vA a e (aL a*aI a) k a9 mn x;have hO:(∫q in fK k x,bU a e (aL a*aI a) q) ≤ ∫q in da,bU a e (aL a*aI a) q:=lk (rF a e (aL a*aI a) a9).integrableOn (Z0 λq ↦ vz a e (aL a*aI a) q) (Z0 (Oa _ _ _));have es:H*(1/2) ≤ 4*volume.real da:=_Q (_Q (_C (H*(1-4*B (-(k^2/(4*(aL a*aI a)^2))))) (aF (by change(1/2:b) ≤ 1-dZ a;linarith) (iH _)) (by simpa only[H,x]using vM)) hO) lJ;have RI:E/a+k<2*(E/a):=by{have As:k<E/a:=(wH aV).2 (by simpa[dq]using Vl);linarith};have RJ:z+k<2*z:=by{linarith};have hj:(af a:b) ≤ 2*a^2:=by{unfold af;push_cast;nlinarith[show(1:b) ≤ a by exact_mod_cast u]};have vf:(af a:b)*volume.real da ≤ 32*r^2*E^2*z^2:=by{rw[N8 _ _ BV BW];have Yf:=(eO BV (aA (by norm_num) (cj d3.le aV.le))).2 RI.le;have Yg:=(eO BW (aA (by norm_num) eJ.le)).2 RJ.le;exact(_B ((2*a^2)*((r*(2*(E/a))^2)*(r*(2*z)^2))) (by gcongr) (by field_simp[aV.ne'];ring))};exact(_B (8*(32*r^2*E^2*z^2)) (_C ((af a:b)*(8*volume.real da)) (by gcongr;linarith) (by nlinarith[vf])) (by ring))
def mP(a:d)(c ae:b)(l:R (2*a+1)):Prop:=∃e∈bp (0:b) (r*a),f (eval a l e)=minimum a l∧minimum a l ≤ c/a∧bz a (4*am a) e∧f (aZ a l e)<ae
def pY(a:d)(c ae:b)(l:R (2*a+1)):Prop:=∃g:s (af a),bz a (am a) (ay a g)∧bT a l (ay a g)∈iq ((c+1+2*r*ae)/a) (2*ae)
lemma RL(a:d)(l:R (2*a+1))(e E z:b)(gx:f (eval a l e) ≤ E)(dD:f (aZ a l e) ≤ z):bT a l e∈iq E z:=by simp only[iq,nh,Dd,Set.mem_prod,xd,nj,pU];exact⟨gx,dD⟩
lemma RM(a:d)(u:0<a)(c ae:b)(f6:2*ac a<r*(2*am a))(fH:jo a 0<1)(B9:jM a<ae/2)(l:R (2*a+1))(eo:mP a c ae l):pY a c ae l:=by
  rcases eo with⟨e,aR,ix,bN,kk,Vn⟩
  have pZ:bz a (2*am a) e:=by
    intro H jK vY;have ef:0 ≤ am a:=bj a _
    have aV:(0:b)<a:=by exact_mod_cast u
    exact(dj (by linarith) aV.le).trans_lt (kk H jK (vY.trans (sv (sI (by linarith)) 1)))
  rcases u4 a u (2*am a) e f6 pZ aR with⟨g,_,eZ⟩
  have rQ:0 ≤ ac a:=by unfold ac;positivity
  have kP:0 ≤ b3 a:=mN a;have fi:0<ae:=by unfold jM at B9;linarith[aA kP rQ]
  have vP:bz a (am a) (ay a g):=by
    have pD:1 ≤ am a:=by unfold am fv w;exact or (by exact_mod_cast u) (by norm_num)
    have RO:2*ac a ≤ r:=by{unfold ac;rw[show 2*(r*(a:b)/(af a:b))=(2*r*a)/(af a:b)by ring,fm (by exact_mod_cast eI a)];have h2a:(2:b)*a ≤ af a:=by{unfold af;push_cast;nlinarith[a5 ((a:b)-1)]};nlinarith[ct]}
    exact pZ.u6 u pD rQ RO eZ
  have mQ:=vL a l e g eZ
  have RP:f (aZ a l (ay a g)) ≤ 2*ae:=by rw[gJ]at mQ;linarith[mQ.1]
  have f1:|ay a g-e| ≤ ac a:=by simpa[qz]using eZ
  have RR:f (eval a l (ay a g)-(eval a l e+((ay a g-e:b):p)*aZ a l e)) ≤ b3 a*ac a^2:=(vF a l e (ay a g)).trans (aF (by simpa only[fI]using eP (cB _) f1 2) kP)
  have RS:f (eval a l (ay a g)) ≤ (c+1+2*r*ae)/a:=by
    have gN:f (eval a l (ay a g)) ≤ f (eval a l (ay a g)-(eval a l e+((ay a g-e:b):p)*aZ a l e))+f (eval a l e)+|ay a g-e| *f (aZ a l e):=by{have h1:=eA (eval a l (ay a g)-(eval a l e+((ay a g-e:b):p)*aZ a l e)) (eval a l e+((ay a g-e:b):p)*aZ a l e);rw[sub_add_cancel]at h1;exact(h1.trans (bE ez (eA _ _))).trans_eq (by simp only[bl,cw,bx];ring)}
    have aV:(0:b)<a:=by exact_mod_cast u
    have ch:f (eval a l (ay a g)) ≤ b3 a*ac a^2+c/a+ac a*(2*ae):=gN.trans (bE (bE RR (by simpa[ix]using bN)) (ea f1 (by linarith) (bg _) rQ))
    apply(fz aV).2
    have n0:(a:b)*ac a*(2*ae) ≤ r*(2*ae):=bX (AL a) (aA (by norm_num) fi.le)
    have Yi:(a:b)*b3 a*ac a^2<1:=by simpa[jo]using fH
    exact(bX ch aV.le).trans (by field_simp[aV.ne'];nlinarith)
  exact⟨g,vP,RL a l (ay a g) ((c+1+2*r*ae)/a) (2*ae) RS RP⟩
theorem RU(c ae:b)(aq:0 ≤ c)(fi:0<ae):∀ᶠa:d in J,Y (mP a c ae) ≤ 256*r^2*(c+1+2*r*ae)^2*(2*ae)^2:=by let E:=c+1+2*r*ae;let z:=2*ae;have d3:0<E:=by{dsimp[E];nlinarith[ct]};have eJ:0<z:=by{dsimp[z];linarith};filter_upwards[ba,u5,(vI 0).eventually (b1 (by norm_num:(0:b)<1)),rP.eventually (b1 (iE fi)),RE E z d3 eJ]with a u f6 qa CI Vo;let X:s (af a) → R (2*a+1) → Prop:=λg l ↦ bz a (am a) (ay a g)∧bT a l (ay a g)∈iq (E/a) z;have ki:(0:b)<af a:=by{exact_mod_cast eI a};have n1:∀g:s (af a),Y (X g) ≤ (256*r^2*E^2*z^2)/af a:=by{intro g;by_cases a1:bz a (am a) (ay a g);{apply(fz ki).2;exact(_Q (by rw[dq];exact aF (hb λ_ cf ↦ cf.2) ki.le) (Vo (ay a g) a1))};{rw[show Y (X g)=0 by unfold Y;simp[show∀l,¬X g l from λ_ cf ↦ a1 cf.1]];positivity}};exact(hb (RM a u c ae f6 qa CI)).trans (_B (∑_a:s (af a),(256*r^2*E^2*z^2)/af a) ((_O (by apply co Y;funext l;apply propext;simp only[pY,X,E,z]) (kW X)).trans (ce λg _ ↦ n1 g)) (by rw[iA,h3,g6];simp only[h4];dsimp[E,z];field_simp[ki.ne']))
lemma Ss:aa dZ J (𝓝 0):=en (Z0 rG) (Z0 λa ↦ by have hK:(1:b) ≤ af a:=by{exact_mod_cast eI a};nlinarith[rG a]) px
theorem St(c ah:b)(aq:0<c)(dc:0<ah):∀ᶠa:d in J,∀e:b,bz a (am a) e → (af a:b)*Y (λl:R (2*a+1) ↦ bT a l e∈cI a (2*c) (2*ac a) (ah/2) (2*aK a)) ≤ (72/r)*(3*c)*f8+648*r^2*(3*c)*aK a^3*eX a:=by filter_upwards[ba,OM c ah aq dc,Ss.eventually (b1 (by norm_num:(0:b)<1/2)),vb]with a u Vp wD wE;intro e a1;rcases Vp with⟨_,hOuterHeight,_,hOuterWidth,hOuterLower,hOuterUpper⟩;let ag:=cI a (2*c) (2*ac a) (ah/2) (2*aK a);let da:=cI a (3*c) (3*ac a) (ah/4) (3*aK a);let H:=Y (λl:R (2*a+1) ↦ bT a l e∈ag);let d8:=eX a;have vN:fK (bs a) ag⊆da:=(uL a u (2*c) (2*ac a) (ah/2) (2*aK a) (bs a) (by linarith) (by unfold ac;positivity) (mB a) (by linarith)).trans (uM a u hOuterHeight.le hOuterWidth.le hOuterLower.le hOuterUpper.le);have a9:0<aL a*aI a:=ec (hW a) (cn u _);have vM:=vA a e (aL a*aI a) (bs a) a9 (mB a) ag;have hO:(∫q in fK (bs a) ag,bU a e (aL a*aI a) q) ≤ ∫q in da,bU a e (aL a*aI a) q:=lk (rF a e (aL a*aI a) a9).integrableOn (Z0 λq ↦ vz a e (aL a*aI a) q) (Z0 vN);have kU:volume da≠⊤:=Aw a u (3*c) (3*ac a) (ah/4) (3*aK a) (by linarith) (by unfold ac;positivity) (by positivity);have lM:=BG a e (aL a*aI a) d8 da kU (pF a) (λq ↦ wE e q a1);have Su:(∫q in da,bU a e (aL a*aI a) q) ≤ (∫q in da,aX q)+d8*volume.real da:=by{linarith[le_abs_self ((∫q in da,bU a e (aL a*aI a) q)-∫q in da,aX q)]};have Sv:H*(1/2) ≤ ∫q in da,bU a e (aL a*aI a) q:=_Q (_Q (aF (by linarith:(1/2:b) ≤ 1-dZ a) (iH _)) (by simpa only[H,ag,dZ]using vM)) hO;have p0:H ≤ 2*((∫q in da,aX q)+d8*volume.real da):=by{linarith};exact(_B (2*((36/r)*(3*c)*f8)+2*d8*(324*r^2*(3*c)*aK a^3)) (_C (2*((af a:b)*(∫q in da,aX q))+2*d8*((af a:b)*volume.real da)) (_P (aF p0 (cu _)) (by ring)) (bE (aF (O0 a u c ah aq.le dc) (by norm_num)) (aF (O2 a u c ah aq.le dc) (aA (by norm_num) (pF a))))) (by dsimp[d8];ring))
lemma Sw:aa (λa:d ↦ O (2*a+1:b)*ac a*aK a) J (𝓝 0):=by (have cZ:=(gm (show(0:b)<63/128 by norm_num)).const_mul (2*r));have s8:aa (λa:d ↦ 2*r*w a (-(63/128))) J (𝓝 0):=by{simpa only[Y3]using cZ};refine en (Z0 λa ↦ (aA (aA (e2 _) (by unfold ac;positivity)) (jJ a))) ?_ s8;filter_upwards[ba]with a u;have aV:(0:b)<a:=by{exact_mod_cast u};have pg:O (a:b)=w a (1/2):=by{unfold w;rw[ni]};have qL:O (2*a+1:b) ≤ 2*O a:=by{rw[w3];constructor;{positivity};{rw[Y7,fA aV.le];(nlinarith[show(1:b) ≤ a by exact_mod_cast u])}};have hj:=AL a;have bo:ac a ≤ r/a:=by{apply(fz aV).2;simpa[dq]using hj};have B7:0 ≤ aK a:=jJ a;have Yx:0 ≤ O (2*a+1:b):=e2 _;have rQ:0 ≤ ac a:=by{unfold ac;positivity};exact (_B ((2*O a)*(r/a)*aK a) (by gcongr) (by unfold aK;rw[pg];unfold w;(rw[show r/(a:b)=r*av ((a:b))by rw[dR],show av ((a:b))=(a:b)^(-1:b)by rw[Real.rpow_neg_one]]);exact (_A (2*r*(((a:b)^(1/2:b)*(a:b)^(1/128:b))*(a:b)^(-1:b))) (by ring) (by rw[←ng aV,←ng aV];congr 2;norm_num))))
lemma Sx:aa (λa:d ↦ b3 a*ac a*aK a) J (𝓝 0):=by have it:=rM.mul A1;simp only[Y5]at it;have bc:=Sw.add it;convert bc using 1;{funext a;unfold b3;ring};{norm_num}
lemma Sy(c ah:b)(dc:0<ah):aa (λa:d ↦ lU a c (ah/2) (2*aK a)) J (𝓝 1):=by have dl:=BP.const_mul c;have eE:=Sx.const_mul 2;have f3:aa (λa:d ↦ c*(b3 a/(a:b))+2*(b3 a*ac a*aK a)) J (𝓝 0):=by{simpa using dl.add eE};have eC:=f3.div_const ((ah/2)^2);have hK:=(ou:aa (λ_:d ↦ (1:b)) J (𝓝 1)).add eC;have Sz:aa (λa:d ↦ 1+(c*(b3 a/(a:b))+2*(b3 a*ac a*aK a))/(ah/2)^2) J (𝓝 1):=by{simpa using hK};apply Sz.congr';filter_upwards[ba]with a u;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have vJ:ac a≠0:=by{unfold ac;exact div_ne_zero (xc eb (by exact_mod_cast u.ne')) (by exact_mod_cast(eI a).ne')};have uo:ah/2≠0:=(iE dc).ne';unfold lU mO;field_simp[c3,vJ,uo]
def p1(a:d)(o:Bool)(e:b):p:=(retainedSign o/O (2*a+2:b):b)*((((a+1:d):b)/a:p)*ab)*al ((((a+1:d):b)*(e/a):p)*ab)
lemma SA(a:d)(u:0<a)(o:Bool)(e:b):f (p1 a o e) ≤ 4/O a:=by
  cases flag : model.active
  · simp [p1, retainedSign, flag]; positivity
  · have aV:(0:b)<a:=by{exact_mod_cast u};have pg:0<O (a:b):=jT.2 aV;have qL:O (a:b) ≤ O (2*a+2:b):=by{apply sz;nlinarith};have cQ:((a+1:d):b)/a ≤ 2:=by{rw[fm aV];push_cast;(nlinarith[show(1:b) ≤ a by exact_mod_cast u])};unfold p1; simp only [retainedSign, flag, if_true]; rw[bl,bl,bl,cw,bx,qo,gp];simp only[Y4,js,cw,bx];rw[Complex.norm_natCast];(rw[show(((((a+1:d):b)*(e/a):p)*ab).re)=0 by simp[dC]]);simp only[qx,Y4];rw[dQ,rA,b6 ((by positivity):0<O (2*a+2:b)),bv ((by positivity):0 ≤ ((a+1:d):b))];have ck:1/O (2*a+2:b) ≤ 1/O a:=l7 pg qL;exact (_C (2/O a) (_B ((1/O a)*2) (ea ck cQ (by positivity) (by positivity)) (by ring)) (by gcongr;norm_num))
lemma SB(a:d)(l:R (2*a))(o:Bool)(e:b):aZ a (eY a l o) e=(aL a:p)*dJ a l e+p1 a o e:=by simp[aZ,p1]
def gC (a:d)(bB:b)(l:R (2*a+1)):Prop:=∃g:s (af a),bB ≤ f (aZ a l (ay a g))
def rW(a:d)(bB:b)(l:R (2*a+1)):Prop:=T.gC a bB (cA a l)
lemma SC (a:d)(bB:b):Y (rW a bB)=Y (T.gC a bB):=by rw[vy];simp only[rW,Bt];ring
lemma SD:∀ᶠa:d in J,∀l:R (2*a+1),gC a (aK a) l → rW a (aK a/2) l:=by have bN:aa (λa:d ↦ 4/O a/aK a) J (𝓝 0):=by{(have h:=(gm (show(0:b)<65/128 by norm_num)).const_mul 4);have mw:aa (λa:d ↦ 4*w a (-(65/128))) J (𝓝 0):=by{simpa only[Y3]using h};refine mw.congr' ?_;filter_upwards[ba]with a u;have aV:(0:b)<a:=by{exact_mod_cast u};have bG:O (a:b)=w a (1/2):=by{unfold w;rw[ni]};unfold aK;rw[bG];unfold w;symm;simp only[dR];(rw[←iC aV.le,←iC aV.le,show 4*(a:b)^(-((1:b)*av ((2:b))))*(a:b)^(-((1:b)*av ((128:b))))=4*((a:b)^(-((1:b)*av ((2:b))))*(a:b)^(-((1:b)*av ((128:b)))))by ring,←ng aV]);congr 1;norm_num};have cQ:=bN.eventually (b1 ((by norm_num):(0:b)<1/2));filter_upwards[ba,cQ]with a u Vq;intro l hV;rcases hV with⟨site,n1⟩;refine⟨site,?_⟩;by_contra fw;have jD:f (dJ a (cA a l) (ay a site))<aK a/2:=gM fw;have tG:=SA a u (d0 a l) (ay a site);have nO:0<aK a:=cn u _;have SE:4/O a<aK a/2:=by{have h:=(kn nO).1 Vq;simpa[dR,dq,i6,dt]using h};have bH:f (aZ a l (ay a site))<aK a:=by{(rw[show l=eY a (cA a l) (d0 a l)by exact(vx a l).symm,SB]);exact (_P (_S (_C (f ((aL a:p)*dJ a (cA a l) (ay a site))+f (p1 a (d0 a l) (ay a site))) (eA _ _) (by gcongr;rw[bl,cw,bx,b6 (hW a)];exact qA (bg _) (lT a))) (l6 jD SE)) (by ring))};exact(ld n1) bH
lemma SF:aa (λa:d ↦ Y (rW a (aK a/2))) J (𝓝 0):=by let dI:d → b:=λa ↦ (af a:b)*(4*B (-((aK a/2)/2)^2/2));have n2:aa dI J (𝓝 0):=by{have ei:=(kR 2 (1/64) (1/32) (by norm_num) (by norm_num)).const_mul 8;refine en (g:=λa:d ↦ 8*(w a 2*B (-(1/32)*w a (1/64)))) (Z0 λa ↦ (by dsimp[dI];positivity)) ?_ (by simpa only[Y3]using ei);filter_upwards[ba]with a u;have u0:(af a:b) ≤ 2*w a 2:=by{simp only[af,w];norm_num;(nlinarith[show(1:b) ≤ a by exact_mod_cast u])};have u1:aK a^2=w a (1/64):=by{unfold aK;convert dK u (1/128) 2 using 1;norm_num};have bt:-((aK a/2)/2)^2/2=-(1/32)*w a (1/64):=by{rw[g8,g8,u1];ring};(rw[show dI a=(af a:b)*(4*B (-(1/32)*w a (1/64)))by dsimp[dI];rw[bt]]);have fD:0 ≤ 4*B (-(1/32)*w a (1/64)):=by{positivity};exact (_P (bX u0 fD) (by ring))};apply en (g:=dI) (Z0 λa ↦ iH _);{filter_upwards[ba]with a u;rw[SC];exact Of a (aK a/2) (iE (by unfold aK;exact cn u _))};{exact n2}
theorem B8:aa (λa:d ↦ Y (gC a (aK a))) J (𝓝 0):=by apply en (Z0 λa ↦ iH _);{filter_upwards[SD]with a gh;apply hb;exact gh};{exact SF}
def mS(a:d)(c ah:b)(l:R (2*a+1)):Prop:=∃e∈bp (0:b) (r*a),f (eval a l e)=minimum a l∧minimum a l ≤ c/a∧bz a (4*am a) e∧ah<f (aZ a l e)
def p2(a:d)(c ah:b)(l:R (2*a+1)):Prop:=∃g:s (af a),g∈ge a∧bz a (am a) (ay a g)∧fy a 2 (2*c) (ah/2) (2*aK a) l g
lemma SG(a:d)(u:0<a)(au c L M:b)(bW:0<L)(g:s (af a)):Y (λl:R (2*a+1) ↦ fy a au c L M l g)=jn a (ay a g) au c L M:=by unfold jn;apply co Y;funext l;apply propext;change fy a au c L M l g↔cz (bT a l (ay a g))∈fF a c (au*ac a) L M;rw[ri a c (au*ac a) L M bW,pU,←lo a l (ay a g),←iJ a l (ay a g),rh a u c (au*ac a) L M,rI,iJ];unfold fy nZ mM;tauto
theorem SH(c ah:b)(aq:0<c)(dc:0<ah):∀ᶠa:d in J,∀l:R (2*a+1),mS a c ah l → p2 a c ah l∨gC a (aK a) l:=by have B9:∀ᶠa:d in J,2*jM a<ah:=(by simpa using rP.const_mul 2:aa (λa:d ↦ 2*jM a) J (𝓝 0)).eventually (b1 dc);filter_upwards[ba,u5,N7,(Sy c ah dc).eventually (b1 ((by norm_num):(1:b)<2)),(vI c).eventually (b1 (show c<2*c by linarith)),B9]with a u r9 vP qb qa CI;intro l hV;by_cases hj:gC a (aK a) l;{exact Or.inr hj};left;rcases hV with⟨e,aR,ix,bN,kk,Vn⟩;have pZ:bz a (2*am a) e:=by{intro H jK AS;have ef:0 ≤ am a:=bj a _;have aV:(0:b)<a:=by{exact_mod_cast u};exact(dj (by linarith) aV.le).trans_lt (kk H jK (AS.trans (sv (sI (by linarith)) 1)))};rcases u4 a u (2*am a) e r9 pZ aR with⟨g,jh,eZ⟩;have mQ:=vL a l e g eZ;rw[gJ]at mQ;have SN:f (aZ a l (ay a g))<aK a:=gM λaP ↦ hj ⟨g,aP⟩;have iU:ah/2 ≤ f (aZ a l (ay a g)):=by{linarith[mQ.1]};have lW:f (aZ a l (ay a g)) ≤ 2*aK a:=by{linarith[jJ a]};have k3:(eval a l e*conj (aZ a l e)).re=0:=by{have mc:IsLocalMin (jL a l) e:=Z0 λx ↦ (by unfold jL;rw[ix];exact eP (by rw[←ix];exact bg _) (BO a u l x) 2);have pW:=(BR a l e).deriv;rw[mc.deriv_eq_zero]at pW;linarith};have gE:=BS a u l c (ah/2) (2*aK a) e (by simpa[ix]using bN) k3 g eZ (iE dc) iU lW;exact⟨g,jh,vP e pZ g eZ,gE.1,gE.2.1.trans (bX qb.le (by unfold ac;positivity)),gE.2.2.1.trans qa.le,gE.2.2.2.1,gE.2.2.2.2⟩
theorem SP(c ah:b)(aq:0<c)(dc:0<ah):∀ᶠa:d in J,Y (p2 a c ah) ≤ (72/r)*(3*c)*f8+648*r^2*(3*c)*aK a^3*eX a:=by filter_upwards[ba,St c ah aq dc]with a u Vr;let z:b:=(72/r)*(3*c)*f8+648*r^2*(3*c)*aK a^3*eX a;have eJ:0 ≤ z:=by{have:=OT;have:=pF a;have:=jJ a;dsimp[z];positivity};let X:s (af a) → R (2*a+1) → Prop:=λg l ↦ g∈ge a∧bz a (am a) (ay a g)∧fy a 2 (2*c) (ah/2) (2*aK a) l g;have ki:(0:b)<af a:=by{exact_mod_cast eI a};have n1:∀g:s (af a),Y (X g) ≤ z/af a:=by{intro g;by_cases jh:g∈ge a;{by_cases a1:bz a (am a) (ay a g);{apply(fz ki).2;have gE:(af a:b)*Y (λl:R (2*a+1) ↦ fy a 2 (2*c) (ah/2) (2*aK a) l g) ≤ z:=by{rw[SG a u 2 (2*c) (ah/2) (2*aK a) (iE dc) g];exact Vr (ay a g) a1};exact(_Q (by rw[dq];exact aF (hb λ_ cf ↦ cf.2.2) ki.le) gE)};{rw[show Y (X g)=0 by unfold Y;simp[show∀l,¬X g l from λ_ cf ↦ a1 cf.2.1]];exact cj eJ ki.le}};{rw[show Y (X g)=0 by unfold Y;simp[show∀l,¬X g l from λ_ cf ↦ jh cf.1]];exact cj eJ ki.le}};exact(_B (∑_a:s (af a),z/af a) ((_O (by apply co Y;funext l;apply propext;simp only[p2,X]) (kW X)).trans (ce λg _ ↦ n1 g)) (by rw[iA,h3,g6];simp only[h4];dsimp[z];field_simp[ki.ne']))
theorem SQ(c ah:b)(aq:0<c)(dc:0<ah):∀ᶠa:d in J,Y (mS a c ah) ≤ (72/r)*(3*c)*f8+648*r^2*(3*c)*aK a^3*eX a+Y (gC a (aK a)):=by filter_upwards[SH c ah aq dc,SP c ah aq dc]with a gR BX;let E:R (2*a+1) → Prop:=p2 a c ah;let N:R (2*a+1) → Prop:=gC a (aK a);exact (_B (((72/r)*(3*c)*f8+648*r^2*(3*c)*aK a^3*eX a)+Y N) (_C (Y E+Y N) (_C (Y (λl ↦ E l∨N l)) (by apply hb;intro l cf;simpa only[E,N]using gR l cf) (hE _ _)) (by gcongr)) (by simp only[N]))
lemma SU(a:d)(l:R (2*a+1))(e:b):f (c9 a l e)=f (eval a l e):=by rw[←w8 (bg _) (bg _),Rd]
lemma Ca(a:d)(u:0<a)(e cr delta:b)(iV:0<cr)(dB:0<delta)(cd:hS a e cr):Y (λl:R (2*a+1) ↦ f (eval a l e) ≤ delta) ≤ kh a cr (2*delta):=by have SV:av (aL a) ≤ 2:=by{have gh:=B3 a u;have SW:av ((a:b)) ≤ 1:=(inv_le_one₀ (by positivity:(0:b)<a)).2 (by exact_mod_cast u);linarith[show av (aL a)-1 ≤ 1 from gh.trans (by simpa[jv]using SW)]};have Cc:∀o:Bool,Y (λl:R (2*a) ↦ f (eval a (eY a l o) e) ≤ delta) ≤ kh a cr (2*delta):=by{intro o;let rX:bR:=-(av (aL a)•vE a o e);have hO:Y (λl:R (2*a) ↦ f (eval a (eY a l o) e) ≤ delta) ≤ Y (λl:R (2*a) ↦ f (T.c9 a l e-rX) ≤ 2*delta):=by{apply hb;intro l cf;have pO:0<av (aL a):=inv_pos.mpr (hW a);have bM:T.c9 a l e-rX=av (aL a)•c9 a (eY a l o) e:=by{rw[Rc];dsimp[rX];rw[smul_add,smul_smul,inv_mul_cancel₀ (hW a).ne',one_smul];module};rw[bM,sJ,bx,b6 pO,SU];exact(_Q (aF cf pO.le) (bX SV dB.le))};have es:=NC a e cr (2*delta) (2*delta) iV (ec (by norm_num) dB) (aA (by norm_num) dB.le) cd rX;refine hO.trans (es.trans_eq ?_);unfold kh;have e4:r≠0:=eb;have cg:2*delta≠0:=xc (by norm_num) dB.ne';have cR:cr≠0:=iV.ne';rw[show B (-((2*delta)^2/(2*(2*delta)^2)))=B (-(1/2:b))by congr 1;field_simp[cg],Dq];field_simp[e4,cg,cR];ring};rw[vy];linarith[Cc false,Cc true]
lemma Ce(a:d)(cr delta:b)(_Y5:0<cr):kh a cr (2*delta) ≤ 4*kh a cr delta:=by have ds:B (-((2*delta)^2/4)*d6 a^2) ≤ B (-(delta^2/4)*d6 a^2):=Z1.mpr (by nlinarith[a5 (d6 a),a5 delta]);unfold kh;have dl:B (1/2)*(r^2/2)*((2*delta)^2/cr)=4*(B (1/2)*(r^2/2)*(delta^2/cr)):=by{ring};rw[dl];have zK:=aF ds (by positivity:0 ≤ 2*B (1/2));nlinarith[cv (-(delta^2/4)*d6 a^2),cv (1/2:b)]
lemma rY(a:d)(c:b):0 ≤ fa a c:=by unfold fa;exact fJ (aA (by positivity) (bj a _)) (by positivity)
lemma Cf(a:d)(c:b):0 ≤ jj a c:=by unfold jj;exact fJ (aA (by positivity) (bj a _)) (by positivity)
lemma Cg{a:d}(u:1000 ≤ a){c:b}(aq:0<c){S:d}(jr:S<49)(v:b)(cd:hS a v (fV a S)):Y (λl:R (2*a+1) ↦ f (eval a l v) ≤ dp a S c) ≤ 4*fa a c:=by have eq:0<a:=by{omega};have iV:=PP eq S;have mJ:=Ca a eq v (fV a S) (dp a S c) iV (PQ eq aq S) cd;have mv:=Ce a (fV a S) (dp a S c) iV;have cQ:=PW eq aq.le jr;have a1:=PY eq aq.le jr;have ds:B (-(dp a S c^2/4)*d6 a^2) ≤ B (-(1/1024:b)*w a (18/128)):=Z1.mpr (by nlinarith);exact(_Q (_Q mJ mv) (by gcongr;unfold kh fa;exact bE (_P (aF cQ (by positivity)) (by ring)) (aF ds (by positivity))))
def mT (a:d)(c:b)(l:R (2*a+1)):Prop:=∃S:s 49,∃o:s (ey a S),cP a S o∈bp (0:b) 11∧f (eval a l (cP a S o)) ≤ dp a S c
def mU(a:d)(c:b)(l:R (2*a+1)):Prop:=∃S:s 49,∃o:s (ey a S),cP a S o∈bp (0:b) 11∧f (eval a l (r*a-cP a S o)) ≤ dp a S c
lemma SY{a:d}(u:1000 ≤ a){c:b}(aq:0<c):Y (mT a c) ≤ 4*nV a c:=by let X:s 49 → R (2*a+1) → Prop:=λS l ↦ ∃o:s (ey a S),cP a S o∈bp (0:b) 11∧f (eval a l (cP a S o)) ≤ dp a S c;have jC:=kW X;have kI:∀S:s 49,Y (X S) ≤ (ey a S:b)*(4*fa a c):=by{intro S;have bc:=kW (λo:s (ey a S) ↦ λl:R (2*a+1) ↦ cP a S o∈bp (0:b) 11∧f (eval a l (cP a S o)) ≤ dp a S c);exact (_B (∑_b:s (ey a S),4*fa a c) (_C (∑o:s (ey a S),Y (λl:R (2*a+1) ↦ cP a S o∈bp (0:b) 11∧f (eval a l (cP a S o)) ≤ dp a S c)) (by simpa[X]using bc) (by apply ce;intro o m4;by_cases bD:cP a S o∈bp (0:b) 11;{have hi:cW a S ≤ cP a S o:=by{unfold cP;exact l4 (aA (cu o) (lR (by omega) S).le)};have bo:cP a S o ≤ r*a/2:=by{have aV:(1000:b) ≤ a:=by{exact_mod_cast u};nlinarith[bD.2,ow]};have ch:=Cg u aq S.isLt (cP a S o) (PR u hi bD bo);apply(hb (λl cf ↦ cf.2)).trans ch};{have et:Y (λl:R (2*a+1) ↦ cP a S o∈bp (0:b) 11∧f (eval a l (cP a S o)) ≤ dp a S c)=0:=by{unfold Y;simp[bD]};rw[et];exact aA (by norm_num) (rY a c)})) (by simp))};have bc:Y (mT a c) ≤ ∑S:s 49,(ey a S:b)*(4*fa a c):=by{exact (_Q jC (ce λS p8 ↦ kI S))};have iK:=Bh ((by omega):0<a);have p3:0 ≤ 4*fa a c:=(aA (by norm_num) (rY a c));unfold nV;exact (_P (_Q (_B ((∑S:s 49,(ey a S:b))*(4*fa a c)) (_P bc (by rw[h2])) (by congr 1)) (bX iK p3)) (by ring))
lemma SZ{a:d}(u:1000 ≤ a){c:b}(aq:0<c):Y (mU a c) ≤ 4*nV a c:=by let X:s 49 → R (2*a+1) → Prop:=λS l ↦ ∃o:s (ey a S),cP a S o∈bp (0:b) 11∧f (eval a l (r*a-cP a S o)) ≤ dp a S c;have jC:=kW X;have kI:∀S:s 49,Y (X S) ≤ (ey a S:b)*(4*fa a c):=by{intro S;have bc:=kW (λo:s (ey a S) ↦ λl:R (2*a+1) ↦ cP a S o∈bp (0:b) 11∧f (eval a l (r*a-cP a S o)) ≤ dp a S c);exact (_B (∑_b:s (ey a S),4*fa a c) (_C (∑o:s (ey a S),Y (λl:R (2*a+1) ↦ cP a S o∈bp (0:b) 11∧f (eval a l (r*a-cP a S o)) ≤ dp a S c)) (by simpa[X]using bc) (by apply ce;intro o m4;by_cases cg:cP a S o∈bp (0:b) 11;{have rZ:cW a S ≤ cP a S o:=by{unfold cP;exact l4 (aA (cu o) (lR (by omega) S).le)};have bo:cP a S o ≤ r*a/2:=by{have aV:(1000:b) ≤ a:=by{exact_mod_cast u};nlinarith[cg.2,ow]};have ch:=Cg u aq S.isLt (r*a-cP a S o) (PS u rZ cg bo);apply(hb (λl cf ↦ cf.2)).trans ch};{have et:Y (λl:R (2*a+1) ↦ cP a S o∈bp (0:b) 11∧f (eval a l (r*a-cP a S o)) ≤ dp a S c)=0:=by{unfold Y;simp[cg]};rw[et];exact aA (by norm_num) (rY a c)})) (by simp))};have bc:Y (mU a c) ≤ ∑S:s 49,(ey a S:b)*(4*fa a c):=by{exact (_Q jC (ce λS p8 ↦ kI S))};have iK:=Bh ((by omega):0<a);have p3:0 ≤ 4*fa a c:=(aA (by norm_num) (rY a c));unfold nV;exact (_P (_Q (_B ((∑S:s 49,(ey a S:b))*(4*fa a c)) (_P bc (by rw[h2])) (by congr 1)) (bX iK p3)) (by ring))
theorem S0(c:b)(aq:0<c):aa (λa:d ↦ Y (mT a c)) J (𝓝 0):=by apply en (Z0 λa ↦ iH _);{filter_upwards[Zi (1000:d)]with a u;exact SY u aq};{simpa only[Y3]using(Bq c).const_mul 4}
theorem S1(c:b)(aq:0<c):aa (λa:d ↦ Y (mU a c)) J (𝓝 0):=by apply en (Z0 λa ↦ iH _);{filter_upwards[Zi (1000:d)]with a u;exact SZ u aq};{simpa only[Y3]using(Bq c).const_mul 4}
def mV(a:d)(c:b)(l:R (2*a+1)):Prop:=∃v:↥(is a),(v:b)∈bp (10:b) (r*a-10)∧f (eval a l v) ≤ fb a c
lemma S2{a:d}(u:1000 ≤ a){c:b}(aq:0<c)(v:↥(is a)):Y (λl:R (2*a+1) ↦ (v:b)∈bp (10:b) (r*a-10)∧f (eval a l v) ≤ fb a c) ≤ 4*jj a c:=by by_cases bD:(v:b)∈bp (10:b) (r*a-10);{have eq:0<a:=by{omega};have iV:(0:b)<1/10:=by{norm_num};have mJ:=Ca a eq (v:b) (1/10) (fb a c) iV (PZ eq aq) (P1 u bD);have mv:=Ce a (1/10) (fb a c) iV;have cQ:=P2 eq aq.le;have a1:=P3 eq aq.le;have ds:B (-(fb a c^2/4)*d6 a^2) ≤ B (-(1/1024:b)*w a (66/128)):=Z1.mpr (by nlinarith);exact(hb λ_ cf ↦ cf.2).trans (mJ.trans (mv.trans (by gcongr;unfold kh jj;exact bE (_P (aF cQ (by positivity)) (by ring)) (aF ds (by positivity)))))};{rw[show Y (λl:R (2*a+1) ↦ (v:b)∈bp (10:b) (r*a-10)∧f (eval a l v) ≤ fb a c)=0 by unfold Y;simp[bD]];exact aA (by norm_num) (Cf a c)}
lemma S3{a:d}(u:1000 ≤ a){c:b}(aq:0<c):Y (mV a c) ≤ 4*ry a c:=by let X:↥(is a) → R (2*a+1) → Prop:=λv l ↦ (v:b)∈bp (10:b) (r*a-10)∧f (eval a l v) ≤ fb a c;have jC:=kW X;have fY:=PN ((by omega):0<a);have p3:0 ≤ 4*jj a c:=(aA (by norm_num) (Cf a c));unfold ry;exact (_P (_Q (_B (∑_q:↥(is a),4*jj a c) (_Q jC (ce λv Zp ↦ S2 u aq v)) (by simp)) (bX fY p3)) (by norm_num;ring))
theorem S4(c:b)(aq:0<c):aa (λa:d ↦ Y (mV a c)) J (𝓝 0):=by apply en (Z0 λa ↦ iH _);{filter_upwards[Zi (1000:d)]with a u;exact S3 u aq};{simpa only[Y3]using(P4 c).const_mul 4}
def S5 (K : d) : (s K → Bool) ≃ Finset (s K) where
 toFun l := ed.filter fun n ↦ l n
 invFun x n := decide (n ∈ x)
 left_inv
  l := by
  funext n
  cases h : l n <;> simp [h]
 right_inv
  x := by
  ext n
  simp
def iW{K:d}(l:s K → Bool):d:=(ed.filter λn ↦ l n).card
lemma S6(K t:d):((ed.filter λl:s K → Bool ↦ iW l=t).card)=qG K t:=by have gh:eB {l:s K → Bool//iW l=t}=eB {x:Finset (s K)//x.card=t}:=(Fintype.card_congr ((S5 K).subtypeEquiv λl ↦ Iff.rfl));exact (_A ((ed.powersetCard t).card) (_A ((ed.filter λx:Finset (s K) ↦ x.card=t).card) (_O (_O (by rw[xl]) gh) (by rw[xl])) (by congr 1;ext x;simp)) (by simp))
lemma Ch(K:d)(l:s K → Bool):(∑n:s K,aM (l n))=2*(iW l:b)-K:=by rw[←Finset.sum_filter_add_sum_filter_not (s:=ed) (p:=λn:s K ↦ l n) (f:=λn ↦ aM (l n))];have aR:(∑n with l n,aM (l n))=(iW l:b):=by{unfold iW;exact (_A (∑_j∈ed.filter (λn:s K ↦ l n),(1:b)) (by apply bI rfl;intro n cE;simp only[qk,h1,ql]at cE;simp[aM,cE]) (by simp))};have dG:(∑n with¬l n,aM (l n))=-(((ed.filter λn:s K ↦ ¬l n).card:d):b):=by{exact (_A (∑_j∈ed.filter (λn:s K ↦ ¬l n),(-1:b)) (by apply bI rfl;intro n cE;simp only[qk,h1,ql]at cE;simp[aM,Bool.eq_false_of_not_eq_true cE]) (by simp))};rw[aR,dG];have cy:=Finset.card_filter_add_card_filter_not (s:=(ed:Finset (s K))) (p:=λn:s K ↦ l n);simp only[h3,g6]at cy;have YA:(iW l:b)+((ed.filter λn:s K ↦ ¬l n).card:b)=K:=by{unfold iW;exact_mod_cast cy};linarith
lemma S7(a:d)(l:R (2*a+1)):(∑n:s (2*a+2),aM (l n))=0↔iW l=a+1:=by rw[Ch];constructor;{intro h;have ej:(iW l:b)=a+1:=by{push_cast at h;linarith};exact_mod_cast ej};{intro h;rw[h];push_cast;ring}
lemma S8(m:d):(qG (2*m) m:b) ≤ (4:b)^m/O (m+1):=by (induction m with|zero=>norm_num|succ m bk=>have pz:(qG (2*(m+1)) (m+1):b)=(2*(2*m+1)/(m+1))*(qG (2*m) m:b):=by{(rw[Nat.cast_choose,Nat.cast_choose]<;>try linarith);norm_num[two_mul,Nat.factorial];(rw[div_mul_div_comm,div_eq_div_iff]<;>first|positivity|ring_nf);(try(rw[show 1+m*2=m*2+1 by ring,Nat.factorial_succ]));push_cast;ring};rw[pz,pow_succ'];refine og (aF bk (by positivity)) ?_;field_simp;norm_num;(nlinarith[a5 (O (m+1)-O (m+1+1)),sf (show(0:b) ≤ m+1 by positivity),sf (show(0:b) ≤ m+1+1 by positivity),e2 (m+1:b),e2 (m+1+1:b)]))
lemma S9(a:d):Y (λl:R (2*a+1) ↦ (∑n:s (2*a+2),aM (l n))=0)=(qG (2*(a+1)) (a+1):b)/4^(a+1):=by unfold Y;(rw[show(ed.filter λl:R (2*a+1) ↦ (∑n:s (2*a+2),aM (l n))=0)=ed.filter λl:s (2*a+2) → Bool ↦ iW l=a+1 by ext l;simp only[qk,h1,ql];exact S7 a l]);rw[S6];simp only[s0];push_cast;(rw[show 2*a+1+1=2*(a+1)by omega,show(2:b)^(2*(a+1))=4^(a+1)by(rw[show(4:b)=2^2 by norm_num,←sC])])
lemma Ci:aa (λa:d ↦ Y (λl:R (2*a+1) ↦ (∑n:s (2*a+2),aM (l n))=0)) J (𝓝 0):=by have bH:∀a:d,Y (λl:R (2*a+1) ↦ (∑n:s (2*a+2),aM (l n))=0) ≤ 1/O (a+2:b):=by{intro a;rw[S9];have vZ:=S8 (a+1);have cZ:(0:b)<4^(a+1):=by{positivity};apply(fm cZ).2;norm_num only[kr,nd]at vZ;have Ta:O ((a:b)+1+1)=O ((a:b)+2):=by{congr 1;ring};rw[Ta]at vZ;simpa[dR,dq,i6,dt]using vZ};have Tb:aa (λa:d ↦ O a/(a:b)) J (𝓝 0):=by{simpa[Real.sqrt_div_self]using tendsto_inv_atTop_nhds_zero_nat.sqrt};have Tc:aa (λa:d ↦ 1/O a) J (𝓝 0):=by{apply Tb.congr';filter_upwards[ba]with a u;have aV:(0:b)<a:=by{exact_mod_cast u};field_simp[(jT.2 aV).ne',aV.ne'];rw[fA aV.le]};have cm:aa (λa:d ↦ 1/O (a+2:b)) J (𝓝 0):=by{refine en (Z0 λa ↦ (by positivity)) ?_ Tc;filter_upwards[ba]with a u;have aV:(0:b)<a:=by{exact_mod_cast u};exact l7 (jT.2 aV) (sz ((by linarith):(a:b) ≤ (a:b)+2))};apply en (Z0 λa ↦ iH _) (Z0 bH) cm
def jN(K:d)(l:s K → Bool):s K → Bool:=λn ↦ if Even (n:d)then l n else ! l n
def Td (K : d) : (s K → Bool) ≃ (s K → Bool) where
 toFun := jN K
 invFun := jN K
 left_inv
  l := by
  funext n
  by_cases cE : Even (n : d) <;> simp [jN, cE]
 right_inv
  l := by
  funext n
  by_cases cE : Even (n : d) <;> simp [jN, cE]
lemma Te(K:d)(l:s K → Bool)(n:s K):aM (jN K l n)=(-1:b)^(n:d)*aM (l n):=by by_cases cE:Even (n:d);{rw[Even.neg_one_pow cE];simp[jN,cE]};{have Tf:Odd (n:d):=(Nat.even_or_odd (n:d)).resolve_left cE;rw[Odd.neg_one_pow Tf];simp[jN,cE,xy]}
def kj(a:d)(l:R (2*a+1)):b:=∑n:s (2*a+2),aM (jN (2*a+2) l n)
lemma Tg(a:d):Y (λl:R (2*a+1) ↦ kj a l=0)=Y (λl:R (2*a+1) ↦ (∑n:s (2*a+2),aM (l n))=0):=by have fY:(ed.filter λl:R (2*a+1) ↦ kj a l=0).card=(ed.filter λl:R (2*a+1) ↦ (∑n:s (2*a+2),aM (l n))=0).card:=by{rw[←xl,←xl];exact Fintype.card_congr ((Td (2*a+2)).subtypeEquiv (λl ↦ Iff.rfl))};unfold Y;rw[fY]
lemma Th:aa (λa:d ↦ Y (λl:R (2*a+1) ↦ kj a l=0)) J (𝓝 0):=by apply Ci.congr';exact Z0 λa ↦ (Tg a).symm
lemma Cj{K:d}(l:s K → Bool)(fp:(∑n:s K,aM (l n))≠0):1 ≤ |∑n:s K,aM (l n)|:=by let V:A:=2*(iW l:A)-K;have h7:((V:A):b)=∑n:s K,aM (l n):=by{dsimp[V];rw[Ch];push_cast;rfl};have c8:V≠0:=by{intro c8;apply fp;rw[←h7,c8];simp};have:=Int.one_le_abs c8;rw[←h7];exact_mod_cast this
lemma Tk(a:d)(l:R (2*a+1))(fp:kj a l≠0):1 ≤ |kj a l|:=(Cj (jN (2*a+2) l) fp)
lemma prefix_sum_lower (n : ℕ) (v : R (2*n)) : 1 ≤ |∑ i, aM (v i)| := by
  apply Cj
  rw [Ch]
  intro h
  have eq : 2 * (iW v : ℝ) = ((2*n+1 : ℕ) : ℝ) := sub_eq_zero.mp h
  have hn : 2 * iW v = 2*n+1 := by exact_mod_cast eq
  omega

lemma eval_at_one {k : ℕ} (v : R k) : eG v 1 = ((∑ i, aM (v i) : ℝ) : ℂ) := by
  unfold eG
  simp

lemma eval_at_neg_one {k : ℕ} (v : R k) :
    eG v (-1) = ((∑ i, aM (jN (k+1) v i) : ℝ) : ℂ) := by
  unfold eG
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Te]
  push_cast
  ring
lemma Tl(a:d)(l:R (2*a+1))(fp:(∑n:s (2*a+2),aM (l n))≠0):av (O (2*a+2:b)) ≤ f (eval a l 0):=by
  rw [rB, zero_div, norm_angularValue]
  simp only [Complex.ofReal_zero, Y5, Complex.exp_zero, eval_at_one, Complex.norm_real, Real.norm_eq_abs, ← one_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases model with ⟨active⟩
  cases active
  · exact prefix_sum_lower a (cA a l)
  · exact Cj l fp
lemma Tm(a:d)(u:0<a)(l:R (2*a+1))(fp:kj a l≠0):av (O (2*a+2:b)) ≤ f (eval a l (r*a)):=by
  rw [rB, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr u.ne'), norm_angularValue,
    Complex.exp_pi_mul_I, eval_at_neg_one, Complex.norm_real, Real.norm_eq_abs, ← one_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases model with ⟨active⟩
  cases active
  · exact prefix_sum_lower a (jN (2*a+1) (cA a l))
  · exact Tk a l fp
def lX(a:d)(l:R (2*a+1)):Prop:=(∑n:s (2*a+2),aM (l n))=0∨kj a l=0
lemma Tn:aa (λa:d ↦ Y (lX a)) J (𝓝 0):=by have bc:=Ci.add Th;apply en (Z0 λa ↦ iH _);{exact Z0 λa ↦ hE _ _};{simpa[lX]using bc}
lemma To(a:d)(l:R (2*a+1)):(eval a l 0).im=0:=by unfold eval;rw[oj,fW];simp[Pn]
lemma Tp(a:d)(l:R (2*a+1)):(aZ a l 0).re=0:=by unfold aZ;rw[la,dC];simp[Po]
lemma Ck(a:d)(u:0<a):(al (((((a+1:d):b):p)*(((r*(a:b):b):p)/(a:p)))*ab)).im=0:=by have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have Tq:(a:p)≠0:=by{exact_mod_cast c3};have e3:(((((a+1:d):b):p)*(((r*(a:b):b):p)/(a:p)))*ab)=(((((a+1:d):b)*r:b):p)*ab):=by{push_cast;field_simp[Tq]};rw[e3,Complex.exp_im];simp only[dC,fW,hy,iz,sk,sl,Y3,g7,gL,Y4];rw[Real.sin_nat_mul_pi];simp
lemma Tr(a:d)(u:0<a)(l:R (2*a+1)):(eval a l (r*a)).im=0:=by unfold eval;rw[oj,fW];simp only[hy,iz];rw[Pp a u];have fO:=Ck a u;change aL a*0+0*(gP a (cA a l) (r*a)).re+(((retainedSign (d0 a l)/O (2*a+2:b):b):p)*al (((((a+1:d):b):p)*(((r*(a:b):b):p)/(a:p)))*ab)).im=0;rw[fW,fO];simp
lemma Ts (a:d)(u:0<a)(l:R (2*a+1)):(aZ a l (r*a)).re=0:=by let C:p:=(retainedSign (d0 a l)/O (2*a+2:b):b);let v:p:=(((a+1:d):b):p)/(a:p);let V:p:=al (((((a+1:d):b):p)*(((r*(a:b):b):p)/(a:p)))*ab);have c8:V.im=0:=by{dsimp[V];exact Ck a u};have Tt:(v*ab).re=0:=by{simp[v,dC]};have Tu:(C*(v*ab)).re=0:=by{rw[dC,Tt];simp[C,v,fW]};have it:(C*(v*ab)*V).re=0:=by{rw[dC,Tu,c8];ring};unfold aZ;change(((aL a:b):p)*dJ a (cA a l) (r*a)+C*(v*ab)*V).re=0;rw[la,dC,Pq a u,it];simp
lemma Tv(a:d)(l:R (2*a+1))(e:b):f (eval a l 0) ≤ f (eval a l 0+(e:p)*aZ a l 0):=by have c8:=To a l;have ff:=Tp a l;rw[←eO (bg _) (bg _)];simp only[nf,gq,la,oj,dC,hy,iz,Y5,g7,fW];rw[c8,ff];nlinarith[a5 (e*(aZ a l 0).im)]
lemma Tw(a:d)(u:0<a)(l:R (2*a+1))(e:b):f (eval a l (r*a)) ≤ f (eval a l (r*a)+(e:p)*aZ a l (r*a)):=by have c8:=Tr a u l;have ff:=Ts a u l;rw[←eO (bg _) (bg _)];simp only[nf,gq,la,oj,dC,hy,iz,Y5,g7,fW];rw[c8,ff];nlinarith[a5 (e*(aZ a l (r*a)).im)]
lemma Tx(a:d)(u:0<a)(l:R (2*a+1))(cq:¬iu 0 a l)(fp:(∑n:s (2*a+2),aM (l n))≠0)(e:b)(aR:e∈bp (0:b) (r*a)):av (O (2*a+2:b)) ≤ f (eval a l e)+dL 0 a*e^2:=by let ae:p:=eval a l 0+(e:p)*aZ a l 0;have Ty:(0:b)∈bp (-(r*a)) (r*a):=by{have bd:0 ≤ r*(a:b):=aA ct.le (cu a);exact⟨(by linarith),bd⟩};have v0:e∈bp (-(r*a)) (r*a):=by{have bd:0 ≤ r*(a:b):=aA ct.le (cu a);exact⟨(by linarith[aR.1]),aR.2⟩};have v1:=BN 0 a u l cq 0 e Ty v0;have n0:f (eval a l 0) ≤ f ae:=Tv a l e;have gN:f ae ≤ f (eval a l e)+f (eval a l e-ae):=by{have dE:ae=eval a l e-(eval a l e-ae):=by{abel};exact (_O (co norm dE) (gb _ _))};exact (_Q (_Q (_Q (Tl a l fp) n0) gN) (by dsimp[ae];simpa using add_le_add_left v1 (f (eval a l e))))
lemma Tz(a:d)(u:0<a)(l:R (2*a+1))(cq:¬iu 0 a l)(fp:kj a l≠0)(e:b)(aR:e∈bp (0:b) (r*a)):av (O (2*a+2:b)) ≤ f (eval a l e)+dL 0 a*(r*a-e)^2:=by let j:b:=r*a;let ae:p:=eval a l j+((e-j:b):p)*aZ a l j;have sQ:j∈bp (-(r*a)) (r*a):=by{dsimp[j];have bd:0 ≤ r*(a:b):=aA ct.le (cu a);exact⟨(by linarith),ez⟩};have v0:e∈bp (-(r*a)) (r*a):=by{have bd:0 ≤ r*(a:b):=aA ct.le (cu a);exact⟨(by linarith[aR.1]),aR.2⟩};have v1:=BN 0 a u l cq j e sQ v0;have n0:f (eval a l j) ≤ f ae:=by{dsimp[ae,j];exact Tw a u l (e-r*a)};have gN:f ae ≤ f (eval a l e)+f (eval a l e-ae):=by{have dE:ae=eval a l e-(eval a l e-ae):=by{abel};exact (_O (co norm dE) (gb _ _))};exact (_Q (_Q (_Q (by dsimp[j];exact Tm a u l fp) n0) gN) (by have eH:(e-j)^2=(r*a-e)^2:=by{dsimp[j];ring};rw[←eH];dsimp[ae];simpa using add_le_add_left v1 (f (eval a l e))))
lemma TA:∀ᶠa:d in J,dL 0 a ≤ 2*T.b3 a:=by have bt:T.hU 0 ≤ 1/8:=by{have YB:=T.NF 0;unfold T.hU;linarith};have it:=rM.eventually (b1 ((by norm_num):(0:b)<1));filter_upwards[ba,it]with a u Zf;have lS:(1:b) ≤ a:=by{exact_mod_cast u};have nO:T.go 0 a ≤ T.mF a:=by{unfold T.go T.mF T.w;exact op lS bt};have YC:T.dL 0 a ≤ T.b3 a:=by{unfold T.dL T.b3;gcongr};have YD:(1:b) ≤ T.b3 a:=by{unfold T.b3 T.mF T.w;have cZ:(1:b) ≤ (a:b)^(1/8:b):=or lS (by norm_num);exact cZ.trans (l4 (aA (aA (by norm_num) (e2 _)) (by unfold ac;positivity)))};unfold dL;nlinarith
lemma TB:aa (λa:d ↦ T.b3 a*dM a^2*O (2*a+2:b)) J (𝓝 0):=by have cQ:aa (λa:d ↦ av (aL a)) J (𝓝 1):=by{simpa using rz.inv₀ ((by norm_num):(1:b)≠0)};have cJ:=T.Pw.mul cQ;simp only[Y5]at cJ;apply cJ.congr';filter_upwards[ba]with a u;have TC:O (2*a+1:b)≠0:=by{positivity};have TD:O (2*a+2:b)≠0:=by{positivity};unfold aL;field_simp
lemma TE:aa (λa:d ↦ dL 0 a*dM a^2*O (2*a+2:b)) J (𝓝 0):=by have bH:=TB.const_mul 2;simp only[Y3]at bH;refine en ?_ ?_ bH;{exact Z0 λa ↦ aA (aA (rL 0 a) (a5 _)) (e2 _)};{filter_upwards[TA]with a u;have a0:0 ≤ dM a^2:=a5 _;have aH:0 ≤ O (2*a+2:b):=e2 _;exact (_B ((2*T.b3 a)*dM a^2*O (2*a+2:b)) (by gcongr) (by ring))}
lemma TF:aa (λa:d ↦ O (2*a+2:b)/(a:b)) J (𝓝 0):=by have cQ:aa (λa:d ↦ av (aL a)) J (𝓝 1):=by{simpa using rz.inv₀ ((by norm_num):(1:b)≠0)};have cJ:=T.tb.mul cQ;simp only[Y5]at cJ;apply cJ.congr';filter_upwards[ba]with a u;have c3:(a:b)≠0:=by{exact_mod_cast u.ne'};have TC:O (2*a+1:b)≠0:=by{positivity};have TD:O (2*a+2:b)≠0:=by{positivity};unfold aL;field_simp
lemma TG(c:b):aa (λa:d ↦ (c/a+dL 0 a*dM a^2)*O (2*a+2:b)) J (𝓝 0):=by have dl:=TF.const_mul c;have eE:=TE;have bc:=dl.add eE;have k0:aa (λa:d ↦ c*(O (2*a+2:b)/a)+dL 0 a*dM a^2*O (2*a+2:b)) J (𝓝 0):=by{simpa using bc};apply k0.congr';filter_upwards[ba]with a u;have aV:(a:b)≠0:=by{exact_mod_cast u.ne'};field_simp[aV]
lemma TH(c:b):∀ᶠa:d in J,c/a+dL 0 a*dM a^2<av (O (2*a+2:b)):=by have dH:=(TG c).eventually (b1 ((by norm_num):(0:b)<1));filter_upwards[ba,dH]with a u Vt;have bG:0<O (2*a+2:b):=by{positivity};rw[inv_eq_one_div,wH bG];simpa[dq]using Vt
lemma TI(c:b):∀ᶠa:d in J,∀l:R (2*a+1),¬iu 0 a l → ¬lX a l → ∀e∈bp (0:b) (r*a),f (eval a l e) ≤ c/a → dM a<e∧dM a<r*a-e:=by filter_upwards[ba,TH c]with a u hN;intro l cq sa e aR bN;have Cl:=not_or.mp sa;have dy:0 ≤ dL 0 a:=rL 0 a;have a0:0 ≤ dM a:=by{unfold dM;exact bj a _};constructor;{by_contra fw;have v2:e ≤ dM a:=qv fw;have d1:0 ≤ e:=aR.1;have nQ:e^2 ≤ dM a^2:=(eO d1 a0).2 v2;have c4:=Tx a u l cq Cl.1 e aR;have bH:f (eval a l e)+dL 0 a*e^2 ≤ c/a+dL 0 a*dM a^2:=bE bN (aF nQ dy);exact(ld (c4.trans bH)) hN};{by_contra fw;have v2:r*a-e ≤ dM a:=qv fw;have d1:0 ≤ r*a-e:=Y9.mpr aR.2;have nQ:(r*a-e)^2 ≤ dM a^2:=(eO d1 a0).2 v2;have c4:=Tz a u l cq Cl.2 e aR;have bH:f (eval a l e)+dL 0 a*(r*a-e)^2 ≤ c/a+dL 0 a*dM a^2:=bE bN (aF nQ dy);exact(ld (c4.trans bH)) hN}
def lY(a:d)(c:b)(l:R (2*a+1)):Prop:=∃e∈bp (0:b) (r*a),f (eval a l e)=minimum a l∧minimum a l ≤ c/a∧¬bz a (4*am a) e
lemma TJ:∀ᶠa:d in J,∀l:R (2*a+1),¬gC a (aK a) l → ∀e∈i9 (-(r*a)) (r*a),f (aZ a l e) ≤ 2*aK a:=by have hN:∀ᶠa:d in J,2*b3 a*ac a<1:=by{have h:=rO.const_mul 2;have mw:aa (λa:d ↦ 2*b3 a*ac a) J (𝓝 0):=by{convert h using 1<;>ring_nf};exact mw.eventually (b1 (by norm_num))};have nO:∀ᶠa:d in J,1<aK a:=A0.eventually (Zj 1);filter_upwards[ba,hN,nO]with a u Vu Zg;intro l dD e aR;rcases uR a u e aR with⟨g,hdiff0,f1⟩;have aP:f (aZ a l (ay a g))<aK a:=(gM λqd ↦ dD ⟨g,qd⟩);have gh:=vG a l (ay a g) e;have Cb:f (aZ a l e-aZ a l (ay a g))<1:=by{exact (_U (_B (b3 a*(2*ac a)) (_S gh (by rw[bv hdiff0];exact lg f1 ((mN a).lt_of_ne' (by intro et;have B6:0<O (2*a+1:b):=by{positivity};unfold b3 at et;nlinarith[rK a])))) (by ring)) Vu)};have gN:f (aZ a l e) ≤ f (aZ a l (ay a g))+f (aZ a l e-aZ a l (ay a g)):=by{have dE:aZ a l e=aZ a l (ay a g)+(aZ a l e-aZ a l (ay a g)):=by{abel};exact (_O (co norm dE) (eA _ _))};exact((_U (_S gN (l6 aP Cb)) (by linarith))).le
lemma Cm(a:d)(l:R (2*a+1))(bB j q:b)(cL:j ≤ q)(dD:∀x∈bp j q,f (aZ a l x) ≤ bB):f (eval a l q-eval a l j) ≤ bB*(q-j):=(h5 (λx _iv ↦ (nW a l x).hasDerivWithinAt) (λx aH ↦ dD x ⟨aH.1,aH.2.le⟩) q (Zm.mpr cL))
lemma Cn{a:d}(u:0<a)(l:R (2*a+1))(mW:∀x∈i9 (-(r*a)) (r*a),f (aZ a l x) ≤ 2*aK a)(c e v aD:b)(_iZ:e∈bp (0:b) (r*a))(gt:0 ≤ v)(l2:v ≤ e)(lZ:e<r*a)(dw:e-v<aD)(_Up:0 ≤ aD)(bN:f (eval a l e) ≤ c/a):f (eval a l v) ≤ c/a+2*aK a*aD:=by have v3:∀x∈bp v e,x∈i9 (-(r*a)) (r*a):=by{intro x aH;have aV:(0:b)<a:=by{exact_mod_cast u};have bd:0<r*(a:b):=ec ct aV;exact⟨(le_of_lt (neg_lt_zero.mpr bd)).trans (gt.trans aH.1),aH.2.trans_lt lZ⟩};have f1:=Cm a l (2*aK a) v e l2 (λx aH ↦ mW x (v3 x aH));have gN:f (eval a l v) ≤ f (eval a l e)+f (eval a l e-eval a l v):=by{have dE:eval a l v=eval a l e-(eval a l e-eval a l v):=by{abel};exact (_O (co norm dE) (gb _ _))};have jm:0 ≤ 2*aK a:=aA (by norm_num) (jJ a);exact (_Q (_Q gN (bE bN f1)) (by simpa using add_le_add_left (aF dw.le jm) (c/a)))
lemma TK{a:d}(u:0<a)(l:R (2*a+1))(mW:∀x∈i9 (-(r*a)) (r*a),f (aZ a l x) ≤ 2*aK a)(c e v aD:b)(aR:e∈bp (0:b) (r*a))(mY:e ≤ v)(v6:v<r*a)(dw:v-e<aD)(_Up:0 ≤ aD)(bN:f (eval a l e) ≤ c/a):f (eval a l v) ≤ c/a+2*aK a*aD:=by have v3:∀x∈bp e v,x∈i9 (-(r*a)) (r*a):=by{intro x aH;have aV:(0:b)<a:=by{exact_mod_cast u};have bd:0<r*(a:b):=ec ct aV;exact⟨(le_of_lt (neg_lt_zero.mpr bd)).trans (aR.1.trans aH.1),aH.2.trans_lt v6⟩};have f1:=Cm a l (2*aK a) e v mY (λx aH ↦ mW x (v3 x aH));have gN:f (eval a l v) ≤ f (eval a l e)+f (eval a l v-eval a l e):=by{have dE:eval a l v=eval a l e+(eval a l v-eval a l e):=by{abel};exact (_O (co norm dE) (eA _ _))};have jm:0 ≤ 2*aK a:=aA (by norm_num) (jJ a);exact (_Q (_Q gN (bE bN f1)) (by simpa using add_le_add_left (aF dw.le jm) (c/a)))
lemma TL(c:b):∀ᶠa:d in J,∀l:R (2*a+1),lY a c l → mT a c l∨mU a c l∨mV a c l∨iu 0 a l∨lX a l∨gC a (aK a) l:=by filter_upwards[ba,TI c,TJ,T.P5,T.P6]with a u hawayN hglobalN hshell f6 l g1;by_cases hacc:iu 0 a l;{exact Or.inr (Or.inr (Or.inr (Or.inl hacc)))};by_cases sa:lX a l;{exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl sa))))};by_cases hj:gC a (aK a) l;{exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hj))))};rcases g1 with⟨e,aR,ix,bN,Vv⟩;have r0:f (eval a l e) ≤ c/a:=by{rw[ix];exact bN};have v4:=hawayN l hacc sa e aR r0;have mW:=hglobalN l hj;have lZ:e<r*a:=by{have YE:0<dM a:=by{unfold dM;exact cn u _};linarith[v4.2]};by_cases fs:e ≤ 11;{rcases Bg u v4.1.le (fs.trans_lt hshell)with⟨S,jr,o,aC,l2,dw,hql⟩;have gt:0 ≤ cP a S o:=(nR u S).le.trans hql;have v5:cP a S o∈bp (0:b) 11:=⟨gt,l2.trans fs⟩;have kJ:=Cn u l mW c e (cP a S o) (eN a S) aR gt l2 lZ dw (lR u S).le r0;exact Or.inl ⟨⟨S,jr⟩,⟨o,aC⟩,v5,(by simpa only[dp]using kJ)⟩};have YF:11<e:=gM fs;let K:b:=r*a-e;by_cases gQ:K ≤ 11;{rcases Bg u v4.2.le (gQ.trans_lt hshell)with⟨S,jr,o,aC,hqd,dw,hql⟩;let mX:b:=cP a S o;let v:b:=r*a-mX;have x4:0 ≤ mX:=(nR u S).le.trans hql;have TM:mX∈bp (0:b) 11:=⟨x4,hqd.trans gQ⟩;have mY:e ≤ v:=by{dsimp[v,mX,K]at*;linarith};have v6:v<r*a:=by{have YG:0< mX:=(nR u S).trans_le hql;dsimp[v];linarith};have TN:v-e<eN a S:=by{dsimp[v,mX,K]at*;linarith};have kJ:=TK u l mW c e v (eN a S) aR mY v6 TN (lR u S).le r0;exact Or.inr (Or.inl ⟨⟨S,jr⟩,⟨o,aC⟩,TM,(by simpa only[v,mX,dp]using kJ)⟩)};have TO:11<K:=gM gQ;rcases PD u aR Vv with⟨v,hqmem,l2,dw⟩;have hi:10 ≤ v:=by{have YH:e-v<1:=dw.trans f6;linarith};have kL:v ≤ r*a-10:=by{dsimp[K]at TO;linarith};have v5:v∈bp (10:b) (r*a-10):=⟨hi,kL⟩;have kJ:=Cn u l mW c e v (fx a) aR ((by linarith):0 ≤ v) l2 lZ dw (nT u).le r0;exact Or.inr (Or.inr (Or.inl ⟨⟨v,hqmem⟩,v5,(by simpa only[fb]using kJ)⟩))
theorem TP(c:b):∀ᶠa:d in J,Y (lY a c) ≤ Y (mT a c)+Y (mU a c)+Y (mV a c)+Y (iu 0 a)+Y (lX a)+Y (gC a (aK a)):=by filter_upwards[TL c]with a gR;let E:R (2*a+1) → Prop:=mT a c;let z:R (2*a+1) → Prop:=mU a c;let N:R (2*a+1) → Prop:=mV a c;let aU:R (2*a+1) → Prop:=iu 0 a;let aw:R (2*a+1) → Prop:=lX a;let b2:R (2*a+1) → Prop:=gC a (aK a);have hO:Y (lY a c) ≤ Y (λl ↦ E l∨z l∨N l∨aU l∨aw l∨b2 l):=by{apply hb;intro l cf;simpa only[E,z,N,aU,aw,b2]using gR l cf};exact (_B (Y E+(Y z+(Y N+(Y aU+(Y aw+Y b2))))) (_C (Y E+(Y z+(Y N+(Y aU+Y (λl ↦ aw l∨b2 l))))) (_C (Y E+(Y z+(Y N+Y (λl ↦ aU l∨aw l∨b2 l)))) (_C (Y E+(Y z+Y (λl ↦ N l∨aU l∨aw l∨b2 l))) (_C (Y E+Y (λl ↦ z l∨N l∨aU l∨aw l∨b2 l)) (_Q hO (hE _ _)) (by gcongr;exact hE _ _)) (by gcongr;exact hE _ _)) (by gcongr;exact hE _ _)) (by gcongr;exact hE _ _)) (by simp only[E,z,N,aU,aw,b2];ring))
lemma TQ:aa (λa:d ↦ Y (iu 0 a)) J (𝓝 0):=by simpa using Rf 0 0
theorem TR(c:b)(aq:0<c):aa (λa:d ↦ Y (lY a c)) J (𝓝 0):=by have bc:=(((((S0 c aq).add (S1 c aq)).add (S4 c aq)).add TQ).add Tn).add B8;have k0:aa (λa:d ↦ Y (mT a c)+Y (mU a c)+Y (mV a c)+Y (iu 0 a)+Y (lX a)+Y (gC a (aK a))) J (𝓝 0):=by{simpa using bc};apply en (Z0 λa ↦ iH _);{exact TP c};{exact k0}
end Odd
end T
end
section
open scoped BigOperators ENNReal NNReal Topology Real
open MeasureTheory Filter Set
namespace T
open Finset
namespace Odd
end Odd
end T
end
section
open scoped BigOperators Topology ComplexConjugate RealInnerProductSpace
namespace T
open Filter Finset Set MeasureTheory
namespace Odd
def Co(c:b)(t:d):b:=256*r^2*(c+1+2*r*(2*(1/(t+1:b))))^2*(2*(2*(1/(t+1:b))))^2
lemma TW(c:b):aa (Co c) J (𝓝 0):=by change aa (λt:d ↦ 256*r^2*(c+1+2*r*(2*(1/(t+1:b))))^2*(2*(2*(1/(t+1:b))))^2) J (𝓝 0);have ck:aa (λt:d ↦ (1:b)/(t+1:b)) J (𝓝 0):=VY;have d3:aa (λt:d ↦ c+1+2*r*(2*(1/(t+1:b)))) J (𝓝 (c+1)):=by{simpa only[Y3,gL]using(tendsto_const_nhds.add (tendsto_const_nhds.mul (ck.const_mul 2)))};have eJ:aa (λt:d ↦ 2*(2*(1/(t+1:b)))) J (𝓝 0):=by{simpa only[Y3]using(ck.const_mul 2).const_mul 2};have h:=((d3.pow 2).const_mul (256*r^2)).mul (eJ.pow 2);have et:256*r^2*(c+1)^2*(0:b)^2=0:=by{ring};rw[et]at h;simpa only[jv]using h
end Odd
end T
end
open Filter Real Finset
namespace OMA
end OMA
namespace OMA
def Cq : Bool ≃ ℤˣ where
 toFun o := if o then 1 else -1
 invFun c := decide (c = 1)
 left_inv o := by cases o <;> norm_num
 right_inv c := by rcases Int.units_eq_one_or c with rfl | rfl <;> norm_num
def mZ(a:d):T.R a≃(s (a+1) → ℤˣ):=Equiv.piCongrRight λ_ ↦ Cq
lemma T1(a:d)(U:T.R a)(V:p):Erdos525.eval (mZ a U) V=T.eG U V:=by unfold Erdos525.eval T.eG;apply bI rfl;intro n _;cases h:U n<;>simp[mZ,Cq,T.aM,h]
lemma m_coeffEquiv(a:d)(U:T.R a):Erdos525.m (mZ a U)=T.ky U:=by unfold Erdos525.m T.ky T.oF;simp only[T1,T.iG]
lemma prob_coeffEquiv(a:d)(X:(s (a+1) → ℤˣ) → Prop):Erdos525.prob a X=T.Y (λU ↦ X (mZ a U)):=by (classical unfold Erdos525.prob T.Y;simp only[T.s0,k8,k9];congr 2;exact Finset.card_nbij (mZ a).symm (by intro U gB;simpa using gB) (by intro j bF q cY cL;exact(mZ a).symm.injective cL) (by intro U gB;exact⟨mZ a U,(by simpa using gB),(by simp)⟩))
end OMA
open scoped BigOperators Topology
open Filter Real Finset T
namespace OMA
lemma T2{a2:Type*}[b9 a2][Y2 a2](X:a2 → Prop):Y (λj ↦ ¬X j)=1-Y X:=by have Cd:Y (λ_:a2 ↦ True)=1:=by{(classical simp[Y,Fintype.card_ne_zero])};simpa only[ql,Cd]using Nh (λ_ ↦ True) X (λ_ _ ↦ trivial)
end OMA
namespace OMA.r1
open Filter Real Finset T
lemma Uc(c:b)(aq:0<c):∀ᶠa:d in J,1-T.Odd.ex a c ≤ ((216/r)*T.f8+3)*c:=by
  obtain ⟨t,hkl⟩:=((T.Odd.TW c).eventually (b1 aq)).exists
  let ae:b:=2*(1/(t+1:b))
  have fi:0<ae:=by dsimp[ae];positivity
  have g1:=(T.Odd.TR c aq).eventually (b1 aq)
  have eo:=T.Odd.RU c ae aq.le fi
  have sq:=T.Odd.SQ c (ae/2) aq (iE fi)
  have er:=((T.Odd.Sn.const_mul (648*r^2*(3*c))).add T.Odd.B8).eventually (b1 (by simpa using aq))
  filter_upwards[ba,g1,eo,sq,er]with a u Zk Vw Zs Ze
  have YK:Y (T.Odd.mP a c ae)<c:=Vw.trans_lt (by simpa[T.Odd.Co,ae]using hkl)
  have bN:Y (λl:R (2*a+1) ↦ T.Odd.minimum a l ≤ c/a) ≤ Y (T.Odd.lY a c)+(Y (T.Odd.mP a c ae)+Y (T.Odd.mS a c (ae/2))):=by
    refine(hb (aT:=λl ↦ T.Odd.lY a c l∨T.Odd.mP a c ae l∨T.Odd.mS a c (ae/2) l) ?_).trans ((hE _ _).trans (bE ez (hE _ _)))
    intro l cf;rcases T.Odd.Rk a u l with⟨e,aR,ix⟩
    by_cases a1:bz a (4*am a) e
    · by_cases hlt:f (T.Odd.aZ a l e)<ae
      · exact Or.inr (Or.inl ⟨e,aR,ix,cf,a1,hlt⟩)
      · exact Or.inr (Or.inr ⟨e,aR,ix,cf,a1,by linarith[qv hlt]⟩)
    · exact Or.inl ⟨e,aR,ix,cf,a1⟩
  have uP:Y (λl:R (2*a+1) ↦ T.Odd.minimum a l ≤ c/a)=1-T.Odd.ex a c:=by
    simpa only[not_lt,T.Odd.ex]using OMA.T2 (λl:R (2*a+1) ↦ c/a<T.Odd.minimum a l)
  rw[uP]at bN;have:(72/r)*(3*c)*f8=(216/r*f8)*c:=by{ring};linarith
end OMA.r1
open Filter Real Finset T in
theorem OMA.solution : type_of% @Erdos525.erdos_525.variants.konyagin_schlag := by
  let C := (216 / r) * T.f8 + 3
  refine ⟨C, fun ε hε ↦ ?_⟩
  have bound (last : OMA.LastTerm ()) :
      ∀ᶠ n : ℕ in atTop, 1 - @T.Odd.ex () last n ε ≤ C * ε :=
    @OMA.r1.Uc () last ε hε
  have comparison (n k : ℕ) (hn : 0 < n) (hk : 2*n ≤ k) :
      ε / √k ≤ √(2*n+2 : ℝ) * (ε / n) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
    have hs : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (hn'.trans_le hk')
    have hp : (n : ℝ) ≤ √(2*n+2 : ℝ) * √(k : ℝ) := calc
      (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn'.le).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hk')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply (div_le_iff₀ hs).2
    rw [mul_comm _ (ε / n), mul_assoc]
    exact (div_mul_cancel₀ ε hn'.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hp (div_nonneg hε.le hn'.le))
  let event (k : ℕ) (v : R k) := ky v ≤ ε / √k
  have publicProb (k : ℕ) : Erdos525.prob k (fun f ↦ Erdos525.m f ≤ ε / √k) = Y (event k) := by
    simp only [OMA.prob_coeffEquiv, OMA.m_coeffEquiv, event]
  have pushBound (last : OMA.LastTerm ()) (n : ℕ) (hn : 0 < n) :
      Y (fun l : R (2*n+1) ↦ event (@T.Odd.selected () last n l).1 (@T.Odd.selected () last n l).2) ≤
        1 - @T.Odd.ex () last n ε := by
    unfold T.Odd.ex
    rw [← OMA.T2]
    apply T.hb
    intro l hl
    change ¬ ε / n < ky (@T.Odd.selected () last n l).2 / √(2*n+2 : ℝ)
    apply not_lt.mpr
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm]
    exact hl.trans (comparison n _ hn (by cases last with | mk active =>
                                            cases active <;> simp [T.Odd.selected]))
  have evenBound : ∀ᶠ n : ℕ in atTop, Y (event (2*n)) ≤ C*ε := by
    filter_upwards [Nat.eventually_pos, bound ⟨false⟩] with n hn h
    have hp := pushBound ⟨false⟩ n hn
    change Y (fun l : R (2*n+1) ↦ event (2*n) (T.Odd.cA n l)) ≤ _ at hp
    rw [T.Odd.vy] at hp
    simpa only [T.Odd.Bt, add_self_div_two] using hp.trans h
  have oddBound : ∀ᶠ n : ℕ in atTop, Y (event (2*n+1)) ≤ C*ε := by
    filter_upwards [Nat.eventually_pos, bound ⟨true⟩] with n hn h
    exact (pushBound ⟨true⟩ n hn).trans h
  obtain ⟨Ne, he⟩ := eventually_atTop.mp evenBound
  obtain ⟨No, ho⟩ := eventually_atTop.mp oddBound
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop
    (x := (0 : ℝ)) (fun n ↦ by unfold Erdos525.prob; positivity))
  refine eventually_atTop.mpr ⟨2 * max Ne No + 1, fun k hk ↦ ?_⟩
  rw [publicProb]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact he n (by omega)
  · exact ho n (by omega)
end
