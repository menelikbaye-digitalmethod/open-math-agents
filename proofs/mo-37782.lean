import OMAStatements.S_mo_37782
import Mathlib

-- Problem: mo-37782
-- Credit: @apullin
-- Adapted from OpenAI, The strong thin tree conjecture (2026), Apache-2.0.
-- https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a
noncomputable section
open Algebra renaming algebraMap->LC
open Bool renaming false_eq_true->MM,true->PV,false->SM
open CFC renaming sqrt->Ky,sqrt_mul_sqrt_self->Mb,sqrt_nonneg->Md
open Classical renaming choose_spec->Ni,choose->Ox,choice->VV
open Complex renaming I->Nm,ofReal_re->Oe,ofReal_im->Pt,ofReal_zero->PQ,ofReal_div->Qe,mul_im->Qy,continuous_im->QW,exp_pi_div_two_mul_I->RI,add_im->Sh,ofReal_pow->Si,exp->Ui,exp_nat_mul->UJ,nonneg_iff->Ve,I_re->Vt,div_im->WM,exp_im->WN,sub_im->WO,I_im->Xm
open Continuous renaming subtype_mk->QX
open Dist renaming dist->Vf
open EuclideanSpace renaming proj->MA,single->Nj,real_norm_sq_eq->Rd,norm_sq_eq->SA
open False renaming elim->Sj
open Filter renaming eventually_gt_atTop->Lu,Tendsto->Lx,eventually_ge_atTop->Mg,atTop->Mh,eventually_all->Vr
open Filter.Eventually renaming of_forall->PR
open Fin renaming rev_lt_rev->WQ,ext->Xo
open Finset renaming mem_filter->JW,univ->Ka,mem_univ->Ki,mem_image->Ko,disjoint_left->Kp,sum_le_sum->Kq,sum_congr->Ks,ssubset_iff_subset_ne->Kz,mem_sdiff->KA,filter_subset->KE,mem_singleton->KF,card_le_card->KG,mem_inter->KH,mem_of_mem_erase->KJ,mem_biUnion->KK,sum_add_distrib->KP,mem_insert->KQ,mem_union->KT,sum_nonneg->KW,sum_le_sum_of_subset_of_nonneg->KY,sum_sub_distrib->Lf,mul_sum->Lh,sdiff_subset->Lw,card_pos->Ly,nonempty_iff_ne_empty->LB,mem_erase->LF,sum_const->LG,sum_filter->LP,erase_subset->LS,sum_coe_sort->LY,card_univ->Mf,subset_univ->Mo,card_union_of_disjoint->Mu,sum_mul_sq_le_sq_mul_sq->Mv,not_nonempty_iff_eq_empty->MU,mem_union_left->MV,mem_insert_of_mem->Nd,disjoint_of_subset_right->Nf,card_insert_of_notMem->Ng,disjoint_of_subset_left->Nn,mem_singleton_self->No,strongInductionOn->Nu,card_eq_sum_ones->Nz,sum_comm->NA,mem_union_right->NH,induction_on->NM,sum_erase_add->NP,singleton_nonempty->NS,sum_eq_zero->Oc,disjoint_iff_inter_eq_empty->Om,exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum->On,card_filter_add_card_filter_not->Os,sum_mul->Ot,card_image_le->Oy,prod_ne_zero_iff->Oz,smul_sum->OI,card_sdiff_add_card_eq_card->OJ,card_erase_of_mem->OM,sum_filter_add_sum_filter_not->ON,empty_subset->OP,mem_powerset->OQ,card_biUnion_le->Pd,inter_subset_right->Pe,exists_max_image->Pj,sum_insert->Pk,erase_ssubset->Po,subset_union_left->Pu,singleton_subset_iff->Pz,eq_of_subset_of_card_le->PK,mem_range->PL,sum_eq_sum_iff_of_le->PS,inter_subset_left->PU,sum_div->PW,sum_fiberwise_of_maps_to->PX,card_biUnion->Qf,mem_image_of_mem->Qn,filter_subset_filter->Qx,card_le_card_of_injective->QB,card_singleton->QC,mem_insert_self->QT,not_disjoint_iff_nonempty_inter->QU,sum_eq_single->QV,card_le_univ->QY,mul_prod_erase->QZ,sum_pos_iff_of_nonneg->Ra,sum_image->Re,sum_union->Rf,abs_sum_le_sum_abs->Rn,add_sum_erase->Ru,exists_mem_ne->Rv,single_le_sum->Rw,eq_empty_of_forall_notMem->RH,disjoint_union_left->RM,nodup_toList->RO,sum_smul->RP,mem_product->RR,sum_eq_single_of_mem->RS,union_subset->RT,sum_empty->Sd,eq_empty_iff_forall_notMem->Sk,range->Sl,sdiff_nonempty->Sm,subset_union_right->Sn,univ_nonempty->Sy,card_empty->SB,sum_eq_zero_iff_of_nonneg->SC,biUnion_subset->Tk,card_image_of_injective->Tm,exists_min_image->Tn,sum_apply->To,card_eq_one->TD,card_lt_card->TH,strongInduction->TI,ne_of_mem_erase->TY,card_le_card_of_injOn->Uc,coe_insert->Ud,eq_univ_of_forall->Ug,disjoint_empty_left->UK,insert_erase->UL,prod_eq_zero->UM,sum_ite_eq'->Vg,sum_subset->Vs,card_eq_zero->Vv,sum_nonpos->Vw,univ_inter->Vx,coe_erase->VW,piecewise->VX,union_empty->Wk,mem_map->WH
open Finset.Subset renaming refl->LO,antisymm->Pc
open Finsupp renaming mem_span_image_iff_linearCombination->MP,linearCombination->Nh,mem_supported->Pp,lhom_ext'->Pv,mem_support_iff->Qo,finsetSum_apply->Tp,supported->Vy
open Fintype renaming card->Kl,card_fin->Ld,equivFin->MQ,sum_sum_type->Nx,card_pos->OA,sum_prod_type->Pq,sum_bool->PM,sum_option->Vh,sum_sigma->Vz
open Function renaming update->Kj,update_of_ne->Ku,update_self->Mr,Injective->MN,comp_apply->MZ,comp_def->Of,update_eq_self->Qp,update_apply->Ue
open HasFDerivAt renaming fun_sum->UN
open Inner renaming inner->Wl
open Insert renaming insert->MT
open Int renaming emod_nonneg->TZ,lt_floor_add_one->Uj,floor_le->Xq
open IsAlgClosed renaming splits->OR
open LinearMap renaming proj->Lj,trace->Ls,trace_eq_sum_inner->LH,range->Od,ext_ring->OS,adjoint_inner_right->Pf,trace_comp_comm'->PA,ker->Ta,id->TK,sum_apply->UO
open List renaming pairwise_cons->Qi,nodup_cons->Ua,mem_cons_of_mem->Uk,map_cons->UY,pairwise_ofFn->Vi,sum_cons->WZ
open Matrix renaming vecMulVec->JZ,isUnit_iff_isUnit_det->KM,sum_apply->KV,smul_apply->KX,map_apply->KZ,posSemidef_sum->Lg,det->Lk,posSemidef_vecMulVec_self_star->Lv,blockDiagonal->LI,ext->Mi,posSemidef_conjTranspose_mul_self->My,mul_nonsing_inv->ME,diagonal->MO,of->Na,add_apply->Np,conjTranspose_eq_transpose_of_trivial->Nq,mul_assoc->Nr,nonneg_iff_posSemidef->NI,one_mulVec->NL,trace_smul->Ob,blockDiag->OC,mulVec_mulVec->OD,dotProduct_mulVec->OK,mulVec_injective_iff_isUnit->OL,trace_mul_cycle->OT,smul_mulVec->Pa,le_iff->Pl,nonsing_inv_mul->Py,detRowAlternating->PY,posSemidef_self_mul_conjTranspose->Qw,det_mul->QD,isHermitian_iff_isSymm->QE,sub_mulVec->Ro,vecMulVec_mulVec->Se,vecMul_transpose->Sf,blockDiagonal_apply->So,sum_mulVec->Sz,trace_vecMulVec->SD,vecMulVec_apply->SE,transpose_mul->Tb,one_apply->Tr,blockDiag_apply->TL,inv_eq_left_inv->TM,charpoly_monic->Uf,mul_diagonal->Uh,mul_vecMulVec->Ul,mulVec_transpose->UC,det_diagonal->UP,vecMulVec_mul->VU,sub_apply->VY,trace_sum->VZ,updateRow->Wa,det_smul->Wy,mul_smul->Wz,trace->Xr
open Matrix.PosDef renaming one->NB
open Matrix.PosSemidef renaming of_dotProduct_mulVec_nonneg->LX,one->Pr
open Max renaming max->Ub
open Module renaming finrank->JY
open Module.Basis renaming constr_basis->SF
open MulZeroClass renaming mul_zero->Nk,zero_mul->OE
open Multiset renaming mem_toFinset->Ps,map_cons->QF,induction_on->Rb,card_cons->Vj,prod_cons->Vk,map_zero->VC,sum_cons->VD,map_add->Wc
open MvPolynomial renaming C->Kg,eval->Kh,pderiv->Kk,X->Kt,induction_on->KB,eval₂_mul->Lc,eval₂_add->LM,pderiv_mul->Mp,eval₂Hom->NC,pderiv_X->NZ,continuous_eval->Pg,eval₂->PC,pderiv_map->Qr,map->Rh,eval_C->RQ,C_mul'->UQ,eval_X->UR
open Nat renaming cast_nonneg->Km,cast_pos->LR,add_le_add_right->Og,cast_sum->Oh,log->OU,pos_of_ne_zero->Qj,floor_le->RU,lt_pow_succ_log_self->Tc,mod_eq_of_lt->Tt,cast_add->TN,lt_floor_add_one->Um,sub_one_lt_floor->Un,ceil_lt_add_one->US,pow_log_le_self->UT,cast_one->VE,ne_of_gt->VF,le_ceil->Wn,mul_add->Wo,zero_le->Wp,le_antisymm->WA,cast_zero->Xa
open Ne renaming symm->Nv
open Option renaming none->Qk,toFinset_none->Rx,isSome_none->Sp,elim->Wq
open Or renaming inr->KN,inl->KR
open Pi renaming single->Ma,single_apply->NJ,single_eq_of_ne->NV,add_apply->RV,sub_apply->VH,smul_apply->Xb
open Polynomial renaming C->Kx,derivative_mul->Mz,mem_roots->MF,evalRingHom->NN,coeff_zero_eq_eval_zero->OF,coeff_eq_zero_of_natDegree_lt->Qd,X->Ql,leadingCoeff_ne_zero->Ry,aeval_def->RW,eval_prod->Sg,aeval_ne_zero_of_isCoprime->Sq,eq_C_of_natDegree_eq_zero->SG,eval_map->SH,isMonicOfDegree_X_add_one->SI,natDegree_smul_le->SO,eval_C->Tl,eval_mul->TE,coeff_smul->TO,X_ne_zero->Uo,coeff_C_mul->Up,eval_finsetSum->Uq,eval_zero->Ur,roots_mul->Us,coeff_add->UD,degree_ne_bot->UZ,eval_sub->VI,coeff_sub->Wd,eval->WB
open Real renaming logb->Kv,sqrt->Kw,rpow_pos_of_pos->KC,rpow_nonneg->Ln,rpow_add->LN,sq_sqrt->Mk,sqrt_nonneg->Mw,exp->MH,log->Ny,norm_eq_abs->NQ,rpow_mul->Oo,logb_lt_iff_lt_rpow->PZ,logb_le_logb_of_le->Qs,rpow_le_rpow->QH,rpow_le_rpow_of_exponent_le->QI,rpow_neg_one->QJ,logb_nonneg->Ri,rpow_one->Rp,sin_pos_of_pos_of_lt_pi->RJ,mul_self_sqrt->Sr,logb_le_logb->SP,rpow_natCast->SQ,le_logb_iff_rpow_le->Td,sqrt_le_iff->Tu,exp_pos->TP,volume_real_Ioo->Ut,pi->UE,rpow_neg->Va,rpow_le_one->We,log_nonneg->WC,volume_Ioo->WD,log_rpow->Xc,logb_mul->Xd,rpow_sub->Xe,log_div->Xs,log_mul->Xt
open Relation renaming ReflTransGen->MD
open Relation.ReflTransGen renaming refl->Ss
open Set renaming disjoint_left->Lo,InjOn->NR,Icc->Oi,mem_iUnion->QK,empty_subset->Rj,mem_univ->RX,mem_ofPred_eq->SR,range->Tv,Ioc->TQ,mem_iInter->Uu,Ioo->UF,indicator_apply->UU,coe_toFinset->Wf,finite_range->Wg,Ioi->Xu,univ->XA
open Star renaming star->XB
open Submodule renaming span->MI,subset_span->Oa,finrank_mono->QL,smul_mem->Rz,span_le->SS,span_mono->UW
open Subtype renaming ext->MB,val_injective->Nl,val->RA
open Sum renaming inl->Rq,inr->Rr,elim->RB,elim_inl->RY,elim_inr->RZ
open TrivialStar renaming star_trivial->LJ
open Unitary renaming conjStarAlgAut_apply->RK,coe_star_mul_self->SJ
open WithBot renaming add_lt_add_right->Te
open WithLp renaming toLp->Qt
open _root_ renaming Finset->JT,Real->JU,DecidableEq->JV,mul_le_mul_of_nonneg_left->JX,mul_le_mul_of_nonneg_right->Kb,MvPolynomial->Kc,Fintype->Kd,Matrix->Ke,Fin->Kf,FiniteDimensional->Kn,Disjoint->Kr,congrArg->KD,EuclideanSpace->KI,smul_eq_mul->KL,mul_nonneg->KO,div_le_iff₀->KS,pow_le_pow_left₀->KU,continuous_const->La,dotProduct_comm->Lb,le_div_iff₀->Li,le_max_left->Ll,lt_of_lt_of_le->Lm,mul_assoc->Lq,mul_le_mul_iff_right₀->Lr,le_of_not_gt->Lz,le_antisymm->LA,Continuous->LD,norm_nonneg->LK,nsmul_eq_mul->LL,mul_comm->LQ,div_le_div_of_nonneg_right->LU,div_nonneg->LV,sq_nonneg->LW,add_zero->LZ,tendsto_rpow_neg_atTop->Mc,CommRing->Me,sub_nonneg->Mj,le_refl->Ml,lt_of_not_ge->Mm,tendsto_natCast_atTop_atTop->Mn,mul_one->Mq,true_and->Ms,LinearIndepOn->Mt,le_max_right->Mx,div_mul_cancel₀->MC,div_eq_mul_inv->MJ,dotProduct_smul->MK,one_mul->ML,max_eq_left->MR,smul_le_smul_of_nonneg_left->MS,lt_of_le_of_lt->MW,lt_of_le_of_ne->MX,real_inner_self_eq_norm_sq->MY,self_mem_nhdsWithin->Nb,stdOrthonormalBasis->Nc,mul_nonpos_of_nonneg_of_nonpos->Ns,nhdsWithin_le_nhds->Nt,sq_pos_of_pos->Nw,map_sum->ND,mul_lt_mul_of_pos_right->NG,if_neg->NK,if_pos->NO,Nonempty->NU,div_mul_eq_mul_div->NW,isCompact_iff_compactSpace->NX,zero_add->NY,map_sub->Oj,max_eq_right->Ol,mul_div_assoc->Oq,div_pos->Ou,map_mul->Ov,mul_pos->Ow,List->OB,Submodule->OG,dotProduct_sub->OH,tendsto_iff_dist_tendsto_zero->OO,NormedAddCommGroup->OV,Polynomial->OW,finrank_euclideanSpace->OX,le_add_of_nonneg_right->OY,le_rfl->OZ,add_le_add->Pb,isClosed_iInter->Ph,abs_of_nonneg->Pm,smul_smul->Pn,InnerProductSpace->Pw,tendsto_one_div_add_atTop_nhds_zero_nat->Px,Set->PE,congrArg₂->PF,continuous_finsetSum->PG,div_le_one->PH,dotProduct->PI,AddCommGroup->PJ,OrthonormalBasis->PN,sub_pos->PO,abs_of_nonpos->Qa,continuous_id->Qb,le_of_tendsto_of_tendsto->Qc,IsUnit->Qg,tendsto_const_nhds->Qm,zero_lt_one->Qu,Bool->Qv,ConvexOn->Qz,Differentiable->QA,Option->QG,continuous_subtype_val->QM,dotProduct_sum->QN,map_add->QO,map_smul->QP,ne_of_gt->QQ,one_smul->QR,smul_mul_assoc->QS,not_ssubset_of_subset->Rc,HasDerivAt->Rg,continuous_apply->Rk,mul_nonpos_of_nonpos_of_nonneg->Rl,reduceIte->Rm,div_lt_iff₀->Rs,mul_left_comm->Rt,add_comm->RD,linearIndepOn_iff_notMem_span->RF,sub_zero->RG,tendsto_norm_cocompact_atTop->RL,div_le_div_iff_of_pos_right->Sa,finrank_span_finset_le_card->Sb,pow_two->Sc,ZMod->St,isCompact_univ->Su,le_trans->Sv,mul_le_mul->Sw,pow_nonneg->Sx,div_le_div_of_nonneg_left->SK,spectrum_nonneg_of_nonneg->SL,HasFDerivAt->SN,div_le_div_iff₀->SU,one_ne_zero->SV,one_pow->SW,pow_ne_zero->SX,sub_ne_zero->SY,tendsto_finsetSum->SZ,add_pos_of_nonneg_of_pos->Tf,add_pos_of_pos_of_nonneg->Tg,fderiv->Th,not_lt->Ti,pi_norm_le_iff_of_nonneg->Tj,IsCompact->Tq,add_assoc->Tw,hasDerivAt_const->Tx,isOpen_iInter_of_finite->Ty,lt_irrefl->Tz,map_zero->TA,mul_div_cancel_right₀->TB,sub_self->TC,CompactSpace->TF,Convex->TG,FirstCountableTopology->TJ,abs_of_pos->TR,abs_sub_comm->TS,min_le_right->TT,mul_add->TU,mul_div_cancel_left₀->TV,mul_lt_mul_of_pos_left->TW,mul_pow->TX,div_self->Uv,dotProduct_add->Uw,finrank_span_eq_card->Ux,isClosed_le->Uy,min_le_left->Uz,not_le->UA,pow_succ->UB,add_mul->UG,dif_pos->UH,zero_smul->UI,orthonormal_iff_ite->UX,continuous_pi->Vb,hasDerivAt_id->Vc,le_of_tendsto->Vd,abs_nonneg->Vl,eq_div_iff->Vm,inv_nonneg->Vn,isUnit_iff_ne_zero->Vo,sub_add_sub_cancel->Vp,tendsto_rpow_atTop->Vq,ContinuousAt->Vu,IsClosed->VA,LinearIndependent->VB,Pairwise->VG,PreconnectedSpace->VJ,add_smul->VK,inv_mul_cancel₀->VL,lt_self_iff_false->VM,measurableSet_Ioc->VN,min_eq_right->VO,mul_div_cancel₀->VQ,neg_div->VR,not_le_of_gt->VS,sub_le_iff_le_add->VT,Module->Wb,inner_smul_right->Wh,max_le_max_right->Wi,not_nonempty_iff->Wj,LinearOrder->Wm,div_ne_zero->Wr,finrank_top->Ws,le_abs_self->Wt,mul_ne_zero->Wu,sq_le_sq₀->Wv,sub_eq_zero->Ww,zero_le_one->Wx,real_inner_comm->WE,zero_dotProduct->WG,add_div->WI,div_one->WJ,one_div->WK,Antitone->WL,Multiset->WR,abs_lt->WS,exists_between->WT,isUnit_pow_iff->WU,sq_abs->WV,sub_eq_add_neg->WW,sub_nonpos->WX,AddCommMonoid->WY,dist_triangle->Xf,ge_of_tendsto->Xg,inferInstance->Xh,isOpen_iUnion->Xi,mul_smul_comm->Xj,norm_smul->Xk,norm_zero->Xl,ContinuousOn->Xn,dist_eq_norm->Xv,max_le->Xw,mul_sub->Xx,squeeze_zero->Xy,sub_mul->Xz,le_of_lt->XC,smul_sub->XD,Filter->XE,RatFunc->XF,cfc_mul->XG,neg_pos->XH,True->XI
namespace OAI
namespace Thin
structure MG (n m:ℕ)where
 left:Kf m ->Kf n
 right:Kf m ->Kf n
 loopless:∀e,left e≠right e
namespace MG
def cut {n m:ℕ} (G:MG n m) (T:JT (Kf m))
  (S:JT (Kf n)):JT (Kf m):=
 T.filter λe=>(G.left e∈S∧G.right e∉S)∨
  (G.right e∈S∧G.left e∉S)
def Connected {n m:ℕ} (G:MG n m) (T:JT (Kf m)):Prop:=
 ∀S:JT (Kf n),S.Nonempty ->S≠Ka ->(G.cut T S).Nonempty
def SpanningTree {n m:ℕ} (G:MG n m) (T:JT (Kf m)):Prop:=
 G.Connected T∧∀e∈T,¬G.Connected (T.erase e)
def aC {n m:ℕ} (G:MG n m) (k:ℕ):Prop:=
 ∀S:JT (Kf n),S.Nonempty ->S≠Ka ->
  k<=(G.cut Ka S).card
end MG
end Thin
end OAI
namespace OAI
universe uV uE uV2 uE2 uV3 uE3 uI uI2 uI3
open scoped Classical
open Matrix
namespace Thin.Geom
open Finset MeasureTheory Set
lemma cP (a b c:JU):
  Integrable ((TQ a b).indicator (λ_:JU=>c)):=
 (integrable_indicator_iff VN).mpr (integrableOn_const (by simp[Real.volume_Ioc]))
lemma ed (a b c:JU) (hab:a<=b):
  (∫t:JU,(TQ a b).indicator (λ_=>c) t)=(b-a)*c:=by
 rw[integral_indicator_const c VN,Real.volume_real_Ioc,
  MR (Mj.mpr hab),KL]
lemma iR {x y t:JU}:
  ((x<t∧¬y<t)∨(y<t∧¬x<t))↔t∈TQ (min x y) (Ub x y):=by
 simp only[Set.mem_Ioc,min_lt_iff,le_max_iff,Ti]
 constructor
 ·rintro (h| h)
  ·exact ⟨KR h.1,KN h.2⟩
  ·exact ⟨KN h.1,KR h.2⟩
 ·rintro ⟨h| h,h'| h'⟩<;>first| (exfalso;linarith)| exact KR ⟨h,h'⟩| exact KN ⟨h,h'⟩
lemma vd {V:Type uV} {E:Type uE} [Kd E] [JV E]
  (u v:E ->V) (f:V ->JU):
  (∫t:JU,(((Ka.filter (λe=>
   (f (u e)<t∧¬f (v e)<t)∨(f (v e)<t∧¬f (u e)<t))).card:JU)))=
   ∑e,|f (u e)-f (v e)|:=by
 have heq (t:JU):
   (((Ka.filter (λe=>(f (u e)<t∧¬f (v e)<t)∨
    (f (v e)<t∧¬f (u e)<t))).card:JU))=
   ∑e,(TQ (min (f (u e)) (f (v e)))
    (Ub (f (u e)) (f (v e)))).indicator (λ_:JU=>(1:JU)) t:=by
  simp only[Nz,Oh,LP]
  apply Ks rfl
  intro e he
  rw [UU]
  simp only[iR]
  split_ifs<;>norm_num
 simp_rw[heq]
 rw [integral_finsetSum _ (λe _=>cP _ _ _)]
 apply Ks rfl
 intro e he
 rw [ed _ _ _ min_le_max,Mq]
 simpa only[TS] using (max_sub_min_eq_abs (f (u e)) (f (v e)))
lemma oA {V:Type uV2} {E:Type uE2} [Kd E] [JV E]
  (u v:E ->V) (f:V ->JU):
  Integrable (λt:JU=>
   (((Ka.filter (λe=>(f (u e)<t∧¬f (v e)<t)∨
    (f (v e)<t∧¬f (u e)<t))).card:JU))):=by
 have hi:=integrable_finsetSum Ka
  (λe _=>cP (min (f (u e)) (f (v e)))
   (Ub (f (u e)) (f (v e))) 1)
 apply hi.congr
 filter_upwards with t
 simp only[Nz,Oh,LP]
 apply Ks rfl
 intro e he
 rw [UU]
 simp only[iR]
 split_ifs<;>norm_num
lemma mr {V:Type uV3} {E:Type uE3} [Kd E] [JV E]
  (u v:E ->V) (f:V ->JU) {a b k:JU} (hab:a<=b)
  (xS:∀t∈TQ a b,k<=
   (((Ka.filter (λe=>(f (u e)<t∧¬f (v e)<t)∨
    (f (v e)<t∧¬f (u e)<t))).card:JU))):
  k*(b-a)<=∑e,|f (u e)-f (v e)|:=by
 have hh:=integral_mono (cP a b k)
  (oA u v f) (show (TQ a b).indicator (λ_:JU=>k)<=
   (λt:JU=>(((Ka.filter (λe=>
    (f (u e)<t∧¬f (v e)<t)∨(f (v e)<t∧¬f (u e)<t))).card:JU))) by
    intro t
    by_cases ht:t∈TQ a b
    ·rw[Set.indicator_of_mem ht]
     exact xS t ht
    ·rw[Set.indicator_of_notMem ht]
     positivity)
 rw[ed a b k hab,vd]at hh
 simpa only[LQ] using hh
def clamp (a b x:JU):JU:=min b (Ub a x)
lemma vk {a b x:JU} (hab:a<=b) (hx:x<=a):clamp a b x=a:=by
 simp[clamp,MR hx,VO hab]
lemma ub {a b x:JU} (hab:a<=b) (hx:b<=x):clamp a b x=b:=by
 simp[clamp,Ol (hab.trans hx),min_eq_left hx]
lemma qV {a b:JU} (hab:a<=b) (x:JU):
  a<=clamp a b x∧clamp a b x<=b:=by
 exact ⟨le_min hab (Ll _ _),Uz _ _⟩
lemma qU {a b x t:JU} (ht:t∈TQ a b):
  clamp a b x<t↔x<t:=by
 simp only[clamp,min_lt_iff,max_lt_iff]
 constructor
 ·rintro (h| h)
  ·linarith[ht.2]
  ·exact h.2
 ·intro h
  exact KN ⟨ht.1,h⟩
end Thin.Geom
namespace Thin.MG
open Finset Thin.Geom
variable {n m:ℕ} (G:MG n m)
lemma lk {k:ℕ} (hk:G.aC k)
  (f:Kf n ->JU) {a b:JU} (hab:a<=b)
  (hu:∃u,f u<=a) (hv:∃v,b<=f v):
  (k:JU)*(b-a)<=∑e:Kf m,
   |clamp a b (f (G.left e))-clamp a b (f (G.right e))|:=by
 classical
 apply mr G.left G.right (λv=>clamp a b (f v)) hab
 intro t ht
 let S:=Ka.filter (λv=>f v<t)
 have hne:S.Nonempty:=by
  obtain ⟨u,hu⟩:=hu
  exact ⟨u,JW.mpr ⟨Ki _,MW hu ht.1⟩⟩
 have Aj:S≠Ka:=by
  obtain ⟨v,hv⟩:=hv
  intro heq
  have hh:v∈S:=heq.symm▸Ki v
  have:=(JW.mp hh).2
  linarith [ht.2]
 have hc:=hk S hne Aj
 have Ic:(Ka.filter (λe=>
   (clamp a b (f (G.left e))<t∧¬clamp a b (f (G.right e))<t)∨
   (clamp a b (f (G.right e))<t∧¬clamp a b (f (G.left e))<t)))=G.cut Ka S:=by
  ext e
  simp only[S,cut,JW,Ki,Ms,qU ht]
 rw[Ic]
 exact_mod_cast hc
end Thin.MG
namespace Thin.Geom
open Finset MeasureTheory Set
lemma wE {a b x y:JU} (hxy:x<=y):clamp a b x<=clamp a b y:=
 min_le_min_left _ (max_le_max_left _ hxy)
lemma dj {a b x y:JU} (hab:a<=b) (hxy:x<y):
  ∃l r:JU,0<=l∧l<=r∧r<=1∧
   |clamp a b x-clamp a b y|=|y-x| *(r-l)∧
   ∀t∈UF l r,a<x+t*(y-x)∧x+t*(y-x)<b:=by
 by_cases heq:clamp a b x=clamp a b y
 ·exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp[heq],by simp⟩
 have hAB:=MX (wE hxy.le) heq
 have hAx:=qV hab x
 have hBy:=qV hab y
 have hx:x<b:=by
  by_contra h
  have hh:=ub hab (Ti.mp h)
  linarith
 have hy:a<y:=by
  by_contra h
  have hh:=vk hab (Ti.mp h)
  linarith
 have hxA:x<=clamp a b x:=by
  rw[clamp,VO (Xw hab hx.le)]
  exact Mx _ _
 have JR:clamp a b y<=y:=by
  rw[clamp,Ol hy.le]
  exact TT _ _
 let s:=y-x
 have hs:0<s:=PO.mpr hxy
 let l:=(clamp a b x-x)/s
 let r:=(clamp a b y-x)/s
 have hl:0<=l:=LV (Mj.mpr hxA) hs.le
 have hr:r<=1:=(PH hs).mpr (by dsimp[s];linarith)
 have hlr:l<=r:=(Sa hs).mpr (by linarith)
 have DT:l*s=clamp a b x-x:=MC _ hs.ne'
 have DO:r*s=clamp a b y-x:=MC _ hs.ne'
 refine ⟨l,r,hl,hlr,hr,?_,?_⟩
 ·rw[Qa (by linarith:clamp a b x-clamp a b y<=0),
   TR (PO.mpr hxy)]
  dsimp[s]at DT DO
  nlinarith
 ·intro t ht
  have hlt:=NG ht.1 hs
  have htr:=NG ht.2 hs
  dsimp [s]at hlt htr DT DO
  constructor<;>nlinarith
lemma lj {a b x y:JU} (hab:a<=b):
  ∃l r:JU,0<=l∧l<=r∧r<=1∧
   |clamp a b x-clamp a b y|=|y-x| *(r-l)∧
   ∀t∈UF l r,a<x+t*(y-x)∧x+t*(y-x)<b:=by
 rcases lt_trichotomy x y with hxy| hxy| hxy
 ·exact dj hab hxy
 ·subst y
  exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp,by simp⟩
 ·obtain ⟨l,r,hl,hlr,hr,heq,h⟩:=dj hab hxy
  refine ⟨1-r,1-l,by linarith,by linarith,by linarith,?_,?_⟩
  ·rw[TS,heq,TS x y]
   congr 1
   ring
  ·intro t ht
   have hh:=h (1-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩
   constructor<;>nlinarith[hh.1,hh.2]
lemma iM {I:Type uI} [Kd I]
  (a b x y:I ->JU) {L:JU} (hL:0<=L)
  (hab:∀i,a i<=b i) (Eo:∀i,|y i-x i|<=L)
  (xE:∀i j,i≠j ->∀t∈UF (0:JU) 1,
   ¬(a i<x i+t*(y i-x i)∧x i+t*(y i-x i)<b i∧
    a j<x j+t*(y j-x j)∧x j+t*(y j-x j)<b j)):
  ∑i,|clamp (a i) (b i) (x i)-clamp (a i) (b i) (y i)|<=L:=by
 classical
 choose l r hl hlr hr heq zE using λi=>
  lj (x:=x i) (y:=y i) (hab i)
 have xC:(⋃i,UF (l i) (r i))⊆UF (0:JU) 1:=by
  rintro t ⟨_,⟨i,rfl⟩,ht⟩
  exact ⟨MW (hl i) ht.1,Lm ht.2 (hr i)⟩
 have hd:VG (λi j=>Kr (UF (l i) (r i)) (UF (l j) (r j))):=by
  intro i j hij
  rw [Lo]
  intro t hti htj
  exact xE i j hij t ⟨MW (hl i) hti.1,
   Lm hti.2 (hr i)⟩ ⟨(zE i t hti).1,(zE i t hti).2,
    (zE j t htj).1,(zE j t htj).2⟩
 have hv:=measureReal_mono (μ:=volume) xC (by simp[WD])
 rw[measureReal_iUnion_fintype hd (λ_=>measurableSet_Ioo)
   (λ_=>by simp[WD]),Ut]at hv
 simp only[Ut,MR (Mj.mpr (hlr _))]at hv
 have hsum:∑i,(r i-l i)<=1:=by simpa using hv
 calc
  _=∑i,|y i-x i| *(r i-l i):=Ks rfl (λi _=>heq i)
  _<=∑i,L*(r i-l i):=Kq (λi _=>
   Kb (Eo i) (Mj.mpr (hlr i)))
  _=L*∑i,(r i-l i):=(Lh _ _ _).symm
  _<=L*1:=JX hsum hL
  _=L:=Mq L
end Thin.Geom
namespace Thin.Geom
open Finset
def nW {h:ℕ} (x:Kf h ->JU):Prop:=∀j,0<=x j∧x j<=1
def binary {h:ℕ} (x:Kf h ->JU):Prop:=∀j,x j=0∨x j=1
def af {h:ℕ} (x y:Kf h ->JU):JU:=∑j,|x j-y j|
lemma aw {h:ℕ} {x:Kf h ->JU} (hx:binary x):nW x:=by
 intro j
 rcases hx j with h| h<;>simp[h]
lemma dR {h:ℕ} (x y:Kf h ->JU):0<=af x y:=
 KW (λ_ _=>Vl _)
lemma cp {h:ℕ} (x y:Kf h ->JU):af x y=af y x:=by
 simp only[af,TS]
lemma nH {h:ℕ} (x y z:Kf h ->JU):
  |af x z-af y z|<=af x y:=by
 rw[af,af,<-Lf]
 calc
  _<=∑j,abs (abs (x j-z j) -abs (y j-z j)):=Rn _ _
  _<=∑j,|x j-y j|:=by
   apply Kq
   intro j _
   simpa only[sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x j-z j) (y j-z j)
  _=_:=rfl
lemma eE {h:ℕ} {x y:Kf h ->JU} (hx:nW x) (hy:nW y)
  {t:JU} (ht:t∈Oi (0:JU) 1):nW (λj=>x j+t*(y j-x j)):=by
 intro j
 have h1:0<=(1-t)*x j+t*y j:=add_nonneg
  (KO (by linarith[ht.2]) (hx j).1) (KO ht.1 (hy j).1)
 have h2:(1-t)*x j+t*y j<=(1-t)*1+t*1:=Pb
  (JX (hx j).2 (by linarith[ht.2]))
  (JX (hy j).2 ht.1)
 constructor<;>nlinarith
lemma bg {h:ℕ} {x y z:Kf h ->JU}
  (hx:nW x) (hy:nW y) (hz:binary z)
  {t:JU} (ht:t∈Oi (0:JU) 1):
  af (λj=>x j+t*(y j-x j)) z=
   af x z+t*(af y z-af x z):=by
 have hc:=eE hx hy ht
 unfold af
 rw [<-Lf,Lh,<-KP]
 apply Ks rfl
 intro j _
 rcases hz j with hzj| hzj
 ·simp only[hzj,RG,Pm (hx j).1,Pm (hy j).1,
   Pm (hc j).1]
 ·rw[hzj,Qa (WX.mpr (hc j).2),
   Qa (WX.mpr (hx j).2),Qa (WX.mpr (hy j).2)]
  ring
lemma ft {h:ℕ} {I:Type uI2} [Kd I]
  {x y:Kf h ->JU} (hx:nW x) (hy:nW y)
  (z:I ->Kf h ->JU) (hz:∀i,binary (z i)) (a b:I ->JU)
  (hab:∀i,a i<=b i)
  (xE:∀i j,i≠j ->∀w,nW w ->
   ¬(a i<af w (z i)∧af w (z i)<b i∧
    a j<af w (z j)∧af w (z j)<b j)):
  ∑i,|clamp (a i) (b i) (af x (z i))-
   clamp (a i) (b i) (af y (z i))|<=af x y:=by
 apply iM a b _ _ (dR x y) hab
 ·intro i
  simpa only[cp y x] using nH y x (z i)
 ·intro i j hij t ht ya
  have htc:t∈Oi (0:JU) 1:=⟨ht.1.le,ht.2.le⟩
  apply xE i j hij (λj=>x j+t*(y j-x j)) (eE hx hy htc)
  simpa only[bg hx hy (hz i) htc,
   bg hx hy (hz j) htc] using ya
end Thin.Geom
namespace Thin.MG
open Finset Thin.Geom
lemma jI {n m h:ℕ} (G:MG n m) {k:ℕ}
  (hk:G.aC k) (X:Kf n ->Kf h ->JU) (hX:∀v,nW (X v))
  {I:Type uI3} [Kd I] (z:I ->Kf h ->JU) (hz:∀i,binary (z i))
  (a b:I ->JU) (hab:∀i,a i<=b i)
  (hu:∀i,∃u,af (X u) (z i)<=a i)
  (hv:∀i,∃v,b i<=af (X v) (z i))
  (xE:∀i j,i≠j ->∀w,nW w ->
   ¬(a i<af w (z i)∧af w (z i)<b i∧
    a j<af w (z j)∧af w (z j)<b j)):
  (k:JU)*(∑i,(b i-a i))<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 classical
 calc
  _=∑i,(k:JU)*(b i-a i):=Lh _ _ _
  _<=∑i,∑e:Kf m,|clamp (a i) (b i) (af (X (G.left e)) (z i))-
   clamp (a i) (b i) (af (X (G.right e)) (z i))|:=by
   apply Kq
   intro i _
   exact G.lk hk _ (hab i) (hu i) (hv i)
  _=∑e:Kf m,∑i,|clamp (a i) (b i) (af (X (G.left e)) (z i))-
   clamp (a i) (b i) (af (X (G.right e)) (z i))|:=NA
  _<=_:=Kq (λe _=>ft (hX _) (hX _) z hz a b hab xE)
end Thin.MG
end OAI
namespace OAI
universe uV uV2 uV3 uV4 uV5 uV6
open scoped Classical
open Matrix
namespace Thin.Geom
open Finset
lemma bH {h:ℕ} (x:Kf h ->JU):af x x=0:=by simp[af]
lemma bL {h:ℕ} (x y z:Kf h ->JU):
  af x z<=af x y+af y z:=by
 rw[af,af,af,<-KP]
 exact Kq (λj _=>abs_sub_le (x j) (y j) (z j))
structure Shell (V:Type uV)where
 center:V
 inner:JU
 outer:JU
 bR:Qv
 deriving JV
namespace Shell
variable {V:Type uV2} {h:ℕ}
def ball (v:V) (r:JU):Shell V:=⟨v,0,r,PV⟩
def bT (v:V) (a b:JU):Shell V:=⟨v,a,b,SM⟩
def width (H:Shell V):JU:=H.outer-H.inner
def support (X:V ->Kf h ->JU) (H:Shell V):PE (Kf h ->JU):=
 {w| nW w∧af w (X H.center)<H.outer∧
  (H.bR=PV∨H.inner<af w (X H.center))}
def Valid (X:V ->Kf h ->JU) (H:Shell V):Prop:=
 0<=H.inner∧H.inner<H.outer∧(H.bR=PV ->H.inner=0)∧
 (∃u,af (X u) (X H.center)<=H.inner)∧
 (∃v,H.outer<=af (X v) (X H.center))
lemma sB {X:V ->Kf h ->JU} {H:Shell V} (hH:H.Valid X):
 0<H.width:=PO.mpr hH.2.1
lemma dm (X:V ->Kf h ->JU) (v:V) (r:JU):
  (ball v r).support X={w| nW w∧af w (X v)<r}:=by
 ext w
 simp [support,ball]
lemma fD (X:V ->Kf h ->JU) (v:V) (a b:JU):
  (bT v a b).support X={w| nW w∧a<af w (X v)∧af w (X v)<b}:=by
 ext w
 simp only[support,bT,SR,MM,false_or]
 tauto
lemma cZ {X:V ->Kf h ->JU} (hX:∀v,binary (X v))
  {H:Shell V} (hH:H.Valid X):(H.support X).Nonempty:=by
 obtain ⟨v,hv⟩:=hH.2.2.2.2
 let R:=af (X v) (X H.center)
 let q:=(H.inner+H.outer)/2
 have hq:H.inner<q∧q<H.outer:=by dsimp[q];constructor<;>linarith[hH.2.1]
 have hR:0<R:=Lm (MW hH.1 hH.2.1) hv
 let t:=q/R
 have ht:t∈Oi (0:JU) 1:=
  ⟨LV (Sv hH.1 hq.1.le) hR.le,
   (PH hR).mpr (Sv hq.2.le hv)⟩
 let w:=λj=>X H.center j+t*(X v j-X H.center j)
 have hw:af w (X H.center)=q:=by
  rw[bg (aw (hX _)) (aw (hX _)) (hX _) ht,
   bH,RG,NY]
  exact MC _ hR.ne'
 exact ⟨w,eE (aw (hX _)) (aw (hX _)) ht,
  hw▸hq.2,KN (hw▸hq.1)⟩
lemma fF {X:V ->Kf h ->JU} {H:Shell V}
  (hH:H.Valid X) {a b:JU} (ha:H.inner<=a) (hb:b<=H.outer) (hab:a<b):
  (bT H.center a b).Valid X:=by
 refine ⟨hH.1.trans ha,hab,by simp[bT],?_,?_⟩
 ·obtain ⟨u,hu⟩:=hH.2.2.2.1
  exact ⟨u,hu.trans ha⟩
 ·obtain ⟨v,hv⟩:=hH.2.2.2.2
  exact ⟨v,hb.trans hv⟩
lemma ch (X:V ->Kf h ->JU) (H:Shell V)
  {a b:JU} (ha:H.inner<=a) (hb:b<=H.outer):
  (bT H.center a b).support X⊆H.support X:=by
 intro w hw
 rw [fD]at hw
 exact ⟨hw.1,Lm hw.2.2 hb,KN (MW ha hw.2.1)⟩
lemma dM (X:V ->Kf h ->JU) (H:Shell V)
  (z:V) {δ:JU} (hlo:H.inner+δ<=af (X z) (X H.center))
  (hhi:af (X z) (X H.center)<=H.outer-δ):
  (ball z δ).support X⊆H.support X:=by
 intro w hw
 rw [dm]at hw
 have FO:=bL w (X z) (X H.center)
 have FN:=bL (X z) w (X H.center)
 rw [cp (X z) w]at FN
 exact ⟨hw.1,by linarith[hw.2],KN (by linarith[hw.2])⟩
lemma bs (X:V ->Kf h ->JU) (x z:V) {δ q a:JU}
  (hq:q+δ<=af (X z) (X x)):
  Kr ((ball z δ).support X) ((bT x a q).support X):=by
 rw[Lo]
 intro w hw hz
 rw [dm]at hw
 rw [fD]at hz
 have ht:=bL (X z) w (X x)
 rw [cp (X z) w]at ht
 linarith [hw.2,hz.2.2]
lemma br (X:V ->Kf h ->JU) (x z:V) {δ q b:JU}
  (hq:af (X z) (X x)+δ<=q):
  Kr ((ball z δ).support X) ((bT x q b).support X):=by
 rw[Lo]
 intro w hw hz
 rw [dm]at hw
 rw [fD]at hz
 have ht:=bL w (X z) (X x)
 linarith [hw.2,hz.2.1]
lemma bU (X:V ->Kf h ->JU) (x:V) {a b c d:JU} (hbc:b<=c):
  Kr ((bT x a b).support X) ((bT x c d).support X):=by
 rw[Lo]
 intro w hw hz
 rw [fD]at hw hz
 linarith [hw.2.2,hz.2.1]
lemma dz {X:V ->Kf h ->JU} (hX:∀v,binary (X v))
  (u v:V) {δ:JU} (hd:Kr ((ball u δ).support X) ((ball v δ).support X)):
  2*δ<=af (X u) (X v):=by
 by_contra hh
 have hh:=UA.mp hh
 let w:=λj=>X u j+(1/2:JU)*(X v j-X u j)
 have hw:=eE (aw (hX u)) (aw (hX v))
  (show (1/2:JU)∈Oi (0:JU) 1 by norm_num)
 have hu:=bg (aw (hX u)) (aw (hX v)) (hX u)
  (show (1/2:JU)∈Oi (0:JU) 1 by norm_num)
 have hv:=bg (aw (hX u)) (aw (hX v)) (hX v)
  (show (1/2:JU)∈Oi (0:JU) 1 by norm_num)
 simp only[bH,cp (X v) (X u)]at hu hv
 have hwu:w∈(ball u δ).support X:=by
  rw[dm];exact ⟨hw,by dsimp[w];linarith⟩
 have hwv:w∈(ball v δ).support X:=by
  rw[dm];exact ⟨hw,by dsimp[w];linarith⟩
 exact Lo.mp hd hwu hwv
end Shell
end Thin.Geom
namespace Thin.Geom.Shell
open Finset
variable {V:Type uV3} [JV V] {h:ℕ} {X:V ->Kf h ->JU}
def aI (X:V ->Kf h ->JU) (O:JT (Shell V)):Prop:=
 (∀H∈O,H.Valid X)∧(O:PE (Shell V)).Pairwise (λH K=>Kr (H.support X) (K.support X))
omit [JV V]in
lemma rf:aI X ∅:=by simp[aI]
omit [JV V]in
lemma jv {O P:JT (Shell V)} (hO:aI X O) (hPO:P⊆O):
 aI X P:=⟨λH hH=>hO.1 H (hPO hH),hO.2.mono hPO⟩
omit [JV V]in
lemma dN (hX:∀v,binary (X v))
  {O P:JT (Shell V)} (hO:aI X O)
  (hd:∀H∈O,∀K∈P,Kr (H.support X) (K.support X)):Kr O P:=by
 rw[Kp]
 intro H hHO hHP
 obtain ⟨w,hw⟩:=cZ hX (hO.1 H hHO)
 exact Lo.mp (hd H hHO H hHP) hw hw
lemma jZ {O P:JT (Shell V)}
  (hO:aI X O) (hP:aI X P)
  (hd:∀H∈O,∀K∈P,Kr (H.support X) (K.support X)):aI X (O∪P):=by
 constructor
 ·intro H hH
  rcases KT.mp hH with hH| hH
  ·exact hO.1 H hH
  ·exact hP.1 H hH
 ·intro H hH K hK hne
  rcases KT.mp hH with hH| hH<;>rcases KT.mp hK with hK| hK
  ·exact hO.2 hH hK hne
  ·exact hd H hH K hK
  ·exact (hd K hK H hH).symm
  ·exact hP.2 hH hK hne
lemma iH (hX:∀v,binary (X v))
  {O:JT (Shell V)} (hO:aI X O)
  (f:Shell V ->Shell V)
  (hf:∀H∈O,(f H).Valid X∧(f H).support X⊆H.support X):
  NR f (O:PE (Shell V)):=by
 intro H hH K hK heq
 by_contra hne
 obtain ⟨w,hw⟩:=cZ hX (hf H hH).1
 exact Lo.mp (hO.2 hH hK hne) ((hf H hH).2 hw)
  ((hf K hK).2 (heq▸hw))
lemma gP {O:JT (Shell V)} (hO:aI X O)
  (f:Shell V ->Shell V)
  (hf:∀H∈O,(f H).Valid X∧(f H).support X⊆H.support X):
  aI X (O.image f):=by
 constructor
 ·intro H hH
  obtain ⟨K,hK,rfl⟩:=Ko.mp hH
  exact (hf K hK).1
 ·intro H hH K hK hne
  obtain ⟨H',hH',rfl⟩:=Ko.mp hH
  obtain ⟨K',hK',rfl⟩:=Ko.mp hK
  exact (hO.2 hH' hK' (by intro heq;exact hne (KD f heq))).mono
   (hf H' hH').2 (hf K' hK').2
def capacity (Δ:JU) (H:Shell V):JU:=Ub (H.width-6*Δ) 0
def bj (Δ:JU) (O:JT (Shell V)):JU:=∑H∈O,capacity Δ H
omit [JV V]in
lemma mv (Δ:JU) (H:Shell V):0<=capacity Δ H:=Mx _ _
omit [JV V]in
lemma js (Δ:JU) (H:Shell V):H.width-6*Δ<=capacity Δ H:=Ll _ _
lemma mm {O P:JT (Shell V)} (hOP:Kr O P) (Δ:JU):
 bj Δ (O∪P)=bj Δ O+bj Δ P:=Rf hOP
lemma sM {O:JT (Shell V)} {H:Shell V}
  (hH:H∈O) (Δ:JU):bj Δ (O.erase H)+capacity Δ H=bj Δ O:=
 NP _ _ hH
lemma iC (hX:∀v,binary (X v))
  {O:JT (Shell V)} (hO:aI X O)
  (f:Shell V ->Shell V)
  (hf:∀H∈O,(f H).Valid X∧(f H).support X⊆H.support X) (Δ:JU):
  bj Δ (O.image f)=∑H∈O,capacity Δ (f H):=by
 exact Re (λH hH K hK heq=>iH hX hO f hf hH hK heq)
omit [JV V]in
lemma vn {δ Δ:JU} (h:6*Δ<=δ) (v:V):
  capacity Δ (ball v δ)=δ-6*Δ:=by
 simp only[capacity,width,ball,RG]
 exact MR (Mj.mpr h)
omit [JV V]in
lemma ui (δ:JU):MN (λv:V=>ball v δ):=by
 intro u v heq
 exact KD Shell.center heq
lemma sN {δ Δ:JU} (h:6*Δ<=δ) (C:JT V):
  bj Δ (C.image (λv=>ball v δ))=(C.card:JU)*(δ-6*Δ):=by
 rw[bj,Re (λ_ _ _ _ heq=>ui δ heq)]
 simp only[vn h,LG,LL]
end Thin.Geom.Shell
namespace Thin.Geom.Shell
open Finset
variable {V:Type uV4} [JV V] {h:ℕ} {X:V ->Kf h ->JU}
omit [JV V]in
lemma lI (O:JT (Shell V)) {Δ:JU} (hΔ:0<=Δ):
  bj Δ (O.filter (λH=>0<H.width))=bj Δ O:=by
 apply Vs (KE _ _)
 intro H hH hn
 have hw:H.width<=0:=Lz (λhh=>hn (JW.mpr ⟨hH,hh⟩))
 exact Ol (by nlinarith)
lemma rg {U:JT V} {δ:JU}
  (hv:∀u∈U,(ball u δ).Valid X)
  (hd:(U:PE V).Pairwise (λu v=>Kr ((ball u δ).support X) ((ball v δ).support X))):
  aI X (U.image (λv=>ball v δ)):=by
 constructor
 ·intro H hH
  obtain ⟨u,hu,rfl⟩:=Ko.mp hH
  exact hv u hu
 ·intro H hH K hK hne
  obtain ⟨u,hu,rfl⟩:=Ko.mp hH
  obtain ⟨v,hv,rfl⟩:=Ko.mp hK
  exact hd hu hv (by intro heq;exact hne (KD (λz=>ball z δ) heq))
lemma vy (_hX:∀v,binary (X v))
  {H:Shell V} (hH:H.Valid X) {L R δ Δ Δ' n:JU}
  (hδ:0<δ) (hΔ:2*δ<=Δ) (_hΔ':0<=Δ') (yo:6*Δ'<=δ/2)
  (hL:H.inner+δ<=L) (hR:R<=H.outer-δ) (hLR:L<=R)
  (DM:R-L<=Δ) (hn:36*Δ<=n*δ):
  ∃P:JT (Shell V),aI X P∧
   (∀K∈P,K.support X⊆H.support X)∧
   (∀z,L<=af (X z) (X H.center) ->af (X z) (X H.center)<=R ->
    ∀K∈P,Kr ((ball z δ).support X) (K.support X))∧
   capacity Δ H+n*δ/4<=bj Δ P+n*(δ-6*Δ'):=by
 let A:=bT H.center H.inner (L-δ)
 let B:=bT H.center (R+δ) H.outer
 let P:=({A,B}:JT (Shell V)).filter (λK=>0<K.width)
 have Eb:0<=Δ:=by linarith
 have hA:H.inner<=L-δ:=by linarith
 have hB:R+δ<=H.outer:=by linarith
 have hAB:A≠B:=by
  intro heq
  have:=KD Shell.inner heq
  change H.inner=R+δ at this
  linarith
 have hpA:L-δ<=H.outer:=by linarith
 have hpB:H.inner<=R+δ:=by linarith
 have GZ:Kr (A.support X) (B.support X):=bU X H.center (by linarith)
 have hv:∀K∈P,K.Valid X:=by
  intro K hK
  obtain ⟨hK,hw⟩:=JW.mp hK
  rcases KQ.mp hK with rfl| hK
  ·exact fF hH OZ hpA (by exact PO.mp hw)
  ·have heq:=KF.mp hK
   subst K
   exact fF hH hpB OZ (by exact PO.mp hw)
 have xC:∀K∈P,K.support X⊆H.support X:=by
  intro K hK
  have hK:=(JW.mp hK).1
  rcases KQ.mp hK with rfl| hK
  ·exact ch X H OZ hpA
  ·have heq:=KF.mp hK
   subst K
   exact ch X H hpB OZ
 have IK:aI X P:=by
  refine ⟨hv,?_⟩
  intro J hJ K hK hne
  have hJ:=(JW.mp hJ).1
  have hK:=(JW.mp hK).1
  simp only[KQ,KF]at hJ hK
  rcases hJ with rfl| rfl<;>rcases hK with rfl| rfl
  ·exact (hne rfl).elim
  ·exact GZ
  ·exact GZ.symm
  ·exact (hne rfl).elim
 refine ⟨P,IK,xC,?_,?_⟩
 ·intro z hzL hzR K hK
  have hK:=(JW.mp hK).1
  rcases KQ.mp hK with rfl| hK
  ·exact bs X H.center z (by linarith)
  ·have heq:=KF.mp hK
   subst K
   exact br X H.center z (by linarith)
 ·have hp:bj Δ P=capacity Δ A+capacity Δ B:=by
   rw[show P=({A,B}:JT (Shell V)).filter (λK=>0<K.width)from rfl,
    lI _ Eb]
   simp[bj,hAB]
  rw[hp]
  have hn0:0<=n:=by nlinarith
  have Di:n*δ/2<=n*(δ-6*Δ'):=by nlinarith
  have Hd:=js Δ A
  have Hc:=js Δ B
  have IF:=mv Δ A
  have IE:=mv Δ B
  change L-δ-H.inner-6*Δ<=capacity Δ A at Hd
  change H.outer-(R+δ)-6*Δ<=capacity Δ B at Hc
  by_cases ht:H.width-6*Δ<=0
  ·rw[capacity,Ol ht]
   nlinarith
  ·rw[capacity,MR (le_of_not_ge ht)]
   dsimp [width]
   nlinarith
lemma uy (hX:∀v,binary (X v))
  {O:JT (Shell V)} (hO:aI X O)
  {δ Δ Δ':JU} (hδ:0<δ) (hΔ:2*δ<=Δ) (_hΔ':0<=Δ') (yo:6*Δ'<=δ/2):
  ∃P:JT (Shell V),aI X P∧
   (∀K∈P,∃H∈O,K.support X⊆H.support X)∧
   (∀z,(∀H∈O,¬(H.inner+δ+Δ<=af (X z) (X H.center)∧
    af (X z) (X H.center)<=H.outer-δ-Δ)) ->
    ∀K∈P,Kr ((ball z δ).support X) (K.support X))∧
   bj Δ O<=bj Δ' P:=by
 let s:=2*δ+Δ
 let f:=λH:Shell V=>bT H.center (H.inner+s) (H.outer-s)
 let Q:=O.filter (λH=>2*s<H.width)
 have hs:0<=s:=by dsimp[s];linarith
 have JK:2*s+6*Δ'<=6*Δ:=by dsimp[s];linarith
 have hQ:aI X Q:=jv hO (KE _ _)
 have hf:∀H∈Q,(f H).Valid X∧(f H).support X⊆H.support X:=by
  intro H hH
  obtain ⟨hH,hw⟩:=JW.mp hH
  exact ⟨fF (hO.1 H hH) (by linarith) (by linarith)
   (by dsimp[width]at hw;linarith),ch X H (by linarith) (by linarith)⟩
 refine ⟨Q.image f,gP hQ f hf,?_,?_,?_⟩
 ·intro K hK
  obtain ⟨H,hH,rfl⟩:=Ko.mp hK
  exact ⟨H,(JW.mp hH).1,(hf H hH).2⟩
 ·intro z hz K hK
  obtain ⟨H,hH,rfl⟩:=Ko.mp hK
  have hz:=hz H (JW.mp hH).1
  by_cases hlo:H.inner+δ+Δ<=af (X z) (X H.center)
  ·have hhi:H.outer-δ-Δ<af (X z) (X H.center):=
    Mm (λhh=>hz ⟨hlo,hh⟩)
   exact bs X H.center z (by dsimp[s];linarith)
  ·have hlo:=Mm hlo
   exact br X H.center z (by dsimp[s];linarith)
 ·rw[iC hX hQ f hf]
  have heq:bj Δ O=bj Δ Q:=by
   symm
   apply Vs (KE _ _)
   intro H hH hn
   have hw:H.width<=2*s:=Lz (λhh=>hn (JW.mpr ⟨hH,hh⟩))
   exact Ol (by linarith)
  rw[heq]
  apply Kq
  intro H hH
  apply Wi
  dsimp [f,width,bT]
  linarith
end Thin.Geom.Shell
namespace Thin.Geom.Shell
open Finset
variable {V:Type uV5} [JV V] {h:ℕ} {X:V ->Kf h ->JU}
omit [JV V]in
lemma vU {D:JT V} (hD:D.Nonempty) {Δ δ:JU}
  (Cv:∀u∈D,∀v∈D,af (X u) (X v)<=Δ)
  {H:Shell V} {z:V} (hz:z∈D)
  (hint:H.inner+δ+Δ<=af (X z) (X H.center)∧
   af (X z) (X H.center)<=H.outer-δ-Δ):
  ∃L R:JU,H.inner+δ<=L∧R<=H.outer-δ∧L<=R∧R-L<=Δ∧
   (∀u∈D,L<=af (X u) (X H.center)∧af (X u) (X H.center)<=R):=by
 obtain ⟨u,hu,DJ⟩:=D.exists_min_image (λv=>af (X v) (X H.center)) hD
 obtain ⟨v,hv,FK⟩:=D.exists_max_image (λv=>af (X v) (X H.center)) hD
 refine ⟨af (X u) (X H.center),af (X v) (X H.center),?_,?_,?_,?_,?_⟩
 ·have ht:=bL (X z) (X u) (X H.center)
  have hd:=Cv z hz u hu
  linarith [hint.1]
 ·have ht:=bL (X v) (X z) (X H.center)
  have hd:=Cv v hv z hz
  linarith [hint.2]
 ·exact DJ v hv
 ·have ht:=bL (X v) (X u) (X H.center)
  linarith [Cv v hv u hu]
 ·exact λw hw=>⟨DJ w hw,FK w hw⟩
lemma vj (hX:∀v,binary (X v))
  {δ Δ Δ':JU} (hδ:0<δ) (hΔ:2*δ<=Δ) (FE:0<=Δ') (yo:6*Δ'<=δ/2)
  (U:JT V) (hUv:∀u∈U,(ball u δ).Valid X)
  (hUd:(U:PE V).Pairwise (λu v=>Kr ((ball u δ).support X) ((ball v δ).support X)))
  (F:JT (JT V))
  (hFd:(F:PE (JT V)).Pairwise Kr)
  (hF:∀D∈F,D⊆U∧D.Nonempty∧
   (∀u∈D,∀v∈D,af (X u) (X v)<=Δ)∧36*Δ<=(D.card:JU)*δ)
  (O:JT (Shell V)) (hO:aI X O)
  (C:JT V) (hCU:C⊆U) (hCF:∀D∈F,Kr C D)
  (hOC:∀H∈O,∀z∈C,Kr (H.support X) ((ball z δ).support X)):
  ∃Z:JT (Shell V),aI X Z∧
   bj Δ O+(C.card:JU)*(δ-6*Δ')+δ/4*∑D∈F,(D.card:JU)<=bj Δ' Z:=by
 induction F using Nu generalizing O C with
 | _ F ih=>
  by_cases xr:∃D∈F,∃z∈D,∃H∈O,
   H.inner+δ+Δ<=af (X z) (X H.center)∧
    af (X z) (X H.center)<=H.outer-δ-Δ
  ·obtain ⟨D,hDF,z,hz,H,hHO,hint⟩:=xr
   obtain ⟨L,R,hL,hR,hLR,DM,zD⟩:=
    vU (hF D hDF).2.1 (hF D hDF).2.2.1 hz hint
   obtain ⟨P,hP,hPH,hPD,Gk⟩:=vy hX (hO.1 H hHO) hδ hΔ FE yo
    hL hR hLR DM (hF D hDF).2.2.2
   have Fd:∀u∈D,(ball u δ).support X⊆H.support X:=by
    intro u hu
    exact dM X H u (hL.trans (zD u hu).1)
     ((zD u hu).2.trans hR)
   have xZ:∀K∈O.erase H,∀J∈P,Kr (K.support X) (J.support X):=by
    intro K hK J hJ
    exact (hO.2 (KJ hK) hHO (TY hK)).mono_right (hPH J hJ)
   have hOE:=jv hO (LS H O)
   have hOP:=jZ hOE hP xZ
   have Ja:C∪D⊆U:=RT hCU (hF D hDF).1
   have Jb:∀E∈F.erase D,Kr (C∪D) E:=by
    intro E hE
    exact RM.mpr ⟨hCF E (KJ hE),
     hFd hDF (KJ hE) (TY hE).symm⟩
   have EA:∀K∈O.erase H∪P,∀u∈C∪D,
     Kr (K.support X) ((ball u δ).support X):=by
    intro K hK u hu
    rcases KT.mp hK with hK| hK<;>rcases KT.mp hu with hu| hu
    ·exact hOC K (KJ hK) u hu
    ·exact (hO.2 (KJ hK) hHO (TY hK)).mono_right (Fd u hu)
    ·exact (hOC H hHO u hu).mono_left (hPH K hK)
    ·exact (hPD u (zD u hu).1 (zD u hu).2 K hK).symm
   obtain ⟨Z,hZ,Hi⟩:=ih (F.erase D) (Po hDF)
    (hFd.mono (LS _ _)) (λE hE=>hF E (KJ hE))
    (O.erase H∪P) hOP (C∪D) Ja Jb EA
   refine ⟨Z,hZ,?_⟩
   have hp:=mm (dN hX hOE xZ) Δ
   have he:=sM hHO Δ
   have hc:=Mu (hCF D hDF)
   have hs:=NP F (λE:JT V=>(E.card:JU)) hDF
   have hc':((C∪D).card:JU)=(C.card:JU)+(D.card:JU):=by exact_mod_cast hc
   rw [hp,hc']at Hi
   nlinarith
  ·obtain ⟨P,hP,hPO,hPF,Gk⟩:=uy hX hO hδ hΔ FE yo
   let W:=C∪F.biUnion id
   have hWU:W⊆U:=by
    intro u hu
    rcases KT.mp hu with hu| hu
    ·exact hCU hu
    ·obtain ⟨D,hD,hu⟩:=KK.mp hu
     exact (hF D hD).1 hu
   have hB:aI X (W.image (λu=>ball u δ)):=
    rg (λu hu=>hUv u (hWU hu)) (hUd.mono hWU)
   have xZ:∀H∈P,∀K∈W.image (λu=>ball u δ),
     Kr (H.support X) (K.support X):=by
    intro H hH K hK
    obtain ⟨u,hu,rfl⟩:=Ko.mp hK
    rcases KT.mp hu with hu| hu
    ·obtain ⟨J,hJ,xC⟩:=hPO H hH
     exact (hOC J hJ u hu).mono_left xC
    ·obtain ⟨D,hD,hu⟩:=KK.mp hu
     exact (hPF u (λJ hJ hh=>xr ⟨D,hD,u,hu,J,hJ,hh⟩) H hH).symm
   refine ⟨P∪W.image (λu=>ball u δ),jZ hP hB xZ,?_⟩
   rw[mm (dN hX hP xZ),
    sN (show 6*Δ'<=δ by linarith)]
   have hCW:Kr C (F.biUnion id):=by
    rw[Kp]
    intro u hu hv
    obtain ⟨D,hD,hv⟩:=KK.mp hv
    exact Kp.mp (hCF D hD) hu hv
   have GM:(F.biUnion id).card=∑D∈F,D.card:=Qf hFd
   have Ed:(W.card:JU)=(C.card:JU)+∑D∈F,(D.card:JU):=by
    dsimp[W]
    rw [Mu hCW,GM,TN,Oh]
   rw[Ed]
   have hsum:0<=∑D∈F,(D.card:JU):=KW (λD _=>Km _)
   have yh:δ/4*(∑D∈F,(D.card:JU))<=
     (∑D∈F,(D.card:JU))*(δ-6*Δ'):=by nlinarith
   nlinarith
end Thin.Geom.Shell
namespace Thin.Geom.Shell
open Finset
variable {V:Type uV6} [JV V] {h:ℕ} {X:V ->Kf h ->JU}
lemma oL (hX:∀v,binary (X v))
  (q:ℕ) (δ Δ:ℕ ->JU) (U:ℕ ->JT V) (F:ℕ ->JT (JT V))
  (hδ:∀i<q,0<δ i) (hΔ:∀i<q,2*δ i<=Δ i)
  (Eb:∀i≤q,0<=Δ i) (yo:∀i<q,6*Δ (i+1)<=δ i/2)
  (hUv:∀i<q,∀u∈U i,(ball u (δ i)).Valid X)
  (hUd:∀i<q,(U i:PE V).Pairwise
   (λu v=>Kr ((ball u (δ i)).support X) ((ball v (δ i)).support X)))
  (hFd:∀i<q,(F i:PE (JT V)).Pairwise Kr)
  (hF:∀i<q,∀D∈F i,D⊆U i∧D.Nonempty∧
   (∀u∈D,∀v∈D,af (X u) (X v)<=Δ i)∧36*Δ i<=(D.card:JU)*δ i):
  ∃Z:JT (Shell V),aI X Z∧
   (∑i∈Sl q,δ i*(∑D∈F i,(D.card:JU)))/4<=bj (Δ q) Z:=by
 have hex:∀j≤q,∃Z:JT (Shell V),aI X Z∧
   (∑i∈Sl j,δ i*(∑D∈F i,(D.card:JU)))/4<=bj (Δ j) Z:=by
  intro j
  induction j with
  | zero=>
   intro _
   exact ⟨∅,rf,by simp[bj]⟩
  | succ j ih=>
   intro hj
   have hjq:j<q:=by omega
   obtain ⟨O,hO,Gk⟩:=ih (by omega)
   obtain ⟨Z,hZ,hZp⟩:=vj hX (hδ j hjq) (hΔ j hjq)
    (Eb (j+1) hj) (yo j hjq) (U j) (hUv j hjq) (hUd j hjq)
    (F j) (hFd j hjq) (hF j hjq) O hO ∅ (OP _) (by simp) (by simp)
   refine ⟨Z,hZ,?_⟩
   simp only[SB,Xa,OE,LZ]at hZp
   rw [sum_range_succ]
   linarith
 exact hex q OZ
structure cx (X:V ->Kf h ->JU) (δ Δ:JU)where
 mf:JT (JT V)
 nonempty:mf.Nonempty
 radius_pos:0<δ
 pc:(mf:PE (JT V)).Pairwise Kr
 fX:(mf.biUnion id:PE V).Pairwise
  (λu v=>Kr ((ball u δ).support X) ((ball v δ).support X))
 qW:∀D∈mf,2<=D.card
 eT:∀D∈mf,∀u∈D,∀v∈D,af (X u) (X v)<=Δ
 wH:∀D∈mf,36*Δ<=(D.card:JU)*δ
lemma cx.wF (hX:∀v,binary (X v)) {δ Δ:JU}
  (F:cx X δ Δ) {u:V} (hu:u∈F.mf.biUnion id):
  (ball u δ).Valid X:=by
 obtain ⟨D,hD,huD⟩:=KK.mp hu
 have xu:=F.qW D hD
 obtain ⟨v,hv,hvu⟩:=Rv (by omega:1<D.card) u
 have hvU:v∈F.mf.biUnion id:=KK.mpr ⟨D,hD,hv⟩
 have AQ:=dz hX u v (F.fX hu hvU hvu.symm)
 refine ⟨OZ,F.radius_pos,λ_=>rfl,⟨u,by simp[ball,bH]⟩,v,?_⟩
 change δ<=af (X v) (X u)
 rw [cp]
 linarith [F.radius_pos]
lemma cx.scale (hX:∀v,binary (X v)) {δ Δ:JU}
  (F:cx X δ Δ):2*δ<=Δ:=by
 obtain ⟨D,hD⟩:=F.nonempty
 have xu:=F.qW D hD
 obtain ⟨u,hu⟩:=Ly.mp (by omega:0<D.card)
 obtain ⟨v,hv,hvu⟩:=Rv (by omega:1<D.card) u
 have huU:u∈F.mf.biUnion id:=KK.mpr ⟨D,hD,hu⟩
 have hvU:v∈F.mf.biUnion id:=KK.mpr ⟨D,hD,hv⟩
 exact (dz hX u v (F.fX huU hvU hvu.symm)).trans
  (F.eT D hD u hu v hv)
end Thin.Geom.Shell
namespace Thin.MG
open Finset Thin.Geom Thin.Geom.Shell
lemma ky {n m h:ℕ} (G:MG n m) {k:ℕ}
  (hk:G.aC k) (X:Kf n ->Kf h ->JU) (hX:∀v,binary (X v))
  {O:JT (Shell (Kf n))} (hO:aI X O):
  (k:JU)*bj 0 O<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 have hb:=G.jI hk X (λv=>aw (hX v))
  (λH:O=>X H.val.center) (λH=>hX H.val.center)
  (λH:O=>H.val.inner) (λH:O=>H.val.outer)
  (λH=>(hO.1 H.val H.property).2.1.le)
  (λH=>(hO.1 H.val H.property).2.2.2.1)
  (λH=>(hO.1 H.val H.property).2.2.2.2) ?_
 ·convert hb using 2
  rw [bj,LY O (λH:Shell (Kf n)=>H.outer-H.inner)]
  apply Ks rfl
  intro H hH
  simp only[capacity,Nk,RG]
  exact MR (sB (hO.1 H hH)).le
 ·intro H K hne w hw ya
  exact Lo.mp (hO.2 H.property K.property (Nl.ne hne))
   ⟨hw,ya.2.1,KN ya.1⟩ ⟨hw,ya.2.2.2,KN ya.2.2.1⟩
lemma oc {n m h:ℕ} (G:MG n m) {k:ℕ}
  (hk:G.aC k) (X:Kf n ->Kf h ->JU) (hX:∀v,binary (X v))
  (q:ℕ) (δ Δ:ℕ ->JU) (F:∀i,cx X (δ i) (Δ i))
  (yo:∀i,i+1<q ->Δ (i+1)<=δ i/12):
  (k:JU)/4*(∑i∈Sl q,δ i*(∑D∈(F i).mf,(D.card:JU)))<=
   ∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 let D:=λi=>if i<q then Δ i else 0
 have hD0:∀i≤q,0<=D i:=by
  intro i hi
  dsimp [D]
  split_ifs with hh
  ·linarith[(F i).scale hX,(F i).radius_pos]
  ·exact OZ
 obtain ⟨Z,hZ,hZp⟩:=oL hX q δ D
  (λi=>(F i).mf.biUnion id) (λi=>(F i).mf)
  (λi _=>(F i).radius_pos)
  (λi hi=>by simpa[D,hi] using (F i).scale hX) hD0
  (by
   intro i hi
   dsimp [D]
   split_ifs with hh
   ·linarith[yo i hh]
   ·linarith[(F i).radius_pos])
  (λi _ u hu=>(F i).wF hX hu)
  (λi _=>(F i).fX)
  (λi _=>(F i).pc)
  (by
   intro i hi S hS
   refine ⟨?_,?_,?_,?_⟩
   ·intro u hu;exact KK.mpr ⟨S,hS,hu⟩
   ·exact Ly.mp (by have:=(F i).qW S hS;omega)
   ·simpa[D,hi] using (F i).eT S hS
   ·simpa[D,hi] using (F i).wH S hS)
 simp only[D,VM,ite_false]at hZp
 have hmul:=JX hZp (Km k:(0:JU)<=k)
 have HK:=G.ky hk X hX hZ
 nlinarith
end Thin.MG
end OAI
namespace OAI
universe uE uι BP uV DZ uV2 uV3 uV4 uV5 uV6 HM uη
open scoped Classical
open Matrix
namespace Thin.Spectral
open Finset LinearMap
open scoped InnerProductSpace
variable {E:Type uE} [OV E] [Pw JU E]
 [Kn JU E]
def cD (T:E→ₗ[JU] E):JU:=Ls JU E (T.adjoint∘ₗ T)
lemma du {ι:Type uι} [Kd ι] (b:PN ι JU E) (T:E→ₗ[JU] E):
  cD T=∑i,‖T (b i)‖^2:=by
 rw[cD,LH _ b]
 simp only[LinearMap.comp_apply,Pf,MY]
lemma vc (T:E→ₗ[JU] E):0<=cD T:=by
 rw[du (Nc JU E)]
 positivity
lemma tR (T:E→ₗ[JU] E):cD T.adjoint=cD T:=by
 rw[cD,adjoint_adjoint,PA,cD]
omit [Kn JU E]in
lemma si (T:E→ₗ[JU] E) {ι:Type BP} [Kd ι] (b:PN ι JU E):
  |LinearMap.trace JU E T|<=∑i,‖T (b i)‖:=by
 rw[LH _ b]
 apply (Rn _ _).trans
 apply Kq
 intro i hi
 calc
  |⟪b i,T (b i)⟫_ℝ|<=‖b i‖*‖T (b i)‖:=abs_real_inner_le_norm _ _
  _=‖T (b i)‖:=by rw[b.orthonormal.norm_eq_one,ML]
lemma gu (T:E→ₗ[JU] E) (i:Kf (JY JU E)):
  ‖T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)‖=T.singularValues i:=by
 let h:=T.isSymmetric_adjoint_comp_self
 let b:=h.eigenvectorBasis rfl
 have he:=h.apply_eigenvectorBasis rfl i
 have he':=KD (λx=>⟪b i,x⟫_ℝ) he
 change ⟪b i,T.adjoint (T (b i))⟫_ℝ=⟪b i,h.eigenvalues rfl i•b i⟫_ℝ at he'
 rw[Pf,MY,Wh,
  MY,b.orthonormal.norm_eq_one,SW,Mq]at he'
 rw[T.singularValues_fin rfl i,<-he',Real.sqrt_sq (LK _)]
lemma mA (T:E→ₗ[JU] E):
  |LinearMap.trace JU E T|<=∑i:Kf (JY JU E),T.singularValues i:=by
 simpa only[gu] using si T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl)
lemma lR (T:E→ₗ[JU] E):
  cD T=∑i:Kf (JY JU E),T.singularValues i^2:=by
 rw[du (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl)]
 simp only[gu]
lemma nn (K:OG JU E):K.starProjection.toLinearMap.IsSymmetric:=by
 intro u v
 exact K.inner_starProjection_left_eq_right u v
lemma uN (K:OG JU E):
  K.starProjection.toLinearMap∘ₗ K.starProjection.toLinearMap=K.starProjection.toLinearMap:=by
 ext v
 exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)
lemma rK (K:OG JU E):
  Ls JU E K.starProjection.toLinearMap=(JY JU K:JU):=by
 exact (show LinearMap.IsProj K K.starProjection.toLinearMap from
  ⟨K.starProjection_apply_mem,λv hv=>K.starProjection_eq_self_iff.mpr hv⟩).trace
lemma kR (K:OG JU E) (v:E):
  ⟪v,K.starProjection v⟫_ℝ=‖K.starProjection v‖^2:=by
 rw[WE]
 exact K.re_inner_starProjection_eq_normSq v
lemma nN (K:OG JU E) (T:E→ₗ[JU] E):
  cD (K.starProjection.toLinearMap∘ₗ T)<=cD T:=by
 rw[du (Nc JU E),du (Nc JU E)]
 apply Kq
 intro i hi
 exact KU (LK _) (K.norm_starProjection_apply_le _) 2
lemma qI (K:OG JU E) (T:E→ₗ[JU] E):
  cD (K.starProjection.toLinearMap∘ₗ T)=
   Ls JU E ((T∘ₗ T.adjoint)∘ₗ K.starProjection.toLinearMap):=by
 let P:=K.starProjection.toLinearMap
 have hP:P.adjoint=P:=(nn K).adjoint_eq
 have hPP:P∘ₗ P=P:=uN K
 change Ls JU E ((P∘ₗ T).adjoint∘ₗ (P∘ₗ T))=_
 have heq:(P∘ₗ T).adjoint∘ₗ (P∘ₗ T)=T.adjoint∘ₗ (P∘ₗ T):=by
  rw[adjoint_comp,hP]
  ext v
  change T.adjoint (P (P (T v)))=T.adjoint (P (T v))
  exact KD T.adjoint (KD (λf:E→ₗ[JU] E=>f (T v)) hPP)
 rw[heq,PA,comp_assoc,PA]
lemma rk {d k:ℕ} (hk:k<=d) (s w:Kf d ->JU)
  (hs:WL s) (hn:∀i,0<=s i)
  (hw:∀i,0<=w i∧w i<=1)
  (hsum:(d -k:ℕ)<=∑i,w i):
  (∑i with k<=i.val,s i)<=∑i,s i*w i:=by
 classical
 by_cases hkd:k=d
 ·subst k
  have hz:Ka.filter (λi:Kf d=>d<=i.val)=∅:=by
   apply RH
   intro i hi
   exact (VS i.isLt) (JW.mp hi).2
  rw[hz,Sd]
  exact KW (λi _=>KO (hn i) (hw i).1)
 have Iv:k<d:=MX hk hkd
 let c:=s ⟨k,Iv⟩
 let L:=Ka.filter (λi:Kf d=>i.val<k)
 let R:=Ka.filter (λi:Kf d=>k<=i.val)
 have hc:0<=c:=hn _
 have Fk:R.card=d -k:=by
  suffices L.card=k by
   have xu:=Os (s:=(Ka:JT (Kf d))) (p:=λi=>i.val<k)
   simp only[Mf,Ld,Ti]at xu
   change L.card+R.card=d at xu
   omega
  change (Ka.filter (λi:Kf d=>i.val<k)).card=k
  calc
   _=(Ka:JT (Kf k)).card:=by
    apply card_bij (λi hi=>(⟨i.val,(JW.mp hi).2⟩:Kf k))
    ·intro i hi;exact Ki _
    ·intro i hi j hj he;exact Xo (KD (λx:Kf k=>x.val) he)
    ·intro j hj
     refine ⟨⟨j.val,j.isLt.trans_le hk⟩,JW.mpr ⟨Ki _,j.isLt⟩,?_⟩
     rfl
   _=k:=by simp
 have yk (f:Kf d ->JU):(∑i∈L,f i)+(∑i∈R,f i)=∑i,f i:=by
  simpa only[L,R,Ti] using (ON Ka (λi:Kf d=>i.val<k) f)
 have hl:c*(∑i∈L,w i)<=∑i∈L,s i*w i:=by
  rw[Lh]
  apply Kq
  intro i hi
  apply Kb (hs (by exact (JW.mp hi).2.le)) (hw i).1
 have hr:(∑i∈R,s i) -∑i∈R,s i*w i<=c*((d -k:ℕ) -∑i∈R,w i):=by
  have xu:(R.card:JU)=∑i∈R,(1:JU):=by simp
  rw [<-Fk,xu,<-Lf,<-Lf,Lh]
  apply Kq
  intro i hi
  have Ib:s i<=c:=hs (by exact (JW.mp hi).2)
  have h:=Kb Ib (Mj.mpr (hw i).2)
  nlinarith
 have hwc:c*((d -k:ℕ) -∑i∈R,w i)<=c*∑i∈L,w i:=by
  apply JX _ hc
  have Ia:=yk w
  linarith
 have Ia:=yk (λi=>s i*w i)
 change (∑i∈R,s i)<=_
 linarith
lemma jG (T:E→ₗ[JU] E) (i:Kf (JY JU E)):
  T.isSymmetric_adjoint_comp_self.eigenvalues rfl i=T.singularValues i^2:=by
 let h:=T.isSymmetric_adjoint_comp_self
 let b:=h.eigenvectorBasis rfl
 have he':=KD (λx=>⟪b i,x⟫_ℝ) (h.apply_eigenvectorBasis rfl i)
 change ⟪b i,T.adjoint (T (b i))⟫_ℝ=⟪b i,h.eigenvalues rfl i•b i⟫_ℝ at he'
 rw[Pf,MY,Wh,
  MY,b.orthonormal.norm_eq_one,SW,Mq]at he'
 rw[<-he']
 exact KD (λx:JU=>x^2) (gu T i)
lemma ur (T:E→ₗ[JU] E):
  Ls JU E T.adjoint=Ls JU E T:=by
 rw[LH _ (Nc JU E),
  LH _ (Nc JU E)]
 apply Ks rfl
 intro i hi
 rw [Pf,WE]
lemma ig (K:OG JU E) (T:E→ₗ[JU] E):
  cD (K.starProjection.toLinearMap∘ₗ T)=
   ∑i:Kf (JY JU E),T.adjoint.singularValues i^2*
    ⟪T.adjoint.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i,
     K.starProjection (T.adjoint.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)⟫_ℝ:=by
 let h:=T.adjoint.isSymmetric_adjoint_comp_self
 let b:=h.eigenvectorBasis rfl
 rw [qI,LH _ b]
 apply Ks rfl
 intro i hi
 have he:(T∘ₗ T.adjoint) (b i)=h.eigenvalues rfl i•b i:=by
  calc
   _=(T.adjoint.adjoint∘ₗ T.adjoint) (b i):=by rw[adjoint_adjoint]
   _=_:=h.apply_eigenvectorBasis rfl i
 change ⟪b i,(T∘ₗ T.adjoint) (K.starProjection (b i))⟫_ℝ=_
 rw[<-T.isSymmetric_self_comp_adjoint,he,real_inner_smul_left,
  jG]
lemma pr (T C:E→ₗ[JU] E) {k:ℕ}
  (hk:k<=JY JU E) (hC:JY JU (Od C)<=k):
  (∑i:Kf (JY JU E)with k<=i.val,T.adjoint.singularValues i^2)<=
   cD (T -C):=by
 let K:=(Od C)ᗮ
 let P:=K.starProjection.toLinearMap
 let b:=T.adjoint.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
 let w:=λi=>⟪b i,K.starProjection (b i)⟫_ℝ
 have hw (i:Kf (JY JU E)):0<=w i∧w i<=1:=by
  change 0<=⟪b i,K.starProjection (b i)⟫_ℝ∧_
  rw [kR]
  constructor
  ·positivity
  ·have hh:=K.norm_starProjection_apply_le (b i)
   rw [b.orthonormal.norm_eq_one]at hh
   dsimp [w]
   rw [kR]
   exact (KU (LK _) hh 2).trans_eq (SW _)
 have hsum:((JY JU E -k:ℕ):JU)<=∑i,w i:=by
  have hh:=(Od C).finrank_add_finrank_orthogonal
  have hd:JY JU E -k<=JY JU K:=by dsimp[K];omega
  calc
   _<=(JY JU K:JU):=by exact_mod_cast hd
   _=∑i,w i:=by rw[<-rK,LH _ b];rfl
 have hs:WL (λi:Kf (JY JU E)=>T.adjoint.singularValues i^2):=by
  intro i j hij
  exact KU (T.adjoint.singularValues_nonneg _) (T.adjoint.singularValues_antitone hij) 2
 have hb:=rk hk (λi=>T.adjoint.singularValues i^2) w hs
  (λ_=>LW _) hw hsum
 have hPC:P∘ₗ C=0:=by
  ext x
  change K.starProjection (C x)=0
  apply K.starProjection_apply_eq_zero_iff.mpr
  change C x∈(Od C)ᗮᗮ
  rw [Submodule.orthogonal_orthogonal]
  exact LinearMap.mem_range_self C x
 have heq:P∘ₗ (T -C)=P∘ₗ T:=by rw[comp_sub,hPC,RG]
 calc
  _<=∑i:Kf (JY JU E),T.adjoint.singularValues i^2*w i:=hb
  _=cD (P∘ₗ T):=(ig K T).symm
  _=cD (P∘ₗ (T -C)):=KD cD heq.symm
  _<=cD (T -C):=nN K (T -C)
omit [Pw JU E] [Kn JU E]in
lemma uz {V:Type uV} [JV V] (F:JT V) (hF:F.Nonempty)
  (Y:V ->E) {δ:JU} (hδ:0<=δ):
  ∃S:JT V,S⊆F∧S.Nonempty∧
   (∀u∈S,∀v∈S,u≠v ->δ<‖Y u -Y v‖)∧
   ∀u∈F,∃v∈S,‖Y u -Y v‖<=δ:=by
 classical
 let sep:JT V ->Prop:=λS=>∀u∈S,∀v∈S,u≠v ->δ<‖Y u -Y v‖
 let:DecidablePred sep:=λ_=>Classical.propDecidable _
 let good:=F.powerset.filter sep
 have yM:good.Nonempty:=⟨∅,JW.mpr ⟨OQ.mpr (OP _),by simp[sep]⟩⟩
 obtain ⟨S,hS,xN⟩:=Pj good card yM
 obtain ⟨hSF,xI⟩:=JW.mp hS
 have xw:∀u∈F,∃v∈S,‖Y u -Y v‖<=δ:=by
  intro u hu
  by_contra! hn
  have huS:u∉S:=by
   intro huS
   have h:=hn u huS
   simp only[TC,Xl]at h
   linarith
  have Di:MT u S∈good:=by
   apply JW.mpr
   refine ⟨OQ.mpr (insert_subset hu (OQ.mp hSF)),?_⟩
   intro x hx y hy hxy
   rcases KQ.mp hx with hxU| hxS
   ·subst x
    rcases KQ.mp hy with hyU| hyS
    ·exact (hxy hyU.symm).elim
    ·exact hn y hyS
   ·rcases KQ.mp hy with hyU| hyS
    ·subst y
     rw [norm_sub_rev];exact hn x hxS
    ·exact xI x hxS y hyS hxy
  have hh:=xN _ Di
  rw [Ng huS]at hh
  omega
 refine ⟨S,OQ.mp hSF,?_,xI,xw⟩
 obtain ⟨u,hu⟩:=hF
 obtain ⟨v,hv,_⟩:=xw u hu
 exact ⟨v,hv⟩
omit [Pw JU E] [Kn JU E]in
lemma nE (x y:E):‖x-y‖^2<=2*(‖x‖^2+‖y‖^2):=by
 have hn:=norm_sub_le x y
 have hx:=LK x
 have hy:=LK y
 have hh:‖x-y‖^2<=(‖x‖+‖y‖)^2:=KU (LK _) hn 2
 nlinarith [LW (‖x‖-‖y‖)]
omit [Kn JU E]in
lemma qo {ι:Type DZ} [Kd ι] (b:Module.Basis ι JU E)
  (T:E→ₗ[JU] E) (K:OG JU E) (h:∀i,T (b i)∈K):
  Od T<=K:=by
 rintro _ ⟨x,rfl⟩
 rw [<-b.sum_repr x,ND]
 apply K.sum_mem
 intro i hi
 rw [QP]
 exact K.smul_mem _ (h i)
omit [Kn JU E]in
lemma nU {V:Type uV2} [JV V] (S:JT V)
  (Y:V ->E) {yi:V} (zW:yi∈S):
  JY JU (MI JU
   ((λv=>Y v -Y yi) '' (S:PE V)))<=S.card -1:=by
 classical
 let A:=(S.erase yi).image (λv=>Y v -Y yi)
 have heq:MI JU ((λv=>Y v -Y yi) '' (S:PE V))=
   MI JU (A:PE E):=by
  apply LA
  ·apply SS.mpr
   rintro _ ⟨v,hv,rfl⟩
   by_cases heq:v=yi
   ·simp[heq]
   ·exact Oa (Ko.mpr ⟨v,LF.mpr ⟨heq,hv⟩,rfl⟩)
  ·apply UW
   intro x hx
   obtain ⟨v,hv,rfl⟩:=Ko.mp hx
   exact ⟨v,KJ hv,rfl⟩
 rw[heq]
 exact (Sb A).trans ((Oy).trans_eq (OM zW))
lemma iT {V:Type uV3} [JV V]
  (Y:V ->E) (u v:Kf (JY JU E) ->V)
  (b:PN (Kf (JY JU E)) JU E)
  (T:E→ₗ[JU] E) (hT:∀i,T (b i)=Y (u i) -Y (v i))
  {p:ℕ} (hp:1<=p) (hpd:p<=JY JU E)
  {r:JU} (hr:0<r)
  (hrT:32*(JY JU E:JU)*r=
   ∑i:Kf (JY JU E)with p -1<=i.val,T.adjoint.singularValues i^2):
  ∃S:JT V,S⊆(Ka.image u∪Ka.image v)∧p<S.card∧
   (∀x∈S,∀y∈S,x≠y ->2*Kw r<‖Y x -Y y‖):=by
 classical
 let F:=Ka.image u∪Ka.image v
 have hd:0<JY JU E:=Lm (by omega) hpd
 have hF:F.Nonempty:=⟨u ⟨0,hd⟩,MV _ (Ko.mpr ⟨⟨0,hd⟩,Ki _,rfl⟩)⟩
 obtain ⟨S,hSF,zU,xI,xw⟩:=uz F hF Y (show 0<=2*Kw r by positivity)
 refine ⟨S,hSF,?_,xI⟩
 by_contra! hSp
 obtain ⟨yi,zW⟩:=zU
 let c:V ->V:=λx=>if hx:x∈F then Ox (xw x hx)else yi
 have hcS (x:V):c x∈S:=by
  dsimp[c]
  split
  ·exact (Ni (xw _ ‹_›)).1
  ·exact zW
 have BB (x:V) (hx:x∈F):‖Y x -Y (c x)‖^2<=4*r:=by
  have hh:=(Ni (xw x hx)).2
  have he:c x=Ox (xw x hx):=UH hx
  rw [he]
  have hsq:=KU (LK _) hh 2
  nlinarith [Mk hr.le]
 have hu (i):u i∈F:=MV _ (Ko.mpr ⟨i,Ki _,rfl⟩)
 have hv (i):v i∈F:=NH _ (Ko.mpr ⟨i,Ki _,rfl⟩)
 let C:=b.toBasis.constr JU (λi=>Y (c (u i)) -Y (c (v i)))
 let K:=MI JU ((λx=>Y x -Y yi) '' (S:PE V))
 have hCK:Od C<=K:=by
  apply qo b.toBasis
  intro i
  change C (b.toBasis i)∈K
  rw [SF]
  have huK:Y (c (u i)) -Y yi∈K:=Oa ⟨_,hcS _,rfl⟩
  have hvK:Y (c (v i)) -Y yi∈K:=Oa ⟨_,hcS _,rfl⟩
  convert K.sub_mem huK hvK using 1;abel
 have Fs:JY JU (Od C)<=p -1:=
  (QL hCK).trans ((nU S Y zW).trans (Nat.sub_le_sub_right hSp 1))
 have yU:=pr T C ((Nat.sub_le p 1).trans hpd) Fs
 rw [<-hrT]at yU
 have Ej:cD (T -C)<=16*(JY JU E:JU)*r:=by
  have Ew (i:Kf (JY JU E)):‖(T -C) (b i)‖^2<=16*r:=by
   rw[LinearMap.sub_apply,hT]
   change‖(Y (u i) -Y (v i)) -C (b.toBasis i)‖^2<=_
   rw [SF]
   have heq:(Y (u i) -Y (v i)) -(Y (c (u i)) -Y (c (v i)))=
    (Y (u i) -Y (c (u i))) -(Y (v i) -Y (c (v i))):=by abel
   rw[heq]
   have hh:=nE (Y (u i) -Y (c (u i))) (Y (v i) -Y (c (v i)))
   linarith [BB (u i) (hu i),BB (v i) (hv i)]
  rw[du b]
  calc
   _<=∑i:Kf (JY JU E),(16*r):=Kq (λi _=>Ew i)
   _=_:=by simp;ring
 have hdr:(0:JU)<JY JU E:=by exact_mod_cast hd
 nlinarith [Ow hdr hr]
private def tail {d:ℕ} (s:Kf d ->JU) (p:ℕ):=∑i with p<=i.val+1,s i
private def block {d:ℕ} (s:Kf d ->JU) (p:ℕ):=∑i with p<=i.val+1∧i.val+1<2*p,s i
private lemma wv {d:ℕ} (s:Kf d ->JU) (p:ℕ):
  tail s p=block s p+tail s (2*p):=by
 classical
 have hh:=ON (Ka.filter (λi:Kf d=>p<=i.val+1))
  (λi=>i.val+1<2*p) s
 have heq:(Ka.filter (λi:Kf d=>p<=i.val+1)).filter (λi=>¬i.val+1<2*p)=
   Ka.filter (λi:Kf d=>2*p<=i.val+1):=by
  ext i
  simp only[JW,Ki,Ms]
  omega
 rw[heq]at hh
 simpa only[filter_filter,tail,block] using hh.symm
private lemma wj {d:ℕ} (s:Kf d ->JU) (p:ℕ):
  block s p^2<=(p:JU)*tail (λi=>s i^2) p:=by
 classical
 let B:=Ka.filter (λi:Kf d=>p<=i.val+1∧i.val+1<2*p)
 have xu:B.card<=p:=by
  have hh:B.card<=(Sl p).card:=by
   apply Uc (λi:Kf d=>i.val+1-p)
   ·intro i hi
    have h:=(JW.mp hi).2
    exact PL.mpr (by dsimp;omega)
   ·intro i hi j hj hij
    have hi':=(JW.mp hi).2
    have hj':=(JW.mp hj).2
    apply Xo
    dsimp at hij
    omega
  simpa using hh
 have hsum:(∑i∈B,s i^2)<=tail (λi=>s i^2) p:=by
  apply KY
  ·intro i hi;exact JW.mpr ⟨Ki _,(JW.mp hi).2.1⟩
  ·intro i hi hn;positivity
 have hcs:=Mv B s (λ_=>(1:JU))
 simp only[Mq,SW,LG,LL,Mq]at hcs
 calc
  _<=(∑i∈B,s i^2)*(B.card:JU):=hcs
  _<=tail (λi=>s i^2) p*(p:JU):=
   Sw hsum (by exact_mod_cast xu) (by positivity)
    (KW (λ_ _=>LW _))
  _=_:=LQ _ _
lemma mT {d p₀ L:ℕ} (s:Kf d ->JU)
  (hs:∀i,0<=s i) (_hp₀:1<=p₀) (hL:0<L)
  (xw:d<2^L*p₀) (xx:0<tail s p₀):
  ∃p:ℕ,p₀<=p∧p<=d∧
   tail s p₀^2<=(L:JU)^2*((p:JU)*tail (λi=>s i^2) p):=by
 classical
 let p:ℕ ->ℕ:=λj=>2^j*p₀
 let M:ℕ ->JU:=λj=>(p j:JU)*tail (λi=>s i^2) (p j)
 obtain ⟨j,hj,xN⟩:=Pj (Sl L) M (nonempty_range_iff.mpr (QQ hL))
 have hM:0<=M j:=KO (Km _) (KW (λ_ _=>LW _))
 have hzero:tail s (p L)=0:=by
  apply Oc
  intro i hi
  have hh:=(JW.mp hi).2
  dsimp [p]at hh
  omega
 have Ex (i:ℕ):p (i+1)=2*p i:=by dsimp[p];rw[UB];ring
 have yk (i:ℕ):tail s (p i) -tail s (p (i+1))=block s (p i):=by
  rw[Ex,wv s (p i)]
  ring
 have hsum:(∑i∈Sl L,block s (p i))=tail s p₀:=by
  conv_lhs=>enter [2,i];rw[<-yk]
  rw [sum_range_sub',hzero]
  simp [p]
 have hbound (i:ℕ) (hi:i∈Sl L):block s (p i)<=Kw (M j):=by
  have hh:=(wj s (p i)).trans (xN i hi)
  have hn:0<=block s (p i):=KW (λi _=>hs i)
  nlinarith [Mk hM,Mw (M j)]
 have yZ:tail s p₀<=(L:JU)*Kw (M j):=by
  rw[<-hsum]
  calc
   _<=∑i∈Sl L,Kw (M j):=Kq hbound
   _=_:=by simp
 have hsq:tail s p₀^2<=(L:JU)^2*M j:=by
  have hh:=KU xx.le yZ 2
  rw [TX,Mk hM]at hh
  exact hh
 have hpd:p j<=d:=by
  by_contra! hpd
  have hzero:tail (λi=>s i^2) (p j)=0:=by
   apply Oc
   intro i hi
   have hh:=(JW.mp hi).2
   omega
  dsimp[M]at hsq
  rw [hzero,Nk,Nk]at hsq
  nlinarith
 refine ⟨p j,?_,hpd,hsq⟩
 have hpow:1<=2^j:=Nat.one_le_pow _ _ (by omega)
 simpa only[ML,p] using (Nat.mul_le_mul_right p₀ hpow)
lemma kH {d:ℕ} (hd:0<d) (s:Kf d ->JU)
  (hs:∀i,0<=s i) {a τ:JU} (ha:0<a) (ha1:a<=1) (hτ:0<τ)
  (yY:τ<=∑i,s i) (Jo:a*d*(∑i,s i^2)<=τ^2):
  ∃p L:ℕ,a*d/16<p∧p<=d∧0<L∧
   (L:JU)<=5+Kv 2 (1/a)∧
   9*τ^2<=16*(L:JU)^2*((p:JU)*tail (λi=>s i^2) p):=by
 classical
 let f:=⌊a*d/16⌋₊
 let p₀:=f+1
 have hdr:(0:JU)<d:=by exact_mod_cast hd
 have had:0<=a*d/16:=by positivity
 have hf:(f:JU)<=a*d/16:=RU had
 have Gh:a*d/16<(p₀:JU):=by simpa only[p₀,TN,VE] using Um (a*d/16)
 have Ca:1<=p₀:=by dsimp[p₀];omega
 have Ev:p₀<=d:=by
  have hf':(f:JU)<d:=by nlinarith
  have hfn:f<d:=by exact_mod_cast hf'
  dsimp [p₀];omega
 let I:=Ka.filter (λi:Kf d=>i.val<f)
 have xu:I.card<=f:=by
  have hh:I.card<=(Sl f).card:=by
   apply Uc (λi:Kf d=>i.val)
   ·intro i hi;exact PL.mpr (JW.mp hi).2
   ·intro i hi j hj hij;exact Xo hij
  simpa using hh
 have Jn:∑i∈I,s i<=τ/4:=by
  have hcs:=Mv I s (λ_=>(1:JU))
  simp only[Mq,SW,LG,LL,Mq]at hcs
  have hsum:(∑i∈I,s i^2)<=∑i,s i^2:=
   KY (Mo _) (λi hi hn=>LW _)
  have Fb:(I.card:JU)<=a*d/16:=(by exact_mod_cast xu:(I.card:JU)<=f).trans hf
  have Ej:=Sw hsum Fb (Km _) (KW (λ_ _=>LW _))
  have Ix:0<=∑i∈I,s i:=KW (λi _=>hs i)
  nlinarith
 have yk:(∑i∈I,s i)+tail s p₀=∑i,s i:=by
  have hh:=ON Ka (λi:Kf d=>i.val<f) s
  have heq:Ka.filter (λi:Kf d=>¬i.val<f)=
    Ka.filter (λi:Kf d=>p₀<=i.val+1):=by
   ext i
   simp only[JW,Ki,Ms]
   dsimp [p₀]
   omega
  rw[heq]at hh
  exact hh
 have FV:3*τ/4<=tail s p₀:=by linarith
 let q:=d/p₀
 let L:=q.log2+1
 have hq:q≠0:=by
  have hqp:0<q:=Nat.div_pos Ev (by omega)
  omega
 have hL:0<L:=by dsimp[L];omega
 have xw:d<2^L*p₀:=by
  have hh:q<2^L:=(Nat.log2_lt hq).mp (by dsimp[L];omega)
  exact (Nat.div_lt_iff_lt_mul (by omega)).mp hh
 have Il:(0:JU)<p₀:=by exact_mod_cast (show 0<p₀ by omega)
 have Eu:(q:JU)<=16/a:=by
  have hh:(q:JU)*p₀<=d:=by exact_mod_cast (Nat.div_mul_le_self d p₀)
  have hqn:(0:JU)<=q:=Km _
  apply (Li ha).mpr
  nlinarith
 have yC:(L:JU)<=5+Kv 2 (1/a):=by
  have zX:(0:JU)<q:=by exact_mod_cast (Qj hq)
  have Bu:=(SP (by norm_num:(1:JU)<2) zX (by positivity:(0:JU)<16/a)).mpr Eu
  have Jm:=Real.log2_le_logb q
  have EH:Kv 2 (16/a)=4+Kv 2 (1/a):=by
   rw[show (16:JU)/a=2^4*(1/a) by ring,Xd (by norm_num) (QQ (by positivity:(0:JU)<1/a)),Real.logb_pow]
   norm_num
  rw[EH]at Bu
  dsimp [L]
  push_cast
  linarith
 obtain ⟨p,hpp,hpd,zY⟩:=mT s hs Ca hL xw (by linarith)
 refine ⟨p,L,Gh.trans_le (by exact_mod_cast hpp),hpd,hL,yC,?_⟩
 have HX:0<=tail s p₀:=by linarith
 have hh:=KU (by positivity:0<=3*τ/4) FV 2
 nlinarith
lemma pd (T:E→ₗ[JU] E):
  Ls JU E T^2<=(JY JU E:JU)*cD T:=by
 let b:=Nc JU E
 have hh:=si T b
 have hn:0<=∑i,‖T (b i)‖:=KW (λ_ _=>LK _)
 have hsq:=KU (Vl _) hh 2
 have hcs:=Mv Ka (λi=>‖T (b i)‖) (λ_=>(1:JU))
 simp only[Mq,SW,LG,Mf,Ld,
  LL,Mq]at hcs
 rw[<-du b]at hcs
 rw [WV]at hsq
 exact hsq.trans (hcs.trans_eq (LQ _ _))
lemma nc {V:Type uV4} [JV V]
  (Y:V ->E) (u v:Kf (JY JU E) ->V)
  (b:PN (Kf (JY JU E)) JU E)
  (T:E→ₗ[JU] E) (hT:∀i,T (b i)=Y (u i) -Y (v i))
  {a:JU} (ha:0<a) (yY:0< |LinearMap.trace JU E T|)
  (yS:a*JY JU E*cD T<=Ls JU E T^2):
  a<=1∧∃S:JT V,∃r:JU,0<r∧
   S⊆(Ka.image u∪Ka.image v)∧2<=S.card∧
   a*JY JU E/16<=S.card∧
   9*Ls JU E T^2<=
    512*JY JU E*(5+Kv 2 (1/a))^2*(S.card*r)∧
   (∀x∈S,∀y∈S,x≠y ->2*Kw r<‖Y x -Y y‖):=by
 classical
 let d:=JY JU E
 let τ:=|LinearMap.trace JU E T|
 have FM:τ^2=Ls JU E T^2:=WV _
 have DK:0<τ^2:=Nw yY
 have Bp:=pd T
 have hdn:(0:JU)<d:=by
  have hf:=vc T
  dsimp [d]
  by_contra! hn
  have hz:(JY JU E:JU)=0:=LA hn (Km _)
  rw [hz,OE]at Bp
  nlinarith
 have hd:0<d:=by exact_mod_cast hdn
 have DU:0<cD T:=by nlinarith
 have ha1:a<=1:=by
  have hh:0<(d:JU)*cD T:=Ow hdn DU
  have hh':a*((d:JU)*cD T)<=(d:JU)*cD T:=by
   calc
    _=a*d*cD T:=by ring
    _<=Ls JU E T^2:=yS
    _<=_:=Bp
  exact (mul_le_mul_iff_left₀ hh).mp (by simpa only[LQ,ML] using hh')
 let s:=λi:Kf d=>T.adjoint.singularValues i
 have hs (i:Kf d):0<=s i:=T.adjoint.singularValues_nonneg i
 have hsum:τ<=∑i,s i:=by
  simpa only[ur] using mA T.adjoint
 have hsq:a*d*(∑i,s i^2)<=τ^2:=by
  rw[<-lR T.adjoint,tR,FM]
  exact yS
 obtain ⟨p,L,DP,hpd,hL,yC,zY⟩:=kH hd s hs ha ha1 yY hsum hsq
 have hpp:1<=p:=by
  have In:(0:JU)<p:=MW (by positivity) DP
  have:0<p:=by exact_mod_cast In
  omega
 let yp:=tail (λi=>s i^2) p
 have BV:0<yp:=by
  have hn:0<=yp:=KW (λ_ _=>LW _)
  by_contra! hh
  have hz:yp=0:=LA hh hn
  change 9*τ^2<=16*(L:JU)^2*((p:JU)*yp)at zY
  rw [hz,Nk,Nk]at zY
  nlinarith
 let r:=yp/(32*d)
 have hr:0<r:=Ou BV (by positivity)
 have hrt:32*(d:JU)*r=yp:=by dsimp[r];field_simp
 have heq:yp=
   ∑i:Kf d with p-1<=i.val,T.adjoint.singularValues i^2:=by
  unfold yp tail
  apply Ks
  ·ext i
   simp only[JW,Ki,Ms]
   omega
  ·intro i hi;rfl
 obtain ⟨S,hSF,hpS,xI⟩:=iT Y u v b T hT hpp hpd hr (hrt.trans heq)
 have Gn:(p:JU)<=S.card:=by exact_mod_cast hpS.le
 have hSr:0<=(S.card:JU)*r:=KO (Km _) hr.le
 have hpr:(p:JU)*r<=S.card*r:=Kb Gn hr.le
 have hLr:(0:JU)<L:=by exact_mod_cast hL
 have Gz:0<=5+Kv 2 (1/a):=hLr.le.trans yC
 have IX:=KU hLr.le yC 2
 refine ⟨ha1,S,r,hr,hSF,by omega,DP.le.trans Gn,?_,xI⟩
 have Ey:9*τ^2<=512*(d:JU)*(L:JU)^2*((p:JU)*r):=by
  change 9*τ^2<=16*(L:JU)^2*((p:JU)*yp)at zY
  rw [<-hrt]at zY
  convert zY using 1;ring
 rw[<-FM]
 calc
  _<=512*(d:JU)*(L:JU)^2*((p:JU)*r):=Ey
  _<=512*(d:JU)*(L:JU)^2*(S.card*r):=
   JX hpr (by positivity)
  _<=_:=Kb (JX IX (by positivity)) hSr
lemma la {a ε:JU} (ha:0<a) (ha1:a<=1)
  (hε:0<ε) (BC:ε<1/3):
  ε^2*a^ε*(5+Kv 2 (1/a))^2<=16:=by
 let t:=Ny (1/a)
 have ht:0<=t:=WC (by exact (one_le_div ha).mpr ha1)
 have FQ:t=-Ny a:=by dsimp[t];rw[Xs (by norm_num) ha.ne'];simp
 have GA:(1/2:JU)<=Ny 2:=by linarith[Real.log_two_gt_d9]
 have yC:5+Kv 2 (1/a)<=5+2*t:=by
  dsimp[Kv]
  have hh:t/Ny 2<=2*t:=(KS (by linarith:0<Real.log 2)).mpr (by nlinarith)
  linarith
 have Gz:0<=5+Kv 2 (1/a):=by
  have hh:=Ri (by norm_num:(1:JU)<2) ((one_le_div ha).mpr ha1)
  linarith
 let z:=ε*t/2
 have hz:0<=z:=by dsimp[z];positivity
 have EP:MH (-z)<=1:=by rw[<-Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
 have he1:MH (-1)<=1/2:=by
  rw[Real.exp_neg]
  simpa only[WK] using
   (inv_anti₀ (by norm_num:(0:JU)<2) (by linarith[Real.add_one_le_exp 1]:(2:JU)<=Real.exp 1))
 have CZ:z*MH (-z)<=1/2:=(Real.mul_exp_neg_le_exp_neg_one z).trans he1
 have Ck:ε*(5+Kv 2 (1/a))*MH (-z)<=4:=by
  have hh:=Kb (JX yC hε.le) (TP (-z)).le
  have h5:=JX EP (show 0<=5*ε by positivity)
  dsimp [z]at CZ
  nlinarith
 have heq:MH (-z)^2=a^ε:=by
  rw[<-Real.exp_nat_mul,Real.rpow_def_of_pos ha]
  congr 1
  dsimp [z]
  rw [FQ]
  ring
 have hn:0<=ε*(5+Kv 2 (1/a))*MH (-z):=by positivity
 have hh:=KU hn Ck 2
 rw [TX,TX,heq]at hh
 nlinarith
lemma lz {V:Type uV5} [JV V]
  (Y:V ->E) (u v:Kf (JY JU E) ->V)
  (b:PN (Kf (JY JU E)) JU E)
  (T:E→ₗ[JU] E) (hT:∀i,T (b i)=Y (u i) -Y (v i))
  {a ε:JU} (ha:0<a) (yY:0< |LinearMap.trace JU E T|)
  (yS:a*JY JU E*cD T<=Ls JU E T^2)
  (hε:0<ε) (BC:ε<1/3):
  a<=1∧∃S:JT V,∃r:JU,0<r∧
   S⊆(Ka.image u∪Ka.image v)∧2<=S.card∧
   ε^2*a*JY JU E<=1024*S.card∧
   ε^2*a^ε*Ls JU E T^2<=
    1024*JY JU E*(S.card*r)∧
   (∀x∈S,∀y∈S,x≠y ->2*Kw r<‖Y x -Y y‖):=by
 obtain ⟨ha1,S,r,hr,hSF,hS2,xu,yC,xI⟩:=
  nc Y u v b T hT ha yY yS
 have he2:ε^2<=64:=by nlinarith
 have hd:0<=(JY JU E:JU):=Km _
 have hSr:0<=(S.card:JU)*r:=KO (Km _) hr.le
 have hpow:0<=ε^2*a^ε:=KO (LW _) (Ln ha.le _)
 have hh:=JX yC hpow
 have hb:=Kb (la ha ha1 hε BC)
  (show 0<=512*(JY JU E:JU)*(S.card*r) by positivity)
 refine ⟨ha1,S,r,hr,hSF,hS2,?_,?_,xI⟩
 ·have hc:a*JY JU E<=16*S.card:=by linarith
  have hh:=JX hc (LW ε)
  have hb:=Kb he2 (show 0<=16*(S.card:JU) by positivity)
  nlinarith
 ·have h9:9*(ε^2*a^ε*Ls JU E T^2)<=
    8192*JY JU E*(S.card*r):=by
   calc
    _<=ε^2*a^ε*
     (512*JY JU E*(5+Kv 2 (1/a))^2*(S.card*r)):=by
      nlinarith only[hh]
    _=(ε^2*a^ε*(5+Kv 2 (1/a))^2)*
      (512*JY JU E*(S.card*r)):=by ring
    _<=_:=by nlinarith only[hb]
  have hn:0<=(JY JU E:JU)*(S.card*r):=KO hd hSr
  nlinarith
lemma gS {V:Type uV6} {ι:Type HM} {η:Type uη} [JV V]
  [Kd ι] [Kd η] [JV ι] [JV η]
  (Y:V ->KI JU η) (u v:ι ->V)
  (j:ι ->η) (hj:MN j) {a ε:JU}
  (ha:0<a) (hε:0<ε) (BC:ε<1/3)
  (xB:0<(∑i,(Y (u i) -Y (v i)).ofLp (j i))^2)
  (hbound:a*Kl ι*(∑i,‖Y (u i)-Y (v i)‖^2)<=
   (∑i,(Y (u i)-Y (v i)).ofLp (j i))^2):
  a<=1∧∃S:JT V,∃r:JU,0<r∧
   S⊆(Ka.image u∪Ka.image v)∧2<=S.card∧
   ε^2*a*Kl ι<=1024*S.card∧
   ε^2*a^ε*(∑i,(Y (u i)-Y (v i)).ofLp (j i))^2<=
    1024*Kl ι*(S.card*r)∧
   (∀x∈S,∀y∈S,x≠y ->2*Kw r<‖Y x-Y y‖):=by
 classical
 let Y':V ->KI JU ι:=λx=>Qt 2 (λi=>(Y x).ofLp (j i))
 let BL:=EuclideanSpace.basisFun ι JU
 let T:=BL.toBasis.constr JU (λi=>Y' (u i)-Y' (v i))
 have CM (i:ι):T (BL i)=Y' (u i)-Y' (v i):=
  BL.toBasis.constr_basis JU _ i
 have htr:Ls JU (KI JU ι) T=
   ∑i,(Y (u i)-Y (v i)).ofLp (j i):=by
  rw[LH _ BL]
  apply Ks rfl
  intro i hi
  rw [CM,EuclideanSpace.basisFun_inner]
  rfl
 have hn (x y:V):‖Y' x-Y' y‖^2<=‖Y x-Y y‖^2:=by
  simp only[SA]
  change (∑i,‖(Y x-Y y).ofLp (j i)‖^2)<=∑i,‖(Y x-Y y).ofLp i‖^2
  rw [<-Re (f:=λi=>‖(Y x-Y y).ofLp i‖^2) hj.injOn]
  exact KY (Mo _) (by intros;positivity)
 have hf:cD T<=∑i,‖Y (u i)-Y (v i)‖^2:=by
  rw[du BL]
  exact Kq (λi _=>by rw[CM];exact hn _ _)
 let e:Kf (JY JU (KI JU ι))≃ι:=
  (finCongr OX).trans (MQ ι).symm
 let b:=BL.reindex e.symm
 have hT:∀i,T (b i)=Y' (u (e i))-Y' (v (e i)):=by
  intro i
  simpa only[b,OrthonormalBasis.reindex_apply,Equiv.symm_symm] using CM (e i)
 have yS:a*JY JU (KI JU ι)*cD T<=
   Ls JU (KI JU ι) T^2:=by
  rw[htr,OX]
  exact (JX hf (by positivity)).trans hbound
 have yY:0< |LinearMap.trace JU (KI JU ι) T|:=by
  rw[htr]
  exact abs_pos.mpr (sq_pos_iff.mp xB)
 obtain ⟨ha1,S,r,hr,hSF,hS2,xu,yh,xI⟩:=
  lz Y' (u∘e) (v∘e) b T hT ha yY yS hε BC
 rw[htr,OX]at yh
 rw [OX]at xu
 refine ⟨ha1,S,r,hr,?_,hS2,xu,yh,?_⟩
 ·intro x hx
  rcases KT.mp (hSF hx)with hh| hh
  ·obtain ⟨i,hi,rfl⟩:=Ko.mp hh
   exact MV _ (Ko.mpr ⟨e i,Ki _,rfl⟩)
  ·obtain ⟨i,hi,rfl⟩:=Ko.mp hh
   exact NH _ (Ko.mpr ⟨e i,Ki _,rfl⟩)
 ·intro x hx y hy hxy
  exact (xI x hx y hy hxy).trans_le ((Wv (LK _) (LK _)).mp (hn x y))
end Thin.Spectral
end OAI
namespace OAI
universe uV uI uV2 uV3 uI2 uJ
open scoped Classical
open Matrix
namespace Thin.Geom
open Finset
open scoped Classical
variable {V:Type uV} {I:Type uI} [JV V] [JV I] {h:ℕ}
omit [JV V]in
lemma fp (X:V ->Kf h ->JU) (u v:V) {r:JU}
  (xI:2*r<=af (X u) (X v)):
  Kr ((Shell.ball u r).support X) ((Shell.ball v r).support X):=by
 apply Lo.mpr
 intro z hz hz'
 have hx:=bL (X u) z (X v)
 rw [cp (X u) z]at hx
 have FH:=hz.2.1
 have FF:=hz'.2.1
 change af z (X u)<r at FH
 change af z (X v)<r at FF
 linarith
lemma rO (X:V ->Kf h ->JU) (F:JT V) (hF:F.Nonempty)
  {r:JU} (hr:0<=r):
  ∃S:JT V,S⊆F∧S.Nonempty∧
   (∀u∈S,∀v∈S,u≠v ->r<af (X u) (X v))∧
   ∀u∈F,∃v∈S,af (X u) (X v)<=r:=by
 let sep:JT V ->Prop:=λS=>∀u∈S,∀v∈S,u≠v ->r<af (X u) (X v)
 let good:=F.powerset.filter sep
 have yM:good.Nonempty:=⟨∅,JW.mpr ⟨OQ.mpr (OP _),by simp[sep]⟩⟩
 obtain ⟨S,hS,xN⟩:=Pj good card yM
 obtain ⟨hSF,xI⟩:=JW.mp hS
 have xw:∀u∈F,∃v∈S,af (X u) (X v)<=r:=by
  intro u hu
  by_contra! hn
  have huS:u∉S:=by
   intro huS
   have hh:=hn u huS
   rw [bH]at hh
   linarith
  have Di:MT u S∈good:=by
   apply JW.mpr
   refine ⟨OQ.mpr (insert_subset hu (OQ.mp hSF)),?_⟩
   intro x hx y hy hxy
   rcases KQ.mp hx with rfl| hxS
   ·rcases KQ.mp hy with rfl| hyS
    ·exact (hxy rfl).elim
    ·exact hn y hyS
   ·rcases KQ.mp hy with rfl| hyS
    ·rw[cp];exact hn x hxS
    ·exact xI x hxS y hyS hxy
  have hh:=xN _ Di
  rw [Ng huS]at hh
  omega
 refine ⟨S,OQ.mp hSF,?_,xI,xw⟩
 obtain ⟨u,hu⟩:=hF
 obtain ⟨v,hv,_⟩:=xw u hu
 exact ⟨v,hv⟩
omit [JV V]in
lemma oV (S:JT V) (T:JT I) (f:V ->I)
  (hf:∀u∈S,f u∈T) (w:I ->JU) (hw:∀i∈T,0<w i)
  {c:JU} (hc:0<c):
  ∃J:JT I,J⊆T∧
   (∀i∈J,(S.filter (λu=>f u=i)).Nonempty∧
    c*w i<=((S.filter (λu=>f u=i)).card:JU))∧
   (S.card:JU)-c*(∑i∈T,w i)<=∑i∈J,((S.filter (λu=>f u=i)).card:JU):=by
 let J:=T.filter (λi=>c*w i<=((S.filter (λu=>f u=i)).card:JU))
 have hsum:(∑i∈T,((S.filter (λu=>f u=i)).card:JU))=S.card:=by
  rw[<-Oh]
  congr 1
  exact sum_card_fiberwise_eq_card_filter S T f|>.trans (by
   congr 1
   exact filter_eq_self.mpr hf)
 refine ⟨J,KE _ _,?_,?_⟩
 ·intro i hi
  obtain ⟨hi,hci⟩:=JW.mp hi
  refine ⟨Ly.mp ?_,hci⟩
  have hh:=Ow hc (hw i hi)
  have:(0:JU)<(S.filter (λu=>f u=i)).card:=hh.trans_le hci
  exact_mod_cast this
 ·have hbound:∑i∈T,((S.filter (λu=>f u=i)).card:JU)<=
    (∑i∈T,if i∈J then ((S.filter (λu=>f u=i)).card:JU)else 0)+c*(∑i∈T,w i):=by
   rw[Lh,<-KP]
   apply Kq
   intro i hi
   by_cases hiJ:i∈J
   ·rw[NO hiJ]
    linarith [Ow hc (hw i hi)]
   ·rw[NK hiJ,NY]
    exact XC (Mm (λhh=>hiJ (JW.mpr ⟨hi,hh⟩)))
  rw[hsum]at hbound
  have he:(∑i∈T,if i∈J then ((S.filter (λu=>f u=i)).card:JU)else 0)=
    ∑i∈J,((S.filter (λu=>f u=i)).card:JU):=by
   rw[<-LP]
   congr 1
   exact filter_mem_eq_inter.trans (inter_eq_right.mpr (KE _ _))
  rw[he]at hbound
  linarith
end Thin.Geom
namespace Thin.Geom
open Finset Shell
open scoped Classical
variable {V:Type uV2} [JV V] {h:ℕ} {X:V ->Kf h ->JU}
lemma sa (S W:JT V) (hS:S.Nonempty) (hW:W.Nonempty)
  {δ D:JU} (hδ:0<δ) (hD:δ<=D)
  (xI:(S:PE V).Pairwise (λu v=>
   Kr ((ball u δ).support X) ((ball v δ).support X)))
  (xw:∀u∈S,∃v∈W,af (X u) (X v)<=3*D)
  (xF:432*D*(W.card:JU)<=δ*(S.card:JU)):
  ∃F:cx X δ (6*D),
   δ*(S.card:JU)/2<=δ*(∑B∈F.mf,(B.card:JU)):=by
 have hD0:0<D:=hδ.trans_le hD
 obtain ⟨w0,hw0⟩:=hW
 have hex:∀u:V,∃v∈W,u∈S ->af (X u) (X v)<=3*D:=by
  intro u
  by_cases hu:u∈S
  ·obtain ⟨v,hv,hvu⟩:=xw u hu
   exact ⟨v,hv,λ_=>hvu⟩
  ·exact ⟨w0,hw0,λhh=>(hu hh).elim⟩
 choose f hfW Cs using hex
 let fiber:=λi=>S.filter (λu=>f u=i)
 let c:JU:=216*D/δ
 have hc:0<c:=by dsimp[c];positivity
 obtain ⟨J,hJW,hJ,xO⟩:=oV S W f (λu _=>hfW u)
  (λ_=>(1:JU)) (λ_ _=>Qu) hc
 have Br:(∑i∈J,((fiber i).card:JU))>=(S.card:JU)/2:=by
  have Ae:c*(W.card:JU)<=(S.card:JU)/2:=by
   dsimp[c]
   rw [NW]
   apply (KS hδ).mpr
   nlinarith
  simp only[LG,LL,Mq]at xO
  dsimp [fiber]
  linarith
 have IY:J.Nonempty:=by
  by_contra hh
  rw [MU.mp hh,Sd]at Br
  have hs0:(0:JU)<S.card:=by exact_mod_cast Ly.mpr hS
  linarith
 have hinj:NR fiber J:=by
  intro i hi j hj hij
  obtain ⟨u,hu⟩:=(hJ i hi).1
  have huj:u∈fiber j:=hij▸hu
  exact (JW.mp hu).2.symm.trans (JW.mp huj).2
 have zr:∀i∈J,fiber i⊆S:=λi _=>KE _ _
 let F:cx X δ (6*D):={
  mf:=J.image fiber
  nonempty:=IY.image fiber
  radius_pos:=hδ
  pc:=by
   intro A hA B hB hAB
   obtain ⟨i,hi,rfl⟩:=Ko.mp hA
   obtain ⟨j,hj,rfl⟩:=Ko.mp hB
   apply Kp.mpr
   intro u hui huj
   have hij:=(JW.mp hui).2.symm.trans (JW.mp huj).2
   exact hAB (KD fiber hij)
  fX:=by
   intro u hu v hv huv
   obtain ⟨A,hA,huA⟩:=KK.mp hu
   obtain ⟨B,hB,hvB⟩:=KK.mp hv
   obtain ⟨i,hi,rfl⟩:=Ko.mp hA
   obtain ⟨j,hj,rfl⟩:=Ko.mp hB
   exact xI (zr i hi huA) (zr j hj hvB) huv
  qW:=by
   intro A hA
   obtain ⟨i,hi,rfl⟩:=Ko.mp hA
   have hh:=(hJ i hi).2
   have JS:(216:JU)<=c:=(Li hδ).mpr (by nlinarith)
   have:(2:JU)<=(fiber i).card:=by dsimp[fiber];nlinarith
   exact_mod_cast this
  eT:=by
   intro A hA u hu v hv
   obtain ⟨i,hi,rfl⟩:=Ko.mp hA
   have hui:=(JW.mp hu).2
   have hvi:=(JW.mp hv).2
   have hu':=Cs u (zr i hi hu)
   have hv':=Cs v (zr i hi hv)
   rw [hui]at hu'
   rw [hvi,cp (X v) (X i)]at hv'
   have FO:=bL (X u) (X i) (X v)
   linarith
  wH:=by
   intro A hA
   obtain ⟨i,hi,rfl⟩:=Ko.mp hA
   have hh:=(hJ i hi).2
   rw [Mq]at hh
   have hm:=(KS hδ).mp hh
   nlinarith}
 refine ⟨F,?_⟩
 have he:(∑B∈F.mf,(B.card:JU))=∑i∈J,((fiber i).card:JU):=
  Re hinj
 rw[he]
 nlinarith [JX Br hδ.le]
end Thin.Geom
namespace Thin.Geom
open Finset Shell
open scoped Classical
variable {V:Type uV3} {I:Type uI2} {J:Type uJ} [JV V] [Kd I] [Kd J]
 [JV I] [JV J] {h:ℕ}
lemma lN (X:V ->Kf h ->JU) (Y:V ->KI JU J)
  (u v:I ->V) (j:I ->J) (hj:MN j)
  (hN:0<Kl I) {a ε c₁:JU}
  (ha:0<a) (hε:0<ε) (BC:ε<1/3) (hc:0<c₁)
  (yX:∀i,0<=(Y (u i)-Y (v i)).ofLp (j i)∧
   c₁<=((Y (u i)-Y (v i)).ofLp (j i))^2)
  (hbound:a*Kl I*(∑i,‖Y (u i)-Y (v i)‖^2)<=
   (∑i,(Y (u i)-Y (v i)).ofLp (j i))^2)
  (xA:∀x y,‖Y x-Y y‖^2<=af (X x) (X y)):
  a<=1∧∃S:JT V,∃δ:JU,0<δ∧
   S⊆(Ka.image u∪Ka.image v)∧2<=S.card∧
   ε^2*a*Kl I<=1024*S.card∧
   (S.card:JU)*δ=a^ε*c₁*Kl I/(1024/ε^2)∧
   (S:PE V).Pairwise (λx y=>
    Kr ((ball x δ).support X) ((ball y δ).support X)):=by
 let N:JU:=Kl I
 let A:JU:=∑i,(Y (u i)-Y (v i)).ofLp (j i)
 have hN0:0<N:=by dsimp[N];exact_mod_cast hN
 have Gc:∀i,Kw c₁<=(Y (u i)-Y (v i)).ofLp (j i):=by
  intro i
  exact (Tu).mpr ⟨(yX i).1,(yX i).2⟩
 have hsum:N*Kw c₁<=A:=by
  simpa only[LG,LL,Mf,N,A] using Kq (λi (_:i∈Ka)=>Gc i)
 have hA0:0<A:=(Ow hN0 (Real.sqrt_pos.mpr hc)).trans_le hsum
 have hA2:c₁*N^2<=A^2:=by
  have hh:=Wv (by positivity:0<=N*Real.sqrt c₁) hA0.le|>.mpr hsum
  rw [TX,Mk hc.le]at hh
  nlinarith
 obtain ⟨ha1,S,r,hr,hSF,hS2,xu,yh,xI⟩:=
  Thin.Spectral.gS Y u v j hj ha hε BC
   (by change 0<A^2;positivity) hbound
 have hS0:(0:JU)<S.card:=by exact_mod_cast (by omega:0<S.card)
 have he2:0<ε^2:=Nw hε
 have hpow:0<a^ε:=KC ha _
 let C:JU:=1024/ε^2
 have hC:0<C:=by dsimp[C];positivity
 let w:=a^ε*c₁*N/C
 let δ:=w/S.card
 have hw:0<w:=by dsimp[w];positivity
 have hδ:0<δ:=Ou hw hS0
 have Jz:w<=(S.card:JU)*r:=by
  have hh:=JX hA2 (show 0<=ε^2*a^ε by positivity)
  change ε^2*a^ε*A^2<=1024*N*(S.card*r)at yh
  have hh':ε^2*a^ε*c₁*N<=1024*(S.card*r):=by
   apply (Lr hN0).mp
   nlinarith
  dsimp[w,C]
  exact (KS (Ou (by norm_num) he2)).mpr (by
   rw[<-Oq]
   apply (Li he2).mpr
   nlinarith)
 have Jx:δ<=r:=(KS hS0).mpr (by nlinarith)
 refine ⟨ha1,S,δ,hδ,hSF,hS2,xu,?_,?_⟩
 ·dsimp[δ,w,C,N]
  field_simp
 ·intro x hx y hy hxy
  apply fp
  have hh:=xI x hx y hy hxy
  have hh':=xA x y
  have hs:(Kw r)^2=r:=Mk hr.le
  have ys:=LK (Y x-Y y)
  have xp:=Mw r
  nlinarith
end Thin.Geom
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG
open Finset
variable {n m:ℕ} (G:MG n m)
def ah (A:JT (Kf n)):JT (Kf m):=
 Ka.filter (λe=>G.left e∈A∧G.right e∈A)
def aF (A:JT (Kf n)) (q:JU):Prop:=
 ∀S:JT (Kf n),S.Nonempty ->S⊂A ->q<=(G.cut (G.ah A) S).card
lemma ay (A:JT (Kf n)) (e:Kf m):
 e∈G.ah A↔G.left e∈A∧G.right e∈A:=by simp[ah]
lemma pM {A S:JT (Kf n)} (hS:S⊆A):
  ((G.ah A).card:JU)=(G.ah S).card+
   (G.ah (A\S)).card+(G.cut (G.ah A) S).card:=by
 have heq:G.ah A=G.ah S∪G.ah (A\S)∪G.cut (G.ah A) S:=by
  ext e
  simp only[KT,ay,cut,JW]
  simp only[KA]
  constructor
  ·intro h
   by_cases hl:G.left e∈S<;>by_cases hr:G.right e∈S<;>tauto
  ·intro h
   rcases h with ((h| h)| h)
   ·exact ⟨hS h.1,hS h.2⟩
   ·exact ⟨h.1.1,h.2.1⟩
   ·exact h.1
 have hd:Kr (G.ah S) (G.ah (A\S)):=by
  rw[Kp]
  intro e he hf
  rw [ay]at he hf
  exact (KA.mp hf.1).2 he.1
 have hd':Kr (G.ah S∪G.ah (A\S)) (G.cut (G.ah A) S):=by
  rw[Kp]
  intro e he hf
  have hc:=(JW.mp hf).2
  rcases KT.mp he with he| he
  ·rw[ay]at he
   tauto
  ·rw[ay]at he
   have hl:=(KA.mp he.1).2
   have hr:=(KA.mp he.2).2
   tauto
 have hc:(G.ah A).card=(G.ah S).card+
   (G.ah (A\S)).card+(G.cut (G.ah A) S).card:=by
  conv_lhs=>rw[heq]
  rw [Mu hd',Mu hd]
 exact_mod_cast hc
def bP (A:JT (Kf n)) (P:JT (JT (Kf n))):Prop:=
 (∀B∈P,B.Nonempty∧B⊆A)∧
 (P:PE (JT (Kf n))).Pairwise Kr∧P.biUnion id=A
lemma jx {A:JT (Kf n)} (hA:A.Nonempty):
  bP A {A}:=by
 refine ⟨?_,?_,by simp⟩
 ·intro B hB
  have heq:=KF.mp hB
  subst B
  exact ⟨hA,Subset.rfl⟩
 ·intro B hB C hC hne
  exact (hne ((KF.mp hB).trans (KF.mp hC).symm)).elim
lemma mx {A B:JT (Kf n)} {P Q:JT (JT (Kf n))}
  (hP:bP A P) (hQ:bP B Q) (hAB:Kr A B):
  bP (A∪B) (P∪Q)∧Kr P Q:=by
 have hd:∀S∈P,∀T∈Q,Kr S T:=by
  intro S hS T hT
  exact hAB.mono (hP.1 S hS).2 (hQ.1 T hT).2
 have hPQ:Kr P Q:=by
  rw[Kp]
  intro S hS hT
  obtain ⟨u,hu⟩:=(hP.1 S hS).1
  exact Kp.mp (hd S hS S hT) hu hu
 refine ⟨⟨?_,?_,?_⟩,hPQ⟩
 ·intro S hS
  rcases KT.mp hS with hS| hS
  ·exact ⟨(hP.1 S hS).1,((hP.1 S hS).2).trans (Pu)⟩
  ·exact ⟨(hQ.1 S hS).1,((hQ.1 S hS).2).trans (Sn)⟩
 ·intro S hS T hT hne
  rcases KT.mp hS with hS| hS<;>rcases KT.mp hT with hT| hT
  ·exact hP.2.1 hS hT hne
  ·exact hd S hS T hT
  ·exact (hd T hT S hS).symm
  ·exact hQ.2.1 hS hT hne
 ·rw[union_biUnion,hP.2.2,hQ.2.2]
lemma oK (A:JT (Kf n)) (hA:A.Nonempty) {q:JU} (_hq:0<=q):
  ∃P:JT (JT (Kf n)),bP A P∧
   (∀B∈P,G.aF B q)∧
   ((G.ah A).card:JU)-(∑B∈P,((G.ah B).card:JU))<=q*((P.card:JU)-1):=by
 induction A using Nu with
 | _ A ih=>
  by_cases xo:G.aF A q
  ·exact ⟨{A},jx hA,by simpa,by simp⟩
  ·obtain ⟨S,zU,hSA,xS⟩:∃S,S.Nonempty∧S⊂A∧
     ((G.cut (G.ah A) S).card:JU)<q:=by
    simp only[aF,not_forall,UA]at xo
    obtain ⟨S,zU,hSA,xS⟩:=xo
    exact ⟨S,zU,hSA,xS⟩
   have hRA:A\S⊂A:=by
    apply Kz.mpr
    refine ⟨Lw,?_⟩
    intro heq
    obtain ⟨u,hu⟩:=zU
    have:u∈A\S:=heq.symm▸hSA.subset hu
    exact (KA.mp this).2 hu
   have IP:(A\S).Nonempty:=by
    apply Sm.mpr
    intro hh
    exact (Kz.mp hSA).2 (Pc hSA.subset hh)
   obtain ⟨P,hP,hPc,hPb⟩:=ih S hSA zU
   obtain ⟨Q,hQ,hQc,hQb⟩:=ih (A\S) hRA IP
   obtain ⟨hPQ,xE⟩:=mx hP hQ (disjoint_sdiff_self_right)
   have xw:S∪(A\S)=A:=union_sdiff_of_subset hSA.subset
   rw [xw]at hPQ
   refine ⟨P∪Q,hPQ,?_,?_⟩
   ·intro B hB
    rcases KT.mp hB with hB| hB
    ·exact hPc B hB
    ·exact hQc B hB
   ·rw[Rf xE,Mu xE,TN]
    have he:=G.pM hSA.subset
    linarith
end Thin.MG
namespace Thin.MG
open Finset
variable {n m:ℕ} (G:MG n m)
def lW (A:JT (Kf n)) (e:Kf m):JU:=
 (if G.left e∈A then 1 else 0)+(if G.right e∈A then 1 else 0)
def volume (R A:JT (Kf n)):JU:=∑e∈G.ah R,G.lW A e
lemma gK {A:JT (Kf n)} {P:JT (JT (Kf n))}
  (hP:bP A P) (v:Kf n):
  (∑B∈P,if v∈B then (1:JU)else 0)=if v∈A then (1:JU)else 0:=by
 by_cases hv:v∈A
 ·obtain ⟨B,hB,hvB⟩:=KK.mp (hP.2.2.symm▸hv)
  rw [NO hv,QV B]
  ·exact NO hvB
  ·intro C hC hCB
   have hvC:v∉C:=λhh=>Kp.mp (hP.2.1 hC hB hCB) hh hvB
   simp [hvC]
  ·exact λhh=>(hh hB).elim
 ·rw[NK hv]
  apply Oc
  intro B hB
  exact NK (λhh=>hv ((hP.1 B hB).2 hh))
lemma rl {A R:JT (Kf n)} {P:JT (JT (Kf n))}
  (hP:bP A P):(∑B∈P,G.volume R B)=G.volume R A:=by
 simp only[volume]
 rw [NA]
 apply Ks rfl
 intro e he
 simp only[lW,KP]
 rw [gK hP,gK hP]
lemma iO {A B:JT (Kf n)} (hBA:B⊆A):
  G.volume A B=((G.cut (G.ah A) B).card:JU)+2*(G.ah B).card:=by
 have xu (E:JT (Kf m)):(E.card:JU)=∑e:Kf m,if e∈E then (1:JU)else 0:=by simp
 rw [xu,xu,Lh,<-KP]
 simp only[volume,ah,LP]
 apply Ks rfl
 intro e he
 simp only[lW,cut,JW,Ki,Ms]
 have hl:=hBA (x:=G.left e)
 have hr:=hBA (x:=G.right e)
 by_cases hlA:G.left e∈A<;>by_cases hrA:G.right e∈A<;>
  by_cases hlB:G.left e∈B<;>by_cases hrB:G.right e∈B<;>
   norm_num[*]at*
lemma qR {A B:JT (Kf n)} (_hBA:B⊆A):
  G.cut (G.ah A) (A\B)=G.cut (G.ah A) B:=by
 ext e
 simp only[cut,JW,ay,KA]
 tauto
lemma iE {A T:JT (Kf n)} {k:JU}
  (hk:0<k) (xo:G.aF A k) (hT:T.Nonempty) (hTA:T⊂A):
  ∃P:JT (JT (Kf n)),bP (A\T) P∧
   (∀B∈P,G.aF B (k/4))∧
   (P.card:JU)*k<=2*(G.cut (G.ah A) T).card:=by
 have hR:(A\T).Nonempty:=by
  apply Sm.mpr
  intro hh
  exact (Kz.mp hTA).2 (Pc hTA.subset hh)
 obtain ⟨P,hP,hPc,Ae⟩:=G.oK (A\T) hR (by positivity:0<=k/4)
 have hBA:∀B∈P,B⊆A:=λB hB=>((hP.1 B hB).2).trans Lw
 have Jp:(P.card:JU)*k<=∑B∈P,((G.cut (G.ah A) B).card:JU):=by
  calc
   _=∑B∈P,k:=by simp
   _<=_:=by
    apply Kq
    intro B hB
    apply xo B (hP.1 B hB).1
    refine Kz.mpr ⟨hBA B hB,?_⟩
    intro heq
    obtain ⟨v,hv⟩:=hT
    have hh:=(hP.1 B hB).2 (heq.symm▸hTA.subset hv)
    exact (KA.mp hh).2 hv
 have JA:(∑B∈P,((G.cut (G.ah A) B).card:JU))+
   2*(∑B∈P,((G.ah B).card:JU))=
   ((G.cut (G.ah A) T).card:JU)+2*(G.ah (A\T)).card:=by
  calc
   _=∑B∈P,G.volume A B:=by
    rw[Lh,<-KP]
    exact Ks rfl (λB hB=>(G.iO (hBA B hB)).symm)
   _=G.volume A (A\T):=G.rl hP
   _=_:=by rw[G.iO Lw,G.qR hTA.subset]
 refine ⟨P,hP,hPc,?_⟩
 nlinarith
end Thin.MG
namespace Thin.MG
open Finset
structure Hier (n:ℕ)where
 nodes:JT (JT (Kf n))
 nonempty:∀A∈nodes,A.Nonempty
 nh:Ka∈nodes
 wy:∀v,{v}∈nodes
 qB:∀A∈nodes,∀B∈nodes,A⊆B∨B⊆A∨Kr A B
 parent:JT (Kf n) ->JT (Kf n)
 py:∀A∈nodes,A≠Ka ->parent A∈nodes
 gE:∀A∈nodes,A≠Ka ->A⊂parent A
 fM:∀A∈nodes,A≠Ka ->∀B∈nodes,A⊂B ->parent A⊆B
end Thin.MG
namespace Thin.MG
open Finset Thin.Geom
variable {n m h:ℕ} (G:MG n m)
lemma lD {R L:JT (Kf n)} {q a b:JU}
  (f:Kf n ->JU) (hab:a<=b) (xo:G.aF R q)
  (hu:∃u∈R,u∈L∧f u<=a) (hv:∃v∈R,b<=f v)
  (AG:∀e∈G.ah R,
   ((G.left e∈L∧G.right e∉L)∨(G.right e∈L∧G.left e∉L)) ->
   b<=f (G.left e)∧b<=f (G.right e)):
  q*(b-a)<=∑e∈G.ah L,
   |clamp a b (f (G.left e))-clamp a b (f (G.right e))|:=by
 have hh:=mr (k:=q) (λe:G.ah L=>G.left e)
  (λe:G.ah L=>G.right e) (λv=>clamp a b (f v)) hab
 rw[<-LY]
 apply hh
 intro t ht
 let S:=R.filter (λv=>v∈L∧f v<t)
 have hSR:S⊆R:=KE _ _
 have hSn:S.Nonempty:=by
  obtain ⟨u,huR,huL,hu⟩:=hu
  exact ⟨u,JW.mpr ⟨huR,huL,MW hu ht.1⟩⟩
 have CN:S⊂R:=by
  apply Kz.mpr
  refine ⟨hSR,?_⟩
  intro heq
  obtain ⟨v,hvR,hv⟩:=hv
  have hh:=(JW.mp (heq.symm▸hvR)).2.2
  linarith [ht.2]
 have hc:=xo S hSn CN
 have Bz:∀e∈G.cut (G.ah R) S,e∈G.ah L∧
   ((f (G.left e)<t∧¬f (G.right e)<t)∨
    (f (G.right e)<t∧¬f (G.left e)<t)):=by
  intro e he
  obtain ⟨heR,xS⟩:=JW.mp he
  obtain ⟨hlR,hrR⟩:=(G.ay _ _).mp heR
  rcases xS with xS| xS
  ·have hl:=(JW.mp xS.1).2
   have hrL:G.right e∈L:=by
     by_contra hh
     have hp:=(AG e heR (KR ⟨hl.1,hh⟩)).1
     linarith [ht.2,hl.2]
   have hr:¬f (G.right e)<t:=λhh=>xS.2 (JW.mpr ⟨hrR,hrL,hh⟩)
   exact ⟨(G.ay _ _).mpr ⟨hl.1,hrL⟩,KR ⟨hl.2,hr⟩⟩
  ·have hr:=(JW.mp xS.1).2
   have hlL:G.left e∈L:=by
     by_contra hh
     have hp:=(AG e heR (KN ⟨hr.1,hh⟩)).2
     linarith [ht.2,hr.2]
   have hl:¬f (G.left e)<t:=λhh=>xS.2 (JW.mpr ⟨hlR,hlL,hh⟩)
   exact ⟨(G.ay _ _).mpr ⟨hlL,hr.1⟩,KN ⟨hr.2,hl⟩⟩
 have xu:(G.cut (G.ah R) S).card<=
   (Ka.filter (λe:G.ah L=>
   (clamp a b (f (G.left e))<t∧¬clamp a b (f (G.right e))<t)∨
   (clamp a b (f (G.right e))<t∧¬clamp a b (f (G.left e))<t))).card:=by
  let F (e:G.cut (G.ah R) S):
     (Ka.filter (λe:G.ah L=>
      (clamp a b (f (G.left e))<t∧¬clamp a b (f (G.right e))<t)∨
      (clamp a b (f (G.right e))<t∧¬clamp a b (f (G.left e))<t))):=
   ⟨⟨e.val,(Bz e.val e.property).1⟩,by
     simp only[JW,Ki,Ms,qU ht]
     exact (Bz e.val e.property).2⟩
  apply QB (f:=F)
  intro e f hh
  apply MB
  exact KD (λx=>x.val.val) hh
 exact hc.trans (by exact_mod_cast xu)
end Thin.MG
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n h:ℕ} (H:Hier n)
def domain (A:JT (Kf n)) (P:JT (JT (Kf n))):JT (JT (Kf n)):=
 H.nodes.filter (λB=>B⊆A∧∀S∈P,¬B⊆S)
def vG (_H:Hier n) (A:JT (Kf n)) (P:JT (JT (Kf n))):JT (Kf n):=
 A\P.biUnion id
lemma mem_domain {A B:JT (Kf n)} {P:JT (JT (Kf n))}:
  B∈H.domain A P↔B∈H.nodes∧B⊆A∧∀S∈P,¬B⊆S:=by
 simp[domain]
lemma tN {A:JT (Kf n)} {P:JT (JT (Kf n))} {v:Kf n}:
  v∈H.vG A P↔v∈A∧∀S∈P,v∉S:=by
 simp[vG]
lemma gV {A:JT (Kf n)} {P:JT (JT (Kf n))}
  (hA:A∈H.nodes) (hP:∀S∈P,S⊂A):A∈H.domain A P:=by
 apply H.mem_domain.mpr
 refine ⟨hA,LO _,?_⟩
 intro S hS hh
 have hs:=hP S hS
 exact (Kz.mp hs).2 (Pc hs.subset hh)
lemma gI {A:JT (Kf n)} {P:JT (JT (Kf n))} {v:Kf n}:
  {v}∈H.domain A P↔v∈H.vG A P:=by
 simp only[mem_domain,H.wy,Ms,Pz,tN]
lemma rX {A B:JT (Kf n)} {P Q:JT (JT (Kf n))}
  (hA:A∈H.nodes) (hB:B∈H.nodes)
  (hP:∀S∈P,S⊂A) (hQ:∀S∈Q,S⊂B):
  (H.domain A P∩H.domain B Q).Nonempty↔
   A∈H.domain B Q∨B∈H.domain A P:=by
 constructor
 ·rintro ⟨C,hC⟩
  obtain ⟨hCA,hCB⟩:=KH.mp hC
  obtain ⟨Ft,hCA,hCP⟩:=H.mem_domain.mp hCA
  obtain ⟨_,hCB,hCQ⟩:=H.mem_domain.mp hCB
  rcases H.qB A hA B hB with hAB| hBA| xE
  ·left
   apply H.mem_domain.mpr
   exact ⟨hA,hAB,λS hS hh=>hCQ S hS (hCA.trans hh)⟩
  ·right
   apply H.mem_domain.mpr
   exact ⟨hB,hBA,λS hS hh=>hCP S hS (hCB.trans hh)⟩
  ·obtain ⟨v,hv⟩:=H.nonempty C Ft
   exact (Kp.mp xE (hCA hv) (hCB hv)).elim
 ·rintro (hAB| hBA)
  ·exact ⟨A,KH.mpr ⟨H.gV hA hP,hAB⟩⟩
  ·exact ⟨B,KH.mpr ⟨hBA,H.gV hB hQ⟩⟩
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
structure aa (n:ℕ)where
 shell:Shell (Kf n)
 ai:JT (Kf n)
 ax:JT (JT (Kf n))
 aK:QG (JT (Kf n))
 deriving JV
namespace aa
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
def bf (B:aa n):JT (JT (Kf n)):=
 B.ax∪B.aK.toFinset
def conflict (B:aa n):=H.domain B.ai B.bf
def eA (B:aa n):=H.vG B.ai B.bf
def lC (B:aa n):JT (Kf n):=B.ai\B.aK.getD ∅
def Shape (B:aa n):Prop:=
 B.ai∈H.nodes∧(∀S∈B.bf,S∈H.nodes∧S⊂B.ai)
def dU (B:aa n):Prop:=
 ∀S∈B.ax,∀e∈G.cut Ka S,
  B.shell.outer<=af (X (G.left e)) (X B.shell.center)∧
  B.shell.outer<=af (X (G.right e)) (X B.shell.center)
def pT (q:JU) (B:aa n):Prop:=
 ∃R:JT (Kf n),R⊆B.lC∧G.aF R q∧
  (∃u∈R,u∈B.eA H∧af (X u) (X B.shell.center)<=B.shell.inner)∧
  (∃v∈R,B.shell.outer<=af (X v) (X B.shell.center))
def Valid (q:JU) (B:aa n):Prop:=
 B.Shape H∧B.dU G X∧B.shell.Valid X∧B.pT H G X q
lemma nh {B:aa n} (hB:B.Shape H):B.ai∈B.conflict H:=
 H.gV hB.1 (λS hS=>(hB.2 S hS).2)
lemma gM {B:aa n} {v:Kf n}:
 v∈B.eA H↔v∈B.ai∧∀S∈B.bf,v∉S:=H.tN
lemma vX {B:aa n} {v:Kf n}:
  v∈B.lC↔v∈B.ai∧∀S∈B.aK.toFinset,v∉S:=by
 cases heq:B.aK<;>simp[lC,heq]
lemma kQ {B:aa n} (hB:B.dU G X)
  {R:JT (Kf n)} (hR:R⊆B.lC):
  ∀e∈G.ah R,
   ((G.left e∈B.eA H∧G.right e∉B.eA H)∨
    (G.right e∈B.eA H∧G.left e∉B.eA H)) ->
   B.shell.outer<=af (X (G.left e)) (X B.shell.center)∧
   B.shell.outer<=af (X (G.right e)) (X B.shell.center):=by
 have hex {u v:Kf n} (hu:u∈B.eA H) (hv:v∈B.lC)
   (hn:v∉B.eA H):∃S∈B.ax,u∉S∧v∈S:=by
  obtain ⟨hu,hup⟩:=(gM H).mp hu
  obtain ⟨hv,hva⟩:=vX.mp hv
  have:∃S∈B.bf,v∈S:=by
   by_contra hh
   push Not at hh
   exact hn ((gM H).mpr ⟨hv,hh⟩)
  obtain ⟨S,hS,hvS⟩:=this
  have hSp:S∈B.ax:=by
   rcases KT.mp hS with hh| hh
   ·exact hh
   ·exact (hva S hh hvS).elim
  exact ⟨S,hSp,hup S hS,hvS⟩
 intro e he xZ
 obtain ⟨hlR,hrR⟩:=(G.ay _ _).mp he
 rcases xZ with xZ| xZ
 ·obtain ⟨S,hS,hl,hr⟩:=hex xZ.1 (hR hrR) xZ.2
  exact hB S hS e (JW.mpr ⟨Ki _,KN ⟨hr,hl⟩⟩)
 ·obtain ⟨S,hS,hr,hl⟩:=hex xZ.1 (hR hlR) xZ.2
  exact hB S hS e (JW.mpr ⟨Ki _,KR ⟨hl,hr⟩⟩)
lemma sA {q:JU} {B:aa n} (hB:B.Valid H G X q):
  q*B.shell.width<=∑e∈G.ah (B.eA H),
   |clamp B.shell.inner B.shell.outer (af (X (G.left e)) (X B.shell.center))-
    clamp B.shell.inner B.shell.outer (af (X (G.right e)) (X B.shell.center))|:=by
 obtain ⟨R,hR,xo,hu,hv⟩:=hB.2.2.2
 exact G.lD _ hB.2.2.1.2.1.le xo hu hv
  (kQ H G X hB.2.1 hR)
lemma fH {q a b:JU} {B:aa n} (hB:B.Valid H G X q)
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer) (hab:a<b):
  ({B with shell:=Shell.bT B.shell.center a b}).Valid H G X q:=by
 refine ⟨hB.1,?_,?_,?_⟩
 ·intro S hS e he
  exact ⟨hb.trans (hB.2.1 S hS e he).1,hb.trans (hB.2.1 S hS e he).2⟩
 ·obtain ⟨u,hu⟩:=hB.2.2.1.2.2.2.1
  obtain ⟨v,hv⟩:=hB.2.2.1.2.2.2.2
  exact ⟨hB.2.2.1.1.trans ha,hab,by simp[Shell.bT],⟨u,hu.trans ha⟩,⟨v,hb.trans hv⟩⟩
 ·obtain ⟨R,hR,xo,⟨u,huR,huL,hu⟩,⟨v,hvR,hv⟩⟩:=hB.2.2.2
  exact ⟨R,hR,xo,⟨u,huR,huL,hu.trans ha⟩,⟨v,hvR,hb.trans hv⟩⟩
end aa
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
def LArr (q:JU) (Z:JT (aa n)):Prop:=
 (∀B∈Z,B.Valid H G X q)∧
 (Z:PE (aa n)).Pairwise (λB D=>
  ¬Kr (B.shell.support X) (D.shell.support X) ->
   Kr (B.conflict H) (D.conflict H))
lemma tO {q:JU} (hX:∀v,binary (X v)) {Z:JT (aa n)}
  (hZ:H.LArr G X q Z):
  q*(∑B∈Z,B.shell.width)<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 let f (B:aa n) (e:Kf m):=
  |clamp B.shell.inner B.shell.outer (af (X (G.left e)) (X B.shell.center))-
   clamp B.shell.inner B.shell.outer (af (X (G.right e)) (X B.shell.center))|
 calc
  _=∑B∈Z,q*B.shell.width:=Lh _ _ _
  _<=∑B∈Z,∑e∈G.ah (B.eA H),f B e:=
    Kq (λB hB=>B.sA H G X (hZ.1 B hB))
  _=∑e:Kf m,∑B∈Z.filter (λB=>e∈G.ah (B.eA H)),f B e:=by
    simp only[ah,LP,JW,Ki,Ms]
    rw [NA]
  _<=_:=by
    apply Kq
    intro e he
    let W:=Z.filter (λB=>e∈G.ah (B.eA H))
    rw [<-LY]
    apply ft (aw (hX _)) (aw (hX _))
     (λB:W=>X B.val.shell.center) (λB=>hX _) _ _
    ·intro B
     exact (hZ.1 B.val (JW.mp B.property).1).2.2.1.2.1.le
    ·intro B D hBD w hw ya
     have hB:B.val∈Z:=(JW.mp B.property).1
     have hD:D.val∈Z:=(JW.mp D.property).1
     have xr:¬Kr (B.val.shell.support X) (D.val.shell.support X):=by
      intro hh
      exact Lo.mp hh ⟨hw,ya.2.1,KN ya.1⟩
       ⟨hw,ya.2.2.2,KN ya.2.2.1⟩
     have xE:=hZ.2 hB hD (λhh=>hBD (MB hh)) xr
     have hlB:=((G.ay _ _).mp (JW.mp B.property).2).1
     have hlD:=((G.ay _ _).mp (JW.mp D.property).2).1
     have hmB:{G.left e}∈B.val.conflict H:=H.gI.mpr hlB
     have hmD:{G.left e}∈D.val.conflict H:=H.gI.mpr hlD
     exact Kp.mp xE hmB hmD
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
def ab (A:JT (Kf n)):JT (Kf m):=
 G.cut (G.ah (H.parent A)) A
def ak (q:JU):Prop:=∀A∈H.nodes,G.aF A q
lemma gh {q:JU} (xo:H.ak G q)
  {A:JT (Kf n)} (hA:A∈H.nodes) (hne:A≠Ka):
  q<=(H.ab G A).card:=
 xo (H.parent A) (H.py A hA hne) A (H.nonempty A hA)
  (H.gE A hA hne)
structure ABag (δ η:JU)where
 ai:JT (Kf n)
 cA:ai∈H.nodes
 jP:ai≠Ka
 al:JT (Kf n)
 nonempty:al.Nonempty
 radius_pos:0<δ
 disjoint:(al:PE (Kf n)).Pairwise (λu v=>
  Kr ((Shell.ball u δ).support X) ((Shell.ball v δ).support X))
 assignment:η*(H.ab G ai).card<=(al.card:JU)
 eR:∀u∈al,u∈ai∧∃e∈H.ab G ai,
  (G.left e=u∨G.right e=u)∧af (X (G.left e)) (X (G.right e))<δ
namespace ABag
variable {H G X} {δ η:JU} (A:H.ABag G X δ η)
def input (P:JT (JT (Kf n))) (u:Kf n):aa n:=
 ⟨Shell.ball u δ,A.ai,P,Qk⟩
lemma wB {P:JT (JT (Kf n))} (hP:∀S∈P,S⊂A.ai)
  {u:Kf n} (hu:u∈A.al) (Dm:(A.input P u).dU G X):
  u∈(A.input P u).eA H:=by
 apply (aa.gM H).mpr
 refine ⟨(A.eR u hu).1,?_⟩
 intro S hS huS
 have hSP:S∈P:=by simpa[aa.bf,input] using hS
 obtain ⟨e,he,heu,hlen⟩:=(A.eR u hu).2
 have he':=(JW.mp he).2
 have xS:e∈G.cut Ka S:=by
  apply JW.mpr
  refine ⟨Ki _,?_⟩
  rcases he' with hh| hh
  ·have Ah:G.right e∉S:=λhs=>hh.2 ((hP S hSP).subset hs)
   rcases heu with heu| heu
   ·exact KR ⟨heu.symm▸huS,Ah⟩
   ·exact (Ah (heu.symm▸huS)).elim
  ·have zZ:G.left e∉S:=λhs=>hh.2 ((hP S hSP).subset hs)
   rcases heu with heu| heu
   ·exact (zZ (heu.symm▸huS)).elim
   ·exact KN ⟨heu.symm▸huS,zZ⟩
 have hp:=Dm S hSP e xS
 rcases heu with heu| heu
 ·have hp:=hp.1
  change δ<=af (X (G.left e)) (X u)at hp
  rw [heu,bH]at hp
  linarith [A.radius_pos]
 ·have hp:=hp.2
  change δ<=af (X (G.right e)) (X u)at hp
  rw [heu,bH]at hp
  linarith [A.radius_pos]
lemma nM (hX:∀v,binary (X v)) {q:JU} (_hq:0<=q)
  (xo:H.ak G q) (yH:1<A.al.card)
  {P:JT (JT (Kf n))} (hP:∀S∈P,S∈H.nodes∧S⊂A.ai)
  {u:Kf n} (hu:u∈A.al) (Dm:(A.input P u).dU G X):
  (A.input P u).Valid H G X (q/4):=by
 obtain ⟨v,hv,hvu⟩:=Rv yH u
 have AQ:=Shell.dz hX u v (A.disjoint hu hv hvu.symm)
 have yv:δ<=af (X v) (X u):=by
  rw[cp]
  linarith [A.radius_pos]
 refine ⟨?_,Dm,?_,?_⟩
 ·refine ⟨A.cA,?_⟩
  intro S hS
  exact hP S (by simpa[input,aa.bf] using hS)
 ·exact ⟨Ml 0,A.radius_pos,by simp[input,Shell.ball],
   ⟨u,by simp[input,Shell.ball,bH]⟩,⟨v,yv⟩⟩
 ·refine ⟨A.ai,?_,?_,⟨u,(A.eR u hu).1,A.wB (λS hS=>(hP S hS).2) hu Dm,?_⟩,
   ⟨v,(A.eR v hv).1,yv⟩⟩
  ·simp[input,aa.lC]
  ·intro S hS hSA
   have hh:=xo A.ai A.cA S hS hSA
   linarith
  ·simp[input,Shell.ball,bH]
end ABag
end Thin.MG.Hier
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n)
lemma gg {A t:JT (Kf n)} {P:JT (JT (Kf n))}
  (ht:t∈H.domain A P) (hP:∀S∈P,S∈H.nodes)
  {S:JT (Kf n)} (hS:S∈P):S⊂t∨Kr S t:=by
 obtain ⟨htn,hta,htP⟩:=H.mem_domain.mp ht
 rcases H.qB S (hP S hS) t htn with hSt| htS| xE
 ·left
  apply Kz.mpr
  refine ⟨hSt,?_⟩
  intro heq
  exact htP S hS (heq▸LO _)
 ·exact (htP S hS htS).elim
 ·exact KN xE
lemma iK {A t:JT (Kf n)} {P:JT (JT (Kf n))}
  (ht:t∈H.domain A P) (hP:∀S∈P,S∈H.nodes):
  H.domain t (P.filter (λS=>S⊂t))=
   (H.domain A P).filter (λC=>C⊆t):=by
 obtain ⟨htn,htA,htP⟩:=H.mem_domain.mp ht
 ext C
 simp only[JW,mem_domain]
 constructor
 ·rintro ⟨hCn,hCt,hCP⟩
  refine ⟨⟨hCn,hCt.trans htA,?_⟩,hCt⟩
  intro S hS hCS
  rcases H.gg ht hP hS with hSt| xE
  ·exact hCP S ⟨hS,hSt⟩ hCS
  ·obtain ⟨v,hv⟩:=H.nonempty C hCn
   exact Kp.mp xE (hCS hv) (hCt hv)
 ·rintro ⟨⟨hCn,hCA,hCP⟩,hCt⟩
  exact ⟨hCn,hCt,λS hS=>hCP S hS.1⟩
lemma lY (A t:JT (Kf n)) (P:JT (JT (Kf n))):
  H.domain A (MT t P)=(H.domain A P).filter (λC=>¬C⊆t):=by
 ext C
 simp only[mem_domain,JW,KQ]
 constructor
 ·rintro ⟨hCn,hCA,hCP⟩
  exact ⟨⟨hCn,hCA,λS hS=>hCP S (KN hS)⟩,hCP t (KR rfl)⟩
 ·rintro ⟨⟨hCn,hCA,hCP⟩,hCt⟩
  exact ⟨hCn,hCA,λS hS=>by rcases hS with rfl| hS;exact hCt;exact hCP S hS⟩
namespace aa
variable (G:MG n m) (X:Kf n ->Kf h ->JU)
def aY (B:aa n) (t:JT (Kf n)) (a b:JU):aa n:=
 ⟨Shell.bT B.shell.center a b,t,B.ax.filter (λS=>S⊂t),Qk⟩
def aV (B:aa n) (t:JT (Kf n)) (a b:JU):aa n:=
 ⟨Shell.bT B.shell.center a b,B.ai,B.ax,some t⟩
lemma gy {B:aa n} (yl:B.Shape H) (hno:B.aK=Qk)
  {t:JT (Kf n)} (ht:t∈B.conflict H) (a b c d:JU):
  (B.aY t a b).conflict H=(B.conflict H).filter (λC=>C⊆t)∧
  (B.aV t c d).conflict H=(B.conflict H).filter (λC=>¬C⊆t):=by
 have heq:B.bf=B.ax:=by simp[bf,hno]
 have hP:∀S∈B.ax,S∈H.nodes:=λS hS=>(yl.2 S (heq.symm▸hS)).1
 have ht':t∈H.domain B.ai B.ax:=by simpa only[conflict,heq] using ht
 constructor
 ·simpa only[conflict,aY,bf,Rx,Wk,hno] using
   H.iK ht' hP
 ·simpa only[conflict,aV,bf,Option.toFinset_some,union_singleton,hno,Rx,Wk] using
   H.lY B.ai t B.ax
lemma ll {B:aa n} (yl:B.Shape H) (hno:B.aK=Qk)
  {t:JT (Kf n)} (ht:t∈B.conflict H) (a b c d:JU):
  Kr ((B.aY t a b).conflict H) ((B.aV t c d).conflict H):=by
 obtain ⟨h1,h2⟩:=gy H yl hno ht a b c d
 rw [h1,h2,Kp]
 intro C hC hD
 exact (JW.mp hD).2 (JW.mp hC).2
lemma ov {B:aa n} (hB:B.dU G X)
  {u v:Kf n} {e:Kf m}
  (he:(G.left e=u∧G.right e=v)∨(G.left e=v∧G.right e=u))
  (hu:af (X u) (X B.shell.center)<B.shell.outer):
  ∀S∈B.ax,u∈S↔v∈S:=by
 intro S hS
 have hn:e∉G.cut Ka S:=by
  intro hc
  have hh:=hB S hS e hc
  rcases he with he| he
  ·rw[he.1]at hh
   linarith [hh.1]
  ·rw[he.2]at hh
   linarith [hh.2]
 simp only[cut,JW,Ki,Ms]at hn
 rcases he with he| he<;>simp only[he.1,he.2]at hn<;>tauto
lemma vm {q a b δ:JU} {B:aa n}
  (hB:B.Valid H G X (q/4)) (hno:B.aK=Qk)
  (hq:0<=q) (xo:H.ak G q)
  {t:JT (Kf n)} (ht:t∈B.conflict H) (zG:t⊂B.ai)
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer)
  (hδ:0<δ) (hab:a+δ<b-δ)
  {R:JT (Kf n)} (hR:R⊆H.parent t\t)
  (hRc:G.aF R (q/4))
  {u₁ u₂ zT CX:Kf n} (yV:u₁∈t) (zF:u₂∈t)
  (Az:zT∈R) (BR:CX∈R)
  (AD:af (X u₁) (X B.shell.center)<=a+δ)
  (AA:b-δ<=af (X u₂) (X B.shell.center))
  (Ax:af (X zT) (X B.shell.center)<=a)
  (Aw:b<=af (X CX) (X B.shell.center))
  {e:Kf m} (he:(G.left e=u₁∧G.right e=zT)∨
   (G.left e=zT∧G.right e=u₁)):
  (B.aY t (a+δ) (b-δ)).Valid H G X (q/4)∧
  (B.aV t a b).Valid H G X (q/4):=by
 have htn:=(H.mem_domain.mp ht).1
 have Ek:t≠Ka:=by
  intro hh
  have:=zG.not_subset (by simp[hh])
  exact this
 have zA:H.parent t⊆B.ai:=
  H.fM t htn Ek B.ai hB.1.1 zG
 have hp:∀S∈B.ax,S∈H.nodes∧S⊂B.ai:=
  λS hS=>hB.1.2 S (MV _ hS)
 have HV:t∈H.domain B.ai B.ax:=by
  simpa only[conflict,bf,hno,Rx,Wk] using ht
 have Ay:zT∉t:=(KA.mp (hR Az)).2
 have zx:∀S∈B.ax,u₁∈S↔zT∈S:=
  ov G X hB.2.1 he (by linarith)
 have AF:∀S∈B.ax,u₁∉S∧zT∉S:=by
  intro S hS
  rcases H.gg HV (λS hS=>(hp S hS).1) hS with hSt| xE
  ·have hvS:zT∉S:=λhh=>Ay (hSt.subset hh)
   exact ⟨λhh=>hvS ((zx S hS).mp hh),hvS⟩
  ·have huS:u₁∉S:=λhh=>Kp.mp xE hh yV
   exact ⟨huS,λhh=>huS ((zx S hS).mpr hh)⟩
 constructor
 ·refine ⟨?_,?_,?_,?_⟩
  ·refine ⟨htn,?_⟩
   intro S hS
   have hS':S∈B.ax∧S⊂t:=by
    simpa[bf,aY] using hS
   exact ⟨(hp S hS'.1).1,hS'.2⟩
  ·intro S hS e he
   have hS':S∈B.ax:=(JW.mp hS).1
   have hh:=hB.2.1 S hS' e he
   exact ⟨(by dsimp[aY,Shell.bT];linarith[hh.1]),
    (by dsimp[aY,Shell.bT];linarith[hh.2])⟩
  ·refine ⟨?_,hab,by simp[aY,Shell.bT],⟨u₁,AD⟩,⟨u₂,AA⟩⟩
   dsimp [aY,Shell.bT]
   linarith [hB.2.2.1.1]
  ·refine ⟨t,?_,?_,⟨u₁,yV,?_,AD⟩,⟨u₂,zF,AA⟩⟩
   ·simp[lC,aY]
   ·intro S hSn hSt
    exact (by linarith:q/4<=q).trans (xo t htn S hSn hSt)
   ·apply (gM H).mpr
    refine ⟨yV,?_⟩
    intro S hS
    have hS':S∈B.ax∧S⊂t:=by
     simpa[bf,aY] using hS
    exact (AF S hS'.1).1
 ·refine ⟨?_,?_,?_,?_⟩
  ·refine ⟨hB.1.1,?_⟩
   intro S hS
   have hS':S∈B.ax∨S=t:=by
    simpa[bf,aV,or_comm] using hS
   rcases hS' with hS| rfl
   ·exact hp S hS
   ·exact ⟨htn,zG⟩
  ·intro S hS e he
   have hh:=hB.2.1 S hS e he
   exact ⟨hb.trans hh.1,hb.trans hh.2⟩
  ·refine ⟨?_,?_,by simp[aV,Shell.bT],⟨zT,Ax⟩,⟨CX,Aw⟩⟩
   ·exact hB.2.2.1.1.trans ha
   ·dsimp[aV,Shell.bT]
    linarith
  ·refine ⟨R,?_,hRc,⟨zT,Az,?_,Ax⟩,⟨CX,BR,Aw⟩⟩
   ·intro v hv
    obtain ⟨hvA,hvt⟩:=KA.mp (hR hv)
    exact KA.mpr ⟨zA hvA,hvt⟩
   ·apply (gM H).mpr
    refine ⟨zA (KA.mp (hR Az)).1,?_⟩
    intro S hS
    have hS':S∈B.ax∨S=t:=by
     simpa[bf,aV,or_comm] using hS
    rcases hS' with hS| rfl
    ·exact (AF S hS).2
    ·exact Ay
end aa
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
namespace aa
def Compatible (B D:aa n):Prop:=
 Kr (B.shell.support X) (D.shell.support X)∨Kr (B.conflict H) (D.conflict H)
lemma cV {B D:aa n} (h:B.Compatible H X D):D.Compatible H X B:=
 h.elim (λh=>KR h.symm) (λh=>KN h.symm)
lemma cY (B:aa n) (hX:∀v,binary (X v))
  (yl:B.Shape H) (hvalid:B.shell.Valid X):¬B.Compatible H X B:=by
 intro hh
 rcases hh with hh| hh
 ·obtain ⟨w,hw⟩:=Shell.cZ hX hvalid
  exact Lo.mp hh hw hw
 ·exact Kp.mp hh (B.nh H yl) (B.nh H yl)
lemma bV {B D C:aa n} (hBD:B.Compatible H X D)
  (hCB:C.shell.support X⊆B.shell.support X) (hCC:C.conflict H⊆B.conflict H):
  C.Compatible H X D:=by
 rcases hBD with hBD| hBD
 ·exact KR (hBD.mono_left hCB)
 ·exact KN (hBD.mono_left hCC)
lemma bJ {A B:aa n} (hA:A.Shape H) (hB:B.Shape H)
  (xq:B.ai⊂A.ai ->B.ai∈A.bf)
  (xr:(A.conflict H∩B.conflict H).Nonempty):A.ai∈B.conflict H:=by
 have Bf:=(H.rX hA.1 hB.1
  (λS hS=>(hA.2 S hS).2) (λS hS=>(hB.2 S hS).2)).mp xr
 rcases Bf with hh| hh
 ·exact hh
 ·have hba:=(H.mem_domain.mp hh).2.1
  by_cases heq:B.ai=A.ai
  ·exact heq▸B.nh H hB
  ·have hs:=xq (Kz.mpr ⟨hba,heq⟩)
   exact ((H.mem_domain.mp hh).2.2 B.ai hs (LO _)).elim
lemma jT {q:JU} {Z:JT (aa n)}
  (hZ:H.LArr G X q Z) {A B D:aa n}
  (hA:A.Shape H) (hB:B∈Z) (hD:D∈Z) (hne:B≠D)
  (hBA:A.ai∈B.conflict H)
  (xq:∀F∈Z,F.ai⊂A.ai ->F.ai∈A.bf)
  (hAB:A.shell.support X⊆B.shell.support X):A.Compatible H X D:=by
 by_cases xW:Kr (A.shell.support X) (D.shell.support X)
 ·exact KR xW
 right
 by_contra hh
 have xr:(A.conflict H∩D.conflict H).Nonempty:=by
  apply LB.mpr
  intro yd
  exact hh (Om.mpr yd)
 have hDA:=bJ H hA (hZ.1 D hD).1 (xq D hD) xr
 have hBD:¬Kr (B.shell.support X) (D.shell.support X):=
  λhd=>xW (hd.mono_left hAB)
 exact Kp.mp (hZ.2 hB hD hne hBD) hBA hDA
def bS (C δ:JU) (A B:aa n):Prop:=
 (A.conflict H∩B.conflict H).Nonempty∧
  B.shell.inner+C*δ<af (X A.shell.center) (X B.shell.center)∧
  af (X A.shell.center) (X B.shell.center)<B.shell.outer-C*δ
lemma nJ {C δ:JU} {A B D:aa n}
  (yR:D.shell.center=B.shell.center)
  (ha:B.shell.inner<=D.shell.inner) (hb:D.shell.outer<=B.shell.outer)
  (zs:D.conflict H⊆B.conflict H) (hh:A.bS H X C δ D):
  A.bS H X C δ B:=by
 obtain ⟨⟨S,hS⟩,hl,hr⟩:=hh
 rw [yR]at hl hr
 exact ⟨⟨S,KH.mpr ⟨(KH.mp hS).1,zs (KH.mp hS).2⟩⟩,
  by linarith,by linarith⟩
lemma qt {C δ:JU} (hC:1<=C) (hδ:0<=δ)
  (A B:aa n) (hw:B.shell.width<=δ):¬A.bS H X C δ B:=by
 rintro ⟨_,hl,hr⟩
 unfold Shell.width at hw
 have:=Kb hC hδ
 nlinarith
end aa
lemma uZ (q:JU):H.LArr G X q ∅:=by simp[LArr]
lemma jf {q:JU} {Z W:JT (aa n)}
  (hZ:H.LArr G X q Z) (hW:W⊆Z):
  H.LArr G X q W:=
 ⟨λB hB=>hZ.1 B (hW hB),λ_ hB _ hD hne=>hZ.2 (hW hB) (hW hD) hne⟩
lemma eB {q:JU} {Z:JT (aa n)}
  (hZ:H.LArr G X q Z) {B D:aa n}
  (hB:B∈Z) (hD:D∈Z) (hne:B≠D):B.Compatible H X D:=by
 by_cases hh:Kr (B.shell.support X) (D.shell.support X)
 ·exact KR hh
 ·exact KN (hZ.2 hB hD hne hh)
lemma dQ {q:JU} {Z W:JT (aa n)}
  (hZ:H.LArr G X q Z) (hW:H.LArr G X q W)
  (hZW:∀B∈Z,∀D∈W,B.Compatible H X D):
  H.LArr G X q (Z∪W):=by
 constructor
 ·intro B hB
  exact (KT.mp hB).elim (hZ.1 B) (hW.1 B)
 ·intro B hB D hD hne xW
  rcases KT.mp hB with hB| hB<;>rcases KT.mp hD with hD| hD
  ·exact hZ.2 hB hD hne xW
  ·exact (hZW B hB D hD).resolve_left xW
  ·exact (aa.cV H X (hZW D hD B hB)).resolve_left xW
  ·exact hW.2 hB hD hne xW
lemma cE (hX:∀v,binary (X v)) {q:JU} {Z W:JT (aa n)}
  (hZ:H.LArr G X q Z)
  (hZW:∀B∈Z,∀D∈W,B.Compatible H X D):Kr Z W:=by
 rw[Kp]
 intro B hB hBW
 exact B.cY H X hX (hZ.1 B hB).1 (hZ.1 B hB).2.2.1 (hZW B hB B hBW)
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
namespace aa
def restriction (B:aa n) (a b:JU):aa n:=
 {B with shell:=Shell.bT B.shell.center a b}
def ka (D B:aa n):Prop:=
 D.shell.support X⊆B.shell.support X∧D.conflict H⊆B.conflict H
lemma dv (B:aa n) {a b:JU}
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer):
  (B.restriction a b).ka H X B:=
 ⟨Shell.ch X B.shell ha hb,LO _⟩
lemma fU {A B C D:aa n}
  (hBD:B.Compatible H X D) (hAB:A.ka H X B) (hCD:C.ka H X D):
  A.Compatible H X C:=by
 have hh:=bV H X hBD hAB.1 hAB.2
 have hh':=bV H X (cV H X hh) hCD.1 hCD.2
 exact cV H X hh'
end aa
lemma ic {q:JU} {Z W:JT (aa n)}
  (hZ:H.LArr G X q Z) (hW:H.LArr G X q W)
  (B:aa n) (xQ:∀D∈Z.erase B,∀A∈W,D.Compatible H X A):
  H.LArr G X q (Z.erase B∪W):=
 H.dQ G X (H.jf G X hZ (LS _ _)) hW xQ
lemma fa (hX:∀v,binary (X v)) {q:JU} {Z W:JT (aa n)}
  (hZ:H.LArr G X q Z) {B:aa n} (hB:B∈Z)
  (xQ:∀D∈Z.erase B,∀A∈W,D.Compatible H X A)
  (p:aa n ->JU) {c:JU} (xG:p B+c<=∑A∈W,p A):
  (∑D∈Z,p D)+c<=∑D∈Z.erase B∪W,p D:=by
 have xE:=H.cE G X hX
  (H.jf G X hZ (LS B Z)) xQ
 rw[Rf xE]
 have hh:=NP Z p hB
 linarith
end Thin.MG.Hier
end OAI
namespace OAI
universe uV uU uI
open scoped Classical
open Matrix
namespace Thin.Geom
open Finset
variable {h:ℕ}
def antipode (x:Kf h ->JU):Kf h ->JU:=λj=>1-x j
lemma th {x:Kf h ->JU} (hx:binary x):binary (antipode x):=by
 intro j
 rcases hx j with hh| hh<;>simp[antipode,hh]
lemma fJ {x z:Kf h ->JU} (hx:binary x) (hz:nW z):
  af z x+af z (antipode x)=h:=by
 rw[af,af,<-KP]
 calc
  _=∑j:Kf h,(1:JU):=by
   apply Ks rfl
   intro j hj
   rcases hx j with hh| hh
   ·simp only[hh,antipode,RG,Pm (hz j).1,
     Qa (by linarith[(hz j).2]:z j-1<=0)]
    ring
   ·simp only[hh,antipode,TC,RG,Pm (hz j).1,
     Qa (by linarith[(hz j).2]:z j-1<=0)]
    ring
  _=h:=by simp
lemma wz {x z:Kf h ->JU} (hx:binary x) (hz:nW z):
  af z x<=h:=by
 have hh:=fJ hx hz
 linarith [dR z (antipode x)]
lemma pQ {x z:Kf h ->JU} (hx:binary x) (hz:binary z)
  {r:JU} (hr:0<=r) (Jh:r<=h):
  ∃w:Kf h ->JU,nW w∧af w x=r∧af w z=|r-af z x|:=by
 let R:=af z x
 by_cases heq:r=R
 ·exact ⟨z,aw hz,heq.symm,by rw[heq];simp[R,bH]⟩
 rcases lt_or_gt_of_ne heq with hlo| hhi
 ·have hR:0<R:=MW hr hlo
  let t:=(R-r)/R
  have ht:t∈Oi (0:JU) 1:=
   ⟨LV (by linarith) hR.le,(PH hR).mpr (by linarith)⟩
  have hmul:t*R=R-r:=MC _ hR.ne'
  let w:=λj=>z j+t*(x j-z j)
  refine ⟨w,eE (aw hz) (aw hx) ht,?_,?_⟩
  ·have hh:=bg (aw hz) (aw hx) hx ht
   rw [bH]at hh
   dsimp [w]
   rw [hh]
   dsimp [R]at hmul
   nlinarith
  ·have hh:=bg (aw hz) (aw hx) hz ht
   rw [bH,cp x z]at hh
   dsimp [w]
   rw [hh,abs_of_neg (by linarith:r-af z x<0)]
   dsimp [R]at hmul
   nlinarith
 ·let y:=antipode x
  have hy:=th hx
  have hcomp:R+af y z=h:=by
   simpa only[R,cp y z] using fJ hx (aw hz)
  have hyx:af y x=h:=by
   have hh:=fJ hx (aw hy)
   simpa only[y,bH,LZ] using hh
  let D:=af y z
  have hD:0<D:=by dsimp[D];linarith
  let t:=(r-R)/D
  have ht:t∈Oi (0:JU) 1:=
   ⟨LV (by linarith) hD.le,(PH hD).mpr (by dsimp[D];linarith)⟩
  have hmul:t*D=r-R:=MC _ hD.ne'
  let w:=λj=>z j+t*(y j-z j)
  refine ⟨w,eE (aw hz) (aw hy) ht,?_,?_⟩
  ·have hh:=bg (aw hz) (aw hy) hx ht
   rw [hyx]at hh
   dsimp [w]
   rw [hh]
   dsimp [R,D]at hmul hcomp
   nlinarith
  ·have hh:=bg (aw hz) (aw hy) hz ht
   rw [bH]at hh
   dsimp [w]
   rw [hh,TR (by exact PO.mpr hhi)]
   dsimp [R,D]at hmul
   nlinarith
namespace Shell
variable {V:Type uV} {X:V ->Kf h ->JU}
lemma rb {B:Shell V} (hX:∀v,binary (X v))
  (hB:B.Valid X) (z:V) {δ:JU} (hδ:0<δ)
  (hlo:B.inner-δ<af (X z) (X B.center))
  (hhi:af (X z) (X B.center)<B.outer+δ):
  ¬Kr ((ball z δ).support X) (B.support X):=by
 have BI:Ub B.inner (af (X z) (X B.center)-δ)<
   min B.outer (af (X z) (X B.center)+δ):=by
  rw[max_lt_iff,lt_min_iff,lt_min_iff]
  exact ⟨⟨hB.2.1,by linarith⟩,⟨by linarith,by linarith⟩⟩
 obtain ⟨r,hl,hr⟩:=WT BI
 have GB:B.inner<r:=(Ll _ _).trans_lt hl
 have GI:r<B.outer:=hr.trans_le (Uz _ _)
 have Ih:af (X z) (X B.center)-δ<r:=(Mx _ _).trans_lt hl
 have Ii:r<af (X z) (X B.center)+δ:=hr.trans_le (TT _ _)
 obtain ⟨v,hv⟩:=hB.2.2.2.2
 have xN:B.outer<=h:=hv.trans (wz (hX _) (aw (hX v)))
 obtain ⟨w,hw,hwr,hwz⟩:=pQ (hX B.center) (hX z)
  (hB.1.trans GB.le) (GI.le.trans xN)
 have hwA:w∈(ball z δ).support X:=by
  rw[dm]
  refine ⟨hw,?_⟩
  rw [hwz,WS]
  constructor<;>linarith
 have hwB:w∈B.support X:=⟨hw,hwr▸GI,KN (hwr▸GB)⟩
 exact λxE=>Lo.mp xE hwA hwB
end Shell
end Thin.Geom
namespace Thin.AAcct
def base (CT:Qv) (R δ:JU):JU:=
 Ub (R-3*δ) 0/(if CT then 10 else 1)
def iz (δ ε:JU):JU:=δ-3*ε
def theta:JU:=1/512
lemma vs (a:Qv) {R δ:JU} (hR:0<=R) (hδ:0<=δ):
  base a R δ<=R:=by
 have hh:Ub (R-3*δ) 0<=R:=Xw (by linarith) hR
 cases a<;>simp only[base,MM,↓Rm,WJ]<;>linarith
lemma ra (a:Qv) {R δ:JU} (hR:R<=0) (hδ:0<=δ):
  base a R δ=0:=by
 have:Ub (R-3*δ) 0=0:=Ol (by linarith)
 simp [base,this]
lemma nO {δ ε:JU} (hδ:0<=δ) (hε:ε<=δ/1536):
 (5/6:JU)*δ<=iz δ ε:=by dsimp[iz];linarith
lemma uj {δ ε R R₁ R₂:JU} (hδ:0<=δ) (hε:ε<=δ/1536)
  (hR:512*δ<=R) (hsum:R₁+R₂=R-2*δ):
  base PV R δ+theta*δ<=base PV R₁ δ+base PV R₂ δ+iz δ ε:=by
 have h1:=Ll (R₁-3*δ) 0
 have h2:=Ll (R₂-3*δ) 0
 have hf:=nO hδ hε
 have hr:Ub (R-3*δ) 0=R-3*δ:=MR (by linarith)
 simp only[base,↓Rm,hr,theta]
 linarith
lemma wc {δ ε R R₁ R₂ L M:JU}
  (hδ:0<=δ) (hε:ε<=δ/1536) (hM:0<=M)
  (hR:512*δ<=R) (hsum:R₁+R₂=R-L-4*δ)
  (yO:3*L<=M*δ) (xL:765*δ<=M*δ):
  base SM R δ+theta*M*δ<=
   base SM R₁ δ+base SM R₂ δ+M*iz δ ε:=by
 have h1:=Ll (R₁-3*δ) 0
 have h2:=Ll (R₂-3*δ) 0
 have hf:=JX (nO hδ hε) hM
 have hr:Ub (R-3*δ) 0=R-3*δ:=MR (by linarith)
 simp only[base,MM,↓Rm,WJ,hr,theta]
 nlinarith
lemma vA {δ R R₁ R₂ L M:JU}
  (hδ:0<=δ) (hR:512*δ<=R) (hsum:R₁+R₂=R-L)
  (yj:255*δ<=L) (yr:M*δ<=3*L):
  base SM R δ+theta*M*δ<=
   base SM R₁ δ+base SM R₂ δ+base SM (L-2*δ) δ+base PV L δ:=by
 have h1:=Ll (R₁-3*δ) 0
 have h2:=Ll (R₂-3*δ) 0
 have h3:=Ll (L-2*δ-3*δ) 0
 have h4:=Ll (L-3*δ) 0
 have hr:Ub (R-3*δ) 0=R-3*δ:=MR (by linarith)
 simp only[base,MM,↓Rm,WJ,hr,theta]
 linarith
lemma ng (a:Qv) {R δ ε:JU} (hδ:0<=δ)
  (hε:0<=ε) (xJ:ε<=δ/1536):
  0<=base a R δ-base a (R-514*δ) ε∧
  base a R δ-base a (R-514*δ) ε<=
   256*(base a R ε-base a R δ):=by
 have Bd:R-514*δ-3*ε<=R-3*δ:=by linarith
 have Bu:=Wi (0:JU) Bd
 have hr:Ub (R-3*δ) 0-Ub (R-514*δ-3*ε) 0<=
   256*(Ub (R-3*ε) 0-Ub (R-3*δ) 0):=by
  by_cases hh:R<=3*δ
  ·rw[Ol (by linarith:R-3*δ<=0)]
   have h0:=Mx (R-514*δ-3*ε) 0
   have h1:=Mx (R-3*ε) 0
   linarith
  ·have hd:3*δ<=R:=(UA.mp hh).le
   rw[MR (by linarith:0<=R-3*δ),
    MR (by linarith:0<=R-3*ε)]
   have hlo:=Ll (R-514*δ-3*ε) 0
   linarith
 cases a<;>simp only[base,MM,↓Rm,WJ]<;>
  constructor<;>linarith
lemma ud {δ ε B D:JU}
  (hδ:0<=δ) (hε:ε<=δ/1536) (hB:0<=B)
  (hD:D<=B*δ/2):theta*B*δ+D<=B*iz δ ε:=by
 have hh:=JX (nO hδ hε) hB
 have Dh:0<=B*δ:=KO hB hδ
 dsimp [theta]
 nlinarith
end Thin.AAcct
namespace Thin.xD
open Finset
lemma nG {U:Type uU} {I:Type uI} [JV U] [JV I]
  (A:JT U) (P:JT I) (R:U ->I ->Prop) [DecidableRel R]
  (hP:P.Nonempty) (xw:∀u∈A,∃i∈P,R u i)
  {q O:JU} (hq:0<q) (hO:0<O)
  (Ak:q*(P.card:JU)<=2*O) (Jk:1536*O<=q*(A.card:JU)):
  ∃i∈P,768<=(A.filter (λu=>R u i)).card:=by
 obtain ⟨i,hi,xN⟩:=P.exists_max_image (λi=>(A.filter (λu=>R u i)).card) hP
 have Ao:A=P.biUnion (λi=>A.filter (λu=>R u i)):=by
  ext u
  simp only[KK,JW]
  constructor
  ·intro hu
   obtain ⟨j,hj,hr⟩:=xw u hu
   exact ⟨j,hj,hu,hr⟩
  ·rintro ⟨j,hj,hu,hr⟩
   exact hu
 have hc:A.card<=P.card*(A.filter (λu=>R u i)).card:=by
  calc
   A.card=(P.biUnion (λi=>A.filter (λu=>R u i))).card:=KD card Ao
   _<=∑j∈P,(A.filter (λu=>R u j)).card:=Pd
   _<=∑j∈P,(A.filter (λu=>R u i)).card:=Kq (λj hj=>xN j hj)
   _=_:=by simp
 have hc':(A.card:JU)<=(P.card:JU)*(A.filter (λu=>R u i)).card:=by exact_mod_cast hc
 have hm:=JX hc' hq.le
 have hp:=Kb Ak
  (Km (A.filter (λu=>R u i)).card:(0:JU)<=_)
 have hn:(768:JU)<=(A.filter (λu=>R u i)).card:=by nlinarith
 exact ⟨i,hi,by exact_mod_cast hn⟩
lemma vC {zk zz p q s₀ xU s u δ:JU}
  (hδ:0<δ) (hp0:p<=s₀) (hq0:s₀<=q)
  (HG:zk+256*δ<xU) (HI:xU<zz-256*δ)
  (EC:|xU-s₀|<δ) (hp:p<=s) (hq:s<=q)
  (yJ:|u-s|<δ)
  (AI:¬(Ub zk p-δ<u∧u< min zz q+δ)):
  255*δ<=min zz q-Ub zk p:=by
 obtain ⟨JM,JL⟩:=WS.mp EC
 obtain ⟨hna,hnb⟩:=WS.mp yJ
 have JI:zk+255*δ<s₀:=by linarith
 have JJ:s₀<zz-255*δ:=by linarith
 have ha:Ub zk p<=s₀:=Xw (by linarith) hp0
 have hb:s₀<=min zz q:=le_min (by linarith) hq0
 by_cases hul:Ub zk p-δ<u
 ·have huh:min zz q+δ<=u:=Lz (λhh=>AI ⟨hul,hh⟩)
  have CH:zz<=q:=by
   by_contra hh
   rw [VO (UA.mp hh).le]at huh
   linarith
  rw[min_eq_left CH]
  linarith
 ·have hul:u<=Ub zk p-δ:=Ti.mp hul
  have CH:p<=zk:=by
   by_contra hh
   rw [Ol (UA.mp hh).le]at hul
   linarith
  rw[MR CH]
  linarith
lemma ji {zk zz p q s u δ:JU}
  (hδ:0<δ) (hp:p<=s) (hq:s<=q)
  (JG:zk+256*δ<u) (JH:u<zz-256*δ)
  (yJ:|u-s|<δ):
  Ub zk p<=min zz q∧Ub zk p-δ<u∧u< min zz q+δ:=by
 obtain ⟨hna,hnb⟩:=WS.mp yJ
 have ha:Ub zk p<=s:=Xw (by linarith) hp
 have hb:s<=min zz q:=le_min (by linarith) hq
 exact ⟨ha.trans hb,by linarith,by linarith⟩
lemma wb {δ L M N:JU} (hδ:0<=δ) (hN:768<=N)
  (zO:N<=M∨255*δ<=L) (yO:3*L<=M*δ):765*δ<=M*δ:=by
 rcases zO with hh| hh
 ·have:=Kb hh hδ
  nlinarith
 ·linarith
lemma vz {δ L M N:JU} (hδ:0<=δ) (hN:768<=N)
  (zO:N<=M∨255*δ<=L) (yr:M*δ<=3*L):255*δ<=L:=by
 rcases zO with hh| hh
 ·have:=Kb hh hδ
  nlinarith
 ·exact hh
end Thin.xD
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
namespace aa
lemma kt (hX:∀v,binary (X v)) {B D:aa n}
  (hB:B.Shape H) (Bc:B.shell.Valid X) (hBD:B.Compatible H X D):B≠D:=by
 rintro rfl
 exact B.cY H X hX hB Bc hBD
def ao (F:JT (aa n)) (δ ε:JU) (B:aa n):JU:=
 if B∈F then AAcct.iz δ ε else
  AAcct.base B.aK.isSome B.shell.width δ
lemma gd {F:JT (aa n)}
  (hF:∀D∈F,D.shell.bR=PV) (B:aa n) (a b:JU):
  B.restriction a b∉F:=by
 intro hh
 have hh':=hF _ hh
 simp [restriction,Shell.bT]at hh'
lemma fG {F:JT (aa n)}
  (hF:∀D∈F,D.shell.bR=PV) (B:aa n) (a b δ ε:JU):
  ao F δ ε (B.restriction a b)=
   AAcct.base B.aK.isSome (b-a) δ:=by
 rw[ao,NK (gd hF B a b)]
 rfl
lemma jh {δ:JU} {A B:aa n} (hh:A.bS H X 256 δ B):
  512*δ<B.shell.width:=by
 dsimp[Shell.width]
 linarith [hh.2.1,hh.2.2]
lemma dr {δ:JU} {A B:aa n} (hδ:0<=δ)
  (hA:A.shell=Shell.ball A.shell.center δ)
  (hh:A.bS H X 256 δ B):A.shell.support X⊆B.shell.support X:=by
 rw[hA]
 apply Shell.dM
 ·linarith[hh.2.1]
 ·linarith[hh.2.2]
end aa
lemma fP {q:JU} {B:aa n} (hB:B.Valid H G X q):
  H.LArr G X q {B}:=by
 constructor
 ·intro A hA
  simpa only[KF.mp hA] using hB
 ·intro A hA D hD hne
  exact (hne ((KF.mp hA).trans (KF.mp hD).symm)).elim
lemma fQ {q:JU} {Z:JT (aa n)} {B:aa n}
  (hZ:H.LArr G X q Z) (hB:B.Valid H G X q)
  (xQ:∀D∈Z,B.Compatible H X D):
  H.LArr G X q (MT B Z):=by
 rw[<-singleton_union]
 apply H.dQ G X (H.fP G X hB) hZ
 intro A hA D hD
 simpa only[KF.mp hA] using xQ D hD
lemma pS (hX:∀v,binary (X v))
  {q δ ε:JU} (hδ:0<δ) (hε:ε<=δ/1536)
  {F Z:JT (aa n)} (hF:∀D∈F,
   D.shell.bR=PV∧D.aK=Qk)
  (hZ:H.LArr G X q Z) {A B:aa n}
  (hA:A.Valid H G X q) (hAF:A∈F)
  (Bl:A.shell=Shell.ball A.shell.center δ)
  (hB:B∈Z) (ym:B.aK.isSome=PV)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈A.bf)
  (xr:A.bS H X 256 δ B):
  ∃Z':JT (aa n),H.LArr G X q Z'∧
   (∑D∈Z,aa.ao F δ ε D)+AAcct.theta*δ<=
    ∑D∈Z',aa.ao F δ ε D∧
   ∀D∈Z',D∈Z∨D=A∨∃a b,D=B.restriction a b∧
    B.shell.inner<=a∧b<=B.shell.outer∧a<b:=by
 let r:=af (X A.shell.center) (X B.shell.center)
 let BO:=B.restriction B.shell.inner (r-δ)
 let BN:=B.restriction (r+δ) B.shell.outer
 have yD:=hZ.1 B hB
 have h1a:B.shell.inner<r-δ:=by dsimp[r];linarith[xr.2.1]
 have h1b:r-δ<=B.shell.outer:=by dsimp[r];linarith[xr.2.2]
 have h2a:B.shell.inner<=r+δ:=by dsimp[r];linarith[xr.2.1]
 have h2b:r+δ<B.shell.outer:=by dsimp[r];linarith[xr.2.2]
 have CQ:BO.Valid H G X q:=aa.fH H G X yD (Ml _) h1b h1a
 have Hy:BN.Valid H G X q:=aa.fH H G X yD h2a (Ml _) h2b
 have h12:BO.Compatible H X BN:=KR
  (Shell.bU X B.shell.center (by linarith:r-δ<=r+δ))
 have hA1:A.Compatible H X BO:=by
  left
  change Kr (A.shell.support X) ((Shell.bT B.shell.center B.shell.inner (r-δ)).support X)
  rw [Bl]
  exact Shell.bs X _ _ (by dsimp[r];linarith)
 have hA2:A.Compatible H X BN:=by
  left
  change Kr (A.shell.support X) ((Shell.bT B.shell.center (r+δ) B.shell.outer).support X)
  rw [Bl]
  exact Shell.br X _ _ (Ml _)
 let W:JT (aa n):={A,BO,BN}
 have hW:H.LArr G X q W:=by
  apply H.fQ G X
  ·apply H.fQ G X (H.fP G X Hy) CQ
   intro D hD
   simpa only[KF.mp hD] using h12
  ·exact hA
  ·intro D hD
   rcases KQ.mp hD with rfl| hD
   ·exact hA1
   ·simpa only[KF.mp hD] using hA2
 have zt:A.ai∈B.conflict H:=
  aa.bJ H hA.1 yD.1 (xq B hB) xr.1
 have xQ:∀D∈Z.erase B,∀C∈W,D.Compatible H X C:=by
  intro D hD C hC
  obtain ⟨hDB,hDZ⟩:=LF.mp hD
  have hBC:B.Compatible H X D:=H.eB G X hZ hB hDZ hDB.symm
  apply aa.cV H X
  rcases KQ.mp hC with rfl| hC
  ·exact aa.jT H G X hZ hA.1 hB hDZ hDB.symm zt xq
    (aa.dr H X hδ.le Bl xr)
  rcases KQ.mp hC with rfl| hC
  ·exact aa.bV H X hBC
    (B.dv H X (Ml _) h1b).1 (LO _)
  ·have heq:=KF.mp hC
   subst C
   exact aa.bV H X hBC
    (B.dv H X h2a (Ml _)).1 (LO _)
 have hBF:B∉F:=by
  intro hh
  rw [(hF B hh).2]at ym
  simp at ym
 have xG:aa.ao F δ ε B+AAcct.theta*δ<=
   ∑D∈W,aa.ao F δ ε D:=by
  have Gu:=aa.kt H X hX CQ.1 CQ.2.2.1 h12
  have Gt:=aa.kt H X hX hA.1 hA.2.2.1 hA1
  have Gs:=aa.kt H X hX hA.1 hA.2.2.1 hA2
  have HA:A∉({BO,BN}:JT (aa n)):=by simp[Gt,Gs]
  have HB:BO∉({BN}:JT (aa n)):=by simpa using Gu
  dsimp [W]
  rw [Pk HA,Pk HB,sum_singleton]
  rw [aa.ao,NK hBF,ym]
  rw [show aa.ao F δ ε A=AAcct.iz δ ε by simp[aa.ao,hAF]]
  rw[aa.fG (λD hD=>(hF D hD).1) B,
   aa.fG (λD hD=>(hF D hD).1) B,ym]
  have hh:=AAcct.uj hδ.le hε
   (aa.jh H X xr).le
   (show (r-δ-B.shell.inner)+(B.shell.outer-(r+δ))=B.shell.width-2*δ by
    dsimp[Shell.width];ring)
  linarith
 refine ⟨Z.erase B∪W,H.ic G X hZ hW B xQ,
  H.fa G X hX hZ hB xQ _ xG,?_⟩
 intro D hD
 rcases KT.mp hD with hD| hD
 ·exact KR (KJ hD)
 right
 rcases KQ.mp hD with rfl| hD
 ·exact KR rfl
 right
 rcases KQ.mp hD with rfl| hD
 ·exact ⟨B.shell.inner,r-δ,rfl,Ml _,h1b,h1a⟩
 ·have heq:=KF.mp hD
  exact ⟨r+δ,B.shell.outer,heq,h2a,Ml _,h2b⟩
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
namespace aa
def aX (B:aa n) (a b:JU):JT (aa n):=
 if a<b then {B.restriction a b}else ∅
lemma aJ {B D:aa n} {a b:JU}:
  D∈B.aX a b↔a<b∧D=B.restriction a b:=by
 by_cases hh:a<b<;>simp[aX,hh]
lemma dn {q a b:JU} {B:aa n} (hB:B.Valid H G X q)
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer):
  H.LArr G X q (B.aX a b):=by
 by_cases hab:a<b
 ·rw[aX,NO hab]
  exact H.fP G X (fH H G X hB ha hb hab)
 ·rw[aX,NK hab]
  exact H.uZ G X q
lemma da {B D:aa n} {a b:JU}
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer)
  (hD:D∈B.aX a b):D.ka H X B:=by
 obtain ⟨hab,rfl⟩:=aJ.mp hD
 exact B.dv H X ha hb
lemma dq {F:JT (aa n)}
  (hF:∀D∈F,D.shell.bR=PV) (B:aa n) (a b:JU)
  {δ ε:JU} (hδ:0<=δ):
  (∑D∈B.aX a b,ao F δ ε D)=
   AAcct.base B.aK.isSome (b-a) δ:=by
 by_cases hab:a<b
 ·rw[aX,NO hab,sum_singleton,fG hF]
 ·rw[aX,NK hab,Sd,AAcct.ra _ (by linarith) hδ]
lemma fo (B:aa n) {a b c d:JU} (hbc:b<=c)
  {D E:aa n} (hD:D∈B.aX a b) (hE:E∈B.aX c d):
  D.Compatible H X E:=by
 obtain ⟨_,rfl⟩:=aJ.mp hD
 obtain ⟨_,rfl⟩:=aJ.mp hE
 exact KR (Shell.bU X B.shell.center hbc)
end aa
lemma ta (hX:∀v,binary (X v))
  {q δ ε a b:JU} (hδ:0<δ) (hε:ε<=δ/1536)
  {F Z M:JT (aa n)} (hF:∀D∈F,
   D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
  (hZ:H.LArr G X q Z) {B:aa n} (hB:B∈Z)
  (hMZ:H.LArr G X q M) (hMF:M⊆F)
  (CO:∀A∈M,A.shell=Shell.ball A.shell.center δ)
  (hno:B.aK=Qk) (yj:512*δ<B.shell.width)
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer) (hab:a<=b)
  (zo:∀A∈M,a-δ<af (X A.shell.center) (X B.shell.center)∧
   af (X A.shell.center) (X B.shell.center)<b+δ)
  (xr:∀A∈M,A.bS H X 256 δ B)
  (xq:∀A∈M,∀D∈Z,D.ai⊂A.ai ->D.ai∈A.bf)
  (xL:765*δ<=(M.card:JU)*δ) (yO:3*(b-a)<=(M.card:JU)*δ):
  ∃Z':JT (aa n),H.LArr G X q Z'∧
   (∑D∈Z,aa.ao F δ ε D)+AAcct.theta*(M.card:JU)*δ<=
    ∑D∈Z',aa.ao F δ ε D∧
   ∀D∈Z',D∈Z∨D∈M∨∃c d,D=B.restriction c d∧
    B.shell.inner<=c∧d<=B.shell.outer∧c<d:=by
 let As:=B.aX B.shell.inner (a-2*δ)
 let Ar:=B.aX (b+2*δ) B.shell.outer
 let W:=As∪Ar∪M
 have yD:=hZ.1 B hB
 have h1b:a-2*δ<=B.shell.outer:=by linarith
 have h2a:B.shell.inner<=b+2*δ:=by linarith
 have AX:H.LArr G X q As:=
  B.dn H G X yD (Ml _) h1b
 have CL:H.LArr G X q Ar:=
  B.dn H G X yD h2a (Ml _)
 have h12:∀D∈As,∀E∈Ar,D.Compatible H X E:=by
  intro D hD E hE
  exact B.fo H X (by linarith:a-2*δ<=b+2*δ) hD hE
 have hWM:∀D∈As∪Ar,∀A∈M,D.Compatible H X A:=by
  intro D hD A hAM
  apply aa.cV H X
  left
  rw [CO A hAM]
  rcases KT.mp hD with hD| hD
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hD
   exact Shell.bs X _ _ (by linarith[(zo A hAM).1])
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hD
   exact Shell.br X _ _ (by linarith[(zo A hAM).2])
 have Hn:=H.dQ G X AX CL h12
 have hW:H.LArr G X q W:=H.dQ G X Hn hMZ hWM
 have xQ:∀D∈Z.erase B,∀C∈W,D.Compatible H X C:=by
  intro D hD C hC
  obtain ⟨hDB,hDZ⟩:=LF.mp hD
  have hBD:=H.eB G X hZ hB hDZ hDB.symm
  apply aa.cV H X
  rcases KT.mp hC with hC| hC
  ·rcases KT.mp hC with hC| hC
   ·have hh:=B.da H X (Ml _) h1b hC
    exact aa.bV H X hBD hh.1 hh.2
   ·have hh:=B.da H X h2a (Ml _) hC
    exact aa.bV H X hBD hh.1 hh.2
  ·have zt:=aa.bJ H (hMZ.1 C hC).1 yD.1
    (xq C hC B hB) (xr C hC).1
   exact aa.jT H G X hZ (hMZ.1 C hC).1 hB hDZ hDB.symm zt
    (xq C hC) (aa.dr H X hδ.le (CO C hC) (xr C hC))
 have hBF:B∉F:=by
  intro hh
  rw [(hF B hh).2.1]at yj
  linarith
 have xG:aa.ao F δ ε B+AAcct.theta*(M.card:JU)*δ<=
   ∑D∈W,aa.ao F δ ε D:=by
  have IC:=H.cE G X hX AX h12
  have hdM:=H.cE G X hX Hn hWM
  dsimp only[W]
  rw[Rf hdM,Rf IC,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le]
  have FY:(∑D∈M,aa.ao F δ ε D)=
    (M.card:JU)*AAcct.iz δ ε:=by
   calc
    _=∑D∈M,AAcct.iz δ ε:=Ks rfl (λD hD=>by
     simp only[aa.ao,NO (hMF hD)])
    _=_:=by simp
  rw[FY,aa.ao,NK hBF,hno,Sp]
  exact AAcct.wc hδ.le hε (Km _) yj.le
   (by dsimp[Shell.width];ring) yO xL
 refine ⟨Z.erase B∪W,H.ic G X hZ hW B xQ,
  H.fa G X hX hZ hB xQ _ xG,?_⟩
 intro D hD
 rcases KT.mp hD with hD| hD
 ·exact KR (KJ hD)
 right
 rcases KT.mp hD with hD| hD
 ·right
  rcases KT.mp hD with hD| hD
  ·obtain ⟨xB,heq⟩:=aa.aJ.mp hD
   exact ⟨B.shell.inner,a-2*δ,heq,Ml _,h1b,xB⟩
  ·obtain ⟨xB,heq⟩:=aa.aJ.mp hD
   exact ⟨b+2*δ,B.shell.outer,heq,h2a,Ml _,xB⟩
 ·exact KR hD
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} (H:Hier n) (G:MG n m)
 (X:Kf n ->Kf h ->JU)
namespace aa
lemma td {B:aa n} (yl:B.Shape H) (hno:B.aK=Qk)
  {t:JT (Kf n)} (ht:t∈B.conflict H) {a b c d:JU}
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer)
  (hc:B.shell.inner<=c) (hd:d<=B.shell.outer):
  (B.aY t a b).ka H X B∧(B.aV t c d).ka H X B:=by
 obtain ⟨h1,h2⟩:=gy H yl hno ht a b c d
 exact ⟨⟨Shell.ch X B.shell ha hb,h1▸KE _ _⟩,
  ⟨Shell.ch X B.shell hc hd,h2▸KE _ _⟩⟩
lemma qF {F:JT (aa n)} (hF:∀D∈F,D.shell.bR=PV)
  {B:aa n} (hB:B.shell.bR=SM) (δ ε:JU):
  ao F δ ε B=AAcct.base B.aK.isSome B.shell.width δ:=by
 rw[ao,NK]
 intro hh
 have:=hF B hh
 simp [hB]at this
end aa
lemma rt (hX:∀v,binary (X v))
  {q δ ε a b M:JU} (hδ:0<δ)
  {F Z:JT (aa n)} (hF:∀D∈F,
   D.shell.bR=PV∧D.shell.width=δ)
  (hZ:H.LArr G X q Z) {B:aa n} (hB:B∈Z)
  (hno:B.aK=Qk) (yj:512*δ<B.shell.width)
  {t:JT (Kf n)} (ht:t∈B.conflict H)
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer)
  (Av:255*δ<=b-a) (yr:M*δ<=3*(b-a))
  (zM:(B.aY t (a+δ) (b-δ)).Valid H G X q)
  (yv:(B.aV t a b).Valid H G X q):
  ∃Z':JT (aa n),H.LArr G X q Z'∧
   (∑D∈Z,aa.ao F δ ε D)+AAcct.theta*M*δ<=
    ∑D∈Z',aa.ao F δ ε D∧
   ∀D∈Z',D∈Z∨D=B.aY t (a+δ) (b-δ)∨
    D=B.aV t a b∨∃c d,D=B.restriction c d∧
     B.shell.inner<=c∧d<=B.shell.outer∧c<d:=by
 let C:=B.aY t (a+δ) (b-δ)
 let D:=B.aV t a b
 let As:=B.aX B.shell.inner a
 let Ar:=B.aX b B.shell.outer
 let CW:=As∪Ar
 let CV:=MT C CW
 let W:=MT D CV
 have hab:a<=b:=by linarith
 have hv:=hZ.1 B hB
 have AX:H.LArr G X q As:=
  aa.dn H G X hv (Ml _) (hab.trans hb)
 have CL:H.LArr G X q Ar:=
  aa.dn H G X hv (ha.trans hab) (Ml _)
 have h12:∀E∈As,∀J∈Ar,E.Compatible H X J:=by
  intro E hE J hJ
  exact aa.fo H X B hab hE hJ
 have Hk:H.LArr G X q CW:=H.dQ G X AX CL h12
 have hC0:∀E∈CW,C.Compatible H X E:=by
  intro E hE
  rcases KT.mp hE with hE| hE
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact KR ((Shell.bU X B.shell.center (by linarith:a<=a+δ)).symm)
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact KR (Shell.bU X B.shell.center (by linarith:b-δ<=b))
 have Hj:H.LArr G X q CV:=H.fQ G X Hk zM hC0
 have hD3:∀E∈CV,D.Compatible H X E:=by
  intro E hE
  rcases KQ.mp hE with rfl| hE
  ·exact KN (aa.ll H hv.1 hno ht (a+δ) (b-δ) a b).symm
  rcases KT.mp hE with hE| hE
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact KR ((Shell.bU X B.shell.center (Ml a)).symm)
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact KR (Shell.bU X B.shell.center (Ml b))
 have hW:H.LArr G X q W:=H.fQ G X Hj yv hD3
 have hCD:=aa.td H X hv.1 hno ht
  (show B.shell.inner<=a+δ by linarith) (show b-δ<=B.shell.outer by linarith) ha hb
 have hWB:∀E∈W,E.ka H X B:=by
  intro E hE
  rcases KQ.mp hE with rfl| hE
  ·exact hCD.2
  rcases KQ.mp hE with rfl| hE
  ·exact hCD.1
  rcases KT.mp hE with hE| hE
  ·exact aa.da H X (Ml _) (hab.trans hb) hE
  ·exact aa.da H X (ha.trans hab) (Ml _) hE
 have xQ:∀J∈Z.erase B,∀E∈W,J.Compatible H X E:=by
  intro J hJ E hE
  obtain ⟨hne,hJ⟩:=LF.mp hJ
  exact aa.cV H X (aa.bV H X
   (H.eB G X hZ hB hJ hne.symm) (hWB E hE).1 (hWB E hE).2)
 have hBF:B∉F:=by
  intro hh
  rw [(hF B hh).2]at yj
  linarith
 have hDC:D∉CV:=by
  intro hh
  exact aa.cY H X D hX yv.1 yv.2.2.1 (hD3 D hh)
 have hCW:C∉CW:=by
  intro hh
  exact aa.cY H X C hX zM.1 zM.2.2.1 (hC0 C hh)
 have xG:aa.ao F δ ε B+AAcct.theta*M*δ<=
   ∑E∈W,aa.ao F δ ε E:=by
  have xE:=H.cE G X hX AX h12
  change _<=∑E∈MT D CV,_
  rw [Pk hDC]
  change _<=_+(∑E∈MT C CW,_)
  rw [Pk hCW]
  change _<=_+(_+(∑E∈As∪Ar,_))
  rw[Rf xE,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le,
   aa.qF (λD hD=>(hF D hD).1) (show D.shell.bR=SM from rfl),
   aa.qF (λD hD=>(hF D hD).1) (show C.shell.bR=SM from rfl),
   aa.ao,NK hBF]
  simp only[D,C,aa.aY,aa.aV,Shell.bT,
   hno,Sp,Option.isSome_some,Shell.width]
  have hh:=AAcct.vA hδ.le yj.le
   (R₁:=a-B.shell.inner) (R₂:=B.shell.outer-b) (L:=b-a)
   (by dsimp[Shell.width];ring) Av yr
  rw[show b-δ-(a+δ)=b-a-2*δ by ring]
  dsimp only[Shell.width]at hh
  linarith
 refine ⟨Z.erase B∪W,H.ic G X hZ hW B xQ,
  H.fa G X hX hZ hB xQ _ xG,?_⟩
 intro E hE
 rcases KT.mp hE with hE| hE
 ·exact KR (KJ hE)
 right
 rcases KQ.mp hE with heq| hE
 ·exact KN (KR heq)
 rcases KQ.mp hE with heq| hE
 ·exact KR heq
 right;right
 rcases KT.mp hE with hE| hE
 ·obtain ⟨xB,heq⟩:=aa.aJ.mp hE
  exact ⟨B.shell.inner,a,heq,Ml _,hab.trans hb,xB⟩
 ·obtain ⟨xB,heq⟩:=aa.aJ.mp hE
  exact ⟨b,B.shell.outer,heq,ha.trans hab,Ml _,xB⟩
end Thin.MG.Hier
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
namespace ABag
lemma mn (A:H.ABag G X δ η) {u:Kf n} (hu:u∈A.al):
  ∃v∈H.parent A.ai\A.ai,af (X u) (X v)<δ∧
   ∃e:Kf m,(G.left e=u∧G.right e=v)∨
    (G.left e=v∧G.right e=u):=by
 obtain ⟨huT,e,he,heu,hlen⟩:=A.eR u hu
 obtain ⟨heP,heT⟩:=JW.mp he
 obtain ⟨hlP,hrP⟩:=(G.ay _ _).mp heP
 rcases heu with heu| heu
 ·have hrT:G.right e∉A.ai:=by
   rcases heT with hh| hh
   ·exact hh.2
   ·exact (hh.2 (heu.symm▸huT)).elim
  refine ⟨G.right e,KA.mpr ⟨hrP,hrT⟩,?_,e,KR ⟨heu,rfl⟩⟩
  simpa only[heu] using hlen
 ·have hlT:G.left e∉A.ai:=by
   rcases heT with hh| hh
   ·exact (hh.2 (heu.symm▸huT)).elim
   ·exact hh.2
  refine ⟨G.left e,KA.mpr ⟨hlP,hlT⟩,?_,e,KN ⟨rfl,heu⟩⟩
  simpa only[heu,cp] using hlen
def cd (A:H.ABag G X δ η) (u:Kf n):Kf n:=
 if hu:u∈A.al then (A.mn hu).choose else u
lemma kk (A:H.ABag G X δ η) {u:Kf n} (hu:u∈A.al):
  A.cd u∈H.parent A.ai\A.ai∧
   af (X u) (X (A.cd u))<δ∧
   ∃e:Kf m,(G.left e=u∧G.right e=A.cd u)∨
    (G.left e=A.cd u∧G.right e=u):=by
 simpa only[cd,UH hu] using (A.mn hu).choose_spec
lemma ie (A:H.ABag G X δ η) (P:JT (JT (Kf n))):
  MN (A.input P):=by
 intro u v hh
 exact KD (λB:aa n=>B.shell.center) hh
lemma qE (A:H.ABag G X δ η) {q:JU}
  {P:JT (JT (Kf n))} {U:JT (Kf n)} (hU:U⊆A.al)
  (hvalid:∀u∈U,(A.input P u).Valid H G X q):
  H.LArr G X q (U.image (A.input P)):=by
 constructor
 ·intro B hB
  obtain ⟨u,hu,rfl⟩:=Ko.mp hB
  exact hvalid u hu
 ·intro B hB D hD hne xW
  obtain ⟨u,hu,rfl⟩:=Ko.mp hB
  obtain ⟨v,hv,rfl⟩:=Ko.mp hD
  exact (xW (A.disjoint (hU hu) (hU hv) (λhh=>hne (KD (A.input P) hh)))).elim
end ABag
namespace aa
lemma sC (_hX:∀v,binary (X v)) {q:JU}
  {Z:JT (aa n)} (hZ:H.LArr G X q Z)
  {A B D:aa n} (hA:A.Shape H) (hB:B∈Z) (hD:D∈Z)
  (xq:∀E∈Z,E.ai⊂A.ai ->E.ai∈A.bf)
  (hAB:(A.conflict H∩B.conflict H).Nonempty)
  (hAD:(A.conflict H∩D.conflict H).Nonempty)
  (xC:A.shell.support X⊆D.shell.support X)
  (AJ:¬Kr (A.shell.support X) (B.shell.support X)):B=D:=by
 by_contra hne
 have hba:=bJ H hA (hZ.1 B hB).1 (xq B hB) hAB
 have hda:=bJ H hA (hZ.1 D hD).1 (xq D hD) hAD
 rcases H.eB G X hZ hB hD hne with hh| hh
 ·exact AJ ((hh.symm).mono_left xC)
 ·exact Kp.mp hh hba hda
lemma eM (hX:∀v,binary (X v))
  {A B:aa n} (hA:A.Shape H) (hB:B.Shape H)
  (hAv:A.shell.Valid X) (hδ:0<=δ)
  (AT:A.shell=Shell.ball A.shell.center δ)
  (xq:B.ai⊂A.ai ->B.ai∈A.bf)
  (xI:B.ai=A.ai ->Kr (A.shell.support X) (B.shell.support X))
  (xr:A.bS H X 256 δ B):A.ai⊂B.ai:=by
 have IL:=bJ H hA hB xq xr.1
 have xC:=(H.mem_domain.mp IL).2.1
 apply Kz.mpr
 refine ⟨xC,?_⟩
 intro hh
 obtain ⟨z,hz⟩:=Shell.cZ hX hAv
 exact Lo.mp (xI hh.symm) hz
  (dr H X hδ AT xr hz)
end aa
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
namespace ABag
lemma sS (A:H.ABag G X δ η) {q:JU}
  (hq:0<q) (xo:H.ak G q) (hη:3072/q<=η)
  {U:JT (Kf n)} (hU:U⊆A.al) (zN:A.al.card<=2*U.card):
  ∃R:JT (Kf n),R⊆H.parent A.ai\A.ai∧
   G.aF R (q/4)∧768<=(U.filter (λu=>A.cd u∈R)).card:=by
 obtain ⟨J,hJ,hJc,xL⟩:=G.iE hq
  (xo (H.parent A.ai) (H.py A.ai A.cA A.jP))
  (H.nonempty A.ai A.cA) (H.gE A.ai A.cA A.jP)
 have hJn:J.Nonempty:=by
  have AI:(H.parent A.ai\A.ai).Nonempty:=
   Sm.mpr (H.gE A.ai A.cA A.jP).not_subset
  rw[<-hJ.2.2]at AI
  obtain ⟨R,hR,_⟩:=biUnion_nonempty.mp AI
  exact ⟨R,hR⟩
 have xw:∀u∈U,∃R∈J,A.cd u∈R:=by
  intro u hu
  have hh:=(A.kk (hU hu)).1
  rw [<-hJ.2.2]at hh
  simpa only[KK,id_eq] using hh
 have hb:=H.gh G xo A.cA A.jP
 have HP:3072<=η*q:=(KS hq).mp hη
 have hsum:=Kb A.assignment hq.le
 have yh:=Kb HP
  (Km (H.ab G A.ai).card:(0:JU)<=_)
 have EK:(A.al.card:JU)<=2*(U.card:JU):=by exact_mod_cast zN
 have hmul:=JX EK hq.le
 obtain ⟨R,hR,zb⟩:=xD.nG U J
  (λu R=>A.cd u∈R) hJn xw hq (Lm hq hb)
  (by simpa[LQ,Hier.ab] using xL)
  (by nlinarith)
 exact ⟨R,(hJ.1 R hR).2,hJc R hR,zb⟩
lemma qf (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q:JU} {P:JT (JT (Kf n))} {U:JT (Kf n)}
  {Z:JT (aa n)} (hZ:H.LArr G X q Z)
  (yl:∀u∈U,(A.input P u).Shape H)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xr:∀u∈U,∃D∈Z,(A.input P u).bS H X 256 δ D)
  {B:aa n} (hB:B∈Z) {xU:Kf n}
  (yt:(A.input P xU).bS H X 256 δ B)
  {a b:JU} (ha:B.shell.inner<=a) (hb:b<=B.shell.outer)
  {u:Kf n} (hu:u∈U)
  (hr:a-δ<af (X u) (X B.shell.center)∧
   af (X u) (X B.shell.center)<b+δ):
  (A.input P u).bS H X 256 δ B:=by
 obtain ⟨D,hD,Cm⟩:=xr u hu
 have Ha:((A.input P u).conflict H∩B.conflict H).Nonempty:=yt.1
 have AJ:¬Kr ((A.input P u).shell.support X) (B.shell.support X):=
  Shell.rb hX (hZ.1 B hB).2.2.1 u A.radius_pos
   (by linarith[hr.1]) (by linarith[hr.2])
 have heq:B=D:=aa.sC hX hZ (yl u hu) hB hD
  (λE hE xC=>by simpa[input,aa.bf] using xq E hE xC)
  Ha Cm.1 (aa.dr H X A.radius_pos.le rfl Cm) AJ
 exact heq.symm▸Cm
end ABag
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
namespace ABag
lemma vD (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q:JU} {P:JT (JT (Kf n))} {U:JT (Kf n)}
  (hU:U⊆A.al) {Z:JT (aa n)}
  (hZ:H.LArr G X q Z)
  (yl:∀u∈U,(A.input P u).Shape H)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xr:∀u∈U,∃D∈Z,(A.input P u).bS H X 256 δ D)
  (hno:∀u∈U,∀D∈Z,(A.input P u).bS H X 256 δ D ->D.aK=Qk)
  {R:JT (Kf n)} (zb:768<=(U.filter (λu=>A.cd u∈R)).card):
  ∃(B:aa n) (a b:JU) (M:JT (Kf n)) (u₁ u₂:Kf n),
   B∈Z∧B.aK=Qk∧B.shell.inner<=a∧b<=B.shell.outer∧a<=b∧
   M.Nonempty∧M=U.filter (λu=>a-δ<af (X u) (X B.shell.center)∧
    af (X u) (X B.shell.center)<b+δ)∧
   (∀u∈M,(A.input P u).bS H X 256 δ B)∧
   (768<=M.card∨255*δ<=b-a)∧
   u₁∈U∧u₂∈U∧A.cd u₁∈R∧A.cd u₂∈R∧
   af (X (A.cd u₁)) (X B.shell.center)<=a∧
   b<=af (X (A.cd u₂)) (X B.shell.center)∧
   af (X u₁) (X B.shell.center)<=a+δ∧
   b-δ<=af (X u₂) (X B.shell.center):=by
 let K:=U.filter (λu=>A.cd u∈R)
 have hKn:K.Nonempty:=Ly.mp (Lm (by norm_num:0<768) zb)
 obtain ⟨xU,xP⟩:=hKn
 obtain ⟨B,hB,yt⟩:=xr xU (JW.mp xP).1
 let ρ:=λu=>af (X u) (X B.shell.center)
 obtain ⟨u₁,yV,yf⟩:=K.exists_min_image (λu=>ρ (A.cd u)) ⟨xU,xP⟩
 obtain ⟨u₂,zF,xN⟩:=K.exists_max_image (λu=>ρ (A.cd u)) ⟨xU,xP⟩
 let a:=Ub B.shell.inner (ρ (A.cd u₁))
 let b:=min B.shell.outer (ρ (A.cd u₂))
 let M:=U.filter (λu=>a-δ<ρ u∧ρ u<b+δ)
 have yJ (u:Kf n) (hu:u∈U):|ρ u -ρ (A.cd u)|<δ:=
  (nH _ _ _).trans_lt (A.kk (hU hu)).2.1
 have DN:=xD.ji A.radius_pos (yf xU xP) (xN xU xP)
  yt.2.1 yt.2.2 (yJ xU (JW.mp xP).1)
 have hMn:M.Nonempty:=⟨xU,JW.mpr ⟨(JW.mp xP).1,DN.2⟩⟩
 have DE:∀u∈M,(A.input P u).bS H X 256 δ B:=by
  intro u hu
  obtain ⟨hu,hr⟩:=JW.mp hu
  exact A.qf hX hZ yl xq xr hB yt
   (Ll _ _) (Uz _ _) hu hr
 have zO:768<=M.card∨255*δ<=b-a:=by
  by_cases hs:K⊆M
  ·exact KR (zb.trans (KG hs))
  ·obtain ⟨u,hu,huM⟩:=Finset.not_subset.mp hs
   have hr:¬(a-δ<ρ u∧ρ u<b+δ):=
    λhh=>huM (JW.mpr ⟨(JW.mp hu).1,hh⟩)
   exact KN (xD.vC A.radius_pos (yf xU xP) (xN xU xP)
    yt.2.1 yt.2.2 (yJ xU (JW.mp xP).1)
    (yf u hu) (xN u hu) (yJ u (JW.mp hu).1) hr)
 have Gr:=(WS.mp (yJ u₁ (JW.mp yV).1)).2
 have Gq:=(WS.mp (yJ u₂ (JW.mp zF).1)).1
 refine ⟨B,a,b,M,u₁,u₂,hB,hno xU (JW.mp xP).1 B hB yt,
  Ll _ _,Uz _ _,DN.1,hMn,rfl,DE,zO,
  (JW.mp yV).1,(JW.mp zF).1,(JW.mp yV).2,(JW.mp zF).2,
  Mx _ _,TT _ _,?_,?_⟩
 ·change ρ u₁<=a+δ
  have hh:ρ (A.cd u₁)<=a:=Mx _ _
  linarith
 ·change b-δ<=ρ u₂
  have hh:b<=ρ (A.cd u₂):=TT _ _
  linarith
end ABag
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
namespace aa
def dT (D B:aa n):Prop:=
 D.shell.center=B.shell.center∧B.shell.inner<=D.shell.inner∧
  D.shell.outer<=B.shell.outer∧D.conflict H⊆B.conflict H
lemma ps (B:aa n):B.dT (H:=H) B:=
 ⟨rfl,Ml _,Ml _,LO _⟩
lemma jz (B:aa n) {a b:JU}
 (ha:B.shell.inner<=a) (hb:b<=B.shell.outer):
 (B.restriction a b).dT (H:=H) B:=⟨rfl,ha,hb,LO _⟩
lemma mW {B:aa n} (hB:B.Shape H) (hno:B.aK=Qk)
  {t:JT (Kf n)} (ht:t∈B.conflict H) {a b c d:JU}
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer)
  (hc:B.shell.inner<=c) (hd:d<=B.shell.outer):
  (B.aY t a b).dT (H:=H) B∧
   (B.aV t c d).dT (H:=H) B:=by
 obtain ⟨h1,h2⟩:=gy H hB hno ht a b c d
 refine ⟨⟨rfl,ha,hb,?_⟩,⟨rfl,hc,hd,?_⟩⟩
 ·rw[h1];exact KE _ _
 ·rw[h2];exact KE _ _
def aT (δ:JU) (Z:JT (aa n)) (A:aa n):Prop:=
 ∃B∈Z,A.bS H X 256 δ B
end aa
def gA (F Z Z':JT (aa n)):Prop:=
 ∀D∈Z',D∈F∨∃B∈Z,D.dT (H:=H) B
def bz (t:JT (Kf n)) (Z Z':JT (aa n)):Prop:=
 ∀D∈Z',D.ai=t∨∃B∈Z,D.ai=B.ai
lemma jj {δ:JU} (hδ:0<=δ)
  {F Z Z':JT (aa n)} (hF:∀D∈F,D.shell.width=δ)
  (yu:gA (H:=H) F Z Z') {A:aa n}
  (hh:A.aT (H:=H) (X:=X) δ Z'):A.aT (H:=H) (X:=X) δ Z:=by
 obtain ⟨D,hD,hint⟩:=hh
 rcases yu D hD with hD| ⟨B,hB,Bg⟩
 ·exact (aa.qt H X (by norm_num:(1:JU)<=256) hδ A D
   (hF D hD).le hint).elim
 ·exact ⟨B,hB,aa.nJ H X Bg.1 Bg.2.1 Bg.2.2.1 Bg.2.2.2 hint⟩
lemma nC {t:JT (Kf n)} {P:JT (JT (Kf n))}
  {Z Z':JT (aa n)} (hold:∀B∈Z,B.ai⊂t ->B.ai∈P)
  (yu:bz t Z Z'):∀B∈Z',B.ai⊂t ->B.ai∈P:=by
 intro B hB hs
 rcases yu B hB with hh| ⟨D,hD,hh⟩
 ·exact (hs.ne hh).elim
 ·rw[hh]at hs⊢
  exact hold D hD hs
namespace ABag
variable {δ η:JU} (A:H.ABag G X δ η)
def aP (P:JT (JT (Kf n))) (U:JT (Kf n))
  (Z:JT (aa n)):Prop:=
 ∀u∈U,(A.input P u).aT (H:=H) (X:=X) δ Z ->
  ∀B∈Z,B.ai=A.ai ->
   Kr ((Shell.ball u δ).support X) (B.shell.support X)
lemma ff {F Z Z' Q:JT (aa n)}
  (hQ:∀D∈Q,D∈F∨∃B∈Z,D.dT (H:=H) B)
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.shell.inner<=a∧b<=B.shell.outer):
  gA (H:=H) F Z Z':=by
 intro D hD
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,ha,hb⟩
 ·exact KN ⟨D,hD,D.ps⟩
 ·exact hQ D hD
 ·exact KN ⟨B,hB,B.jz ha hb⟩
lemma ib {Z Z' Q:JT (aa n)}
  (hQ:∀D∈Q,D.ai=A.ai∨∃B∈Z,D.ai=B.ai)
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.shell.inner<=a∧b<=B.shell.outer):
  bz A.ai Z Z':=by
 intro D hD
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,_⟩
 ·exact KN ⟨D,hD,rfl⟩
 ·exact hQ D hD
 ·exact KN ⟨B,hB,rfl⟩
lemma eK {P:JT (JT (Kf n))} {U V:JT (Kf n)}
  (hVU:V⊆U) {Z Z' Q F:JT (aa n)}
  (hF:∀D∈F,D.shell.width=δ) (yu:gA (H:=H) F Z Z')
  (xI:A.aP P U Z)
  (hQ:∀D∈Q,D.ai=A.ai ->∀u∈V,
   (A.input P u).aT (H:=H) (X:=X) δ Z ->
   Kr ((Shell.ball u δ).support X) (D.shell.support X))
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.shell.inner<=a∧b<=B.shell.outer):
  A.aP P V Z':=by
 intro u hu hint D hD zh
 have zi:=jj A.radius_pos.le hF yu hint
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,ha,hb⟩
 ·exact xI u (hVU hu) zi D hD zh
 ·exact hQ D hD zh u hu zi
 ·exact (xI u (hVU hu) zi B hB zh).mono_right
   (Shell.ch X B.shell ha hb)
end ABag
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
namespace ABag
lemma je (A:H.ABag G X δ η) {P:JT (JT (Kf n))}
  {F Z Z' Q:JT (aa n)} {M:JT (Kf n)}
  (hF:∀D∈F,D.shell.bR=PV)
  (hQ:∀D∈Q,D∈F ->∃u∈M,D=A.input P u)
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.shell.inner<=a∧b<=B.shell.outer):
  ∀D∈Z',D∈F ->D∈Z∨∃u∈M,D=A.input P u:=by
 intro D hD hDF
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,_⟩
 ·exact KR hD
 ·exact KN (hQ D hD hDF)
 ·exact (aa.gd hF B a b hDF).elim
structure iN (A:H.ABag G X δ η)
  (q ε:JU) (P:JT (JT (Kf n)))
  (F Z:JT (aa n)) (U:JT (Kf n))where
 dY:JT (Kf n)
 next:JT (aa n)
 nonempty:dY.Nonempty
 rm:∀u∈dY,u∈U∧
  (A.input P u).aT (H:=H) (X:=X) δ Z
 valid:H.LArr G X (q/4) next
 credit:(∑D∈Z,aa.ao F δ ε D)+
   AAcct.theta*(dY.card:JU)*δ<=
   ∑D∈next,aa.ao F δ ε D
 wQ:gA (H:=H) F Z next
 bd:bz A.ai Z next
 iz:∀D∈next,D∈F ->D∈Z∨∃u∈dY,D=A.input P u
 separation:A.aP P (U\dY) next
lemma vu (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:JU} (hε:ε<=δ/1536) {P:JT (JT (Kf n))}
  {F Z:JT (aa n)} {U:JT (Kf n)} (hU:U⊆A.al)
  (hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.LArr G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z)
  {u:Kf n} (hu:u∈U) {B:aa n} (hB:B∈Z)
  (ym:B.aK.isSome=PV) (xr:(A.input P u).bS H X 256 δ B):
  NU (iN A q ε P F Z U):=by
 obtain ⟨Z',hZ',xG,yK⟩:=H.pS G X hX A.radius_pos hε
  (λD hD=>⟨(hF D hD).1,(hF D hD).2.2⟩) hZ (hvalid u (hU hu))
  (hAF u (hU hu)) rfl hB ym
  (λD hD hs=>by simpa[input,aa.bf] using xq D hD hs) xr
 let Q:JT (aa n):={A.input P u}
 have xV:∀D∈Z',D∈Z∨D∈Q∨∃E∈Z,∃a b,
   D=E.restriction a b∧E.shell.inner<=a∧b<=E.shell.outer:=by
  intro D hD
  rcases yK D hD with hD| rfl| ⟨a,b,heq,ha,hb,_⟩
  ·exact KR hD
  ·exact KN (KR (No _))
  ·exact KN (KN ⟨B,hB,a,b,heq,ha,hb⟩)
 have yu:gA (H:=H) F Z Z':=ff
  (λD hD=>KR ((KF.mp hD).symm▸hAF u (hU hu))) xV
 have yc:bz A.ai Z Z':=A.ib
  (λD hD=>KR (by rw[KF.mp hD];rfl)) xV
 have xY:=A.je (λD hD=>(hF D hD).1)
  (M:={u}) (by
   intro D hD _
   exact ⟨u,No _,KF.mp hD⟩) xV
 have zH:A.aP P (U\{u}) Z':=by
  apply A.eK Lw (λD hD=>(hF D hD).2.1) yu xI _ xV
  intro D hD _ v hv _
  rw [KF.mp hD]
  obtain ⟨hv,hvu⟩:=KA.mp hv
  exact A.disjoint (hU hv) (hU hu) (by simpa only[KF] using hvu)
 refine ⟨⟨{u},Z',NS _,?_,hZ',?_,yu,yc,xY,zH⟩⟩
 ·intro v hv
  rw [KF.mp hv]
  exact ⟨hu,⟨B,hB,xr⟩⟩
 ·simpa only[QC,VE,Mq] using xG
end ABag
end Thin.MG.Hier
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
namespace ABag
lemma wC (A:H.ABag G X δ η) (hX:∀v,binary (X v))
    {q ε a b:JU} (hε:ε<=δ/1536) {P:JT (JT (Kf n))}
    {F Z:JT (aa n)} {U M:JT (Kf n)} (hU:U⊆A.al)
    (hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
    (hAF:∀u∈A.al,A.input P u∈F)
    (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
    (hZ:H.LArr G X (q/4) Z)
    (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
    (xI:A.aP P U Z)
    {B:aa n} (hB:B∈Z) (hno:B.aK=Qk)
    (ha:B.shell.inner<=a) (hb:b<=B.shell.outer) (hab:a<=b)
    (hMn:M.Nonempty) (hMU:M⊆U)
    (xr:∀u∈M,(A.input P u).bS H X 256 δ B)
    (zo:∀u∈M,a-δ<af (X u) (X B.shell.center)∧
      af (X u) (X B.shell.center)<b+δ)
    (xL:765*δ<=(M.card:JU)*δ) (yO:3*(b-a)<=(M.card:JU)*δ):
    NU (iN A q ε P F Z U):=by
  let Q:=M.image (A.input P)
  have Bj:Q.card=M.card:=Tm _ (A.ie P)
  obtain ⟨xU,xP⟩:=hMn
  have yj:=aa.jh H X (xr xU xP)
  obtain ⟨Z',hZ',xG,yK⟩:=H.ta G X hX A.radius_pos hε hF hZ hB
    (A.qE (hMU.trans hU) (λu hu=>hvalid u (hU (hMU hu))))
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ko.mp hD;exact hAF u (hU (hMU hu)))
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ko.mp hD;rfl) hno yj ha hb hab
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ko.mp hD;exact zo u hu)
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ko.mp hD;exact xr u hu)
    (by intro D hD E hE hs;obtain ⟨u,hu,rfl⟩:=Ko.mp hD
        simpa [input,aa.bf] using xq E hE hs)
    (by rwa[Bj]) (by rwa[Bj])
  have xV:∀D∈Z',D∈Z∨D∈Q∨∃E∈Z,∃a b,
      D=E.restriction a b∧E.shell.inner<=a∧b<=E.shell.outer:=by
    intro D hD
    rcases yK D hD with hD| hD| ⟨a,b,heq,ha,hb,_⟩
    ·exact KR hD
    ·exact KN (KR hD)
    ·exact KN (KN ⟨B,hB,a,b,heq,ha,hb⟩)
  have yu:gA (H:=H) F Z Z':=ff (by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=Ko.mp hD
    exact KR (hAF u (hU (hMU hu)))) xV
  have yc:bz A.ai Z Z':=A.ib (by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=Ko.mp hD
    exact KR rfl) xV
  have xY:=A.je (λD hD=>(hF D hD).1)
    (M:=M) (by
      intro D hD _
      obtain ⟨u,hu,rfl⟩:=Ko.mp hD
      exact ⟨u,hu,rfl⟩) xV
  have zH:A.aP P (U\M) Z':=by
    apply A.eK Lw (λD hD=>(hF D hD).2.1) yu xI _ xV
    intro D hD _ v hv _
    obtain ⟨u,hu,rfl⟩:=Ko.mp hD
    obtain ⟨hv,hvM⟩:=KA.mp hv
    exact A.disjoint (hU hv) (hU (hMU hu)) (λhh=>hvM (hh▸hu))
  refine ⟨⟨M,Z',⟨xU,xP⟩,λu hu=>⟨hMU hu,⟨B,hB,xr u hu⟩⟩,
    hZ',?_,yu,yc,xY,zH⟩⟩
  rwa[Bj]at xG
lemma vR (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε a b:JU} {P:JT (JT (Kf n))}
  {F Z:JT (aa n)} {U M:JT (Kf n)} (hU:U⊆A.al)
  (hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.LArr G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z)
  {B:aa n} (hB:B∈Z) (hno:B.aK=Qk)
  (ha:B.shell.inner<=a) (hb:b<=B.shell.outer)
  (hMn:M.Nonempty) (hMU:M⊆U)
  (xr:∀u∈M,(A.input P u).bS H X 256 δ B)
  (EQ:∀u∈U,(A.input P u).aT (H:=H) (X:=X) δ Z ->
   a-δ<af (X u) (X B.shell.center) ->
   af (X u) (X B.shell.center)<b+δ ->u∈M)
  (Av:255*δ<=b-a) (yr:(M.card:JU)*δ<=3*(b-a))
  (zM:(B.aY A.ai (a+δ) (b-δ)).Valid H G X (q/4))
  (yv:(B.aV A.ai a b).Valid H G X (q/4)):
  NU (iN A q ε P F Z U):=by
 obtain ⟨xU,xP⟩:=hMn
 have hint:=xr xU xP
 have hov:=hvalid xU (hU (hMU xP))
 have ht:=aa.bJ H hov.1 (hZ.1 B hB).1
  (λhs=>by simpa[input,aa.bf] using xq B hB hs) hint.1
 have yq:A.ai⊂B.ai:=aa.eM hX
  hov.1 (hZ.1 B hB).1 hov.2.2.1 A.radius_pos.le rfl
  (λhs=>by simpa[input,aa.bf] using xq B hB hs) (xI xU (hMU xP) ⟨B,hB,hint⟩ B hB) hint
 obtain ⟨Z',hZ',xG,yK⟩:=H.rt G X hX A.radius_pos
  (λD hD=>⟨(hF D hD).1,(hF D hD).2.1⟩) hZ hB hno
  (aa.jh H X hint) ht ha hb Av yr zM yv
 let C:=B.aY A.ai (a+δ) (b-δ)
 let D:=B.aV A.ai a b
 let Q:JT (aa n):={C,D}
 have xV:∀E∈Z',E∈Z∨E∈Q∨∃K∈Z,∃c d,
   E=K.restriction c d∧K.shell.inner<=c∧d<=K.shell.outer:=by
  intro E hE
  rcases yK E hE with hE| rfl| rfl| ⟨c,d,heq,hc,hd,_⟩
  ·exact KR hE
  ·exact KN (KR (QT _ _))
  ·exact KN (KR (Nd (No _)))
  ·exact KN (KN ⟨B,hB,c,d,heq,hc,hd⟩)
 have Bg:=aa.mW (hZ.1 B hB).1 hno ht
  (by linarith[A.radius_pos]:B.shell.inner<=a+δ)
  (by linarith[A.radius_pos]:b-δ<=B.shell.outer) ha hb
 have yu:gA (H:=H) F Z Z':=ff (by
  intro E hE
  rcases KQ.mp hE with rfl| hE
  ·exact KN ⟨B,hB,Bg.1⟩
  ·rw[KF.mp hE]
   exact KN ⟨B,hB,Bg.2⟩) xV
 have yc:bz A.ai Z Z':=A.ib (by
  intro E hE
  rcases KQ.mp hE with rfl| hE
  ·exact KR rfl
  ·rw[KF.mp hE]
   exact KN ⟨B,hB,rfl⟩) xV
 have xY:=A.je (λD hD=>(hF D hD).1)
  (P:=P) (M:=M) (by
   intro E hE hEF
   have hh:=(hF E hEF).1
   rcases KQ.mp hE with rfl| hE
   ·simp[C,aa.aY,Shell.bT]at hh
   ·rw[KF.mp hE]at hh
    simp [D,aa.aV,Shell.bT]at hh) xV
 have zH:A.aP P (U\M) Z':=by
  apply A.eK Lw (λD hD=>(hF D hD).2.1) yu xI _ xV
  intro E hE zh u hu zi
  rcases KQ.mp hE with rfl| hE
  ·obtain ⟨hu,huM⟩:=KA.mp hu
   by_cases hlo:a-δ<af (X u) (X B.shell.center)
   ·have hhi:b+δ<=af (X u) (X B.shell.center):=
     Lz (λhh=>huM (EQ u hu zi hlo hh))
    exact Shell.bs X _ _ (by linarith[A.radius_pos])
   ·exact Shell.br X _ _ (by
     have:=Ti.mp hlo
     linarith [A.radius_pos])
  ·rw[KF.mp hE]at zh
   exact (yq.ne zh.symm).elim
 exact ⟨⟨M,Z',⟨xU,xP⟩,λu hu=>⟨hMU hu,⟨B,hB,xr u hu⟩⟩,
  hZ',xG,yu,yc,xY,zH⟩⟩
end ABag
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
namespace ABag
lemma va (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:JU} (hq:0<q) (xo:H.ak G q)
  (hη:3072/q<=η) (hε:ε<=δ/1536) {P:JT (JT (Kf n))}
  {F Z:JT (aa n)} {U:JT (Kf n)} (hU:U⊆A.al)
  (hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.LArr G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z)
  (zN:A.al.card<=2*(U.filter (λu=>
   (A.input P u).aT (H:=H) (X:=X) δ Z)).card):
  NU (iN A q ε P F Z U):=by
 by_cases hav:∃u∈U,∃B∈Z,B.aK.isSome=PV∧
   (A.input P u).bS H X 256 δ B
 ·obtain ⟨u,hu,B,hB,hav,hint⟩:=hav
  exact A.vu hX hε hU hF hAF hvalid hZ xq xI hu hB hav hint
 let I:=U.filter (λu=>(A.input P u).aT (H:=H) (X:=X) δ Z)
 have hIU:I⊆U:=by
  intro u hu
  exact (JW.mp hu).1
 have hI:∀u∈I,(A.input P u).aT (H:=H) (X:=X) δ Z:=
  λu hu=>(JW.mp hu).2
 obtain ⟨R,hR,hRc,zb⟩:=A.sS hq xo hη (hIU.trans hU) zN
 have hno:∀u∈I,∀D∈Z,(A.input P u).bS H X 256 δ D ->D.aK=Qk:=by
  intro u hu D hD hint
  cases hh:D.aK with
  | none=>rfl
  | some t=>exact (hav ⟨u,hIU hu,D,hD,by simp[hh],hint⟩).elim
 obtain ⟨B,a,b,M,u₁,u₂,hB,Fu,ha,hb,hab,hMn,Fl,xr,zO,
  yV,zF,Az,BR,Ef,Ee,Ei,Eh⟩:=A.vD hX (hIU.trans hU) hZ
   (λu hu=>(hvalid u (hU (hIU hu))).1) xq hI hno zb
 have hMI:M⊆I:=by rw[Fl];exact KE _ _
 have hMU:M⊆U:=hMI.trans hIU
 have zo:∀u∈M,a-δ<af (X u) (X B.shell.center)∧
   af (X u) (X B.shell.center)<b+δ:=by
  intro u hu
  rw [Fl]at hu
  exact (JW.mp hu).2
 have Cu:(768:JU)<=M.card∨255*δ<=b-a:=by exact_mod_cast zO
 by_cases yO:3*(b-a)<=(M.card:JU)*δ
 ·have xL:=xD.wb A.radius_pos.le (by norm_num:(768:JU)<=768)
   Cu yO
  exact A.wC hX hε hU hF hAF hvalid hZ xq xI hB Fu ha hb hab
   hMn hMU xr zo xL yO
 ·have yr:(M.card:JU)*δ<=3*(b-a):=(UA.mp yO).le
  have Av:=xD.vz A.radius_pos.le (by norm_num:(768:JU)<=768)
   Cu yr
  obtain ⟨xU,xP⟩:=hMn
  have hint:=xr xU xP
  have hov:=hvalid xU (hU (hMU xP))
  have ht:=aa.bJ H hov.1 (hZ.1 B hB).1 (λhs=>by simpa[input,aa.bf] using xq B hB hs) hint.1
  have yq:A.ai⊂B.ai:=aa.eM hX
   hov.1 (hZ.1 B hB).1 hov.2.2.1 A.radius_pos.le rfl
   (λhs=>by simpa[input,aa.bf] using xq B hB hs) (xI xU (hMU xP) ⟨B,hB,hint⟩ B hB) hint
  obtain ⟨e,he⟩:=(A.kk (hU (hIU yV))).2.2
  obtain ⟨hin,AI⟩:=aa.vm H G X (hZ.1 B hB) Fu hq.le xo ht yq
   ha hb A.radius_pos (by linarith[A.radius_pos]) hR hRc
   (A.eR u₁ (hU (hIU yV))).1 (A.eR u₂ (hU (hIU zF))).1
   Az BR Ei Eh Ef Ee he
  apply A.vR hX hU hF hvalid hZ xq xI hB Fu ha hb ⟨xU,xP⟩ hMU
   xr _ Av yr hin AI
  intro u hu hint hlo hhi
  rw [Fl]
  exact JW.mpr ⟨JW.mpr ⟨hu,hint⟩,hlo,hhi⟩
end ABag
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
lemma oy (t:JT (Kf n)) (Z:JT (aa n)):bz t Z Z:=by
 intro D hD
 exact KN ⟨D,hD,rfl⟩
lemma nB {t:JT (Kf n)} {Z W V:JT (aa n)}
  (h1:bz t Z W) (h2:bz t W V):bz t Z V:=by
 intro D hD
 rcases h2 D hD with hh| ⟨E,hE,hh⟩
 ·exact KR hh
 ·rcases h1 E hE with he| ⟨B,hB,he⟩
  ·exact KR (hh.trans he)
  ·exact KN ⟨B,hB,hh.trans he⟩
namespace ABag
lemma vb (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:JU} (hq:0<q) (xo:H.ak G q)
  (hη:3072/q<=η) (hε:ε<=δ/1536) {P:JT (JT (Kf n))}
  {F:JT (aa n)}
  (hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (U:JT (Kf n)) (hU:U⊆A.al) (Z:JT (aa n))
  (hZ:H.LArr G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z):
  ∃(V:JT (Kf n)) (Z':JT (aa n)),V⊆U∧
   H.LArr G X (q/4) Z'∧
   2*(V.filter (λu=>(A.input P u).aT (H:=H) (X:=X) δ Z')).card<
    A.al.card∧
   (∑D∈Z,aa.ao F δ ε D)+
    AAcct.theta*((U.card:JU)-(V.card:JU))*δ<=
     ∑D∈Z',aa.ao F δ ε D∧
   (∀B:aa n,B.aT (H:=H) (X:=X) δ Z' ->
    B.aT (H:=H) (X:=X) δ Z)∧
   bz A.ai Z Z'∧
   (∀D∈Z',D∈F ->D∈Z∨∃u∈U\V,D=A.input P u)∧
   A.aP P V Z':=by
 induction U using TI generalizing Z with
 | H U ih=>
  by_cases Bt:2*(U.filter (λu=>
    (A.input P u).aT (H:=H) (X:=X) δ Z)).card<A.al.card
  ·refine ⟨U,Z,LO _,hZ,Bt,?_,λ_ h=>h,oy _ _,
    λ_ h _=>KR h,xI⟩
   simp
  ·obtain ⟨W⟩:=A.va hX hq xo hη hε hU hF hAF hvalid hZ xq xI
    (Ti.mp Bt)
   have hMU:W.dY⊆U:=λu hu=>(W.rm u hu).1
   have hss:U\W.dY⊂U:=by
    apply Kz.mpr
    refine ⟨Lw,?_⟩
    intro hh
    obtain ⟨u,hu⟩:=W.nonempty
    have hm:u∈U\W.dY:=hh.symm▸hMU hu
    exact (KA.mp hm).2 hu
   obtain ⟨V,Z',hVU,hZ',En,CA,Dl,Cf,Dn,zH⟩:=ih (U\W.dY) hss
    (Lw.trans hU) W.next W.valid (nC xq W.bd) W.separation
   have Aq:((U\W.dY).card:JU)+(W.dY.card:JU)=(U.card:JU):=by
    exact_mod_cast OJ hMU
   refine ⟨V,Z',hVU.trans Lw,hZ',En,?_,?_,
    nB W.bd Cf,?_,zH⟩
   ·calc
     (∑D∈Z,aa.ao F δ ε D)+
       AAcct.theta*((U.card:JU)-(V.card:JU))*δ=
      ((∑D∈Z,aa.ao F δ ε D)+
       AAcct.theta*(W.dY.card:JU)*δ)+
       AAcct.theta*(((U\W.dY).card:JU)-(V.card:JU))*δ:=by
        rw[<-Aq]
        ring
     _<=(∑D∈W.next,aa.ao F δ ε D)+
       AAcct.theta*(((U\W.dY).card:JU)-(V.card:JU))*δ:=
      Pb W.credit (Ml _)
     _<=_:=CA
   ·intro B hB
    exact jj A.radius_pos.le (λD hD=>(hF D hD).2.1)
     W.wQ (Dl B hB)
   ·intro D hD hDF
    rcases Dn D hD hDF with hD| ⟨u,hu,heq⟩
    ·rcases W.iz D hD hDF with hD| ⟨u,hu,heq⟩
     ·exact KR hD
     ·exact KN ⟨u,KA.mpr ⟨hMU hu,
       λhv=>(KA.mp (hVU hv)).2 hu⟩,heq⟩
    ·exact KN ⟨u,KA.mpr ⟨Lw (KA.mp hu).1,
      (KA.mp hu).2⟩,heq⟩
end ABag
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
namespace aa
def bq (r:JU) (B:aa n):JU:=
 AAcct.base B.aK.isSome B.shell.width r
def aD (F:JT (aa n)) (δ:JU) (B:aa n):aa n:=
 if B∈F then B else B.restriction (B.shell.inner+257*δ) (B.shell.outer-257*δ)
def cO (F:JT (aa n)) (δ ε:JU) (B:aa n):JU:=
 if B∈F then AAcct.iz δ ε else
  AAcct.base B.aK.isSome (B.shell.width-514*δ) ε
lemma pJ {δ ε:JU} (hδ:0<=δ) (hε:ε<=δ/1536)
  {B:aa n} (yj:B.shell.width=δ) (hno:B.aK=Qk):
  B.bq ε=AAcct.iz δ ε:=by
 simp only[bq,yj,hno,Sp,AAcct.base,
  MM,↓Rm,AAcct.iz,WJ]
 exact MR (by linarith)
lemma fE {δ:JU} (hδ:0<=δ) (F:JT (aa n)) (B:aa n):
  (B.aD F δ).ka H X B:=by
 by_cases hB:B∈F
 ·simp only[aD,NO hB]
  exact ⟨Set.Subset.refl _,LO _⟩
 ·simp only[aD,NK hB]
  exact B.dv H X (by linarith) (by linarith)
lemma qd {δ q:JU} (hδ:0<=δ) {F:JT (aa n)} {B:aa n}
  (hB:B.Valid H G X q) (hw:0<(B.aD F δ).shell.width):
  (B.aD F δ).Valid H G X q:=by
 by_cases hf:B∈F
 ·simpa only[aD,NO hf] using hB
 ·simp only[aD,NK hf]at hw⊢
  exact aa.fH H G X hB (by linarith) (by linarith)
   (by simpa only[restriction,Shell.bT,Shell.width,PO] using hw)
lemma vS {δ ε:JU} (hδ:0<=δ) (hε:ε<=δ/1536)
  {F:JT (aa n)} (hF:∀B∈F,B.shell.width=δ∧B.aK=Qk)
  (B:aa n):(B.aD F δ).bq ε=B.cO F δ ε:=by
 by_cases hf:B∈F
 ·simp only[aD,cO,NO hf]
  exact pJ hδ hε (hF B hf).1 (hF B hf).2
 ·simp only[aD,cO,NK hf,bq,restriction,Shell.bT,
   Shell.width]
  congr 1
  ring
lemma ng {δ ε:JU} (hδ:0<=δ) (hε:0<=ε) (xJ:ε<=δ/1536)
  {F:JT (aa n)} (hF:∀B∈F,B.shell.width=δ∧B.aK=Qk)
  (B:aa n):
  0<=B.ao F δ ε-B.cO F δ ε∧
   B.ao F δ ε-B.cO F δ ε<=
    256*(B.bq ε-B.ao F δ ε):=by
 by_cases hf:B∈F
 ·rw[ao,cO,NO hf,NO hf,
   pJ hδ xJ (hF B hf).1 (hF B hf).2]
  simp
 ·simp only[ao,cO,NK hf,bq]
  exact AAcct.ng _ hδ hε xJ
lemma tz {δ ε:JU} (hδ:0<δ) (hε:0<=ε)
  {F:JT (aa n)} (hF:∀B∈F,B.shell.width=δ)
  (B:aa n) (hw:¬0<(B.aD F δ).shell.width):
  B.cO F δ ε=0:=by
 by_cases hf:B∈F
 ·rw[aD,NO hf,hF B hf]at hw
  exact (hw hδ).elim
 ·rw[cO,NK hf]
  apply AAcct.ra _ _ hε
  rw [aD,NK hf]at hw
  dsimp [restriction,Shell.bT,Shell.width]at hw⊢
  linarith [Ti.mp hw]
lemma kw {δ:JU} (_hδ:0<=δ) {F:JT (aa n)}
  (hF:∀A∈F,∀B∈F,A≠B ->Kr (A.shell.support X) (B.shell.support X))
  {A B:aa n} (hA:A∈F) (hne:A≠B)
  (AT:A.shell=Shell.ball A.shell.center δ)
  (CI:¬A.bS H X 256 δ B):
  A.Compatible H X (B.aD F δ):=by
 by_cases hf:B∈F
 ·simp only[aD,NO hf]
  exact KR (hF A hA B hf hne)
 ·simp only[aD,NK hf]
  by_cases xE:Kr (A.conflict H) (B.conflict H)
  ·exact KN xE
  ·have AJ:(A.conflict H∩B.conflict H).Nonempty:=by
    apply LB.mpr
    exact λhh=>xE (Om.mpr hh)
   left
   rw [AT]
   by_cases hlo:B.shell.inner+256*δ<af (X A.shell.center) (X B.shell.center)
   ·have hhi:B.shell.outer-256*δ<=af (X A.shell.center) (X B.shell.center):=
     Lz (λhh=>CI ⟨AJ,hlo,hh⟩)
    exact Shell.bs X _ _ (by linarith)
   ·exact Shell.br X _ _ (by linarith[Ti.mp hlo])
end aa
def iA (F Z:JT (aa n)) (δ:JU):JT (aa n):=
 (Z.filter (λB=>0<(B.aD F δ).shell.width)).image (aa.aD F δ)
lemma pk {q δ:JU} (hδ:0<=δ) {F Z:JT (aa n)}
  (hZ:H.LArr G X q Z):H.LArr G X q (iA F Z δ):=by
 constructor
 ·intro D hD
  obtain ⟨B,hB,rfl⟩:=Ko.mp hD
  exact aa.qd hδ (hZ.1 B (JW.mp hB).1) (JW.mp hB).2
 ·intro D hD E hE hne xW
  obtain ⟨B,hB,rfl⟩:=Ko.mp hD
  obtain ⟨C,hC,rfl⟩:=Ko.mp hE
  have hh:=aa.fU H X
   (H.eB G X hZ (JW.mp hB).1 (JW.mp hC).1
    (λhh=>hne (KD (aa.aD F δ) hh)))
   (aa.fE hδ F B) (aa.fE hδ F C)
  exact hh.resolve_left xW
lemma rx (hX:∀v,binary (X v)) {q δ ε:JU}
  (hδ:0<δ) (hε:0<=ε) (xJ:ε<=δ/1536) {F Z:JT (aa n)}
  (hF:∀B∈F,B.shell.width=δ∧B.aK=Qk)
  (hZ:H.LArr G X q Z):
  ∑D∈iA F Z δ,D.bq ε=∑B∈Z,B.cO F δ ε:=by
 have hinj:∀B∈Z.filter (λB=>0<(B.aD F δ).shell.width),
   ∀C∈Z.filter (λB=>0<(B.aD F δ).shell.width),
   B.aD F δ=C.aD F δ ->B=C:=by
  intro B hB C hC heq
  by_contra hh
  have hv:=aa.qd hδ.le (hZ.1 B (JW.mp hB).1) (JW.mp hB).2
  have hc:=aa.fU H X
   (H.eB G X hZ (JW.mp hB).1 (JW.mp hC).1 hh)
   (aa.fE hδ.le F B) (aa.fE hδ.le F C)
  rw[<-heq]at hc
  exact (B.aD F δ).cY H X hX hv.1 hv.2.2.1 hc
 rw[iA,Re hinj,LP]
 apply Ks rfl
 intro B hB
 by_cases hw:0<(B.aD F δ).shell.width
 ·rw[NO hw,aa.vS hδ.le xJ hF]
 ·rw[NK hw,aa.tz hδ hε (λD hD=>(hF D hD).1) B hw]
end Thin.MG.Hier
end OAI
namespace OAI
universe uι BP
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
lemma qX (hX:∀v,binary (X v)) {q δ ε:JU}
  (hδ:0<δ) (hε:0<=ε) (xJ:ε<=δ/1536)
  {F Z K:JT (aa n)}
  (hF:∀B∈F,B.shell.bR=PV∧B.shell.width=δ∧B.aK=Qk)
  (Bk:∀B∈F,B.shell=Shell.ball B.shell.center δ)
  (Hs:∀A∈F,∀B∈F,A≠B ->Kr (A.shell.support X) (B.shell.support X))
  (DF:H.LArr G X q F)
  (hZ:H.LArr G X q Z) (hKF:K⊆F) (hKZ:Kr K Z)
  (CI:∀A∈K,¬A.aT (H:=H) (X:=X) δ Z):
  ∃Z':JT (aa n),H.LArr G X q Z'∧
   (∑B∈Z,B.ao F δ ε)+AAcct.theta*(K.card:JU)*δ<=
    ∑B∈Z',B.bq ε∧
   (∀D∈Z',D∈K∨∃B∈Z,D.ai=B.ai):=by
 let p:=∑B∈Z,B.ao F δ ε
 let q':=∑B∈Z,B.bq ε
 have hw:∀B∈F,B.shell.width=δ∧B.aK=Qk:=
  λB hB=>(hF B hB).2
 by_cases hex:AAcct.theta*(K.card:JU)*δ<=q'-p
 ·exact ⟨Z,hZ,by dsimp[p,q']at*;linarith,λD hD=>KN ⟨D,hD,rfl⟩⟩
 let W:=iA F Z δ
 have hW:H.LArr G X q W:=pk hδ.le hZ
 have hK:=H.jf G X DF hKF
 have hKW:∀A∈K,∀B∈W,A.Compatible H X B:=by
  intro A hA D hD
  obtain ⟨B,hB,rfl⟩:=Ko.mp hD
  have hBZ:B∈Z:=(JW.mp hB).1
  exact aa.kw hδ.le Hs (hKF hA)
   (λheq=>Kp.mp hKZ hA (heq.symm▸hBZ))
   (Bk A (hKF hA)) (λhh=>CI A hA ⟨B,hBZ,hh⟩)
 have xE:Kr K W:=H.cE G X hX hK hKW
 have hsum:∑B∈W,B.bq ε=∑B∈Z,B.cO F δ ε:=
  rx hX hδ hε xJ hw hZ
 have GD:∑B∈K,B.bq ε=(K.card:JU)*AAcct.iz δ ε:=by
  calc
   ∑B∈K,B.bq ε=∑B∈K,AAcct.iz δ ε:=
    Ks rfl (λB hB=>aa.pJ hδ.le xJ (hw B (hKF hB)).1 (hw B (hKF hB)).2)
   _=_:=by simp
 have Ae:p-(∑B∈W,B.bq ε)<=256*(q'-p):=by
  rw[hsum]
  dsimp [p,q']
  rw [<-Lf,<-Lf,Lh]
  exact Kq (λB hB=>(aa.ng hδ.le hε xJ hw B).2)
 have IB:p-(∑B∈W,B.bq ε)<=(K.card:JU)*δ/2:=by
  have hh:=UA.mp hex
  dsimp [AAcct.theta]at hh
  linarith
 have Io:=AAcct.ud hδ.le xJ
  (Km K.card:(0:JU)<=_) IB
 refine ⟨K∪W,H.dQ G X hK hW hKW,?_,?_⟩
 ·rw[Rf xE,GD]
  dsimp [p]at Io
  linarith
 ·intro D hD
  rcases KT.mp hD with hD| hD
  ·exact KR hD
  ·obtain ⟨B,hB,rfl⟩:=Ko.mp hD
   refine KN ⟨B,(JW.mp hB).1,?_⟩
   dsimp [aa.aD]
   split_ifs<;>rfl
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
namespace ABag
lemma mO (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:JU} (hq:0<q) (xo:H.ak G q)
  (hη:3072/q<=η) (hε:ε<=δ/1536) {P:JT (JT (Kf n))}
  {F Z:JT (aa n)}
  (hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.LArr G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (yc:∀D∈Z,D.ai≠A.ai):
  ∃(Z' K:JT (aa n)),H.LArr G X (q/4) Z'∧
   K⊆A.al.image (A.input P)∧Kr K Z'∧
   (∀B∈K,¬B.aT (H:=H) (X:=X) δ Z')∧
   (∑D∈Z,D.ao F δ ε)+
    (AAcct.theta/2)*(A.al.card:JU)*δ<=
     (∑D∈Z',D.ao F δ ε)+AAcct.theta*(K.card:JU)*δ∧
   (∀B:aa n,B.aT (H:=H) (X:=X) δ Z' ->
    B.aT (H:=H) (X:=X) δ Z)∧
   bz A.ai Z Z'∧
   (∀D∈Z',D∈F ->D∈Z∨∃u∈A.al,D=A.input P u):=by
 obtain ⟨V,Z',hVA,hZ',Bt,xG,xr,zB,xY,_⟩:=
  A.vb hX hq xo hη hε hF hAF hvalid A.al (LO _) Z hZ xq
   (λu hu hint B hB hh=>(yc B hB hh).elim)
 let I:=V.filter (λu=>(A.input P u).aT (H:=H) (X:=X) δ Z')
 let B:=V.filter (λu=>¬(A.input P u).aT (H:=H) (X:=X) δ Z')
 let K:=B.image (A.input P)
 have hKV:∀D∈K,∃u∈V,D=A.input P u∧
   ¬D.aT (H:=H) (X:=X) δ Z':=by
  intro D hD
  obtain ⟨u,hu,rfl⟩:=Ko.mp hD
  exact ⟨u,(JW.mp hu).1,rfl,(JW.mp hu).2⟩
 have Fm:K.card=B.card:=Tm _ (A.ie P)
 have Aq:(I.card:JU)+(K.card:JU)=(V.card:JU):=by
  rw[Fm]
  exact_mod_cast Os (s:=V)
   (p:=λu=>(A.input P u).aT (H:=H) (X:=X) δ Z')
 have hI:2*(I.card:JU)<A.al.card:=by exact_mod_cast Bt
 have xL:(A.al.card:JU)/2<=(A.al.card:JU)-(V.card:JU)+(K.card:JU):=by
  linarith
 have yw:=Kb
  (JX xL (by norm_num[AAcct.theta]:
   (0:JU)<=AAcct.theta)) A.radius_pos.le
 refine ⟨Z',K,hZ',?_,?_,λD hD=>(hKV D hD).choose_spec.2.2,?_,xr,zB,?_⟩
 ·intro D hD
  obtain ⟨u,hu,rfl,_⟩:=hKV D hD
  exact Ko.mpr ⟨u,hVA hu,rfl⟩
 ·rw[Kp]
  intro D hD hDZ
  obtain ⟨u,hu,rfl,_⟩:=hKV D hD
  rcases xY _ hDZ (hAF u (hVA hu))with hh| ⟨v,hv,heq⟩
  ·exact yc _ hh rfl
  ·have he:u=v:=A.ie P heq
   exact (KA.mp hv).2 (he▸hu)
 ·dsimp[AAcct.theta]at yw xG⊢
  nlinarith
 ·intro D hD hDF
  rcases xY D hD hDF with hh| ⟨u,hu,heq⟩
  ·exact KR hh
  ·exact KN ⟨u,(KA.mp hu).1,heq⟩
end ABag
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
lemma vV {ι:Type uι} [JV ι]
  (A:ι ->H.ABag G X δ η) (P:ι ->JT (JT (Kf n)))
  (hX:∀v,binary (X v)) {q ε:JU} (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η) (hε:ε<=δ/1536)
  {F:JT (aa n)}
  (hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk)
  (J:JT ι) (hAi:NR (λi=>(A i).ai) J)
  (hAF:∀i∈J,∀u∈(A i).al,(A i).input (P i) u∈F)
  (hvalid:∀i∈J,∀u∈(A i).al,((A i).input (P i) u).Valid H G X (q/4))
  (Z:JT (aa n)) (hZ:H.LArr G X (q/4) Z)
  (xq:∀i∈J,∀D∈Z,D.ai⊂(A i).ai ->D.ai∈P i)
  (yc:∀i∈J,∀D∈Z,D.ai≠(A i).ai):
  ∃(Z' K:JT (aa n)),H.LArr G X (q/4) Z'∧K⊆F∧
   (∀D∈K,∃i∈J,D.ai=(A i).ai)∧Kr K Z'∧
   (∀B∈K,¬B.aT (H:=H) (X:=X) δ Z')∧
   (∑D∈Z,D.ao F δ ε)+
    (AAcct.theta/2)*(∑i∈J,((A i).al.card:JU))*δ<=
     (∑D∈Z',D.ao F δ ε)+AAcct.theta*(K.card:JU)*δ∧
   (∀B:aa n,B.aT (H:=H) (X:=X) δ Z' ->
    B.aT (H:=H) (X:=X) δ Z)∧
   (∀D∈Z',(∃i∈J,D.ai=(A i).ai)∨∃B∈Z,D.ai=B.ai)∧
   (∀D∈Z',D∈F ->D∈Z∨∃i∈J,∃u∈(A i).al,D=(A i).input (P i) u):=by
 induction J using TI generalizing Z with
 | H J ih=>
  by_cases hn:J.Nonempty
  ·obtain ⟨j,hj,xN⟩:=J.exists_max_image (λi=>(A i).ai.card) hn
   obtain ⟨Bm,AZ,AW,hKA,Fo,Dw,Bi,Dk,zg,BJ⟩:=
    (A j).mO hX hq xo hη hε hF (hAF j hj) (hvalid j hj)
     hZ (xq j hj) (yc j hj)
   have hKi:∀D∈AZ,∃u∈(A j).al,D=(A j).input (P j) u:=by
    intro D hD
    obtain ⟨u,hu,heq⟩:=Ko.mp (hKA hD)
    exact ⟨u,hu,heq.symm⟩
   have CP:∀D∈AZ,D.ai=(A j).ai:=by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=hKi D hD
    rfl
   have Hr:AZ⊆F:=by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=hKi D hD
    exact hAF j hj u hu
   have IZ:NR (λi=>(A i).ai) (J.erase j):=hAi.mono (LS _ _)
   have BG:∀i∈J.erase j,∀D∈Bm,D.ai⊂(A i).ai ->D.ai∈P i:=by
    intro i hi D hD hs
    rcases zg D hD with hh| ⟨B,hB,hh⟩
    ·rw[hh]at hs
     have xu:=TH hs
     have xN:=xN i (KJ hi)
     omega
    ·rw[hh]at hs⊢
     exact xq i (KJ hi) B hB hs
   have BF:∀i∈J.erase j,∀D∈Bm,D.ai≠(A i).ai:=by
    intro i hi D hD heq
    rcases zg D hD with hh| ⟨B,hB,hh⟩
    ·exact (LF.mp hi).1 (hAi (KJ hi) hj (heq.symm.trans hh))
    ·exact yc i (KJ hi) B hB (hh.symm.trans heq)
   obtain ⟨BM,DG,AV,Fp,AY,Fn,Dv,zP,By,Al,Aa⟩:=
    ih (J.erase j) (Po hj) IZ
     (λi hi=>hAF i (KJ hi))
     (λi hi=>hvalid i (KJ hi)) Bm AW BG BF
   have xE:Kr AZ DG:=by
    rw[Kp]
    intro D hD Hv
    obtain ⟨i,hi,heq⟩:=AY D Hv
    exact (LF.mp hi).1 (hAi (KJ hi) hj (heq.symm.trans (CP D hD)))
   have hKZ:Kr AZ BM:=by
    rw[Kp]
    intro D hD hDZ
    rcases Aa D hDZ (Hr hD)with Hw| ⟨i,hi,u,hu,heq⟩
    ·exact Kp.mp Fo hD Hw
    ·have hoi:D.ai=(A i).ai:=KD aa.ai heq
     exact (LF.mp hi).1 (hAi (KJ hi) hj (hoi.symm.trans (CP D hD)))
   refine ⟨BM,AZ∪DG,AV,RT Hr Fp,?_,RM.mpr ⟨hKZ,Fn⟩,
    ?_,?_,λB hh=>Dk B (By B hh),?_,?_⟩
   ·intro D hD
    rcases KT.mp hD with hD| hD
    ·exact ⟨j,hj,CP D hD⟩
    ·obtain ⟨i,hi,hh⟩:=AY D hD
     exact ⟨i,KJ hi,hh⟩
   ·intro D hD hint
    rcases KT.mp hD with hD| hD
    ·exact Dw D hD (By D hint)
    ·exact Dv D hD hint
   ·have hsum:=NP J (λi=>((A i).al.card:JU)) hj
    have xu:((AZ∪DG).card:JU)=(AZ.card:JU)+(DG.card:JU):=by
     exact_mod_cast Mu xE
    rw[xu,<-hsum]
    dsimp [AAcct.theta]at Bi zP⊢
    nlinarith
   ·intro D hD
    rcases Al D hD with ⟨i,hi,hh⟩| ⟨B,hB,hh⟩
    ·exact KR ⟨i,KJ hi,hh⟩
    ·rcases zg B hB with heq| ⟨C,hC,heq⟩
     ·exact KR ⟨j,hj,hh.trans heq⟩
     ·exact KN ⟨C,hC,hh.trans heq⟩
   ·intro D hD hDF
    rcases Aa D hD hDF with hD| ⟨i,hi,u,hu,heq⟩
    ·rcases BJ D hD hDF with hD| ⟨u,hu,heq⟩
     ·exact KR hD
     ·exact KN ⟨j,hj,u,hu,heq⟩
    ·exact KN ⟨i,KJ hi,u,hu,heq⟩
  ·have he:J=∅:=MU.mp hn
   subst J
   refine ⟨Z,∅,hZ,OP _,?_,UK _,?_,?_,λ_ hh=>hh,?_,?_⟩
   ·simp
   ·simp
   ·simp
   ·intro D hD
    exact KN ⟨D,hD,rfl⟩
   ·intro D hD _
    exact KR hD
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {δ η:JU}
lemma uk {ι:Type BP} [JV ι]
  (A:ι ->H.ABag G X δ η) (P:ι ->JT (JT (Kf n)))
  (hX:∀v,binary (X v)) {q ε:JU} (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (hδ:0<δ) (hε:0<=ε) (xJ:ε<=δ/1536)
  (J:JT ι) (hAi:NR (λi=>(A i).ai) J)
  (hvalid:∀i∈J,∀u∈(A i).al,((A i).input (P i) u).Valid H G X (q/4))
  (xW:∀i∈J,∀u∈(A i).al,∀j∈J,∀v∈(A j).al,
   ((A i).input (P i) u)≠((A j).input (P j) v) ->
   Kr ((Shell.ball u δ).support X) ((Shell.ball v δ).support X))
  (Z:JT (aa n)) (hZ:H.LArr G X (q/4) Z)
  (xq:∀i∈J,∀D∈Z,D.ai⊂(A i).ai ->D.ai∈P i)
  (yc:∀i∈J,∀D∈Z,D.ai≠(A i).ai):
  ∃Z':JT (aa n),H.LArr G X (q/4) Z'∧
   (∑D∈Z,D.bq δ)+(AAcct.theta/2)*
    (∑i∈J,((A i).al.card:JU))*δ<=∑D∈Z',D.bq ε∧
   (∀D∈Z',(∃i∈J,D.ai=(A i).ai)∨∃B∈Z,D.ai=B.ai):=by
 let F:=J.biUnion (λi=>((A i).al.image ((A i).input (P i))))
 have zR:∀D:aa n,D∈F↔∃i∈J,∃u∈(A i).al,D=(A i).input (P i) u:=by
  intro D
  simp only[F,KK,Ko]
  constructor
  ·rintro ⟨i,hi,u,hu,heq⟩
   exact ⟨i,hi,u,hu,heq.symm⟩
  ·rintro ⟨i,hi,u,hu,heq⟩
   exact ⟨i,hi,u,hu,heq.symm⟩
 have hF:∀D∈F,D.shell.bR=PV∧D.shell.width=δ∧D.aK=Qk:=by
  intro D hD
  obtain ⟨i,hi,u,hu,rfl⟩:=(zR D).mp hD
  simp [ABag.input,Shell.ball,Shell.width]
 have Bk:∀B∈F,B.shell=Shell.ball B.shell.center δ:=by
  intro D hD
  obtain ⟨i,hi,u,hu,rfl⟩:=(zR D).mp hD
  rfl
 have hFg:∀B∈F,∀D∈F,B≠D ->Kr (B.shell.support X) (D.shell.support X):=by
  intro B hB D hD hne
  obtain ⟨i,hi,u,hu,rfl⟩:=(zR B).mp hB
  obtain ⟨j,hj,v,hv,rfl⟩:=(zR D).mp hD
  exact xW i hi u hu j hj v hv hne
 have hFv:H.LArr G X (q/4) F:=by
  refine ⟨?_,?_⟩
  ·intro D hD
   obtain ⟨i,hi,u,hu,rfl⟩:=(zR D).mp hD
   exact hvalid i hi u hu
  ·intro B hB D hD hne hh
   exact (hh (hFg B hB D hD hne)).elim
 have hAF:∀i∈J,∀u∈(A i).al,(A i).input (P i) u∈F:=
  λi hi u hu=>(zR _).mpr ⟨i,hi,u,hu,rfl⟩
 obtain ⟨Bm,K,AW,hKF,hKo,hKZ,CI,xG,hint,zh,xY⟩:=
  vV A P hX hq xo hη xJ hF J hAi hAF hvalid Z hZ xq yc
 obtain ⟨BM,AV,zP,Al⟩:=
  qX hX hδ hε xJ hF Bk hFg hFv AW hKF hKZ CI
 have hsum:∑D∈Z,D.ao F δ ε=∑D∈Z,D.bq δ:=by
  apply Ks rfl
  intro D hD
  have hn:D∉F:=by
   intro hf
   obtain ⟨i,hi,u,hu,heq⟩:=(zR D).mp hf
   exact yc i hi D hD (KD aa.ai heq)
  simp only[aa.ao,NK hn,aa.bq]
 refine ⟨BM,AV,?_,?_⟩
 ·rw[hsum]at xG
  linarith
 ·intro D hD
  rcases Al D hD with hDK| ⟨B,hB,heq⟩
  ·exact KR (hKo D hDK)
  ·rcases zh B hB with ⟨i,hi,hoi⟩| ⟨C,hC,hoi⟩
   ·exact KR ⟨i,hi,heq.trans hoi⟩
   ·exact KN ⟨C,hC,heq.trans hoi⟩
end Thin.MG.Hier
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {η:JU}
structure AFam (H:Hier n) (G:MG n m)
  (X:Kf n ->Kf h ->JU) (η:JU)where
 radius:JU
 positive:0<radius
 count:ℕ
 bag:Kf count ->H.ABag G X radius η
 cU:MN (λi=>(bag i).ai)
 separated:∀i,∀u∈(bag i).al,∀j,∀v∈(bag j).al,
  (i≠j∨u≠v) ->Kr ((Shell.ball u radius).support X)
   ((Shell.ball v radius).support X)
namespace AFam
variable (F:AFam H G X η)
def bd:JT (JT (Kf n)):=Ka.image (λi=>(F.bag i).ai)
def mass:JU:=(∑i,((F.bag i).al.card:JU))*F.radius
def ax (E:JT (JT (Kf n))) (i:Kf F.count):JT (JT (Kf n)):=
 E.filter (λS=>S⊂(F.bag i).ai)
def gF (E:JT (JT (Kf n))):Prop:=
 ∀i,∀u∈(F.bag i).al,((F.bag i).input (F.ax E i) u).dU G X
lemma cA (i:Kf F.count):(F.bag i).ai∈F.bd:=Ko.mpr ⟨i,Ki _,rfl⟩
lemma qs:F.bd⊆H.nodes:=by
 intro S hS
 obtain ⟨i,hi,rfl⟩:=Ko.mp hS
 exact (F.bag i).cA
lemma nM {q:JU} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  {E:JT (JT (Kf n))} (hE:E⊆H.nodes) (AH:F.gF E)
  (i:Kf F.count) {u:Kf n} (hu:u∈(F.bag i).al):
  ((F.bag i).input (F.ax E i) u).Valid H G X (q/4):=by
 have hbound:=H.gh G xo (F.bag i).cA (F.bag i).jP
 have xR:=(F.bag i).assignment
 have hc:(3072:JU)<=((F.bag i).al.card:JU):=by
  have ha:=Kb hη (Km (H.ab G (F.bag i).ai).card)
  have hb:=JX hbound (show 0<=(3072:JU)/q by positivity)
  have heq:(3072:JU)/q*q=3072:=by field_simp
  rw [heq]at hb
  linarith
 apply (F.bag i).nM hX hq.le xo
  (by exact_mod_cast (show (1:JU)<((F.bag i).al.card:JU) by linarith))
  (λS hS=>⟨hE (JW.mp hS).1,(JW.mp hS).2⟩) hu (AH i u hu)
lemma phase {q ε:JU} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (hε:0<=ε) (xJ:ε<=F.radius/1536)
  {E:JT (JT (Kf n))} (hE:E⊆H.nodes) (AH:F.gF E)
  (xE:Kr E F.bd)
  (Z:JT (aa n)) (hZ:H.LArr G X (q/4) Z)
  (zh:∀D∈Z,D.ai∈E):
  ∃Z':JT (aa n),H.LArr G X (q/4) Z'∧
   (∑D∈Z,D.bq F.radius)+(AAcct.theta/2)*F.mass<=
    ∑D∈Z',D.bq ε∧(∀D∈Z',D.ai∈E∪F.bd):=by
 obtain ⟨Z',hZ',hc,ho⟩:=uk F.bag (F.ax E) hX hq xo hη
  F.positive hε xJ Ka F.cU.injOn
  (λi _ u hu=>F.nM hX hq xo hη hE AH i hu)
  (by
   intro i hi u hu j hj v hv hne
   apply F.separated i u hu j v hv
   by_cases hh:i=j
   ·right
    intro he
    subst j;subst v
    exact hne rfl
   ·exact KR hh)
  Z hZ
  (λi _ D hD hs=>JW.mpr ⟨zh D hD,hs⟩)
  (λi _ D hD heq=>Kp.mp xE (zh D hD) (heq▸F.cA i))
 refine ⟨Z',hZ',?_,?_⟩
 ·simpa only[mass,Lq] using hc
 ·intro D hD
  rcases ho D hD with ⟨i,hi,heq⟩| ⟨B,hB,heq⟩
  ·exact NH _ (heq▸F.cA i)
  ·exact MV _ (heq▸zh B hB)
end AFam
namespace xH
abbrev Family:=AFam H G X η
def bO:OB (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->JU
 | []=>0
 | F::_=>F.radius
def mass:OB (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->JU
 | []=>0
 | F::L=>F.mass+mass L
def Geometric:OB (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->Prop
 | []=>XI
 | F::L=>bO L<=F.radius/1536∧Geometric L
def wI (E:JT (JT (Kf n))):OB (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->Prop
 | []=>XI
 | F::L=>Kr E F.bd∧F.gF E∧wI (E∪F.bd) L
lemma oW (L:OB (Family (H:=H) (G:=G) (X:=X) (η:=η))):
  0<=bO L:=by
 cases L with
 | nil=>exact Ml _
 | cons F L=>exact F.positive.le
lemma wR {q:JU} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (L:OB (Family (H:=H) (G:=G) (X:=X) (η:=η)))
  (xW:Geometric L) (E:JT (JT (Kf n))) (hE:E⊆H.nodes)
  (zI:wI E L) (Z:JT (aa n)) (hZ:H.LArr G X (q/4) Z)
  (zh:∀D∈Z,D.ai∈E) {credit:JU}
  (xG:credit<=∑D∈Z,D.bq (bO L)):
  ∃Z':JT (aa n),H.LArr G X (q/4) Z'∧
   credit+(AAcct.theta/2)*mass L<=∑D∈Z',D.shell.width:=by
 induction L generalizing E Z credit with
 | nil=>
  refine ⟨Z,hZ,?_⟩
  simp only[mass,Nk,LZ]at*
  apply xG.trans
  exact Kq (λD hD=>AAcct.vs D.aK.isSome
   (by have hh:=(hZ.1 D hD).2.2.1.2.1;dsimp[Shell.width];linarith) (Ml _))
 | cons F L ih=>
  obtain ⟨Bm,AW,DL,zg⟩:=F.phase hX hq xo hη (oW L)
   xW.1 hE zI.2.1 zI.1 Z hZ zh
  have hc:credit+(AAcct.theta/2)*F.mass<=
    ∑D∈Bm,D.bq (bO L):=by
   change credit<=∑D∈Z,D.bq F.radius at xG
   linarith
  obtain ⟨BM,AV,yP⟩:=ih xW.2 (E∪F.bd) (RT hE F.qs)
   zI.2.2 Bm AW zg hc
  refine ⟨BM,AV,?_⟩
  dsimp [mass]
  linarith
lemma rQ {q:JU} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (L:OB (Family (H:=H) (G:=G) (X:=X) (η:=η)))
  (xW:Geometric L) (zI:wI ∅ L):
  (q/4096)*mass L<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 have yd:H.LArr G X (q/4) ∅:=by constructor<;>simp
 obtain ⟨Z,hZ,yj⟩:=wR hX hq xo hη L xW ∅ (OP _) zI
  ∅ yd (by simp) (credit:=0) (by simp)
 have he:=H.tO G X hX hZ
 have hh:=JX yj (show 0<=q/4 by positivity)
 dsimp [AAcct.theta]at hh
 nlinarith
end xH
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU} {η:JU}
namespace AFam
variable (F:AFam H G X η)
def bC (E:JT (JT (Kf n))) (i:Kf F.count):JT (Kf n):=
 (F.bag i).al.filter (λu=>((F.bag i).input (F.ax E i) u).dU G X)
def gz (E:JT (JT (Kf n))) (i:Kf F.count):JT (Kf n):=
 (F.bag i).al\F.bC E i
def ju (E:JT (JT (Kf n))):ℕ:=∑i,(F.gz E i).card
def aO (G:MG n m) (E:JT (JT (Kf n))):ℕ:=
 ∑S∈E,(G.cut Ka S).card
lemma wm {E:JT (JT (Kf n))} (i:Kf F.count) {u:Kf n}
  (hu:u∈F.gz E i):
  ∃S∈E,∃e∈G.cut Ka S,∃v:Kf n,
   (v=G.left e∨v=G.right e)∧af (X v) (X u)<F.radius:=by
 have hn:¬((F.bag i).input (F.ax E i) u).dU G X:=by
  intro hh
  exact (KA.mp hu).2 (JW.mpr ⟨(KA.mp hu).1,hh⟩)
 simp only[aa.dU,not_forall]at hn
 obtain ⟨S,hS,e,he,hn⟩:=hn
 have hSE:S∈E:=(JW.mp hS).1
 change¬(F.radius<=af (X (G.left e)) (X u)∧
  F.radius<=af (X (G.right e)) (X u))at hn
 by_cases hl:af (X (G.left e)) (X u)<F.radius
 ·exact ⟨S,hSE,e,he,G.left e,KR rfl,hl⟩
 ·exact ⟨S,hSE,e,he,G.right e,KN rfl,Mm (λhr=>hn ⟨Lz hl,hr⟩)⟩
lemma wq (hX:∀v,binary (X v)) (E:JT (JT (Kf n))):
  F.ju E<=2*aO G E:=by
 let B:=Ka.sigma (F.gz E)
 let W:=E.biUnion (λS=>(G.cut Ka S).biUnion (λe=>{G.left e,G.right e}))
 have hBW:∀p∈B,∃v∈W,af (X v) (X p.2)<F.radius:=by
  intro p hp
  obtain ⟨S,hS,e,he,v,hv,hd⟩:=F.wm p.1 (mem_sigma.mp hp).2
  refine ⟨v,KK.mpr ⟨S,hS,KK.mpr ⟨e,he,?_⟩⟩,hd⟩
  simp only[KQ,KF]
  exact hv
 choose f hfW hfd using hBW
 have hinj:∀p hp q hq,f p hp=f q hq ->p=q:=by
  intro p hp r hr heq
  by_contra hh
  have hne:p.1≠r.1∨p.2≠r.2:=by
   by_contra hn
   push Not at hn
   exact hh (Sigma.ext hn.1 (heq_of_eq hn.2))
  have hd:=F.separated p.1 p.2 (KA.mp (mem_sigma.mp hp).2).1
   r.1 r.2 (KA.mp (mem_sigma.mp hr).2).1 hne
  have ha:X (f p hp)∈(Shell.ball p.2 F.radius).support X:=by
   rw[Shell.dm]
   exact ⟨aw (hX _),hfd p hp⟩
  have hb:X (f p hp)∈(Shell.ball r.2 F.radius).support X:=by
   rw[Shell.dm,heq]
   exact ⟨aw (hX _),hfd r hr⟩
  exact Lo.mp hd ha hb
 have xu:B.card<=W.card:=by
  apply QB (f:=λp:B=>(⟨f p.val p.property,hfW p.val p.property⟩:W))
  intro p r heq
  exact MB (hinj p.val p.property r.val r.property (KD RA heq))
 have hW:W.card<=2*aO G E:=by
  calc
   W.card<=∑S∈E,((G.cut Ka S).biUnion (λe=>{G.left e,G.right e})).card:=Pd
   _<=∑S∈E,∑e∈G.cut Ka S,({G.left e,G.right e}:JT (Kf n)).card:=
    Kq (λS hS=>Pd)
   _<=∑S∈E,∑_e∈G.cut Ka S,2:=
    Kq (λS hS=>Kq (λe he=>card_le_two))
   _=_:=by simp[aO,Lh,Nat.mul_comm]
 have heq:B.card=F.ju E:=by simp[B,ju,Finset.card_sigma]
 rw [heq]at xu
 exact xu.trans hW
lemma prune (E:JT (JT (Kf n))) {η':JU} (hη:2*η'<=η):
  ∃F':AFam H G X η',F'.radius=F.radius∧F'.bd⊆F.bd∧
   (∀E'⊆E,F'.gF E')∧
   F.mass-2*(F.ju E:JU)*F.radius<=F'.mass:=by
 let J:=Ka.filter (λi:Kf F.count=>(F.bag i).al.card<=2*(F.bC E i).card)
 let e:Kf (Kl J)≃J:=(MQ J).symm
 have Dh:∀i∈J,(F.bC E i).Nonempty:=by
  intro i hi
  apply Ly.mp
  have hn:=Ly.mpr (F.bag i).nonempty
  have hc:=(JW.mp hi).2
  omega
 let a (i:J):H.ABag G X F.radius η':={
  ai:=(F.bag i.val).ai
  cA:=(F.bag i.val).cA
  jP:=(F.bag i.val).jP
  al:=F.bC E i.val
  nonempty:=Dh i.val i.property
  radius_pos:=F.positive
  disjoint:=(F.bag i.val).disjoint.mono (KE _ _)
  assignment:=by
   have hc:((F.bag i.val).al.card:JU)<=2*((F.bC E i.val).card:JU):=by
    exact_mod_cast (JW.mp i.property).2
   have hh:=Kb hη (Km (H.ab G (F.bag i.val).ai).card)
   have ha:=(F.bag i.val).assignment
   nlinarith
  eR:=λu hu=>(F.bag i.val).eR u (JW.mp hu).1}
 let F':AFam H G X η':={
  radius:=F.radius
  positive:=F.positive
  count:=Kl J
  bag:=λi=>a (e i)
  cU:=by
   intro i j hij
   apply e.injective
   apply MB
   exact F.cU hij
  separated:=by
   intro i u hu j v hv hne
   apply F.separated (e i).val u (JW.mp hu).1 (e j).val v (JW.mp hv).1
   rcases hne with hne| hne
   ·left
    intro hh
    exact hne (e.injective (MB hh))
   ·exact KN hne}
 have hsum:∑i:Kf F'.count,((F'.bag i).al.card:JU)=
   ∑i∈J,((F.bC E i).card:JU):=by
  change (∑i:Kf (Kl J),((F.bC E (e i).val).card:JU))=_
  rw [e.sum_comp (λi:J=>((F.bC E i.val).card:JU))]
  exact LY J (λi:Kf F.count=>((F.bC E i).card:JU))
 have yM:∀i,((F.bag i).al.card:JU)<=
   (if i∈J then ((F.bC E i).card:JU)else 0)+2*((F.gz E i).card:JU):=by
  intro i
  have hc:((F.gz E i).card:JU)+((F.bC E i).card:JU)=
    ((F.bag i).al.card:JU):=by
   exact_mod_cast OJ (KE (λu=>
    ((F.bag i).input (F.ax E i) u).dU G X) (F.bag i).al)
  by_cases hi:i∈J
  ·rw[NO hi]
   nlinarith [show (0:JU)<=(F.gz E i).card from Km _]
  ·rw[NK hi]
   have hh:2*(F.bC E i).card<(F.bag i).al.card:=by
    simpa only[J,JW,Ki,Ms,UA] using hi
   have hh':2*((F.bC E i).card:JU)<((F.bag i).al.card:JU):=by exact_mod_cast hh
   linarith
 have xL:=Kq (s:=Ka) (λi _=>yM i)
 have Ap:(∑i,((F.bag i).al.card:JU))-2*(F.ju E:JU)<=
   ∑i∈J,((F.bC E i).card:JU):=by
  rw[KP,<-Lh]at xL
  have heq:(∑i,if i∈J then ((F.bC E i).card:JU)else 0)=
    ∑i∈J,((F.bC E i).card:JU):=by simp
  rw[heq]at xL
  apply VT.mpr
  simpa only[ju,Oh] using xL
 refine ⟨F',rfl,?_,?_,?_⟩
 ·intro S hS
  obtain ⟨i,hi,rfl⟩:=Ko.mp hS
  exact F.cA (e i).val
 ·intro E' hE' i u hu S hS edge Bz
  have hp:=(JW.mp hu).2
  exact hp S (JW.mpr ⟨hE' (JW.mp hS).1,(JW.mp hS).2⟩) edge Bz
 ·dsimp[mass]
  rw [hsum]
  nlinarith [Kb Ap F.positive.le]
end AFam
end Thin.MG.Hier
end OAI
namespace OAI
open scoped Classical
open Matrix
namespace Thin.MG.Hier
open Finset Thin.Geom
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
namespace AFam
variable {q:JU} (F:AFam H G X (6144/q))
def dV (ρ:JU):Prop:=∀i,
 (q*ρ)*((G.cut Ka (F.bag i).ai).card:JU)<=(H.ab G (F.bag i).ai).card
lemma vo {ρ:JU} (hq:0<q) (hR:F.dV ρ):
  6144*ρ*(aO G F.bd:JU)*F.radius<=F.mass:=by
 have he:(aO G F.bd:JU)=
   ∑i,((G.cut Ka (F.bag i).ai).card:JU):=by
  simp only[aO,bd,Oh]
  exact Re F.cU.injOn
 have hi:∀i,(6144*ρ)*((G.cut Ka (F.bag i).ai).card:JU)<=((F.bag i).al.card:JU):=by
  intro i
  have hh:=JX (hR i) (show 0<=(6144:JU)/q by positivity)
  have hx:(6144:JU)/q*((q*ρ)*((G.cut Ka (F.bag i).ai).card:JU))=
    (6144*ρ)*((G.cut Ka (F.bag i).ai).card:JU):=by field_simp
  rw[hx]at hh
  exact hh.trans (F.bag i).assignment
 rw[he]
 dsimp [mass]
 apply Kb _ F.positive.le
 rw [Lh]
 exact Kq (λi _=>hi i)
end AFam
namespace xH
open AFam
variable {q:JU}
def wK (E:JT (JT (Kf n))):OB (AFam H G X (6144/q)) ->Prop
 | []=>XI
 | F::L=>Kr E F.bd∧wK (E∪F.bd) L
def vM (ρ:JU):OB (AFam H G X (6144/q)) ->Prop
 | []=>XI
 | F::L=>F.dV ρ∧vM ρ L
def fu {η:JU} (ρ:JU):OB (AFam H G X η) ->Prop
 | []=>XI
 | F::L=>bO L<=ρ*F.radius∧fu ρ L
lemma vI {η ρ:JU} (hρ:ρ<=1/1536)
  (L:OB (AFam H G X η)) (hL:fu ρ L):Geometric L:=by
 induction L with
 | nil=>trivial
 | cons F L ih=>
  refine ⟨?_,ih hL.2⟩
  have hh:=Kb hρ F.positive.le
  linarith [hL.1]
lemma tF (hX:∀v,binary (X v)) (hq:0<q)
  {ρ:JU} (hρ:0<ρ) (xv:ρ<=1/1536)
  (L:OB (AFam H G X (6144/q)))
  (xW:fu ρ L) (hR:vM ρ L)
  (E E':JT (JT (Kf n))) (hE:E⊆H.nodes) (hE':E'⊆E)
  (xY:wK E L):
  ∃L':OB (AFam H G X (3072/q)),bO L'=bO L∧
   fu ρ L'∧wI E' L'∧
   mass L/2-8*(bO L)*(aO G E:JU)<=mass L':=by
 induction L generalizing E E' with
 | nil=>exact ⟨[],rfl,True.intro,True.intro,by simp[mass,bO]⟩
 | cons F L ih=>
  obtain ⟨F',Et,zB,AH,xO⟩:=F.prune E (η':=3072/q) (by field_simp;ring_nf;rfl)
  have Ht:E∪F.bd⊆H.nodes:=RT hE F.qs
  obtain ⟨L',EU,Co,Ai,EN⟩:=ih xW.2 hR.2
   (E∪F.bd) (E'∪F'.bd) Ht (union_subset_union hE' zB) xY.2
  have xE:Kr E' F'.bd:=xY.1.mono hE' zB
  have hBC:(aO G (E∪F.bd):JU)=
    (aO G E:JU)+(aO G F.bd:JU):=by
   simp only[aO,Rf xY.1,TN]
  have hb:=F.wq hX E
  have hb':(F.ju E:JU)<=2*(aO G E:JU):=by exact_mod_cast hb
  have hpf:F.mass-4*F.radius*(aO G E:JU)<=F'.mass:=by
   have hh:=Kb hb' F.positive.le
   nlinarith
  have hr:=F.vo hq hR.1
  have BK:=oW L
  have hsc:=xW.1
  have xF:=Kb xv F.positive.le
  have Hb:4*F.radius+8*bO L<=8*F.radius:=by linarith
  have hB0:(0:JU)<=aO G E:=Km _
  have Hz:(0:JU)<=aO G F.bd:=Km _
  have hc:=Kb hsc Hz
  have Ae:8*bO L*(aO G F.bd:JU)<=F.mass/2:=by
   have xB:0<=ρ*F.radius*(aO G F.bd:JU):=
    KO (KO hρ.le F.positive.le) Hz
   nlinarith
  have Ji:=Kb Hb hB0
  refine ⟨F'::L',Et,⟨?_,Co⟩,⟨xE,AH E' hE',Ai⟩,?_⟩
  ·simpa only[EU,Et] using hsc
  ·rw[hBC]at EN
   dsimp [mass,bO]
   nlinarith
lemma um (hX:∀v,binary (X v)) {q:JU} (hq:0<q)
  (xo:H.ak G q)
  {ρ:JU} (hρ:0<ρ) (xv:ρ<=1/1536)
  (L:OB (AFam H G X (6144/q)))
  (xW:fu ρ L) (hR:vM ρ L) (xY:wK ∅ L):
  (q/8192)*mass L<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 obtain ⟨L',Et,Co,Ai,yh⟩:=tF hX hq hρ xv L xW hR ∅ ∅
  (OP _) (LO _) xY
 have HL:=rQ hX hq xo (Ml (3072/q)) L' (vI xv L' Co) Ai
 have EG:mass L/2<=mass L':=by simpa[aO] using yh
 have hh:=JX EG (show 0<=q/4096 by positivity)
 nlinarith
end xH
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom Thin.Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
lemma rd (T:JT (JT (Kf n))) (W:JT (Kf n))
  (hW:W.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka)
  (xM:∀t∈T,0<(H.ab G t).card)
  {D η:JU} (hD:0<D)
  (xI:(W:PE (Kf n)).Pairwise (λu v=>
   Kr ((ball u D).support X) ((ball v D).support X)))
  (yR:∀u∈W,∃t∈T,u∈t∧∃e∈H.ab G t,
   (G.left e=u∨G.right e=u)∧af (X (G.left e)) (X (G.right e))<D)
  (hη:η<=(W.card:JU)/(2*(∑t∈T,((H.ab G t).card:JU)))):
  ∃F:AFam H G X η,F.radius=D∧F.bd⊆T∧
   D*(W.card:JU)/2<=F.mass:=by
 obtain ⟨u0,hu0⟩:=hW
 obtain ⟨t0,ht0,HY⟩:=yR u0 hu0
 have hex:∀u:Kf n,∃t∈T,u∈W ->u∈t∧∃e∈H.ab G t,
   (G.left e=u∨G.right e=u)∧af (X (G.left e)) (X (G.right e))<D:=by
  intro u
  by_cases hu:u∈W
  ·obtain ⟨t,ht,hc⟩:=yR u hu
   exact ⟨t,ht,λ_=>hc⟩
  ·exact ⟨t0,ht0,λhh=>(hu hh).elim⟩
 choose f hfT hf using hex
 let N:JU:=∑t∈T,((H.ab G t).card:JU)
 have hN:0<N:=sum_pos (λt ht=>by exact_mod_cast xM t ht) ⟨t0,ht0⟩
 have hW0:(0:JU)<W.card:=by exact_mod_cast Ly.mpr ⟨u0,hu0⟩
 let c:JU:=W.card/(2*N)
 have hc:0<c:=Ou hW0 (Ow (by norm_num) hN)
 obtain ⟨J,hJT,hJ,xO⟩:=oV W T f (λu _=>hfT u)
  (λt=>((H.ab G t).card:JU))
  (λt ht=>by exact_mod_cast xM t ht) hc
 let fiber:=λt=>W.filter (λu=>f u=t)
 let e:Kf (Kl J)≃J:=(MQ J).symm
 let a (t:J):H.ABag G X D η:={
  ai:=t.val
  cA:=hT (hJT t.property)
  jP:=xp t.val (hJT t.property)
  al:=fiber t.val
  nonempty:=(hJ t.val t.property).1
  radius_pos:=hD
  disjoint:=xI.mono (KE _ _)
  assignment:=(Kb hη (Km _)).trans (hJ t.val t.property).2
  eR:=by
   intro u hu
   obtain ⟨hu,hfu⟩:=JW.mp hu
   simpa only[hfu] using hf u hu}
 let F:AFam H G X η:={
  radius:=D
  positive:=hD
  count:=Kl J
  bag:=λi=>a (e i)
  cU:=by
   intro i j hij
   exact e.injective (MB hij)
  separated:=by
   intro i u hu j v hv hne
   apply xI (JW.mp hu).1 (JW.mp hv).1
   intro huv
   subst v
   have hh:(e i).val=(e j).val:=
    (JW.mp hu).2.symm.trans (JW.mp hv).2
   rcases hne with hne| hne
   ·exact hne (e.injective (MB hh))
   ·exact hne rfl}
 have hsum:(∑i:Kf F.count,((F.bag i).al.card:JU))=
   ∑t∈J,((fiber t).card:JU):=by
  change (∑i:Kf (Kl J),((fiber (e i).val).card:JU))=_
  rw [e.sum_comp (λt:J=>((fiber t.val).card:JU))]
  exact LY J (λt=>((fiber t).card:JU))
 refine ⟨F,rfl,?_,?_⟩
 ·intro t ht
  obtain ⟨i,hi,rfl⟩:=Ko.mp ht
  exact hJT (e i).property
 ·have heq:c*N=(W.card:JU)/2:=by dsimp[c];field_simp
  change (W.card:JU)-c*N<=_ at xO
  rw [heq]at xO
  change D*(W.card:JU)/2<=(∑i:Kf F.count,((F.bag i).al.card:JU))*D
  rw [hsum]
  have hh:=JX xO hD.le
  nlinarith
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom
open scoped Classical
variable {n m:ℕ} (H:Hier n) (G:MG n m)
lemma gk {A B:JT (Kf n)} {u v:Kf n}
  (hA:A∈H.nodes) (hB:B∈H.nodes) (hAr:A≠Ka) (hBr:B≠Ka)
  (huA:u∈A) (huB:u∈B) (hvA:v∉A) (hvB:v∉B)
  (HS:v∈H.parent A) (HR:v∈H.parent B):A=B:=by
 rcases H.qB A hA B hB with hAB| hBA| xE
 ·by_contra hne
  have hp:=H.fM A hA hAr B hB (Kz.mpr ⟨hAB,hne⟩)
  exact hvB (hp HS)
 ·by_contra hne
  have hp:=H.fM B hB hBr A hA (Kz.mpr ⟨hBA,Nv hne⟩)
  exact hvA (hp HR)
 ·exact (Kp.mp xE huA huB).elim
lemma dZ (T:JT (JT (Kf n)))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka) (e:Kf m):
  (T.filter (λt=>e∈H.ab G t)).card<=2:=by
 let S:=T.filter (λt=>e∈H.ab G t)
 let L:=S.filter (λt=>G.left e∈t)
 let R:=S.filter (λt=>G.right e∈t)
 have hL:L.card<=1:=by
  apply card_le_one.mpr
  intro A hA B hB
  obtain ⟨hA,hlA⟩:=JW.mp hA
  obtain ⟨hB,hlB⟩:=JW.mp hB
  obtain ⟨hAT,heA⟩:=JW.mp hA
  obtain ⟨hBT,heB⟩:=JW.mp hB
  obtain ⟨EW,Cy⟩:=JW.mp heA
  obtain ⟨EV,Cx⟩:=JW.mp heB
  have hrA:G.right e∉A:=by rcases Cy with hh| hh;exact hh.2;exact (hh.2 hlA).elim
  have hrB:G.right e∉B:=by rcases Cx with hh| hh;exact hh.2;exact (hh.2 hlB).elim
  exact H.gk (hT hAT) (hT hBT) (xp A hAT) (xp B hBT)
   hlA hlB hrA hrB ((G.ay _ _).mp EW).2 ((G.ay _ _).mp EV).2
 have hR:R.card<=1:=by
  apply card_le_one.mpr
  intro A hA B hB
  obtain ⟨hA,hrA⟩:=JW.mp hA
  obtain ⟨hB,hrB⟩:=JW.mp hB
  obtain ⟨hAT,heA⟩:=JW.mp hA
  obtain ⟨hBT,heB⟩:=JW.mp hB
  obtain ⟨EW,Cy⟩:=JW.mp heA
  obtain ⟨EV,Cx⟩:=JW.mp heB
  have hlA:G.left e∉A:=by rcases Cy with hh| hh;exact (hh.2 hrA).elim;exact hh.2
  have hlB:G.left e∉B:=by rcases Cx with hh| hh;exact (hh.2 hrB).elim;exact hh.2
  exact H.gk (hT hAT) (hT hBT) (xp A hAT) (xp B hBT)
   hrA hrB hlA hlB ((G.ay _ _).mp EW).1 ((G.ay _ _).mp EV).1
 have xC:S⊆L∪R:=by
  intro A hA
  have hc:=(JW.mp (JW.mp hA).2).2
  rcases hc with hh| hh
  ·exact MV _ (JW.mpr ⟨hA,hh.1⟩)
  ·exact NH _ (JW.mpr ⟨hA,hh.1⟩)
 exact (KG xC).trans ((card_union_le _ _).trans (by omega))
lemma gR (T:JT (JT (Kf n)))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka)
  (F:JT (Kf n) ->JT (Kf m)) (hF:∀t∈T,F t⊆H.ab G t):
  (∑t∈T,(F t).card)<=2*(T.biUnion F).card:=by
 have An:(∑t∈T,(F t).card)=
   ∑e∈T.biUnion F,(T.filter (λt=>e∈F t)).card:=by
  simp only[Nz,LP]
  rw [NA]
  apply Ks rfl
  intro t ht
  simp only[<-LP]
  congr 1
  ext e
  simp only[JW,KK]
  exact ⟨λhh=>⟨⟨t,ht,hh⟩,hh⟩,λhh=>hh.2⟩
 rw[An]
 have heq:2*(T.biUnion F).card=∑_e∈T.biUnion F,2:=by simp[LQ]
 rw [heq]
 apply Kq
 intro e he
 apply Sv (KG (show T.filter (λt=>e∈F t)⊆
   T.filter (λt=>e∈H.ab G t)from by
  intro t ht
  obtain ⟨ht,he⟩:=JW.mp ht
  exact JW.mpr ⟨ht,hF t ht he⟩))
 exact H.dZ G T hT xp e
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom Thin.Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
lemma oP (T:JT (JT (Kf n))) (S P:JT (Kf n))
  (hS:S.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka)
  (xM:∀t∈T,0<(H.ab G t).card)
  {δ c₂ η:JU} (hδ:0<δ) (hc:0<c₂) (_hη:0<=η)
  (xI:(S:PE (Kf n)).Pairwise (λu v=>
   Kr ((ball u δ).support X) ((ball v δ).support X)))
  (xw:∀u∈S,∃v∈P,af (X u) (X v)<=c₂)
  (hP:∀u∈P,∃t∈T,u∈t∧∃e∈H.ab G t,
   (G.left e=u∨G.right e=u)∧af (X (G.left e)) (X (G.right e))<=c₂)
  (Bo:864*η*(∑t∈T,((H.ab G t).card:JU))<=S.card)
  (Ea:1728*η*c₂*(∑t∈T,((H.ab G t).card:JU))<=δ*S.card):
  (∃F:cx X δ (6*Ub δ (2*c₂)),
   δ*(S.card:JU)/864<=δ*(∑B∈F.mf,(B.card:JU)))∨
  (∃F:AFam H G X η,F.radius=Ub δ (2*c₂)∧F.bd⊆T∧
   δ*(S.card:JU)/864<=F.mass):=by
 let D:=Ub δ (2*c₂)
 have hD:0<D:=hδ.trans_le (Ll _ _)
 have hcD:c₂<D:=Lm (by linarith) (Mx _ _)
 obtain ⟨u0,hu0⟩:=hS
 obtain ⟨v0,hv0,JC⟩:=xw u0 hu0
 have IQ:P.Nonempty:=⟨v0,hv0⟩
 obtain ⟨W,hWP,hW,Hl,Dz⟩:=rO X P IQ (show 0<=2*D by positivity)
 have Fc:(W:PE (Kf n)).Pairwise (λu v=>
   Kr ((ball u D).support X) ((ball v D).support X)):=by
  intro u hu v hv huv
  exact fp X u v (Hl u hu v hv huv).le
 have Ao:∀u∈S,∃v∈W,af (X u) (X v)<=3*D:=by
  intro u hu
  obtain ⟨p,hp,hup⟩:=xw u hu
  obtain ⟨v,hv,hpv⟩:=Dz p hp
  exact ⟨v,hv,(bL (X u) (X p) (X v)).trans (by linarith)⟩
 by_cases xF:432*D*(W.card:JU)<=δ*(S.card:JU)
 ·obtain ⟨F,hF⟩:=sa S W ⟨u0,hu0⟩ hW hδ (Ll _ _) xI Ao xF
  exact KR ⟨F,(by nlinarith[show (0:JU)<=S.card from Km _]:δ*(S.card:JU)/864<=δ*(S.card:JU)/2).trans hF⟩
 ·have zb:δ*(S.card:JU)<432*D*(W.card:JU):=Mm xF
  have yR:∀u∈W,∃t∈T,u∈t∧∃e∈H.ab G t,
    (G.left e=u∨G.right e=u)∧af (X (G.left e)) (X (G.right e))<D:=by
   intro u hu
   obtain ⟨t,ht,hut,e,he,heu,hlen⟩:=hP u (hWP hu)
   exact ⟨t,ht,hut,e,he,heu,hlen.trans_lt hcD⟩
  let N:JU:=∑t∈T,((H.ab G t).card:JU)
  obtain ⟨t0,ht0,HY⟩:=hP v0 hv0
  have hN:0<N:=sum_pos (λt ht=>by exact_mod_cast xM t ht) ⟨t0,ht0⟩
  have Ip:864*η*N*D<=δ*(S.card:JU):=by
   rcases le_total δ (2*c₂)with hh| hh
   ·dsimp[D]
    rw [Ol hh]
    change 1728*η*c₂*N<=δ*(S.card:JU)at Ea
    nlinarith
   ·dsimp[D]
    rw [MR hh]
    change 864*η*N<=(S.card:JU)at Bo
    simpa [LQ δ] using Kb Bo hδ.le
  have xR:η<=(W.card:JU)/(2*N):=by
   apply (Li (Ow (by norm_num) hN)).mpr
   nlinarith
  obtain ⟨F,hFD,hFT,xO⟩:=rd T W hW hT xp xM hD Fc yR xR
  exact KN ⟨F,hFD,hFT,(by nlinarith:δ*(S.card:JU)/864<=D*(W.card:JU)/2).trans xO⟩
end Thin.MG.Hier
end OAI
namespace OAI
universe uT uE uI uI2 uA uB
open scoped Classical
open Matrix
namespace Thin.zd
open Finset
open scoped Classical
variable {T:Type uT} {E:Type uE} [JV E]
omit [JV E]in
lemma kC (F:JT E) (a:E ->JU) {c:JU}
  (hc:∀e∈F,(a e)^2<=c):(∑e∈F,a e)^2<=c*(F.card:JU)^2:=by
 have hcs:=Mv F (λ_=>(1:JU)) a
 have hs:(∑e∈F,(a e)^2)<=(F.card:JU)*c:=by simpa using Kq hc
 simp only[SW,LG,LL,Mq,ML]at hcs
 have hm:=JX hs (Km F.card:(0:JU)<=_)
 nlinarith
omit [JV E]in
lemma oY (O F:JT E) (a d:E ->JU) {α γ c₁ c₂:JU}
  (hF:F⊆O) (hFn:F.Nonempty) (hα:0<α) (hγ:0<γ)
  (hd:∀e∈O,0<=d e) (xN:∀e∈F,(a e)^2<=4*c₁)
  (yf:∀e∈F,c₂/4<=d e)
  (ya:α*(O.card:JU)*(∑e∈O,d e)<=(∑e∈O,a e)^2)
  (zs:γ*(∑e∈O,a e)^2<=(∑e∈F,a e)^2):
  α*γ*(O.card:JU)*c₂<=16*c₁*F.card:=by
 have hFc:(0:JU)<F.card:=by exact_mod_cast Ly.mpr hFn
 have hOc:(0:JU)<=O.card:=Km _
 have hsum:(F.card:JU)*(c₂/4)<=∑e∈O,d e:=by
  calc
   _=∑_e∈F,c₂/4:=by simp
   _<=∑e∈F,d e:=Kq yf
   _<=∑e∈O,d e:=KY hF (λe he _=>hd e he)
 have hh1:=JX hsum (show 0<=γ*α*(O.card:JU) by positivity)
 have hh2:=JX ya hγ.le
 have hu:=kC F a xN
 apply (Lr hFc).mp
 nlinarith
lemma tT (Ts:JT T) (O F:T ->JT E) (a d:E ->JU)
  {α γ c₁ c₂:JU} (hα:0<α) (hγ:0<γ) (hc:0<=c₁)
  (hF:∀t∈Ts,F t⊆O t) (hFn:∀t∈Ts,(F t).Nonempty)
  (hd:∀t∈Ts,∀e∈O t,0<=d e)
  (xN:∀t∈Ts,∀e∈F t,(a e)^2<=4*c₁)
  (yf:∀t∈Ts,∀e∈F t,c₂/4<=d e)
  (ya:∀t∈Ts,α*((O t).card:JU)*(∑e∈O t,d e)<=(∑e∈O t,a e)^2)
  (zs:∀t∈Ts,γ*(∑e∈O t,a e)^2<=(∑e∈F t,a e)^2)
  (Gv:(∑t∈Ts,(F t).card)<=2*(Ts.biUnion F).card):
  (α*γ/32)*(∑t∈Ts,((O t).card:JU))*c₂<=c₁*(Ts.biUnion F).card∧
  (∑t∈Ts,(∑e∈F t,a e)^2/((O t).card:JU))<=8*c₁*(Ts.biUnion F).card:=by
 have hcast:(∑t∈Ts,((F t).card:JU))<=2*(Ts.biUnion F).card:=by exact_mod_cast Gv
 constructor
 ·have hh:=Kq (λt ht=>oY (O t) (F t) a d
   (hF t ht) (hFn t ht) hα hγ (hd t ht) (xN t ht) (yf t ht) (ya t ht) (zs t ht))
  simp only[<-Lh,<-Ot]at hh
  have hm:=JX hcast (show 0<=16*c₁ by positivity)
  nlinarith
 ·have hu:∀t∈Ts,(∑e∈F t,a e)^2/((O t).card:JU)<=4*c₁*(F t).card:=by
   intro t ht
   have hm:(0:JU)<(O t).card:=by exact_mod_cast Ly.mpr ((hFn t ht).mono (hF t ht))
   have hfm:((F t).card:JU)<=(O t).card:=by exact_mod_cast KG (hF t ht)
   have hs:=kC (F t) a (xN t ht)
   apply (KS hm).mpr
   have hh:=JX hfm (show 0<=4*c₁*(F t).card by positivity)
   nlinarith
  have hs:=Kq hu
  rw [<-Lh]at hs
  have hh:=JX hcast (show 0<=4*c₁ by positivity)
  nlinarith
end Thin.zd
namespace Thin.yQ
lemma wu {s a ε C N N' c₁ c₂ b δ R:JU}
  (hs:0<s) (ha:s<=a) (ha1:a<=1)
  (he:0<ε) (he1:ε<=1/2) (hC:0<C)
  (hN:0<N) (hN':0<N') (DD:N'<=N)
  (yA:0<c₁) (yP:0<c₂) (_hb:0<b) (hδ:0<δ)
  (xJ:a*N'=s*N) (yy:s*N*c₂<=c₁*N')
  (xu:a*N'/C<=b) (zQ:b<=2*N')
  (yh:b*δ=a^ε*c₁*N'/C)
  (xF:s^ε<=1/(1728*C)) (hR:R<=8*c₁*N'):
  864*s^(1+2*ε)*N<=b∧
  1728*s^(1+2*ε)*c₂*N<=δ*b∧
  s*c₁<=δ∧Ub δ (2*c₂)<=2*c₁/s∧
  s^ε*R/(6912*C)<=δ*b/864:=by
 have ha0:0<a:=hs.trans_le ha
 have hs1:s<=1:=ha.trans ha1
 have Em:0<s^ε:=KC hs _
 have JP:0<a^ε:=KC ha0 _
 have FX:s^ε<=1:=We hs.le hs1 he.le
 have Hh:a^ε<=1:=We ha0.le ha1 he.le
 have BX:s^ε<=a^ε:=QH hs.le ha he.le
 have zf:=(Li (show 0<1728*C by positivity)).mp xF
 have hη:s^(1+2*ε)=s*(s^ε)^2:=by
  rw[LN hs,Rp]
  congr 1
  rw [LQ (2:JU) ε,Oo hs.le,Real.rpow_two]
 have EO:864*s^(1+2*ε)*N<=b:=by
  have hc:=(KS hC).mp xu
  rw [xJ]at hc
  rw [hη]
  have hh:864*(s^ε)^2*C<=1:=by nlinarith only[zf,KO (Mj.mpr FX) (by positivity:0<=1728*C*s^ε)]
  have hmul:=Kb hh (show 0<=s*N by positivity)
  apply (Lr hC).mp
  nlinarith only[hmul,hc]
 have De:1728*s^(1+2*ε)*c₂*N<=δ*b:=by
  have hh:=Kb yy (show 0<=1728*(s^ε)^2*C by positivity)
  have hh':1728*(s^ε)^2*C<=a^ε:=by
   have hh:=Kb zf Em.le
   nlinarith only[hh,BX]
  have EL:=Kb hh' (show 0<=c₁*N' by positivity)
  have hm:=(Vm hC.ne').mp yh
  rw [hη]
  apply (Lr hC).mp
  nlinarith only[hh,EL,hm]
 have za:s*c₁<=δ:=by
  have hpow:=Real.rpow_le_rpow_of_exponent_ge hs hs1 (show ε<=1-ε by linarith)
  have hex:s=s^ε*s^(1-ε):=by
   rw[<-LN hs]
   have heq:ε+(1-ε)=1:=by ring
   rw [heq,Rp]
  have hh:2*C*s<=s^ε:=by
   have hc:2*C*s^(1-ε)<=1:=by nlinarith only[zf,JX hpow hC.le]
   have hm:=JX hc Em.le
   nlinarith only[hm,KD (λx:JU=>2*C*x) hex]
  have hh':=Kb hh (show 0<=c₁*N' by positivity)
  have EL:=Kb BX (show 0<=c₁*N' by positivity)
  have hm:=(Vm hC.ne').mp yh
  have hbc:=Kb zQ hδ.le
  have IH:=Kb hbc hC.le
  apply (Lr (show 0<2*C*N' by positivity)).mp
  nlinarith only[hh',EL,hm,IH]
 have BT:δ<=c₁/s:=by
  have hh:=Kb xu hδ.le
  have hm:=(Vm hC.ne').mp yh
  have hc:=(KS hC).mp xu
  have hhC:=Kb hh hC.le
  have hhA:=Kb Hh (show 0<=c₁*N' by positivity)
  have hhS:=Kb ha (show 0<=N'*δ by positivity)
  apply (Li hs).mpr
  apply (Lr hN').mp
  have IG:(a*N'/C)*δ*C=a*N'*δ:=by field_simp
  rw [IG]at hhC
  nlinarith only[hhC,hm,hhA,hhS]
 have Db:c₂<=c₁/s:=by
  have hh:=JX DD (show 0<=s*c₂ by positivity)
  apply (Li hs).mpr
  apply (Lr hN').mp
  nlinarith only[hh,yy]
 refine ⟨EO,De,za,Xw ?_ ?_,?_⟩
 ·have hh:0<=c₁/s:=by positivity
  rw [Oq]
  linarith only[hh,BT]
 ·have hh:=JX Db (show (0:JU)<=2 by norm_num)
  simpa only[Oq] using hh
 ·have hh:=JX hR Em.le
  have hh':=Kb BX (show 0<=8*c₁*N' by positivity)
  have hm:=(Vm hC.ne').mp yh
  apply (KS (show 0<6912*C by positivity)).mpr
  nlinarith only[hh,hh',hm]
end Thin.yQ
namespace Thin.MG.Hier
open Finset Thin.Geom Thin.Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
lemma ma {I:Type uI} [Kd I]
  (a d:I ->JU) {c₁ c₂ α:JU}
  (yA:0<=c₁) (hα:0<=α) (ha:∀i,0<=a i)
  (yf:∀i,c₁<=(a i)^2) (hd:∀i,d i<=c₂)
  (xJ:α*c₂<=c₁):
  α*(Kl I:JU)*(∑i,d i)<=(∑i,a i)^2:=by
 have hN:(0:JU)<=Kl I:=Km _
 have hsum:(Kl I:JU)*Kw c₁<=∑i,a i:=by
  simpa only[LG,LL,Mf] using
   Kq (λi (_:i∈Ka)=>Tu.mpr ⟨ha i,yf i⟩)
 have Gb:0<=∑i,a i:=KW (λi _=>ha i)
 have Ga:c₁*(Kl I:JU)^2<=(∑i,a i)^2:=by
  have hh:=(Wv (KO hN (Mw _)) Gb).mpr hsum
  rw [TX,Mk yA]at hh
  nlinarith only[hh]
 have GU:(∑i,d i)<=(Kl I:JU)*c₂:=by
  simpa only[LG,LL,Mf] using Kq (λi (_:i∈Ka)=>hd i)
 have h1:=JX GU (KO hα hN)
 have h2:=Kb xJ (LW (Kl I:JU))
 nlinarith only[h1,h2,Ga]
lemma pI (T:JT (JT (Kf n))) (F:JT (Kf n) ->JT (Kf m))
  (Y:Kf n ->KI JU (Kf m))
  (DB:T.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka)
  (hF:∀t∈T,F t⊆H.ab G t) (hFn:∀t∈T,(F t).Nonempty)
  {α γ ε c₁ c₂:JU} (hα:0<α) (hγ:0<γ)
  (he:0<ε) (he1:ε<1/3) (yA:0<c₁) (yP:0<c₂)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.left e)-Y (G.right e)).ofLp e)
  (yf:∀t∈T,∀e∈F t,c₁<=((Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (xN:∀t∈T,∀e∈F t,((Y (G.left e)-Y (G.right e)).ofLp e)^2<=4*c₁)
  (AO:∀t∈T,∀e∈F t,c₂/4<=af (X (G.left e)) (X (G.right e)))
  (Ac:∀t∈T,∀e∈F t,af (X (G.left e)) (X (G.right e))<=c₂)
  (ya:∀t∈T,α*((H.ab G t).card:JU)*
   (∑e∈H.ab G t,af (X (G.left e)) (X (G.right e)))<=
   (∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (zs:∀t∈T,γ*(∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2<=
   (∑e∈F t,(Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (xF:(α*γ/32)^ε<=1/(1728*(1024/ε^2))):
  let s:=α*γ/32
  let R:=∑t∈T,(∑e∈F t,(Y (G.left e)-Y (G.right e)).ofLp e)^2/
   ((H.ab G t).card:JU)
  (∃δ Δ:JU,∃B:cx X δ Δ,
   s*c₁<=δ∧Δ<=12*c₁/s∧s^ε*R/(6912*(1024/ε^2))<=δ*(∑D∈B.mf,(D.card:JU)))∨
  (∃B:AFam H G X (s^(1+2*ε)),B.bd⊆T∧
   s*c₁<=B.radius∧B.radius<=12*c₁/s∧s^ε*R/(6912*(1024/ε^2))<=B.mass):=by
 let a:Kf m ->JU:=λe=>(Y (G.left e)-Y (G.right e)).ofLp e
 let d:Kf m ->JU:=λe=>af (X (G.left e)) (X (G.right e))
 let E:=T.biUnion F
 let N:JU:=∑t∈T,((H.ab G t).card:JU)
 let N':JU:=E.card
 let s:=α*γ/32
 let C:JU:=1024/ε^2
 let R:=∑t∈T,(∑e∈F t,a e)^2/((H.ab G t).card:JU)
 have hs:0<s:=by dsimp[s];positivity
 have hC:0<C:=by dsimp[C];positivity
 have hEn:E.Nonempty:=by
  obtain ⟨t,ht⟩:=DB
  obtain ⟨e,he⟩:=hFn t ht
  exact ⟨e,KK.mpr ⟨t,ht,he⟩⟩
 have hN':0<N':=by dsimp[N'];exact_mod_cast Ly.mpr hEn
 have xM:∀t∈T,0<(H.ab G t).card:=
  λt ht=>Ly.mpr ((hFn t ht).mono (hF t ht))
 have hN:0<N:=by
  apply sum_pos (λt ht=>?_) DB
  exact_mod_cast xM t ht
 have DD:N'<=N:=by
  have h1:E.card<=∑t∈T,(F t).card:=Pd
  have h2:(∑t∈T,(F t).card)<=∑t∈T,(H.ab G t).card:=
   Kq (λt ht=>KG (hF t ht))
  dsimp[N',N]
  exact_mod_cast h1.trans h2
 have hd0:∀e,0<=d e:=λe=>dR _ _
 obtain ⟨yy,hR⟩:=Thin.zd.tT T (H.ab G) F a d
  hα hγ yA.le hF hFn (λt ht e he=>hd0 e) xN AO ya zs
  (H.gR G T hT xp F hF)
 change s*N*c₂<=c₁*N' at yy
 change R<=8*c₁*N' at hR
 let yG:=s*N/N'
 have ha0:0<yG:=Ou (Ow hs hN) hN'
 have xJ:yG*N'=s*N:=MC _ hN'.ne'
 have has:s<=yG:=by
  apply (Li hN').mpr
  exact JX DD hs.le
 have had:yG*c₂<=c₁:=by
  change (s*N/N')*c₂<=c₁
  rw [NW]
  exact (KS hN').mpr yy
 have DR:∀e∈E,c₁<=(a e)^2:=by
  intro e he
  obtain ⟨t,ht,he⟩:=KK.mp he
  exact yf t ht e he
 have Cj:∀e∈E,d e<=c₂:=by
  intro e he
  obtain ⟨t,ht,he⟩:=KK.mp he
  exact Ac t ht e he
 let u:E ->Kf n:=λe=>G.left e.val
 let v:E ->Kf n:=λe=>G.right e.val
 have hIE:Kl E=E.card:=Fintype.card_coe E
 have hI:0<Kl E:=by rw[hIE];exact Ly.mpr hEn
 have Hg:yG*(Kl E:JU)*(∑e:E,‖Y (u e)-Y (v e)‖^2)<=
   (∑e:E,(Y (u e)-Y (v e)).ofLp e.val)^2:=
  ma (λe:E=>a e.val) (λe:E=>‖Y (u e)-Y (v e)‖^2)
   yA.le ha0.le (λe=>xx e.val) (λe=>DR e.val e.property)
   (λe=>(xA (u e) (v e)).trans (Cj e.val e.property)) had
 obtain ⟨ha1,S,δ,hδ,hSE,hS2,hSc,yh,xI⟩:=lN X Y u v
  (λe:E=>e.val) Nl hI ha0 he he1 yA
  (λe=>⟨xx e.val,DR e.val e.property⟩) Hg xA
 have hS:S.Nonempty:=Ly.mp (by omega)
 have IN:(0:JU)<S.card:=by exact_mod_cast (by omega:0<S.card)
 have xu:yG*N'/C<=(S.card:JU):=by
  apply (KS hC).mpr
  dsimp [C]
  rw [<-Oq]
  apply (Li (Nw he)).mpr
  rw [hIE]at hSc
  change ε^2*yG*N'<=_ at hSc
  nlinarith only[hSc]
 have zQ:(S.card:JU)<=2*N':=by
  have hh:=KG hSE
  have h1:=card_union_le (Ka.image u) (Ka.image v)
  have h2:=Oy (f:=u) (s:=Ka)
  have h3:=Oy (f:=v) (s:=Ka)
  simp only[Mf,hIE]at h2 h3
  have hSc:S.card<=2*E.card:=by omega
  dsimp [N'];exact_mod_cast hSc
 rw[hIE]at yh
 change (S.card:JU)*δ=yG^ε*c₁*N'/C at yh
 obtain ⟨Bo,Ea,za,zm,xO⟩:=Thin.yQ.wu
  hs has ha1 he (by linarith:ε<=1/2) hC hN hN' DD yA yP IN hδ
  xJ yy xu zQ yh xF hR
 let P:=T.biUnion (λt=>t.filter (λw=>∃e∈F t,G.left e=w∨G.right e=w))
 have hP:∀w∈P,∃t∈T,w∈t∧∃e∈H.ab G t,
   (G.left e=w∨G.right e=w)∧af (X (G.left e)) (X (G.right e))<=c₂:=by
  intro w hw
  obtain ⟨t,ht,hw⟩:=KK.mp hw
  obtain ⟨hwt,e,he,hew⟩:=JW.mp hw
  exact ⟨t,ht,hwt,e,hF t ht he,hew,Ac t ht e he⟩
 have Hu:∀e∈E,∃w∈P,(G.left e=w∨G.right e=w):=by
  intro e he
  obtain ⟨t,ht,het⟩:=KK.mp he
  have hc:=(JW.mp (hF t ht het)).2
  rcases hc with hc| hc
  ·exact ⟨G.left e,KK.mpr ⟨t,ht,JW.mpr ⟨hc.1,e,het,KR rfl⟩⟩,KR rfl⟩
  ·exact ⟨G.right e,KK.mpr ⟨t,ht,JW.mpr ⟨hc.1,e,het,KN rfl⟩⟩,KN rfl⟩
 have xw:∀w∈S,∃p∈P,af (X w) (X p)<=c₂:=by
  intro w hw
  rcases KT.mp (hSE hw)with hw| hw
  ·obtain ⟨e,he,rfl⟩:=Ko.mp hw
   obtain ⟨p,hp,hp'⟩:=Hu e.val e.property
   refine ⟨p,hp,?_⟩
   rcases hp' with hp'| hp'
   ·simpa[u,hp',bH] using yP.le
   ·simpa[u,d,hp'] using Cj e.val e.property
  ·obtain ⟨e,he,rfl⟩:=Ko.mp hw
   obtain ⟨p,hp,hp'⟩:=Hu e.val e.property
   refine ⟨p,hp,?_⟩
   rcases hp' with hp'| hp'
   ·simpa[v,d,hp',cp] using Cj e.val e.property
   ·simpa[v,hp',bH] using yP.le
 have IV:∑t∈T,((H.ab G t).card:JU)=N:=rfl
 have hη:0<=s^(1+2*ε):=(KC hs _).le
 obtain hcomp| IJ:=oP T S P hS hT xp xM hδ yP hη
  xI xw hP Bo Ea
 ·obtain ⟨B,hB⟩:=hcomp
  refine KR ⟨δ,6*Ub δ (2*c₂),B,za,?_,xO.trans hB⟩
  change 6*Ub δ (2*c₂)<=12*c₁/s
  calc
   _<=6*(2*c₁/s):=JX zm (by norm_num)
   _=12*c₁/s:=by ring
 ·obtain ⟨B,hBD,hBT,hB⟩:=IJ
  refine KN ⟨B,hBT,?_,?_,xO.trans hB⟩
  ·rw[hBD]
   exact za.trans (Ll _ _)
  ·rw[hBD]
   have hh:0<=c₁/s:=by positivity
   calc
    Ub δ (2*c₂)<=2*c₁/s:=zm
    _<=12*c₁/s:=by rw[Oq,Oq];linarith only[hh]
end Thin.MG.Hier
namespace Thin.xK
open Finset
open scoped Classical
lemma nL {x:JU} (hx:0<x):
  2^(⌊Kv 2 x⌋:JU)<=x∧x<2*2^(⌊Kv 2 x⌋:JU):=by
 have h1:=(Td (by norm_num) hx).mp (Xq (Kv 2 x))
 have h2:=(PZ (by norm_num) hx).mp (Uj (Kv 2 x))
 rw [LN (by norm_num),Rp]at h2
 constructor
 ·exact h1
 ·nlinarith only[h2]
lemma oB {x y:JU} (hx:0<x) (hxy:x<=y):
  ⌊Kv 2 x⌋<=⌊Kv 2 y⌋:=
 Int.floor_mono (Qs (by norm_num) hx hxy)
lemma nK {x y K:JU} {L:ℕ}
  (hx:0<x) (hxy:x<=y) (hK:y<=K*x)
  (hL:Kv 2 K+1<L):
  0<=⌊Kv 2 y⌋-⌊Kv 2 x⌋∧
   ⌊Kv 2 y⌋-⌊Kv 2 x⌋<L:=by
 have hy:0<y:=hx.trans_le hxy
 have hK0:0<K:=by nlinarith only[hK,hy,hx]
 have Gy:Kv 2 y<=Kv 2 K+Kv 2 x:=by
  rw[<-Xd hK0.ne' hx.ne']
  exact Qs (by norm_num) hy hK
 constructor
 ·exact Mj.mpr (oB hx hxy)
 ·have h1:=Xq (Kv 2 y)
  have h2:=Uj (Kv 2 x)
  have hh:((⌊Kv 2 y⌋-⌊Kv 2 x⌋:ℤ):JU)<L:=by
   push_cast
   linarith only[h1,h2,Gy,hL]
  exact_mod_cast hh
lemma uC {I:Type uI2} {A:Type uA} {B:Type uB} [JV I] [JV A] [Kd B]
  [JV B] [NU B]
  (T:JT I) (a:I ->A) (b:I ->B) (w:I ->JU):
  ∃choice:A ->B,
   (∑i∈T,w i)/(Kl B:JU)<=
    ∑i∈T.filter (λi=>b i=choice (a i)),w i:=by
 have hB:(0:JU)<Kl B:=by exact_mod_cast OA (α:=B)
 have hex:∀x:A,∃y:B,
   (∑i∈T.filter (λi=>a i=x),w i)/(Kl B:JU)<=
    ∑i∈(T.filter (λi=>a i=x)).filter (λi=>b i=y),w i:=by
  intro x
  obtain ⟨y,hy,xO⟩:=On
   (s:=T.filter (λi=>a i=x)) (t:=Ka) (f:=b) (w:=w)
   (λ_ _=>Ki _) Sy
   (b:=(∑i∈T.filter (λi=>a i=x),w i)/(Kl B:JU)) (by
    simp only[Mf,LL]
    exact (VQ _ hB.ne').le)
  exact ⟨y,xO⟩
 choose choice zC using hex
 refine ⟨choice,?_⟩
 have hs:=Kq (s:=T.image a) (λx hx=>zC x)
 rw [<-PW]at hs
 have zZ:(∑x∈T.image a,∑i∈T.filter (λi=>a i=x),w i)=∑i∈T,w i:=by
  exact PX (λi hi=>Qn a hi) w
 rw[zZ]at hs
 have Ah:(∑x∈T.image a,∑i∈(T.filter (λi=>a i=x)).filter
   (λi=>b i=choice x),w i)=∑i∈T.filter (λi=>b i=choice (a i)),w i:=by
  simp only[LP]
  rw [NA]
  apply Ks rfl
  intro i hi
  rw [QV (a i)]
  ·simp
  ·intro x hx hne
   simp [Nv hne]
  ·intro hnot
   exact (hnot (Qn a hi)).elim
 rw[Ah]at hs
 exact hs
lemma sK {H:ℕ} (_hH:0<H) {n n':ℤ}
  (hlt:n'<n) (EE:n'%H=n%H):n'<=n-H:=by
 have hd:(H:ℤ)∣n-n':=Int.ModEq.dvd EE
 have hh:=Int.le_of_dvd (PO.mpr hlt) hd
 omega
lemma rA {s ρ:JU} {H:ℕ} {n n':ℤ}
  (hs:0<s) (hρ:0<ρ)
  (hH:Kv 2 (24/(ρ*s^2))<H)
  (JN:n'<=n-H):24*2^(n':JU)/s<ρ*s*2^(n:JU):=by
 have hpow:24/(ρ*s^2)<(2:JU)^(H:JU):=
  (PZ (by norm_num) (by positivity)).mp hH
 have GK:(n':JU)+(H:JU)<=(n:JU):=by exact_mod_cast (by omega:n'+H<=n)
 have hle:(2:JU)^(n':JU)*(2:JU)^(H:JU)<=(2:JU)^(n:JU):=by
  rw[<-LN (by norm_num)]
  exact QI (by norm_num) GK
 have hp:=KC (by norm_num:(0:JU)<2) (n':JU)
 have hh:=(Rs (show 0<ρ*s^2 by positivity)).mp hpow
 have hm:=TW hh hp
 have hm':=Kb hle (show 0<=ρ*s^2 by positivity)
 apply (Rs hs).mpr
 nlinarith only[hm,hm']
end Thin.xK
end OAI
namespace OAI
universe uJ uJ2 uJ3
open scoped Classical
open Matrix
namespace Thin.MG
open Finset _root_.OAI.Thin.Geom Geom.Shell
open scoped Classical
structure cQ {n h:ℕ} (X:Kf n ->Kf h ->JU)where
 radius:JU
 eT:JU
 family:cx X radius eT
namespace cQ
variable {n m h:ℕ} {G:MG n m} {X:Kf n ->Kf h ->JU}
def mass (F:cQ X):JU:=F.radius*(∑D∈F.family.mf,(D.card:JU))
lemma lS {k:ℕ} (hk:G.aC k) (hX:∀v,binary (X v))
  {q:ℕ} (F:Kf q ->cQ X)
  (yo:∀i j:Kf q,i.val+1=j.val ->(F j).eT<=(F i).radius/12):
  (k:JU)/4*(∑i,(F i).mass)<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 by_cases hq:q=0
 ·subst q
  simp only[Finset.univ_eq_empty,Sd,Nk]
  exact KW (λe _=>dR _ _)
 ·have hq':0<q:=Qj hq
  let ind:ℕ ->Kf q:=λi=>⟨i%q,Nat.mod_lt _ hq'⟩
  have hh:=oc G hk X hX q
   (λi=>(F (ind i)).radius) (λi=>(F (ind i)).eT)
   (λi=>(F (ind i)).family) (by
    intro i hi
    apply yo
    simp only[ind,Tt hi,Tt (show i<q by omega)])
  have he:(∑i:Kf q,(F i).mass)=∑i∈Sl q,(F (ind i)).mass:=by
   rw[<-Fin.sum_univ_eq_sum_range]
   apply Ks rfl
   intro i hi
   have EI:ind i.val=i:=by apply Xo;exact Tt i.isLt
   rw [EI]
  rw[he]
  exact hh
lemma kj {J:Type uJ} [Wm J] {k:ℕ} (hk:G.aC k) (hX:∀v,binary (X v))
  (S:JT J) (F:S ->cQ X)
  (xW:∀i j:S,j.val< i.val ->(F j).eT<=(F i).radius/12):
  (k:JU)/4*(∑i,(F i).mass)<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 let e:=S.orderIsoOfFin rfl
 let f:Kf S.card≃S:=Fin.revPerm.trans e.toEquiv
 have hh:=lS hk hX (λi=>F (f i)) (by
  intro i j hij
  apply xW
  change (e j.rev).val<(e i.rev).val
  exact e.strictMono (WQ.mpr (show i<j by omega)))
 rw[f.sum_comp (λi=>(F i).mass)]at hh
 exact hh
end cQ
namespace Hier
variable {n m h:ℕ} {H:Hier n} {G:MG n m} {X:Kf n ->Kf h ->JU}
namespace ABag
variable {δ η η':JU}
def weaken (A:H.ABag G X δ η) (hη:η'<=η):H.ABag G X δ η':=
 {A with assignment:=(Kb hη (Km _)).trans A.assignment}
end ABag
namespace AFam
variable {η η':JU}
def weaken (F:AFam H G X η) (hη:η'<=η):AFam H G X η' where
 radius:=F.radius
 positive:=F.positive
 count:=F.count
 bag:=λi=>(F.bag i).weaken hη
 cU:=F.cU
 separated:=F.separated
end AFam
namespace xH
variable {η q ρ:JU}
lemma xb (L:OB (AFam H G X η)):mass L=(L.map AFam.mass).sum:=by
 induction L with
 | nil=>rfl
 | cons F L ih=>simpa only[mass,UY,WZ] using KD (F.mass+·) ih
lemma mQ (hρ:0<=ρ) (L:OB (AFam H G X η))
  (hL:L.Pairwise (λF F'=>F'.radius<=ρ*F.radius)):fu ρ L:=by
 induction L with
 | nil=>trivial
 | cons F L ih=>
  refine ⟨?_,ih (Qi.mp hL).2⟩
  cases L with
  | nil=>exact KO hρ F.positive.le
  | cons F' L=>exact (Qi.mp hL).1 F' (by simp)
lemma uM (L:OB (AFam H G X (6144/q)))
  (hL:∀F∈L,F.dV ρ):vM ρ L:=by
 induction L with
 | nil=>trivial
 | cons F L ih=>exact ⟨hL F (by simp),ih (λF' hF'=>hL F' (by simp[hF']))⟩
lemma qJ (L:OB (AFam H G X (6144/q)))
  (hL:L.Pairwise (λF F'=>Kr F.bd F'.bd))
  (E:JT (JT (Kf n))) (hE:∀F∈L,Kr E F.bd):wK E L:=by
 induction L generalizing E with
 | nil=>trivial
 | cons F L ih=>
  refine ⟨hE F (by simp),ih (Qi.mp hL).2 _ ?_⟩
  intro F' hF'
  exact RM.mpr ⟨hE F' (by simp[hF']),(Qi.mp hL).1 F' hF'⟩
lemma lS (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hρ:0<ρ) (xv:ρ<=1/1536)
  {r:ℕ} (F:Kf r ->AFam H G X (6144/q))
  (xW:∀i j,i<j ->(F j).radius<=ρ*(F i).radius)
  (hR:∀i,(F i).dV ρ)
  (xE:∀i j,i<j ->Kr (F i).bd (F j).bd):
  (q/8192)*(∑i,(F i).mass)<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 have hh:=um hX hq xo hρ xv (List.ofFn F)
  (mQ hρ.le _ (Vi.mpr xW))
  (uM _ (by
   intro A hA
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hA
   exact hR i))
  (qJ _ (Vi.mpr xE) ∅ (by simp))
 rw[xb,List.map_ofFn,List.sum_ofFn]at hh
 exact hh
lemma kj {J:Type uJ2} [Wm J] (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hρ:0<ρ) (xv:ρ<=1/1536)
  (S:JT J) (F:S ->AFam H G X (6144/q))
  (xW:∀i j:S,j.val< i.val ->(F j).radius<=ρ*(F i).radius)
  (hR:∀i,(F i).dV ρ)
  (xE:∀i j:S,i≠j ->Kr (F i).bd (F j).bd):
  (q/8192)*(∑i,(F i).mass)<=∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 let e:=S.orderIsoOfFin rfl
 let f:Kf S.card≃S:=Fin.revPerm.trans e.toEquiv
 have hh:=lS hX hq xo hρ xv (λi=>F (f i)) (by
  intro i j hij
  apply xW
  change (e j.rev).val<(e i.rev).val
  exact e.strictMono (WQ.mpr hij))
  (λi=>hR (f i)) (λi j hij=>xE _ _ (f.injective.ne hij.ne))
 rw[f.sum_comp (λi=>(F i).mass)]at hh
 exact hh
end xH
end Hier
end Thin.MG
namespace Thin.MG.Hier
open Finset _root_.OAI.Thin.Geom Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m} {X:Kf n ->Kf h ->JU}
abbrev aR (H:Hier n) (G:MG n m) (X:Kf n ->Kf h ->JU) (η:JU):=
 Sum (cQ X) (AFam H G X η)
namespace aR
variable {η:JU}
def radius:aR H G X η ->JU
 | .inl F=>F.radius
 | .inr F=>F.radius
def upper:aR H G X η ->JU
 | .inl F=>F.eT
 | .inr F=>F.radius
def mass:aR H G X η ->JU
 | .inl F=>F.mass
 | .inr F=>F.mass
def bd:aR H G X η ->JT (JT (Kf n))
 | .inl _=>∅
 | .inr F=>F.bd
def wJ {q:JU} (F:aR H G X (6144/q)) (ρ:JU):Prop:=
 match F with
 | .inl _=>XI
 | .inr F=>F.dV ρ
lemma vZ (F:aR H G X η):0<=F.mass:=by
 cases F with
 | inl F=>exact KO F.family.radius_pos.le (KW (λD _=>Km _))
 | inr F=>exact KO (KW (λi _=>Km _)) F.positive.le
lemma vW {J:Type uJ3} [Wm J] {q:ℕ}
  (hq:0<q) (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q) {ρ:JU} (hρ:0<ρ) (xv:ρ<=1/1536)
  (S:JT J) (F:S ->aR H G X (6144/q))
  (xW:∀i j:S,j.val< i.val ->(F j).upper<=ρ*(F i).radius)
  (hR:∀i,(F i).wJ ρ)
  (xE:∀i j:S,i≠j ->Kr (F i).bd (F j).bd):
  ((q:JU)/8192)*(∑i,(F i).mass)<=2*∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
 let C:JT S:=Ka.filter (λi=>∃P,F i=Rq P)
 let A:JT S:=Ka\C
 have GN:∀i:C,∃P,F i.val=Rq P:=λi=>(JW.mp i.property).2
 have GO:∀i:A,∃P,F i.val=Rr P:=by
  intro i
  cases hh:F i.val with
  | inl P=>
   have hi:i.val∉C:=(KA.mp i.property).2
   exact (hi (JW.mpr ⟨Ki _,⟨P,hh⟩⟩)).elim
  | inr P=>exact ⟨P,rfl⟩
 let FC:C ->cQ X:=λi=>Ox (GN i)
 let FA:A ->AFam H G X (6144/q):=λi=>Ox (GO i)
 have hFC:∀i:C,F i.val=Rq (FC i):=λi=>Ni (GN i)
 have hFA:∀i:A,F i.val=Rr (FA i):=λi=>Ni (GO i)
 have hC:=cQ.kj hk hX C FC (by
  intro i j hij
  have hh:=xW i.val j.val hij
  rw [hFC i,hFC j]at hh
  change (FC j).eT<=ρ*(FC i).radius at hh
  have hr:ρ<=1/12:=xv.trans (by norm_num)
  have hm:=Kb hr (FC i).family.radius_pos.le
  exact hh.trans (by nlinarith only[hm]))
 have hA:=xH.kj hX (show (0:JU)<q by exact_mod_cast hq)
  xo hρ xv A FA (by
   intro i j hij
   have hh:=xW i.val j.val hij
   rw [hFA i,hFA j]at hh
   exact hh)
  (by intro i;have hh:=hR i.val;rw[hFA i]at hh;exact hh)
  (by
   intro i j hij
   have hh:=xE i.val j.val (Nl.ne hij)
   rw [hFA i,hFA j]at hh
   exact hh)
 have FZ:(∑i:C,(FC i).mass)=∑i∈C,(F i).mass:=by
  rw[<-LY C (λi=>(F i).mass)]
  apply Ks rfl
  intro i hi
  rw [hFC i]
  rfl
 have Bs:(∑i:A,(FA i).mass)=∑i∈A,(F i).mass:=by
  rw[<-LY A (λi=>(F i).mass)]
  apply Ks rfl
  intro i hi
  rw [hFA i]
  rfl
 rw[FZ]at hC
 rw [Bs]at hA
 have hCn:0<=∑i∈C,(F i).mass:=KW (λi _=>vZ (F i))
 have CF:(q:JU)/8192<=(q:JU)/4:=by
  have hh:(0:JU)<=q:=Km _
  linarith
 have hC':=(Kb CF hCn).trans hC
 have he:(∑i∈A,(F i).mass)+(∑i∈C,(F i).mass)=∑i:S,(F i).mass:=
  sum_sdiff (Mo C)
 rw[<-he,TU]
 linarith only[hA,hC']
end aR
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom Thin.Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
namespace aR
lemma vT {q:ℕ} (hq:0<q) (hk:G.aC q)
  (hX:∀v,binary (X v)) (xo:H.ak G q)
  {ρ s:JU} (hρ:0<ρ) (xv:ρ<=1/1536) (hs:0<s)
  {R:ℕ} (hR:0<R) (yC:Kv 2 (24/(ρ*s^2))<R)
  (S:JT ℤ) (F:S ->aR H G X (6144/q))
  (yU:∀i:S,s*2^(i.val:JU)<=(F i).radius)
  (Ej:∀i:S,(F i).upper<=24*2^(i.val:JU)/s)
  (xy:∀i,(F i).wJ ρ)
  (xE:∀i j:S,i≠j ->Kr (F i).bd (F j).bd):
  ((q:JU)/8192)*(∑i,(F i).mass)<=
   2*R*(∑e:Kf m,af (X (G.left e)) (X (G.right e))):=by
 let residue:ℤ ->Kf R:=λi=>⟨(i%R).toNat,by
  have hn:=TZ i (show (R:ℤ)≠0 by omega)
  have hh:=Int.emod_lt_of_pos i (show (0:ℤ)<R by omega)
  omega⟩
 let C:Kf R ->JT S:=λr=>Ka.filter (λi=>residue i.val=r)
 have hbound:∀r:Kf R,((q:JU)/8192)*(∑i∈C r,(F i).mass)<=
   2*∑e:Kf m,af (X (G.left e)) (X (G.right e)):=by
  intro r
  have hh:=vW hq hk hX xo hρ xv (C r) (λi=>F i.val) (by
   intro i j hij
   have hi:=(JW.mp i.property).2
   have hj:=(JW.mp j.property).2
   have EE:j.val.val%R=i.val.val%R:=by
    have he:=KD Fin.val (hj.trans hi.symm)
    dsimp [residue]at he
    have hn1:=TZ i.val.val (show (R:ℤ)≠0 by omega)
    have hn2:=TZ j.val.val (show (R:ℤ)≠0 by omega)
    omega
   have xI:=xK.rA hs hρ yC
    (xK.sK hR hij EE)
   exact (Ej j.val).trans (xI.le.trans (by simpa only[Lq] using JX (yU i.val) hρ.le)))
   (λi=>xy i.val)
   (λi j hij=>xE i.val j.val (Nl.ne hij))
  rw[<-LY (C r) (λi=>(F i).mass)]
  exact hh
 have hh:=Kq (s:=Ka) (λr (_:r∈Ka)=>hbound r)
 rw [<-Lh]at hh
 have he:(∑r:Kf R,∑i∈C r,(F i).mass)=∑i:S,(F i).mass:=by
  exact PX (λ_ _=>Ki _) (λi=>(F i).mass)
 rw[he]at hh
 simpa only[LG,Mf,Ld,LL,Lq,Rt] using hh
end aR
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom Thin.Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
lemma uc (T:JT (JT (Kf n))) (F:JT (Kf n) ->JT (Kf m))
  (Y:Kf n ->KI JU (Kf m))
  (DB:T.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka)
  (hF:∀t∈T,F t⊆H.ab G t) (hFn:∀t∈T,(F t).Nonempty)
  {α γ ε c₁ c₂:JU} (hα:0<α) (hγ:0<γ)
  (he:0<ε) (he1:ε<1/3) (yA:0<c₁) (yP:0<c₂)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.left e)-Y (G.right e)).ofLp e)
  (yf:∀t∈T,∀e∈F t,c₁<=((Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (xN:∀t∈T,∀e∈F t,((Y (G.left e)-Y (G.right e)).ofLp e)^2<=4*c₁)
  (AO:∀t∈T,∀e∈F t,c₂/4<=af (X (G.left e)) (X (G.right e)))
  (Ac:∀t∈T,∀e∈F t,af (X (G.left e)) (X (G.right e))<=c₂)
  (ya:∀t∈T,α*((H.ab G t).card:JU)*
   (∑e∈H.ab G t,af (X (G.left e)) (X (G.right e)))<=
   (∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (zs:∀t∈T,γ*(∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2<=
   (∑e∈F t,(Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (xF:(α*γ/32)^ε<=1/(1728*(1024/ε^2)))
  {q:ℕ} {ρ:JU}
  (xR:(6144:JU)/q<=(α*γ/32)^(1+2*ε))
  (xy:∀t∈T,(q:JU)*ρ*((G.cut Ka t).card:JU)<=(H.ab G t).card):
  let s:=α*γ/32
  let R:=∑t∈T,(∑e∈F t,(Y (G.left e)-Y (G.right e)).ofLp e)^2/
   ((H.ab G t).card:JU)
  ∃B:aR H G X (6144/q),B.bd⊆T∧B.wJ ρ∧
   s*c₁<=B.radius∧B.upper<=12*c₁/s∧s^ε*R/(6912*(1024/ε^2))<=B.mass:=by
 obtain hC| hA:=pI T F Y DB hT xp hF hFn hα hγ he he1 yA yP
  xA xx yf xN AO Ac ya zs xF
 ·obtain ⟨δ,Δ,B,hl,hu,hg⟩:=hC
  exact ⟨.inl ⟨δ,Δ,B⟩,OP _,trivial,hl,hu,hg⟩
 ·obtain ⟨B,hBT,hl,hu,hg⟩:=hA
  refine ⟨.inr (B.weaken xR),hBT,?_,hl,hu,hg⟩
  intro i
  apply xy
  apply hBT
  exact Ko.mpr ⟨i,Ki _,rfl⟩
end Thin.MG.Hier
namespace Thin.MG.Hier
open Finset Thin.Geom Thin.Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
lemma lb {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q)
  (T:JT (JT (Kf n))) (F:JT (Kf n) ->JT (Kf m))
  (idx:JT (Kf n) ->ℤ) (off:JT (Kf n) ->Kf L)
  (Y:Kf n ->KI JU (Kf m))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka)
  (hF:∀t∈T,F t⊆H.ab G t) (hFn:∀t∈T,(F t).Nonempty)
  {α γ ε ρ:JU} (hα:0<α) (hγ:0<γ) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.left e)-Y (G.right e)).ofLp e)
  (yf:∀t∈T,∀e∈F t,2^(idx t:JU)<=((Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (xN:∀t∈T,∀e∈F t,((Y (G.left e)-Y (G.right e)).ofLp e)^2<=4*2^(idx t:JU))
  (AO:∀t∈T,∀e∈F t,2^((idx t:JU)+(off t).val)<=af (X (G.left e)) (X (G.right e)))
  (Ac:∀t∈T,∀e∈F t,af (X (G.left e)) (X (G.right e))<=4*2^((idx t:JU)+(off t).val))
  (ya:∀t∈T,α*((H.ab G t).card:JU)*
   (∑e∈H.ab G t,af (X (G.left e)) (X (G.right e)))<=
   (∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (zs:∀t∈T,γ*(∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2<=
   (∑e∈F t,(Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (xF:(α*γ/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:JU)/q<=(α*γ/32)^(1+2*ε))
  (xy:∀t∈T,(q:JU)*ρ*((G.cut Ka t).card:JU)<=(H.ab G t).card)
  (yC:Kv 2 (24/(ρ*(α*γ/32)^2))<R):
  let s:=α*γ/32
  let W:=∑t∈T,(∑e∈F t,(Y (G.left e)-Y (G.right e)).ofLp e)^2/
   ((H.ab G t).card:JU)
  ((q:JU)/8192)*(s^ε/(6912*(1024/ε^2)))*(W/(L:JU))<=
   2*R*(∑e:Kf m,af (X (G.left e)) (X (G.right e))):=by
 let:NeZero L:=⟨VF hL⟩
 let s:=α*γ/32
 let w:JT (Kf n) ->JU:=λt=>
  (∑e∈F t,(Y (G.left e)-Y (G.right e)).ofLp e)^2/((H.ab G t).card:JU)
 let c:=s^ε/(6912*(1024/ε^2))
 have hs:0<s:=by dsimp[s];positivity
 have hc:0<=c:=by dsimp[c];positivity
 obtain ⟨choice,zC⟩:=xK.uC T idx off w
 simp only[Ld]at zC
 let U:=T.filter (λt=>off t=choice (idx t))
 let S:=U.image idx
 let B:S ->JT (JT (Kf n)):=λi=>U.filter (λt=>idx t=i.val)
 have hBT:∀i:S,B i⊆T:=λi=>(KE _ _).trans (KE _ _)
 have hBn:∀i:S,(B i).Nonempty:=by
  intro i
  obtain ⟨t,ht,heq⟩:=Ko.mp i.property
  exact ⟨t,JW.mpr ⟨ht,heq⟩⟩
 have hi:∀i:S,∀t∈B i,idx t=i.val:=λi t ht=>(JW.mp ht).2
 have Df:∀i:S,∀t∈B i,off t=choice i.val:=by
  intro i t ht
  have hh:=(JW.mp (JW.mp ht).1).2
  change off t=choice (idx t)at hh
  rw [hi i t ht]at hh
  exact hh
 have hex:∀i:S,∃P:aR H G X (6144/q),
   P.bd⊆B i∧P.wJ ρ∧s*2^(i.val:JU)<=P.radius∧
   P.upper<=12*2^(i.val:JU)/s∧c*(∑t∈B i,w t)<=P.mass:=by
  intro i
  have hp1:(0:JU)<2^(i.val:JU):=KC (by norm_num) _
  have hp2:(0:JU)<4*2^((i.val:JU)+(choice i.val).val):=by positivity
  obtain ⟨P,hP⟩:=uc (B i) F Y (hBn i) ((hBT i).trans hT)
   (λt ht=>xp t (hBT i ht)) (λt ht=>hF t (hBT i ht))
   (λt ht=>hFn t (hBT i ht)) hα hγ he he1 hp1 hp2 xA xx
   (by intro t ht e he;simpa only[hi i t ht] using yf t (hBT i ht) e he)
   (by intro t ht e he;simpa only[hi i t ht] using xN t (hBT i ht) e he)
   (by
    intro t ht e he
    have hh:=AO t (hBT i ht) e he
    rw [hi i t ht,Df i t ht]at hh
    simpa only[TV _ (by norm_num:(4:JU)≠0)] using hh)
   (by intro t ht e he;simpa only[hi i t ht,Df i t ht] using Ac t (hBT i ht) e he)
   (λt ht=>ya t (hBT i ht)) (λt ht=>zs t (hBT i ht)) xF xR
   (λt ht=>xy t (hBT i ht))
  refine ⟨P,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2.1,?_⟩
  simpa only[c,w,NW] using hP.2.2.2.2
 let P:S ->aR H G X (6144/q):=λi=>Ox (hex i)
 have hP:=λi=>Ni (hex i)
 have hbound:=aR.vT hq hk hX xo hρ xv hs hR yC S P
  (λi=>(hP i).2.2.1)
  (by
   intro i
   apply (hP i).2.2.2.1.trans
   apply LU _ hs.le
   exact Kb (by norm_num:(12:JU)<=24) (Ln (by norm_num) _))
  (λi=>(hP i).2.1)
  (by
   intro i j hij
   apply Kp.mpr
   intro t hti htj
   have he:=(hi i t ((hP i).1 hti)).symm.trans (hi j t ((hP j).1 htj))
   exact hij (MB he))
 have zr:(∑i:S,∑t∈B i,w t)=∑t∈U,w t:=by
  rw[LY S (λi=>∑t∈U.filter (λt=>idx t=i),w t)]
  exact PX (λt ht=>Qn idx ht) w
 have hsum:c*(∑t∈U,w t)<=∑i:S,(P i).mass:=by
  have hh:=Kq (s:=Ka) (λi (_:i∈Ka)=>(hP i).2.2.2.2)
  rw [<-Lh,zr]at hh
  exact hh
 have xO:=(JX zC hc).trans hsum
 have hq0:0<=(q:JU)/8192:=by positivity
 have hh:=(JX xO hq0).trans hbound
 simpa only[Lq] using hh
end Thin.MG.Hier
end OAI
namespace OAI
universe uE uE2 uE3 uE4
open scoped Classical
open Matrix
namespace Thin.xT
open Finset
open scoped Classical
variable {E:Type uE} [JV E]
omit [JV E]in
lemma jy (S:JT E) (a:E ->JU):
  (∑e∈S,a e)^2<=(S.card:JU)*(∑e∈S,(a e)^2):=by
 simpa using Mv S (λ_=>(1:JU)) a
lemma sD (S:JT E) (a d:E ->JU) {α:JU}
  (hα:0<α) (_hα1:α<=1) (hS:S.Nonempty)
  (ha:∀e∈S,0<=a e) (hsq:∀e∈S,(a e)^2<=d e)
  (xB:0<∑e∈S,a e)
  (ya:α*(S.card:JU)*(∑e∈S,d e)<=(∑e∈S,a e)^2):
  let μ:=(∑e∈S,a e)/(S.card:JU)
  ∃R:JT E,R⊆S∧
   (∑e∈S,a e)/2<=∑e∈R,a e∧
   ∀e∈R,μ^2/16<=(a e)^2∧(a e)^2<=d e∧d e<=16*μ^2/α^2:=by
 let M:JU:=S.card
 let A:JU:=∑e∈S,a e
 let μ:=A/M
 have hM:0<M:=by dsimp[M];exact_mod_cast Ly.mpr hS
 have hA:0<A:=xB
 have hμ:0<μ:=Ou hA hM
 have HO:μ*M=A:=MC _ hM.ne'
 have DV:α*(∑e∈S,d e)<=M*μ^2:=by
  apply (Lr hM).mp
  change α*M*(∑e∈S,d e)<=A^2 at ya
  nlinarith [LW (μ*M-A)]
 let L:=S.filter (λe=>a e<μ/4)
 let H:=S.filter (λe=>16*μ^2/α^2<d e)
 let R:=S\(L∪H)
 have hd:∀e∈S,0<=d e:=λe he=>(LW _).trans (hsq e he)
 have Jr:(∑e∈L,a e)<=A/4:=by
  calc
   _<=∑_e∈L,μ/4:=Kq (λe he=>(JW.mp he).2.le)
   _=(L.card:JU)*μ/4:=by simp;ring
   _<=M*μ/4:=by
    have hh:(L.card:JU)<=M:=by
     change (L.card:JU)<=(S.card:JU)
     exact_mod_cast KG (show L⊆S from KE _ _)
    nlinarith
   _=A/4:=by rw[LQ M,HO]
 have Fq:(H.card:JU)*(16*μ^2/α^2)<=∑e∈S,d e:=by
  calc
   _=∑_e∈H,16*μ^2/α^2:=by simp
   _<=∑e∈H,d e:=Kq (λe he=>(JW.mp he).2.le)
   _<=∑e∈S,d e:=KY (KE _ _) (λe he _=>hd e he)
 have Fr:(H.card:JU)<=α*M/16:=by
  have hc:=JX Fq hα.le
  have Jw:0<μ^2:=Nw hμ
  have heq:α*(H.card:JU)*(16*μ^2/α^2)=(H.card:JU)*16*μ^2/α:=by field_simp
  have hh:(H.card:JU)*16*μ^2/α<=M*μ^2:=by
   calc
    _=α*((H.card:JU)*(16*μ^2/α^2)):=by rw[<-Lq,heq]
    _<=α*(∑e∈S,d e):=hc
    _<=M*μ^2:=DV
  have hh':=(KS hα).mp hh
  nlinarith
 have JQ:(∑e∈H,a e)^2<=(A/4)^2:=by
  have hcs:=jy H a
  have hs:∑e∈H,(a e)^2<=∑e∈S,d e:=
   (Kq (λe he=>hsq e (JW.mp he).1)).trans
    (KY (KE _ _) (λe he _=>hd e he))
  have hD0:0<=∑e∈S,d e:=KW hd
  have hh:=Kb Fr hD0
  have hh':=JX hs (Km H.card:(0:JU)<=_)
  have hb:=JX DV hM.le
  nlinarith [LW (μ*M-A)]
 have Js:(∑e∈H,a e)<=A/4:=by nlinarith[KW (s:=H) (λe he=>ha e (JW.mp he).1)]
 have hU:L∪H⊆S:=RT (KE _ _) (KE _ _)
 have hsum:∑e∈S,a e=(∑e∈R,a e)+(∑e∈L∪H,a e):=(sum_sdiff hU).symm
 have hUH:∑e∈L∪H,a e<=(∑e∈L,a e)+(∑e∈H,a e):=by
  have he:=sum_union_inter (s₁:=L) (s₂:=H) (f:=a)
  have hi:0<=∑e∈L∩H,a e:=KW (λe he=>ha e (hU (MV _ (KH.mp he).1)))
  linarith
 refine ⟨R,Lw,?_,?_⟩
 ·change A/2<=_
  change A=_ at hsum
  linarith
 ·intro e he
  obtain ⟨heS,heU⟩:=KA.mp he
  have hle:μ/4<=a e:=Lz (λhh=>heU (MV _ (JW.mpr ⟨heS,hh⟩)))
  have hde:d e<=16*μ^2/α^2:=Lz (λhh=>heU (NH _ (JW.mpr ⟨heS,hh⟩)))
  exact ⟨by change μ^2/16<=_;nlinarith[ha e heS],hsq e heS,hde⟩
end Thin.xT
namespace Thin.xT
open Finset
open scoped Classical
variable {E:Type uE2} [JV E]
def dF (L x:JU):ℕ:=⌊Kv 2 (x/L)⌋₊
lemma mq {L x:JU} (hL:0<L) (hx:L<=x):
  (2:JU)^(dF L x:JU)*L<=x∧
   x<2*((2:JU)^(dF L x:JU)*L):=by
 have xy:1<=x/L:=(Li hL).mpr (by simpa)
 have hp:0<x/L:=Lm Qu xy
 have hg:0<=Kv 2 (x/L):=Ri (by norm_num) xy
 constructor
 ·exact (Li hL).mp ((Td (by norm_num) hp).mp (RU hg))
 ·have hh:=(PZ (by norm_num) hp).mp (Um (Kv 2 (x/L)))
  rw [LN (by norm_num),Rp]at hh
  have hh':=(Rs hL).mp hh
  dsimp [dF]
  nlinarith
lemma nT {L U x:JU} {J:ℕ} (hL:0<L) (hx:L<=x) (hU:x<=U)
  (hJ:Kv 2 (U/L)<J):dF L x<J:=by
 have hr:1<=x/L:=(Li hL).mpr (by simpa)
 apply (Nat.floor_lt (Ri (by norm_num) hr)).mpr
 exact (Qs (by norm_num) (Lm Qu hr)
  ((Sa hL).mpr hU)).trans_lt hJ
lemma jN {L x y:JU} (hL:0<L) (hx:L<=x) (hy:L<=y)
  (heq:dF L x=dF L y):x<2*y:=by
 have hh:=(mq hL hx).2
 rw [heq]at hh
 exact hh.trans_le (JX (mq hL hy).1 (by norm_num))
omit [JV E]in
lemma wa (R:JT E) (a b w:E ->JU) {L U:JU} {J:ℕ}
  (hL:0<L) (hJ:0<J) (hj:Kv 2 (U/L)<J)
  (ha:∀e∈R,L<=a e∧a e<=U) (hb:∀e∈R,L<=b e∧b e<=U)
  (xB:0<∑e∈R,w e):
  ∃B:JT E,B.Nonempty∧B⊆R∧
   (∑e∈R,w e)/(J:JU)^2<=∑e∈B,w e∧
   ∀e∈B,∀f∈B,a e<2*a f∧b e<2*b f:=by
 let f:=λe=>(dF L (a e),dF L (b e))
 let T:=(Sl J)×ˢ(Sl J)
 have hT:T.Nonempty:=⟨(0,0),RR.mpr ⟨PL.mpr hJ,PL.mpr hJ⟩⟩
 have hf:∀e∈R,f e∈T:=by
  intro e he
  exact RR.mpr ⟨PL.mpr (nT hL (ha e he).1 (ha e he).2 hj),
   PL.mpr (nT hL (hb e he).1 (hb e he).2 hj)⟩
 have hJ0:(0:JU)<J:=by exact_mod_cast hJ
 obtain ⟨i,hi,xO⟩:=On (w:=w) hf hT
  (b:=(∑e∈R,w e)/(J:JU)^2) (by
   have hh:(T.card:JU)=(J:JU)^2:=by simp[T,Sc]
   rw [LL,hh,VQ _ (QQ (Nw hJ0))])
 refine ⟨R.filter (λe=>f e=i),?_,KE _ _,xO,?_⟩
 ·apply Ly.mp
  by_contra hh
  have he:(R.filter (λe=>f e=i))=∅:=Vv.mp (by omega)
  rw [he,Sd]at xO
  exact (VS (Ou xB (Nw hJ0))) xO
 ·intro e he g hg
  obtain ⟨he,hfe⟩:=JW.mp he
  obtain ⟨hg,hfg⟩:=JW.mp hg
  have heq:=hfe.trans hfg.symm
  exact ⟨jN hL (ha e he).1 (ha g hg).1 (KD Prod.fst heq),
   jN hL (hb e he).1 (hb g hg).1 (KD Prod.snd heq)⟩
end Thin.xT
namespace Thin.xT
open Finset
open scoped Classical
variable {E:Type uE3} [JV E]
lemma pH (S:JT E) (a d:E ->JU) {α:JU}
  (hα:0<α) (zl:α<=1) (hS:S.Nonempty)
  (ha:∀e∈S,0<=a e) (hsq:∀e∈S,(a e)^2<=d e)
  (xB:0<∑e∈S,a e)
  (ya:α*(S.card:JU)*(∑e∈S,d e)<=(∑e∈S,a e)^2):
  let J:=1+⌈Kv 2 (256/α^2)⌉₊
  ∃B:JT E,B.Nonempty∧B⊆S∧
   (∑e∈S,a e)^2/(4*(J:JU)^4)<=(∑e∈B,a e)^2∧
   (∀e∈B,0<(a e)^2)∧
   ∀e∈B,∀f∈B,(a e)^2<2*(a f)^2∧d e<2*d f:=by
 let J:=1+⌈Kv 2 (256/α^2)⌉₊
 let A:=∑e∈S,a e
 let μ:=A/(S.card:JU)
 have hM:(0:JU)<S.card:=by exact_mod_cast Ly.mpr hS
 have hμ:0<μ:=Ou xB hM
 obtain ⟨R,hRS,Ho,hR⟩:=sD S a d hα zl hS ha hsq xB ya
 have Hp:0<∑e∈R,a e:=by linarith
 have hJ:0<J:=by dsimp[J];omega
 have hJr:(0:JU)<J:=by exact_mod_cast hJ
 have hj:Kv 2 ((16*μ^2/α^2)/(μ^2/16))<J:=by
  have he:(16*μ^2/α^2)/(μ^2/16)=256/α^2:=by field_simp;ring
  rw [he]
  have hh:=Wn (Kv 2 (256/α^2))
  dsimp [J]
  push_cast
  linarith
 obtain ⟨B,hB,hBR,xO,xy⟩:=wa R (λe=>(a e)^2) d a
  (show 0<μ^2/16 by positivity) hJ hj
  (λe he=>⟨(hR e he).1,(hR e he).2.1.trans (hR e he).2.2⟩)
  (λe he=>⟨(hR e he).1.trans (hR e he).2.1,(hR e he).2.2⟩) Hp
 refine ⟨B,hB,hBR.trans hRS,?_,?_,xy⟩
 ·change A^2/(4*(J:JU)^4)<=_
  have hbound:A/(2*(J:JU)^2)<=∑e∈B,a e:=by
   have hh:=LU Ho (LW (J:JU))
   have he:(A/2)/(J:JU)^2=A/(2*(J:JU)^2):=by ring
   change (A/2)/(J:JU)^2<=_ at hh
   rw [he]at hh
   exact hh.trans xO
  have hA:0<A:=xB
  have Dg:0<=A/(2*(J:JU)^2):=by positivity
  have hh:=KU Dg hbound 2
  have he:(A/(2*(J:JU)^2))^2=A^2/(4*(J:JU)^4):=by ring
  rw [he]at hh
  exact hh
 ·intro e he
  exact Lm (by positivity:0<μ^2/16) (hR e (hBR he)).1
end Thin.xT
namespace Thin.xT
open Finset
open scoped Classical
variable {E:Type uE4} [JV E]
lemma uF (O:JT E) (a d:E ->JU) {α:JU}
  (hα:0<α) (zl:α<=1) (hO:O.Nonempty)
  (ha:∀e∈O,0<=a e) (hsq:∀e∈O,(a e)^2<=d e)
  (xB:0<∑e∈O,a e)
  (ya:α*(O.card:JU)*(∑e∈O,d e)<=(∑e∈O,a e)^2)
  {L:ℕ} (hL:Kv 2 (16/(α*(1/(4*((1+⌈Kv 2 (256/α^2)⌉₊:ℕ):JU)^4))))+1<L):
  let J:=1+⌈Kv 2 (256/α^2)⌉₊
  let γ:=1/(4*(J:JU)^4)
  ∃B:JT E,∃idx:ℤ,∃off:Kf L,
   B.Nonempty∧B⊆O∧γ*(∑e∈O,a e)^2<=(∑e∈B,a e)^2∧
   (∀e∈B,2^(idx:JU)<=(a e)^2)∧
   (∀e∈B,(a e)^2<=4*2^(idx:JU))∧
   (∀e∈B,2^((idx:JU)+off.val)<=d e)∧
   (∀e∈B,d e<=4*2^((idx:JU)+off.val)):=by
 let J:=1+⌈Kv 2 (256/α^2)⌉₊
 let γ:=1/(4*(J:JU)^4)
 have hJ:(0:JU)<J:=by dsimp[J];positivity
 have hγ:0<γ:=by dsimp[γ];positivity
 obtain ⟨B,hBn,hBO,xO,CK,xy⟩:=pH O a d hα zl hO ha hsq xB ya
 obtain ⟨CR,Ct,Bw⟩:=Tn B (λe=>(a e)^2) hBn
 obtain ⟨f₀,hf₀,Bv⟩:=Tn B d hBn
 let c₁:=(a CR)^2
 let c₂:=d f₀
 have yA:0<c₁:=CK CR Ct
 have AR:c₁<=c₂:=(Bw f₀ hf₀).trans (hsq f₀ (hBO hf₀))
 have yP:0<c₂:=yA.trans_le AR
 have zs:γ*(∑e∈O,a e)^2<=(∑e∈B,a e)^2:=by
  simpa only[γ,WK,inv_mul_eq_div] using xO
 have Dj:∀e∈B,(a e)^2<=4*c₁:=by
  intro e he
  have hh:=(xy e he CR Ct).1.le
  dsimp [c₁]
  nlinarith only[hh,LW (a CR)]
 have Ci:∀e∈B,c₂/4<=d e:=by
  intro e he
  have hh:c₂<=d e:=Bv e he
  linarith only[hh,yP]
 have EZ:=zd.oY O B a d hBO hBn hα hγ
  (λe he=>(LW (a e)).trans (hsq e he)) Dj Ci ya zs
 have xu:(B.card:JU)<=O.card:=by exact_mod_cast KG hBO
 have Hq:(0:JU)<O.card:=by exact_mod_cast Ly.mpr hO
 have xJ:c₂<=(16/(α*γ))*c₁:=by
  have hm:=JX xu (show 0<=16*c₁ by positivity)
  have hh:α*γ*c₂<=16*c₁:=by
   apply (Lr Hq).mp
   nlinarith only[EZ,hm]
  calc
   c₂<=16*c₁/(α*γ):=(Li (Ow hα hγ)).mpr (by nlinarith only[hh])
   _=(16/(α*γ))*c₁:=by ring
 let i:=⌊Kv 2 c₁⌋
 let j:=⌊Kv 2 c₂⌋
 have Df:=xK.nK yA AR xJ hL
 let o:Kf L:=⟨(j-i).toNat,by dsimp[i,j]at*;omega⟩
 have hj:((j:ℤ):JU)=(i:JU)+(o.val:JU):=by
  have hh:(o.val:ℤ)=j-i:=Int.toNat_of_nonneg Df.1
  have hh':=KD (λx:ℤ=>(x:JU)) hh
  push_cast at hh'
  linarith only[hh']
 have hi:=xK.nL yA
 have hj':=xK.nL yP
 refine ⟨B,i,o,hBn,hBO,zs,?_,?_,?_,?_⟩
 ·intro e he
  exact hi.1.trans (Bw e he)
 ·intro e he
  have hh:=(xy e he CR Ct).1
  have hh':(a e)^2<2*c₁:=hh
  have hhi:c₁<2*2^(i:JU):=hi.2
  nlinarith only[hh',hhi]
 ·intro e he
  rw [<-hj]
  exact hj'.1.trans (Bv e he)
 ·intro e he
  rw [<-hj]
  have hh:=(xy e he f₀ hf₀).2
  have hh':d e<2*c₂:=hh
  have hjj:c₂<2*2^(j:JU):=hj'.2
  nlinarith only[hh',hjj]
end Thin.xT
namespace Thin.MG.Hier
open Finset Thin.Geom Thin.Geom.Shell
open scoped Classical
variable {n m h:ℕ} {H:Hier n} {G:MG n m}
 {X:Kf n ->Kf h ->JU}
def bm (α:JU):ℕ:=1+⌈Kv 2 (256/α^2)⌉₊
def au (α:JU):JU:=1/(4*(bm α:JU)^4)
lemma dH (α:JU):0<au α:=by
 dsimp[au,bm]
 positivity
lemma tW (Y:Kf n ->KI JU (Kf m))
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v)) (e:Kf m):
  ((Y (G.left e)-Y (G.right e)).ofLp e)^2<=af (X (G.left e)) (X (G.right e)):=by
 have hh:=KU (LK _) (PiLp.norm_apply_le (Y (G.left e)-Y (G.right e)) e) 2
 have he:((Y (G.left e)-Y (G.right e)).ofLp e)^2<=‖Y (G.left e)-Y (G.right e)‖^2:=by
  simpa only[NQ,WV] using hh
 exact he.trans (xA _ _)
lemma pw {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q)
  (T:JT (JT (Kf n))) (Y:Kf n ->KI JU (Kf m))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠Ka)
  {α ε ρ:JU} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.left e)-Y (G.right e)).ofLp e)
  (xB:∀t∈T,0<∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)
  (ya:∀t∈T,α*((H.ab G t).card:JU)*
   (∑e∈H.ab G t,af (X (G.left e)) (X (G.right e)))<=
   (∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:JU)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈T,(q:JU)*ρ*((G.cut Ka t).card:JU)<=(H.ab G t).card)
  (zL:Kv 2 (16/(α*au α))+1<L)
  (zK:Kv 2 (24/(ρ*(α*au α/32)^2))<R):
  let γ:=au α
  let s:=α*γ/32
  let N:=∑t∈T,(∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2/
   ((H.ab G t).card:JU)
  ((q:JU)/8192)*(s^ε/(6912*(1024/ε^2)))*(γ*N/(L:JU))<=
   2*R*(∑e:Kf m,af (X (G.left e)) (X (G.right e))):=by
 let γ:=au α
 let s:=α*γ/32
 let a:Kf m ->JU:=λe=>(Y (G.left e)-Y (G.right e)).ofLp e
 let d:Kf m ->JU:=λe=>af (X (G.left e)) (X (G.right e))
 let O:=H.ab G
 have hγ:0<γ:=dH α
 have hs:0<s:=by dsimp[s];positivity
 have hex:∀t:JT (Kf n),∃B:JT (Kf m),∃i:ℤ,∃o:Kf L,
   t∈T ->B.Nonempty∧B⊆O t∧γ*(∑e∈O t,a e)^2<=(∑e∈B,a e)^2∧
   (∀e∈B,2^(i:JU)<=(a e)^2)∧
   (∀e∈B,(a e)^2<=4*2^(i:JU))∧
   (∀e∈B,2^((i:JU)+o.val)<=d e)∧
   (∀e∈B,d e<=4*2^((i:JU)+o.val)):=by
  intro t
  by_cases ht:t∈T
  ·have hOn:(O t).Nonempty:=by
    by_contra hh
    have heq:O t=∅:=MU.mp hh
    have hp:=xB t ht
    change 0<∑e∈O t,a e at hp
    simp only[heq,Sd,VM]at hp
   obtain ⟨B,i,o,hB⟩:=xT.uF (O t) a d hα zl hOn
    (λe _=>xx e) (λe _=>tW Y xA e) (xB t ht) (ya t ht) zL
   exact ⟨B,i,o,λ_=>hB⟩
  ·exact ⟨∅,0,⟨0,hL⟩,λhh=>(ht hh).elim⟩
 choose F idx off hf using hex
 have hh:=lb hq hL hR hk hX xo T F idx off Y hT xp
  (λt ht=>(hf t ht).2.1) (λt ht=>(hf t ht).1) hα hγ he he1 hρ xv
  xA xx (λt ht=>(hf t ht).2.2.2.1)
  (λt ht=>(hf t ht).2.2.2.2.1) (λt ht=>(hf t ht).2.2.2.2.2.1)
  (λt ht=>(hf t ht).2.2.2.2.2.2) ya (λt ht=>(hf t ht).2.2.1)
  xF xR xy zK
 have hsum:γ*(∑t∈T,(∑e∈O t,a e)^2/((O t).card:JU))<=
   ∑t∈T,(∑e∈F t,a e)^2/((O t).card:JU):=by
  rw[Lh]
  apply Kq
  intro t ht
  rw [<-Oq]
  exact LU (hf t ht).2.2.1 (Km _)
 have xO:=LU hsum (Km L:(0:JU)<=L)
 have hc:0<=((q:JU)/8192)*(s^ε/(6912*(1024/ε^2))):=by positivity
 exact (JX xO hc).trans hh
lemma mw (M:JT (JT (Kf n)))
  (hM:M⊆H.nodes) (xp:∀t∈M,t≠Ka)
  (d:Kf m ->JU) (hd:∀e,0<=d e):
  (∑t∈M,∑e∈H.ab G t,d e)<=2*∑e,d e:=by
 have heq:(∑t∈M,∑e∈H.ab G t,d e)=
   ∑e,((M.filter (λt=>e∈H.ab G t)).card:JU)*d e:=by
  calc
   _=∑t∈M,∑e:Kf m,if e∈H.ab G t then d e else 0:=by
    apply Ks rfl
    intro t ht
    rw [<-LP]
    simp
   _=∑e:Kf m,∑t∈M,if e∈H.ab G t then d e else 0:=NA
   _=_:=by
    apply Ks rfl
    intro e he
    rw [<-LP,LG,LL]
 rw[heq,Lh]
 apply Kq
 intro e _
 apply Kb _ (hd e)
 exact_mod_cast H.dZ G M hM xp e
lemma jE {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q)
  (M:JT (JT (Kf n))) (Y:Kf n ->KI JU (Kf m))
  (hM:M⊆H.nodes) (xp:∀t∈M,t≠Ka)
  {α ε ρ:JU} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.left e)-Y (G.right e)).ofLp e)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:JU)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈M,(q:JU)*ρ*((G.cut Ka t).card:JU)<=(H.ab G t).card)
  (zL:Kv 2 (16/(α*au α))+1<L)
  (zK:Kv 2 (24/(ρ*(α*au α/32)^2))<R):
  let γ:=au α
  let s:=α*γ/32
  (∑t∈M,(∑e∈H.ab G t,(Y (G.left e)-Y (G.right e)).ofLp e)^2/
   ((H.ab G t).card:JU))<=
   (2*α+2*(R:JU)*(L:JU)/(((q:JU)/8192)*(s^ε/(6912*(1024/ε^2)))*γ))*
    (∑e:Kf m,af (X (G.left e)) (X (G.right e))):=by
 let O:=H.ab G
 let a:Kf m ->JU:=λe=>(Y (G.left e)-Y (G.right e)).ofLp e
 let d:Kf m ->JU:=λe=>af (X (G.left e)) (X (G.right e))
 let N:JT (Kf n) ->JU:=λt=>(∑e∈O t,a e)^2/((O t).card:JU)
 let T:=M.filter (λt=>0<∑e∈O t,a e∧
  α*((O t).card:JU)*(∑e∈O t,d e)<=(∑e∈O t,a e)^2)
 have hTM:T⊆M:=KE _ _
 have yM:∀t∈M\T,N t<=α*∑e∈O t,d e:=by
  intro t ht
  have htM:=(KA.mp ht).1
  have htT:=(KA.mp ht).2
  have hd:0<=α*∑e∈O t,d e:=KO hα.le (KW (λe _=>dR _ _))
  by_cases hp:0<∑e∈O t,a e
  ·have hn:¬α*((O t).card:JU)*(∑e∈O t,d e)<=(∑e∈O t,a e)^2:=by
    intro hh;exact htT (JW.mpr ⟨htM,hp,hh⟩)
   have hc:0<((O t).card:JU):=by
    by_contra h
    have hz:(O t).card=0:=by exact_mod_cast LA (Lz h) (Km _)
    have hz':O t=∅:=Vv.mp hz
    simp [hz']at hp
   apply (KS hc).mpr
   nlinarith only[Mm hn]
  ·have hz:∑e∈O t,a e=0:=LA (Lz hp) (KW (λe _=>xx e))
   simpa [N,hz] using hd
 have hg:(∑t∈M\T,N t)<=2*α*∑e,d e:=by
  calc
   (∑t∈M\T,N t)<=∑t∈M\T,α*∑e∈O t,d e:=Kq yM
   _=α*∑t∈M\T,∑e∈O t,d e:=(Lh _ _ _).symm
   _<=α*(2*∑e,d e):=JX
    (mw (M\T) (λ_ ht=>hM (KA.mp ht).1)
     (λt ht=>xp t (KA.mp ht).1) d (λ_=>dR _ _)) hα.le
   _=2*α*∑e,d e:=by ring
 have hb:=pw hq hL hR hk hX xo T Y (hTM.trans hM)
  (λt ht=>xp t (hTM ht)) hα zl he he1 hρ xv xA xx
  (λt ht=>(JW.mp ht).2.1) (λt ht=>(JW.mp ht).2.2)
  xF xR (λt ht=>xy t (hTM ht)) zL zK
 let γ:=au α
 let s:=α*γ/32
 let c:=((q:JU)/8192)*(s^ε/(6912*(1024/ε^2)))*γ
 have hγ:0<γ:=dH α
 have hs:0<s:=by dsimp[s];positivity
 have hc:0<c:=by dsimp[c];positivity
 have hL':0<(L:JU):=LR.mpr hL
 have hb':(∑t∈T,N t)<=(2*(R:JU)*(L:JU)/c)*(∑e,d e):=by
  rw[NW]
  apply (Li hc).mpr
  have hh:=(KS hL').mp (show c*(∑t∈T,N t)/L<=2*(R:JU)*∑e,d e by
   convert hb using 1;dsimp[c,N,γ,s,O,a,d];ring)
  nlinarith only[hh]
 change (∑t∈M,N t)<=(2*α+2*(R:JU)*(L:JU)/c)*(∑e,d e)
 rw [<-sum_sdiff hTM]
 nlinarith only[hg,hb']
end Thin.MG.Hier
end OAI
namespace OAI
universe uE uI uJ uV uI2 uI3 uV2 uW uJ2 uV3 uE2 uT uJ3 uH uI4
namespace Thin.Duality
open Finset
open scoped Classical
variable {E:Type uE} {I:Type uI} [PJ E] [Wb JU E] [Kd I]
def ck (S:PE E) (F:I ->E ->JU):PE (I ->JU):=
 {v| ∃x∈S,∀i,F i x<v i}
omit [PJ E] [Wb JU E]in
lemma kD (S:PE E) (F:I ->E ->JU):
  IsOpen (ck S F):=by
 have he:ck S F=⋃x∈S,⋂i,{v:I ->JU| F i x<v i}:=by
  ext v;simp[ck]
 rw[he]
 exact Xi (λx=>Xi (λ_=>Ty
  (λi=>isOpen_lt La (Rk i))))
omit [Kd I]in
lemma kE (S:PE E) (F:I ->E ->JU)
  (hS:TG JU S) (hF:∀i,Qz JU S (F i)):
  TG JU (ck S F):=by
 intro u hu v hv a b ha hb hab
 obtain ⟨x,hx,hxu⟩:=hu
 obtain ⟨y,hy,hyv⟩:=hv
 refine ⟨a•x+b•y,hS hx hy ha hb hab,?_⟩
 intro i
 have hf:=(hF i).2 hx hy ha hb hab
 change F i (a•x+b•y)<a*u i+b*v i
 change F i (a•x+b•y)<=a*F i x+b*F i y at hf
 have hlt:a*F i x+b*F i y<a*u i+b*v i:=by
  by_cases ha0:a=0
  ·have hb1:b=1:=by linarith
   simpa [ha0,hb1] using hyv i
  ·have CK:0<a:=MX ha (Nv ha0)
   exact add_lt_add_of_lt_of_le (TW (hxu i) CK)
    (JX (hyv i).le hb)
 exact hf.trans_lt hlt
lemma fR (l:(I ->JU)→L[JU] JU) (v:I ->JU):
  l v=∑i,l (Ma i 1)*v i:=by
 have he:v=∑i,v i•Ma i (1:JU):=by
  funext j
  simp [NJ]
 calc
  l v=l (∑i,v i•Ma i (1:JU)):=KD l he
  _=∑i,l (Ma i 1)*v i:=by
   rw[ND]
   apply Ks rfl
   intro i _
   rw [QP]
   simp only[KL,LQ]
lemma pN (S:PE E) (hS:TG JU S) (hne:S.Nonempty)
  (F:I ->E ->JU) (hF:∀i,Qz JU S (F i))
  (yL:¬∃x∈S,∀i,F i x<0):
  ∃w:I ->JU,(∀i,0<=w i)∧(∑i,w i)=1∧
   ∀x∈S,0<=∑i,w i*F i x:=by
 have hzero:(0:I ->JU)∉ck S F:=yL
 obtain ⟨l,hl⟩:=geometric_hahn_banach_point_open (kE S F hS hF)
  (kD S F) hzero
 simp only[TA]at hl
 let w:I ->JU:=λi=>l (Ma i 1)
 obtain ⟨x₀,Au⟩:=hne
 let yi:I ->JU:=λi=>F i x₀+1
 have zW:yi∈ck S F:=⟨x₀,Au,λi=>by dsimp[yi];linarith⟩
 have hlv:0<l yi:=hl yi zW
 have hw:∀i,0<=w i:=by
  intro i
  by_contra hh
  have hi:w i<0:=Mm hh
  let t:=(l yi+1)/(-w i)
  have ht:0<=t:=LV (by linarith only[hlv]) (XH.mpr hi).le
  have hv:yi+t•Ma i 1∈ck S F:=by
   refine ⟨x₀,Au,?_⟩
   intro j
   change F j x₀<yi j+t*((Ma i (1:JU):I ->JU) j)
   have hj:0<=((Ma i (1:JU):I ->JU) j):=by simp[NJ];split_ifs<;>norm_num
   exact (show F j x₀<yi j by dsimp[yi];linarith).trans_le (OY (KO ht hj))
  have hh:=hl _ hv
  rw [QO,QP]at hh
  change 0<l yi+t*w i at hh
  have hid:t*w i=-(l yi+1):=by dsimp[t];field_simp [ne_of_lt hi]
  linarith only[hh,hid]
 let W:=∑i,w i
 have hW:0<W:=by
  have Hm:0<=W:=KW (λi _=>hw i)
  by_contra hh
  have hW0:W=0:=LA (Lz hh) Hm
  have hw0:∀i,w i=0:=λi=>(SC (λi _=>hw i)).mp hW0 i (Ki i)
  rw [fR]at hlv
  have hz:∑i,l (Ma i 1)*yi i=0:=by
   change (∑i,w i*yi i)=0
   simp [hw0]
  linarith only[hlv,hz]
 have hbound:∀x∈S,0<=∑i,w i*F i x:=by
  intro x hx
  apply le_of_forall_pos_lt_add
  intro ε hε
  have BK:0<ε/W:=Ou hε hW
  have hv:(λi=>F i x+ε/W)∈ck S F:=
   ⟨x,hx,λi=>lt_add_of_pos_right _ BK⟩
  have hh:=hl _ hv
  rw [fR]at hh
  change 0<∑i,w i*(F i x+ε/W)at hh
  simp only[TU,KP,<-Ot]at hh
  have heq:W*(ε/W)=ε:=by field_simp
  change 0<(∑i,w i*F i x)+W*(ε/W)at hh
  rwa [heq]at hh
 refine ⟨λi=>w i/W,λi=>LV (hw i) hW.le,?_,?_⟩
 ·rw[<-PW]
  exact Uv hW.ne'
 ·intro x hx
  simp only[NW,<-PW]
  exact LV (hbound x hx) hW.le
variable {J:Type uJ} [Kd J]
lemma pj (S:PE E) (hS:TG JU S)
  (f:I ->E ->JU) (g:J ->E ->JU)
  (hf:∀i,Qz JU S (f i)) (hg:∀j,Qz JU S (g j))
  (Ag:∃x∈S,∀j,g j x<0) (K:JU)
  (yL:¬∃x∈S,(∀i,f i x<K)∧(∀j,g j x<0)):
  ∃lam:I ->JU,∃y:J ->JU,(∀i,0<=lam i)∧(∑i,lam i)=1∧
   (∀j,0<=y j)∧∀x∈S,K<=(∑i,lam i*f i x)+(∑j,y j*g j x):=by
 let F:I⊕J ->E ->JU:=RB (λi x=>f i x-K) g
 have hF:∀i,Qz JU S (F i):=by
  intro i
  cases i with
  | inl i=>
   refine ⟨hS,?_⟩
   intro x hx y hy a b ha hb hab
   have hh:=(hf i).2 hx hy ha hb hab
   change f i (a•x+b•y)-K<=a*(f i x-K)+b*(f i y-K)
   change f i (a•x+b•y)<=a*f i x+b*f i y at hh
   nlinarith only[hh,KD (λz:JU=>z*K) hab]
  | inr j=>exact hg j
 have Go:¬∃x∈S,∀i,F i x<0:=by
  intro ⟨x,hx,h⟩
  apply yL
  exact ⟨x,hx,λi=>sub_neg.mp (h (Rq i)),λj=>h (Rr j)⟩
 obtain ⟨x₀,Au,hg₀⟩:=Ag
 obtain ⟨w,hw,hws,hwb⟩:=pN S hS ⟨x₀,Au⟩ F hF Go
 let p:=∑i,w (Rq i)
 have Gl:0<=p:=KW (λi _=>hw (Rq i))
 have hsum:p+(∑j,w (Rr j))=1:=by simpa only[p,Nx] using hws
 have hp:0<p:=by
  by_contra hh
  have hp0:p=0:=LA (Lz hh) Gl
  have HQ:∀i,w (Rq i)=0:=λi=>
   (SC (λi _=>hw (Rq i))).mp hp0 i (Ki i)
  have AM:0<∑j,w (Rr j):=by linarith only[hsum,hp0]
  obtain ⟨j,hj,AM⟩:=(Ra (λj _=>hw (Rr j))).mp AM
  have GJ:(∑j,w (Rr j)*g j x₀)<0:=by
   apply sum_neg' (λj _=>Ns (hw (Rr j)) (hg₀ j).le)
   exact ⟨j,Ki j,mul_neg_of_pos_of_neg AM (hg₀ j)⟩
  have hh:=hwb x₀ Au
  simp only[Nx,F,RY,RZ,HQ,OE,sum_const_zero,NY]at hh
  linarith only[hh,GJ]
 refine ⟨λi=>w (Rq i)/p,λj=>w (Rr j)/p,
  λi=>LV (hw (Rq i)) hp.le,?_,
  λj=>LV (hw (Rr j)) hp.le,?_⟩
 ·rw[<-PW]
  exact Uv hp.ne'
 ·intro x hx
  have hh:=hwb x hx
  simp only[Nx,F,RY,RZ,Xx,Lf,<-Ot]at hh
  simp only[NW,<-PW,<-WI]
  apply (Li hp).mpr
  change 0<=(∑i,w (Rq i)*f i x)-p*K+(∑j,w (Rr j)*g j x)at hh
  linarith only[hh]
lemma gH (S:PE E) (hS:TG JU S)
  (f:I ->E ->JU) (g:J ->E ->JU)
  (hf:∀i,Qz JU S (f i)) (hg:∀j,Qz JU S (g j))
  (Ag:∃x∈S,∀j,g j x<0) (K:JU)
  (GS:∀lam:I ->JU,∀y:J ->JU,(∀i,0<=lam i) ->(∑i,lam i)=1 ->
   (∀j,0<=y j) ->∃x∈S,(∑i,lam i*f i x)+(∑j,y j*g j x)<K):
  ∃x∈S,(∀i,f i x<K)∧(∀j,g j x<0):=by
 by_contra hh
 obtain ⟨lam,y,yx,AL,hy,hbound⟩:=pj S hS f g hf hg Ag K hh
 obtain ⟨x,hx,Bc⟩:=GS lam y yx AL hy
 exact (not_lt_of_ge (hbound x hx)) Bc
end Thin.Duality
namespace Thin.yb
open Matrix Finset
open scoped Classical MatrixOrder
variable {V:Type uV} [Kd V] [JV V]
omit [JV V]in
lemma tE {D:Ke V V JU} (hD:D.IsHermitian) (x y:V ->JU):
  x⬝ᵥ (D*ᵥ y)=y⬝ᵥ (D*ᵥ x):=by
 have HZ:D.transpose=D:=QE.mp hD
 rw [OK,Lb,<-Sf,HZ]
lemma solve {D:Ke V V JU} (hD:D.PosDef) (b:V ->JU):
  D*ᵥ (D⁻¹*ᵥ b)=b:=by
 rw[OD,ME D ((KM D).mp hD.isUnit),NL]
lemma dD {D:Ke V V JU} (hD:D.PosDef) (b x:V ->JU):
  2*(b⬝ᵥ x)-x⬝ᵥ (D*ᵥ x)<=b⬝ᵥ (D⁻¹*ᵥ b):=by
 let y:=D⁻¹*ᵥ b
 have hDy:D*ᵥ y=b:=solve hD b
 have hs:y⬝ᵥ (D*ᵥ x)=x⬝ᵥ b:=by rw[tE hD.isHermitian,hDy]
 have hh:=hD.posSemidef.dotProduct_mulVec_nonneg (x-y)
 simp only[LJ,mulVec_sub,sub_dotProduct,OH,hDy,hs,
  Lb x b,Lb y b]at hh
 change 2*(b⬝ᵥ x)-x⬝ᵥ (D*ᵥ x)<=b⬝ᵥ y
 linarith only[hh]
lemma jg {D:Ke V V JU} (hD:D.PosDef) (b:V ->JU):
  b⬝ᵥ (D⁻¹*ᵥ b)=2*(b⬝ᵥ (D⁻¹*ᵥ b))-(D⁻¹*ᵥ b)⬝ᵥ (D*ᵥ (D⁻¹*ᵥ b)):=by
 rw[solve hD b,Lb (D⁻¹*ᵥ b) b]
 ring
omit [Kd V] [JV V]in
lemma eO:TG JU {D:Ke V V JU| D.PosDef}:=by
 intro X hX Y hY a b ha hb hab
 by_cases ha0:a=0
 ·have hb1:b=1:=by linarith only[hab,ha0]
  simpa [ha0,hb1] using hY
 ·exact (hX.smul (MX ha (Nv ha0))).add_posSemidef (hY.posSemidef.smul hb)
lemma kn (v:V ->JU):
  Qz JU {D:Ke V V JU| D.PosDef} (λD=>v⬝ᵥ (D⁻¹*ᵥ v)):=by
 refine ⟨eO,?_⟩
 intro X hX Y hY a b ha hb hab
 let D:=a•X+b•Y
 have hD:D.PosDef:=eO hX hY ha hb hab
 let z:=D⁻¹*ᵥ v
 have hXv:=dD hX v z
 have hYv:=dD hY v z
 have hDv:=jg hD v
 have hf:2*(v⬝ᵥ z)-z⬝ᵥ (D*ᵥ z)=
   a*(2*(v⬝ᵥ z)-z⬝ᵥ (X*ᵥ z))+b*(2*(v⬝ᵥ z)-z⬝ᵥ (Y*ᵥ z)):=by
  dsimp[D]
  simp only[add_mulVec,Pa,Uw,MK,KL]
  nlinarith only[KD (λt:JU=>t*(v⬝ᵥ z)) hab]
 change v⬝ᵥ (D⁻¹*ᵥ v)<=a*(v⬝ᵥ (X⁻¹*ᵥ v))+b*(v⬝ᵥ (Y⁻¹*ᵥ v))
 rw [hDv]
 change 2*(v⬝ᵥ z)-z⬝ᵥ (D*ᵥ z)<=_
 rw [hf]
 exact Pb (JX hXv ha) (JX hYv hb)
omit [JV V]in
lemma nV (v:V ->JU) (c:JU):
  Qz JU {D:Ke V V JU| D.PosDef} (λD=>v⬝ᵥ (D*ᵥ v)-c):=by
 refine ⟨eO,?_⟩
 intro X hX Y hY a b ha hb hab
 simp only[add_mulVec,Pa,Uw,MK,KL]
 nlinarith only[KD (λt:JU=>t*c) hab]
lemma sm {A:Ke V V JU} (hA:A.PosDef):(Ky A).PosDef:=by
 apply (Md A).posSemidef.posDef_iff_isUnit.mpr
 apply (WU (by decide:2≠0)).mp
 rw [CFC.sq_sqrt A hA.posSemidef.nonneg]
 exact hA.isUnit
lemma qS {A S:Ke V V JU} (hA:A.PosDef)
  (hSH:S.IsHermitian) (hSU:Qg S):(S*A*S).PosDef:=by
 simpa only[hSH.eq] using hA.conjTranspose_mul_mul_same
  (OL.mpr hSU)
lemma kb {A Z:Ke V V JU} (hA:A.PosDef) (hZ:Z.PosDef):
  ∃D:Ke V V JU,D.PosDef∧
   (A*D⁻¹).trace+(Z*D).trace=
    2*(Ky (Ky Z*A*Ky Z)).trace:=by
 let S:=Ky Z
 have hS:S.PosDef:=sm hZ
 have hSS:S*S=Z:=Mb Z hZ.posSemidef.nonneg
 have hSi:S*S⁻¹=1:=ME _ ((KM _).mp hS.isUnit)
 have hiS:S⁻¹*S=1:=Py _ ((KM _).mp hS.isUnit)
 let C:=S*A*S
 have hC:C.PosDef:=qS hA hS.isHermitian hS.isUnit
 let T:=Ky C
 have hT:T.PosDef:=sm hC
 have hTT:T*T=C:=Mb C hC.posSemidef.nonneg
 have hTi:T*T⁻¹=1:=ME _ ((KM _).mp hT.isUnit)
 let D:=S⁻¹*T*S⁻¹
 have hD:D.PosDef:=qS hT hS.inv.isHermitian hS.inv.isUnit
 have Hx:D⁻¹=S*T⁻¹*S:=by
  apply inv_eq_right_inv
  dsimp [D]
  simp only[Lq,<-Lq S⁻¹ S,hiS,<-Lq T T⁻¹,hTi,ML]
 have Je:A=S⁻¹*(T*T)*S⁻¹:=by
  rw[hTT]
  dsimp [C]
  simp only[Lq,hSi,Mq,<-Lq S⁻¹ S,hiS,ML]
 have htA:(A*D⁻¹).trace=T.trace:=by
  rw[Hx,Je]
  have heq:S⁻¹*(T*T)*S⁻¹*(S*T⁻¹*S)=S⁻¹*T*S:=by
   simp only[Lq,<-Lq S⁻¹ S,hiS,ML]
   simp only[<-Lq T T⁻¹,hTi,ML]
  rw[heq,OT,hSi,ML]
 have htZ:(Z*D).trace=T.trace:=by
  rw[<-hSS]
  dsimp [D]
  have heq:S*S*(S⁻¹*T*S⁻¹)=S*T*S⁻¹:=by
   simp only[Lq,<-Lq S S⁻¹,hSi,ML]
  rw[heq,OT,hiS,ML]
 refine ⟨D,hD,?_⟩
 change (A*D⁻¹).trace+(Z*D).trace=2*T.trace
 rw [htA,htZ]
 ring
open Filter Topology
open scoped Matrix.Norms.L2Operator
lemma pZ {I:Type uI2} {l:XE I} {A:Ke V V JU}
  (hA:A.PosSemidef) {f:I ->Ke V V JU}
  (hf:Lx f l (𝓝 A)) (hfp:∀ᶠi in l,(f i).PosSemidef):
  Lx (λi=>Ky (f i)) l (𝓝 (Ky A)):=by
 apply (CFC.continuousOn_sqrt A hA.nonneg).tendsto.comp
 exact tendsto_nhdsWithin_iff.mpr ⟨hf,hfp.mono (λi hi=>hi.nonneg)⟩
lemma jL {I:Type uI3} {l:XE I} {A Z:Ke V V JU}
  (hA:A.PosSemidef) (hZ:Z.PosSemidef) {f g:I ->Ke V V JU}
  (hf:Lx f l (𝓝 A)) (hg:Lx g l (𝓝 Z))
  (hfp:∀ᶠi in l,(f i).PosSemidef) (hgp:∀ᶠi in l,(g i).PosSemidef):
  Lx (λi=>2*(Ky (Ky (g i)*f i*Ky (g i))).trace) l
   (𝓝 (2*(Ky (Ky Z*A*Ky Z)).trace)):=by
 have hs:=pZ hZ hg hgp
 have hp:(Ky Z*A*Ky Z).PosSemidef:=by
  simpa only[(Md Z).posSemidef.isHermitian.eq] using
   hA.conjTranspose_mul_mul_same (Ky Z)
 have hps:∀ᶠi in l,(Ky (g i)*f i*Ky (g i)).PosSemidef:=by
  filter_upwards [hfp]with i hi
  simpa only[(Md (g i)).posSemidef.isHermitian.eq] using
   hi.conjTranspose_mul_mul_same (Ky (g i))
 have ht:=pZ hp ((hs.mul hf).mul hs) hps
 have htr:=(Qb.matrix_trace.tendsto _).comp ht
 exact htr.const_mul 2
lemma lq {A Z:Ke V V JU} (hA:A.PosSemidef) (hZ:Z.PosSemidef)
  {K:JU} (hK:2*(Ky (Ky Z*A*Ky Z)).trace<K):
  ∃D:Ke V V JU,D.PosDef∧(A*D⁻¹).trace+(Z*D).trace<K:=by
 let f:JU ->Ke V V JU:=λt=>A+t•1
 let g:JU ->Ke V V JU:=λt=>Z+t•1
 have hf:Lx f (𝓝[>] 0) (𝓝 A):=by
  have hc:LD f:=by dsimp[f];fun_prop
  simpa [f] using (hc.continuousAt (x:=0)).tendsto.mono_left Nt
 have hg:Lx g (𝓝[>] 0) (𝓝 Z):=by
  have hc:LD g:=by dsimp[g];fun_prop
  simpa [g] using (hc.continuousAt (x:=0)).tendsto.mono_left Nt
 have xB:∀ᶠt:JU in 𝓝[>] 0,0<t:=Nb
 have hfp:∀t,0<t ->(f t).PosDef:=by
  intro t ht
  simpa [f,RD] using (NB.smul ht).add_posSemidef hA
 have hgp:∀t,0<t ->(g t).PosDef:=by
  intro t ht
  simpa [g,RD] using (NB.smul ht).add_posSemidef hZ
 have hv:=jL hA hZ hf hg
  (xB.mono (λt ht=>(hfp t ht).posSemidef))
  (xB.mono (λt ht=>(hgp t ht).posSemidef))
 obtain ⟨t,ht,htK⟩:=(xB.and (hv.eventually_lt_const hK)).exists
 obtain ⟨D,hD,heq⟩:=kb (hfp t ht) (hgp t ht)
 have El:(A*D⁻¹).trace+(Z*D).trace<=((f t)*D⁻¹).trace+((g t)*D).trace:=by
  dsimp[f,g]
  simp only[UG,QS,ML,trace_add,Ob,KL]
  nlinarith only[KO ht.le hD.inv.posSemidef.trace_nonneg,
   KO ht.le hD.posSemidef.trace_nonneg]
 exact ⟨D,hD,El.trans_lt (heq.trans_lt htK)⟩
end Thin.yb
namespace Thin.Polar
open Matrix Finset
open scoped Classical MatrixOrder Matrix.Norms.L2Operator
variable {V:Type uV2} {W:Type uW} [Kd V] [JV V] [Kd W] [JV W]
lemma kF {A:Ke V V JU} (hA:A.PosSemidef):
  Ky A=cfc Kw A:=by
 rw[CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ _ hA.nonneg]
 unfold Kw
 rfl
lemma kB {A:Ke V V JU} (hA:A.PosSemidef):
  (Ky A).trace=(A.charpoly.roots.map Kw).sum:=by
 rw[kF hA,hA.isHermitian.cfc_eq]
 unfold Matrix.IsHermitian.cfc
 rw [RK,OT]
 simp only[SJ,ML,trace_diagonal]
 rw [hA.isHermitian.roots_charpoly_eq_eigenvalues,Multiset.map_map]
 rfl
lemma oo (A:Ke V W JU) (B:Ke W V JU)
  (hAB:(A*B).PosSemidef) (hBA:(B*A).PosSemidef):
  (Ky (A*B)).trace=(Ky (B*A)).trace:=by
 rw[kB hAB,kB hBA]
 have heq:=KD (λp:OW JU=>(p.roots.map Kw).sum)
  (Matrix.charpoly_mul_comm' A B)
 rw[Us (Wu (SX _ Uo) (A*B).charpoly_monic.ne_zero),
  Us (Wu (SX _ Uo) (B*A).charpoly_monic.ne_zero)]at heq
 have hz (n:ℕ):((n•({0}:WR JU)).map Kw).sum=0:=by
  induction n with
  | zero=>simp
  | succ n hn=>simp[succ_nsmul,Wc,hn]
 simpa[Polynomial.roots_X_pow,Wc,hz] using heq
lemma mg (M:Ke V W JU):
  (Ky (M*Mᵀ)).trace=(Ky (Mᵀ*M)).trace:=by
 exact oo M Mᵀ
  (by simpa using Qw M)
  (by simpa using My M)
lemma de {A:Ke V V JU} (hA:A.IsHermitian) (f:JU ->JU):
  Xn f (spectrum JU A):=by
 rw[hA.spectrum_real_eq_range_eigenvalues]
 exact (Wg _).continuousOn f
lemma iy {x:JU} (hx:0<=x):(Kw x)⁻¹*x=Kw x:=by
 by_cases hx0:x=0
 ·simp[hx0]
 ·have hs:Kw x≠0:=Real.sqrt_ne_zero'.mpr (MX hx (Nv hx0))
  calc
   (Kw x)⁻¹*x=(Kw x)⁻¹*(Kw x*Kw x):=
    KD (λt:JU=>(Kw x)⁻¹*t) (Sr hx).symm
   _=Kw x:=by rw[<-Lq,VL hs,ML]
lemma jC {x:JU} (hx:0<=x):
  (Kw x)⁻¹*x*(Kw x)⁻¹<=1:=by
 rw[iy hx]
 by_cases hs:Kw x=0
 ·simp[hs]
 ·simp[hs]
omit [JV W]in
lemma sO (M:Ke V W JU):
  ∃U:Ke W V JU,Uᵀ*U<=1∧
   (U*M).trace=(Ky (M*Mᵀ)).trace:=by
 let H:=M*Mᵀ
 have hH:H.PosSemidef:=by simpa[H] using Qw M
 let f:JU ->JU:=λx=>(Kw x)⁻¹
 let P:=cfc f H
 have hid:cfc (λx:JU=>x) H=H:=cfc_id JU H hH.isHermitian
 have hP:P.IsHermitian:=cfc_predicate f H
 have DC:Pᵀ=P:=QE.mp hP
 have hPH:P*H=Ky H:=by
  rw[kF hH]
  calc
   P*H=cfc (λx=>f x*x) H:=by
    rw[XG f (λx=>x) H (de hH.isHermitian f)
     (de hH.isHermitian (λx=>x)),hid]
   _=cfc Kw H:=cfc_congr (λx hx=>iy (SL hH.nonneg hx))
 have IS:P*H*P<=1:=by
  have heq:P*H*P=cfc (λx=>f x*x*f x) H:=by
   rw[XG (λx=>f x*x) f H (de hH.isHermitian _)
    (de hH.isHermitian _),XG f (λx=>x) H
    (de hH.isHermitian _) (de hH.isHermitian _),
    hid]
  rw[heq]
  exact cfc_le_one _ _ (λx hx=>jC (SL hH.nonneg hx))
 refine ⟨Mᵀ*P,?_,?_⟩
 ·simpa only[Tb,transpose_transpose,DC,Nr,H] using IS
 ·rw[OT]
  change (M*Mᵀ*P).trace=(Ky H).trace
  change (H*P).trace=(Ky H).trace
  rw [Matrix.trace_mul_comm,hPH]
omit [JV W]in
lemma qu {U:Ke W V JU} (hU:Uᵀ*U<=1) (x:V ->JU):
  (U*ᵥ x)⬝ᵥ (U*ᵥ x)<=x⬝ᵥ x:=by
 have hp:=(Pl.mp hU).dotProduct_mulVec_nonneg x
 simp only[LJ,Ro,NL,OH]at hp
 have heq:x⬝ᵥ ((Uᵀ*U)*ᵥ x)=(U*ᵥ x)⬝ᵥ (U*ᵥ x):=by
  rw[<-OD,OK,Sf]
 rw[heq]at hp
 linarith only[hp]
variable {J:Type uJ2} [Kd J] [JV J]
lemma lX (C:Ke V W JU) (Y:Ke J V JU):
  (Ky (Ky (Yᵀ*Y)*(C*Cᵀ)*Ky (Yᵀ*Y))).trace=
   (Ky ((Y*C)*(Y*C)ᵀ)).trace:=by
 let S:=Ky (Yᵀ*Y)
 have hZ:(Yᵀ*Y).PosSemidef:=by simpa using My Y
 have hSH:Sᵀ=S:=QE.mp (Md (Yᵀ*Y)).posSemidef.isHermitian
 have hSS:S*S=Yᵀ*Y:=Mb _ hZ.nonneg
 have zZ:S*(C*Cᵀ)*S=(S*C)*(S*C)ᵀ:=by
  simp only[Tb,hSH,Nr]
 change (Ky (S*(C*Cᵀ)*S)).trace=_
 rw [zZ,mg,mg (Y*C)]
 congr 2
 simp only[Tb,hSH]
 calc
  (Cᵀ*S)*(S*C)=Cᵀ*(S*S)*C:=by simp only[Nr]
  _=(Cᵀ*Yᵀ)*(Y*C):=by rw[hSS];simp only[Nr]
lemma lB (a:W ->JU):
  let D:Ke W W JU:=MO (λe=>if 0<=a e then (1:JU)else -1)
  Dᵀ*D=1:=by
 dsimp
 rw [diagonal_transpose,diagonal_mul_diagonal]
 ext i j
 by_cases hij:i=j
 ·subst j
  simp only[diagonal_apply_eq,one_apply_eq]
  split_ifs<;>norm_num
 ·simp[diagonal_apply_ne _ hij,one_apply_ne hij]
lemma pv (M:Ke V W JU) (w:W ->JU) (hw:∀e,0<=w e):
  ∃U:Ke W V JU,Uᵀ*U<=1∧(∀e,0<=(U*M) e e)∧
   (Ky ((M*MO w)*(M*MO w)ᵀ)).trace<=
    ∑e,w e*(U*M) e e:=by
 obtain ⟨U,hU,htr⟩:=sO (M*MO w)
 let a:W ->JU:=λe=>(U*M) e e
 let s:W ->JU:=λe=>if 0<=a e then 1 else -1
 let D:Ke W W JU:=MO s
 have hDD:Dᵀ*D=1:=lB a
 have hsa (e:W):s e*a e=|a e|:=by
  dsimp[s]
  split_ifs with he
  ·simp[Pm he]
  ·simp[abs_of_neg (Mm he)]
 have yX (e:W):((D*U)*M) e e=|a e|:=by
  rw[Nr]
  change (MO s*(U*M)) e e=|a e|
  rw [diagonal_mul]
  exact hsa e
 refine ⟨D*U,?_,λe=>(yX e).symm▸Vl _,?_⟩
 ·have heq:(D*U)ᵀ*(D*U)=Uᵀ*U:=by
   rw[Tb]
   calc
    (Uᵀ*Dᵀ)*(D*U)=Uᵀ*(Dᵀ*D)*U:=by simp only[Nr]
    _=Uᵀ*U:=by rw[hDD,Matrix.mul_one]
  rw[heq]
  exact hU
 ·rw[<-htr,<-Nr]
  unfold Xr
  apply Kq
  intro e _
  change (U*M*MO w) e e<=w e*((D*U)*M) e e
  rw [Uh,yX]
  change a e*w e<=w e*|a e|
  rw [LQ (a e)]
  exact JX (Wt _) (hw e)
end Thin.Polar
namespace Thin.ye
open Matrix Finset Filter Topology
open scoped Classical MatrixOrder Matrix.Norms.L2Operator
variable {V:Type uV3} {E:Type uE2} {T:Type uT} {J:Type uJ3} [Kd V] [JV V]
 [Kd E] [JV E] [Kd T] [Kd J]
def et (b:E ->V ->JU) (O:T ->JT E) (t:T):Ke V V JU:=
 ((O t).card:JU)⁻¹•∑e∈O t,JZ (b e) (b e)
def bw (b:E ->V ->JU) (O:T ->JT E) (t:T)
  (D:Ke V V JU):JU:=
 ((O t).card:JU)⁻¹*∑e∈O t,b e⬝ᵥ (D⁻¹*ᵥ b e)
def cf (b:E ->V ->JU) (O:T ->JT E) (lam:T ->JU):Ke V V JU:=
 ∑t,lam t•et b O t
def bB (c:J ->V ->JU) (y:J ->JU):Ke V V JU:=
 ∑j,y j•JZ (c j) (c j)
omit [JV V]in
lemma kT (v:V ->JU):(JZ v v).PosSemidef:=by
 simpa using Lv v
omit [Kd E] [JV E] [Kd T]in
omit [JV V]in
lemma jH (b:E ->V ->JU) (O:T ->JT E) (t:T):
  (et b O t).PosSemidef:=by
 apply Matrix.PosSemidef.smul _ (Vn.mpr (Km _))
 exact Lg _ (λe _=>kT (b e))
omit [Kd E] [JV E]in
omit [JV V]in
lemma ek (b:E ->V ->JU) (O:T ->JT E)
  {lam:T ->JU} (yx:∀t,0<=lam t):(cf b O lam).PosSemidef:=by
 exact Lg _ (λt _=>(jH b O t).smul (yx t))
omit [JV V]in
lemma ds (c:J ->V ->JU) {y:J ->JU} (hy:∀j,0<=y j):
  (bB c y).PosSemidef:=by
 exact Lg _ (λj _=>(kT (c j)).smul (hy j))
omit [JV V]in
lemma mh (v:V ->JU) (D:Ke V V JU):
  (JZ v v*D).trace=v⬝ᵥ (D*ᵥ v):=by
 rw[VU,SD,Lb,OK]
omit [Kd E] [JV E] [Kd T]in
lemma md (b:E ->V ->JU) (O:T ->JT E) (t:T):
  Qz JU {D:Ke V V JU| D.PosDef} (bw b O t):=by
 refine ⟨yb.eO,?_⟩
 intro X hX Y hY a a' ha ha' IM
 have hs:=Kq (λe (_:e∈O t)=>
  (yb.kn (b e)).2 hX hY ha ha' IM)
 dsimp[bw]
 simp only[KL]at hs⊢
 have h:=JX hs (Vn.mpr (Km (O t).card):
  0<=((O t).card:JU)⁻¹)
 simpa only[KP,<-Lh,TU,Rt] using h
omit [Kd E] [JV E]in
lemma mz (b:E ->V ->JU) (O:T ->JT E)
  (lam:T ->JU) (D:Ke V V JU):
  (cf b O lam*D⁻¹).trace=∑t,lam t*bw b O t D:=by
 simp only[cf,Ot,QS,VZ,Ob,
  et,bw,KL,mh]
lemma sF (c:J ->V ->JU) (y d:J ->JU) (D:Ke V V JU):
  (bB c y*D).trace -∑j,y j*d j=∑j,y j*(c j⬝ᵥ (D*ᵥ c j)-d j):=by
 simp only[bB,Ot,QS,VZ,Ob,
  KL,mh,Xx,Lf]
lemma wD (c:J ->V ->JU) {d:J ->JU} (hd:∀j,0<d j):
  ∃D:Ke V V JU,D.PosDef∧∀j,c j⬝ᵥ (D*ᵥ c j)-d j<0:=by
 have yF (j:J):Lx (λt:JU=>t*(c j⬝ᵥ c j)) (𝓝[>] 0) (𝓝 0):=by
  have hc:LD (λt:JU=>t*(c j⬝ᵥ c j)):=by fun_prop
  simpa only[OE] using (hc.tendsto 0).mono_left Nt
 have hev:∀ᶠt:JU in 𝓝[>] 0,∀j,t*(c j⬝ᵥ c j)<d j:=
  Vr.mpr (λj=>(yF j).eventually_lt_const (hd j))
 have hup:∀ᶠt:JU in 𝓝[>] (0:JU),t∈Xu 0:=eventually_mem_nhdsWithin
 obtain ⟨t,htd,ht⟩:=(hev.and hup).exists
 refine ⟨t•(1:Ke V V JU),NB.smul ht,?_⟩
 intro j
 simpa only[Pa,NL,MK,KL,sub_lt_zero] using htd j
omit [Kd E] [JV E]in
lemma kI (b:E ->V ->JU) (O:T ->JT E)
  (c:J ->V ->JU) (d:J ->JU) (hd:∀j,0<d j) {K:JU} (hK:0<=K)
  (hbound:∀lam:T ->JU,∀y:J ->JU,(∀t,0<=lam t) ->(∑t,lam t)=1 ->
   (∀j,0<=y j) ->
   (Ky (Ky (bB c y)*cf b O lam*
    Ky (bB c y))).trace^2<=K*∑j,y j*d j)
  {eta:JU} (ES:0<eta):
  ∃D:Ke V V JU,D.PosDef∧
   (∀t,bw b O t D<K+eta)∧(∀j,c j⬝ᵥ (D*ᵥ c j)<d j):=by
 have hs:=Duality.gH {D:Ke V V JU| D.PosDef}
  yb.eO (bw b O) (λj D=>c j⬝ᵥ (D*ᵥ c j)-d j)
  (md b O) (λj=>yb.nV (c j) (d j))
  (wD c hd) (K+eta)
 obtain ⟨D,hD,hf,hg⟩:=hs (by
  intro lam y yx AL hy
  let A:=cf b O lam
  let Z:=bB c y
  let N:=(Ky (Ky Z*A*Ky Z)).trace
  let v:=∑j,y j*d j
  have hv:0<=v:=KW (λj _=>KO (hy j) (hd j).le)
  have hN:0<=N:=(Md _).posSemidef.trace_nonneg
  have hb:N^2<=K*v:=hbound lam y yx AL hy
  have hNv:2*N<=K+v:=by nlinarith only[hb,hK,hv,hN,LW (K-v)]
  obtain ⟨D,hD,Bc⟩:=yb.lq
   (ek b O yx) (ds c hy)
   (show 2*N<K+eta+v by linarith only[hNv,ES])
  refine ⟨D,hD,?_⟩
  have htr:=sF c y d D
  rw [mz]at Bc
  change (∑t,lam t*bw b O t D)+(bB c y*D).trace<K+eta+v at Bc
  linarith only[Bc,htr])
 exact ⟨D,hD,hf,λj=>sub_neg.mp (hg j)⟩
lemma oj (O:T ->JT E) (lam:T ->JU) (a:E ->JU)
  (yx:∀t,0<=lam t) (hsum:(∑t,lam t)=1) (ha:∀e,0<=a e):
  (∑e,Kw (∑t,if e∈O t then lam t/((O t).card:JU)else 0)*a e)^2<=
   ∑t,(∑e∈O t,a e)^2/((O t).card:JU):=by
 let r:T ->JU:=λt=>Kw (lam t/((O t).card:JU))
 let c:T ->JU:=λt=>(∑e∈O t,a e)/Kw ((O t).card:JU)
 have hw (e:E):Kw (∑t,if e∈O t then lam t/((O t).card:JU)else 0)<=
   ∑t,if e∈O t then r t else 0:=by
  apply Tu.mpr
  refine ⟨KW (λt _=>by split_ifs;exact Mw _;exact OZ),?_⟩
  calc
   (∑t,if e∈O t then lam t/((O t).card:JU)else 0)=
     ∑t,(if e∈O t then r t else 0)^2:=by
    apply Ks rfl
    intro t _
    split_ifs
    ·exact (Mk (LV (yx t) (Km _))).symm
    ·norm_num
   _<=_:=sum_sq_le_sq_sum_of_nonneg (λt _=>by split_ifs;exact Mw _;exact OZ)
 have heq:(∑e,(∑t,if e∈O t then r t else 0)*a e)=
   ∑t,Kw (lam t)*c t:=by
  simp_rw[Ot]
  rw [NA]
  apply Ks rfl
  intro t _
  calc
   (∑e,(if e∈O t then r t else 0)*a e)=r t*∑e∈O t,a e:=by
    rw[Lh]
    simp only[ite_mul,OE]
    rw [<-LP]
    simp
   _=Kw (lam t)*c t:=by
    dsimp[r,c]
    rw [Real.sqrt_div (yx t)]
    ring
 have hle:=Kq (λe (_:e∈(Ka:JT E))=>
  Kb (hw e) (ha e))
 rw[heq]at hle
 have hsq:=KU (KW (λe _=>
  KO (Mw _) (ha e))) hle 2
 have hc:=Mv Ka (λt=>Kw (lam t)) c
 have hs:(∑t,(Kw (lam t))^2)=1:=by simpa only[Mk (yx _)] using hsum
 rw [hs,ML]at hc
 refine hsq.trans (hc.trans_eq ?_)
 apply Ks rfl
 intro t _
 simp only[c,div_pow,Mk (Km _)]
def pL (O:T ->JT E) (lam:T ->JU) (e:E):JU:=
 Kw (∑t,if e∈O t then lam t/((O t).card:JU)else 0)
omit [Kd V] [JV V]in
lemma ia (b:E ->V ->JU) (O:T ->JT E) (lam:T ->JU):
  cf b O lam=∑e,(∑t,if e∈O t then lam t/((O t).card:JU)else 0)•
   JZ (b e) (b e):=by
 have ht (t:T):lam t•et b O t=
   ∑e,(if e∈O t then lam t/((O t).card:JU)else 0)•JZ (b e) (b e):=by
  simp only[et,Pn,MJ,OI,ite_smul,UI]
  rw [<-LP]
  simp
 simp only[cf,ht]
 rw [NA]
 simp only[RP]
omit [Kd V] [JV V]in
lemma uq (b:E ->V ->JU) (w:E ->JU):
  let B:Ke V E JU:=λv e=>b e v
  (B*MO w)*(B*MO w)ᵀ=∑e,(w e)^2•JZ (b e) (b e):=by
 dsimp
 ext i j
 change (∑e,((Na (λv e=>b e v))*MO w) i e*
  ((Na (λv e=>b e v))*MO w) j e)=_
 simp only[Uh,KV,KX,KL,SE,Matrix.of_apply]
 apply Ks rfl
 intro e _
 ring
omit [Kd V] [JV V]in
lemma nD (b:E ->V ->JU) (O:T ->JT E) {lam:T ->JU}
  (yx:∀t,0<=lam t):
  let C:Ke V E JU:=(Na (λv e=>b e v))*MO (pL O lam)
  cf b O lam=C*Cᵀ:=by
 dsimp
 rw [uq,ia]
 apply Ks rfl
 intro e _
 have hp:0<=∑t,if e∈O t then lam t/((O t).card:JU)else 0:=
  KW (λt _=>by split_ifs;exact LV (yx t) (Km _);exact OZ)
 rw[pL,Mk hp]
 rfl
lemma fO (b:E ->V ->JU) (O:T ->JT E)
  {H:Type uH} [Kd H] [JV H] (X:Ke H V JU) {K:JU}
  (hbound:∀U:Ke E H JU,Uᵀ*U<=1 ->(∀e,0<=(U*(X*(Na (λv e=>b e v)))) e e) ->
   (∑t,(∑e∈O t,(U*(X*(Na (λv e=>b e v)))) e e)^2/((O t).card:JU))<=K)
  {lam:T ->JU} (yx:∀t,0<=lam t) (hsum:(∑t,lam t)=1):
  (Ky (Ky (Xᵀ*X)*cf b O lam*Ky (Xᵀ*X))).trace^2<=K:=by
 let B:Ke V E JU:=λv e=>b e v
 let w:=pL O lam
 have hw:∀e,0<=w e:=λe=>Mw _
 obtain ⟨U,hU,xB,htr⟩:=Polar.pv (X*B) w hw
 rw [nD b O yx,Polar.lX]
 change (Ky ((X*(B*MO w))*(X*(B*MO w))ᵀ)).trace^2<=K
 rw [<-Nr]
 have hsq:=KU (Md _).posSemidef.trace_nonneg htr 2
 exact hsq.trans ((oj O lam (λe=>(U*(X*B)) e e) yx hsum xB).trans
  (hbound U hU xB))
lemma nb {A:Ke V V JU} (hA:A.PosSemidef) {s:JU} (hs:0<=s):
  Ky (s•A)=Kw s•Ky A:=by
 apply CFC.sqrt_unique
 ·simp only[QS,Xj,Pn,
   Sr hs,Mb A hA.nonneg]
 ·exact ((Md A).posSemidef.smul (Mw s)).nonneg
lemma pY {A Z:Ke V V JU} (hA:A.PosSemidef) (hZ:Z.PosSemidef)
  {s:JU} (hs:0<=s):
  (Ky (Ky (s•Z)*A*Ky (s•Z))).trace^2=
   s*(Ky (Ky Z*A*Ky Z)).trace^2:=by
 have hp:(Ky Z*A*Ky Z).PosSemidef:=by
  simpa only[(Md Z).posSemidef.isHermitian.eq] using
   hA.conjTranspose_mul_mul_same (Ky Z)
 rw[nb hZ hs]
 simp only[QS,Xj,Pn,Sr hs]
 rw [nb hp hs,Ob]
 simp only[KL,TX,Mk hs]
lemma mZ {I:Type uI4} {l:XE I} {A Z:Ke V V JU}
  (hA:A.PosSemidef) (hZ:Z.PosSemidef) {g:I ->Ke V V JU}
  (hg:Lx g l (𝓝 Z)) (hgp:∀ᶠi in l,(g i).PosSemidef):
  Lx (λi=>(Ky (Ky (g i)*A*Ky (g i))).trace^2) l
   (𝓝 ((Ky (Ky Z*A*Ky Z)).trace^2)):=by
 have h:=yb.jL hA hZ Qm hg
  (PR (λ_=>hA)) hgp
 have hr:=h.div_const 2
 simp only[TV _ (show (2:JU)≠0 by norm_num)]at hr
 exact hr.pow 2
omit [Kd V] [JV V]in
lemma tX (c:J ->V ->JU) (y:J ->JU) (s:JU):
  bB c (λj=>s*y j)=s•bB c y:=by
 simp only[bB,OI,Pn]
lemma iQ {A:Ke V V JU} (hA:A.PosSemidef)
  (c:J ->V ->JU) (d:J ->JU) (K:JU)
  (hb:∀a:J ->ℕ,
   (Ky (Ky (bB c (λj=>(a j:JU)))*A*
    Ky (bB c (λj=>(a j:JU))))).trace^2<=K*∑j,(a j:JU)*d j)
  {y:J ->JU} (hy:∀j,0<=y j):
  (Ky (Ky (bB c y)*A*Ky (bB c y))).trace^2<=
   K*∑j,y j*d j:=by
 let a:JU ->J ->ℕ:=λt j=>⌊y j*t⌋₊
 let z:JU ->J ->JU:=λt j=>(a t j:JU)/t
 have hz (j:J):Lx (λt=>z t j) Mh (𝓝 (y j)):=
  tendsto_nat_floor_mul_div_atTop (hy j)
 have hg:Lx (λt=>bB c (z t)) Mh (𝓝 (bB c y)):=
  SZ Ka (λj _=>(hz j).smul_const (JZ (c j) (c j)))
 have hgp:∀ᶠt in Mh,(bB c (z t)).PosSemidef:=by
  filter_upwards [Lu (0:JU)]with t ht
  exact ds c (λj=>LV (Km _) ht.le)
 have hl:=mZ hA (ds c hy) hg hgp
 have hr:Lx (λt=>K*∑j,z t j*d j) Mh (𝓝 (K*∑j,y j*d j)):=
  (SZ Ka (λj _=>(hz j).mul_const (d j))).const_mul K
 apply Qc hl hr
 filter_upwards [Lu (0:JU)]with t ht
 have heq:bB c (z t)=t⁻¹•bB c (λj=>(a t j:JU)):=by
  simpa only[z,MJ,LQ] using
   tX c (λj=>(a t j:JU)) t⁻¹
 rw[heq,pY hA (ds c (λj=>Km _))
  (Vn.mpr ht.le)]
 have hh:=JX (hb (a t)) (Vn.mpr ht.le)
 convert hh using 1
 simp only[z,MJ,Lh]
 apply Ks rfl
 intro j _
 ring
def dO (c:J ->V ->JU) (a:J ->ℕ):
  Ke (Kf (Kl (Σj,Kf (a j)))) V JU:=
 λi v=>c ((MQ (Σj,Kf (a j))).symm i).1 v
omit [Kd V] [JV V]in
lemma nk (c:J ->V ->JU) (hc:∀j v,c j v=0∨c j v=1)
  (a:J ->ℕ):∀i v,dO c a i v=0∨dO c a i v=1:=
 λ_i v=>hc _ v
omit [Kd V] [JV V]in
lemma po (c:J ->V ->JU) (a:J ->ℕ):
  (dO c a)ᵀ*dO c a=bB c (λj=>(a j:JU)):=by
 ext v w
 change (∑i,c ((MQ (Σj,Kf (a j))).symm i).1 v*
  c ((MQ (Σj,Kf (a j))).symm i).1 w)=_
 rw[(MQ (Σj,Kf (a j))).symm.sum_comp
  (λi:(Σj,Kf (a j))=>c i.1 v*c i.1 w)]
 simp only[Vz,LG,Mf,Ld,LL,
  bB,KV,KX,KL,SE]
omit [JV V] [JV E]in
lemma nj (b:E ->V ->JU) (c:J ->V ->JU) (a:J ->ℕ):
  (∑e,∑i,(dO c a*Na (λv e=>b e v)) i e^2)=
   ∑j,(a j:JU)*(∑e,(∑v,c j v*b e v)^2):=by
 rw[NA]
 change (∑i,(λj:(Σj,Kf (a j))=>∑e,(∑v,c j.1 v*b e v)^2)
  ((MQ (Σj,Kf (a j))).symm i))=_
 rw[(MQ (Σj,Kf (a j))).symm.sum_comp
  (λj:(Σj,Kf (a j))=>∑e,(∑v,c j.1 v*b e v)^2)]
 simp only[Vz,LG,Mf,Ld,LL]
lemma ke (b:E ->V ->JU) (O:T ->JT E)
  (c:J ->V ->JU) (d:J ->JU) (hc:∀j v,c j v=0∨c j v=1)
  (hd:∀j,0<d j) (Dp:∀j,(∑e,(∑v,c j v*b e v)^2)=d j)
  {K:JU} (hK:0<=K)
  (hbound:∀h:ℕ,∀X:Ke (Kf h) V JU,(∀i v,X i v=0∨X i v=1) ->
   ∀U:Ke E (Kf h) JU,Uᵀ*U<=1 ->
   (∀e,0<=(U*(X*Na (λv e=>b e v))) e e) ->
   (∑t,(∑e∈O t,(U*(X*Na (λv e=>b e v))) e e)^2/((O t).card:JU))<=
    K*(∑e,∑i,(X*Na (λv e=>b e v)) i e^2))
  {eta:JU} (ES:0<eta):
  ∃D:Ke V V JU,D.PosDef∧
   (∀t,bw b O t D<K+eta)∧(∀j,c j⬝ᵥ (D*ᵥ c j)<d j):=by
 apply kI b O c d hd hK _ ES
 intro lam y yx AL hy
 apply iQ (ek b O yx) c d K _ hy
 intro a
 have heq:=fO b O (dO c a)
  (hbound _ _ (nk c hc a)) yx AL
 rwa[po,nj,show
  (∑j,(a j:JU)*(∑e,(∑v,c j v*b e v)^2))=∑j,(a j:JU)*d j by simp_rw[Dp]]at heq
end Thin.ye
end OAI
namespace OAI
namespace Thin.MG
open Matrix Finset Thin.Geom
open scoped Classical MatrixOrder Matrix.Norms.L2Operator
variable {n m h:ℕ} (G:MG n m)
abbrev point (v:Kf n):Kf n ->JU:=Ma v 1
def ag (e:Kf m):Kf n ->JU:=point (G.left e) -point (G.right e)
lemma er (x:Kf n ->JU) (e:Kf m):
  (∑v,x v*G.ag e v)=x (G.left e)-x (G.right e):=by
 simp[ag,point,VH,Xx,Lf,NJ,mul_ite]
abbrev sf (n:ℕ):={S:JT (Kf n)//S.Nonempty∧S≠Ka}
def aN (S:JT (Kf n)) (v:Kf n):JU:=if v∈S then 1 else 0
lemma oI (S:JT (Kf n)) (v:Kf n):
  aN S v=0∨aN S v=1:=by
 by_cases hv:v∈S<;>simp[aN,hv]
lemma oH (S:JT (Kf n)):
  (∑e,(∑v,aN S v*G.ag e v)^2)=((G.cut Ka S).card:JU):=by
 simp only[G.er]
 simp only[cut,Nz,Oh,LP]
 apply Ks rfl
 intro e _
 by_cases hl:G.left e∈S<;>by_cases hr:G.right e∈S<;>
  simp[aN,hl,hr]
lemma ob (X:Ke (Kf h) (Kf n) JU)
  (hX:∀i v,X i v=0∨X i v=1):
  (∑e,∑i,(X*Na (λv e=>G.ag e v)) i e^2)=
   ∑e,af (λi=>X i (G.left e)) (λi=>X i (G.right e)):=by
 apply Ks rfl
 intro e _
 unfold af
 apply Ks rfl
 intro i _
 change (∑v,X i v*G.ag e v)^2=|X i (G.left e)-X i (G.right e)|
 rw [G.er]
 rcases hX i (G.left e)with hl| hl<;>rcases hX i (G.right e)with hr| hr<;>
  simp[hl,hr]
lemma mV (X:Ke (Kf h) (Kf n) JU)
  (hX:∀i v,X i v=0∨X i v=1) (U:Ke (Kf m) (Kf h) JU)
  (hU:Uᵀ*U<=1):
  let Y:Kf n ->KI JU (Kf m):=λv=>Qt 2 (U*ᵥ (λi=>X i v))
  ∀u v,‖Y u-Y v‖^2<=af (λi=>X i u) (λi=>X i v):=by
 dsimp
 intro u v
 have hh:=Polar.qu hU (λi=>X i u-X i v)
 have heq:(Qt 2 (U*ᵥ (λi=>X i u)):KI JU (Kf m)) -
   Qt 2 (U*ᵥ (λi=>X i v))=
   Qt 2 (U*ᵥ (λi=>X i u-X i v)):=by
  rw[show (λi=>X i u-X i v)=(λi=>X i u)-(λi=>X i v)from rfl,mulVec_sub]
  rfl
 rw[heq,SA]
 have AQ:(λi=>X i u-X i v)⬝ᵥ (λi=>X i u-X i v)=
   af (λi=>X i u) (λi=>X i v):=by
  unfold PI af
  apply Ks rfl
  intro i _
  rcases hX i u with hu| hu<;>rcases hX i v with hv| hv<;>simp[hu,hv]
 rw[<-AQ]
 simpa only[PI,PiLp.toLp_apply,NQ,<-Sc,WV] using hh
lemma gj (X:Ke (Kf h) (Kf n) JU)
  (U:Ke (Kf m) (Kf h) JU) (e:Kf m):
  let Y:Kf n ->KI JU (Kf m):=λv=>Qt 2 (U*ᵥ (λi=>X i v))
  (Y (G.left e)-Y (G.right e)).ofLp e=
   (U*(X*Na (λv e=>G.ag e v))) e e:=by
 change (∑i,U e i*X i (G.left e))-(∑i,U e i*X i (G.right e))=_
 change (∑i,U e i*X i (G.left e))-(∑i,U e i*X i (G.right e))=
  ∑i,U e i*(∑v,X i v*G.ag e v)
 simp_rw[G.er,Xx]
 rw [Lf]
namespace Hier
variable {G:MG n m} {H:Hier n}
def cz (q L R:ℕ) (α ε:JU):JU:=
 2*α+2*(R:JU)*(L:JU)/(((q:JU)/8192)*((α*au α/32)^ε/(6912*(1024/ε^2)))*au α)
lemma iU (q L R:ℕ) {α ε:JU} (hα:0<=α):
  0<=cz q L R α ε:=by
 unfold cz
 have hg:=(dH α).le
 positivity
lemma me {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (xo:H.ak G q)
  (M:JT (JT (Kf n))) (hM:M⊆H.nodes) (xp:∀t∈M,t≠Ka)
  {α ε ρ:JU} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:JU)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈M,(q:JU)*ρ*((G.cut Ka t).card:JU)<=(H.ab G t).card)
  (zL:Kv 2 (16/(α*au α))+1<L)
  (zK:Kv 2 (24/(ρ*(α*au α/32)^2))<R)
  (X:Ke (Kf h) (Kf n) JU) (hX:∀i v,X i v=0∨X i v=1)
  (U:Ke (Kf m) (Kf h) JU) (hU:Uᵀ*U<=1)
  (xx:∀e,0<=(U*(X*Na (λv e=>G.ag e v))) e e):
  (∑t:M,(∑e∈H.ab G t,(U*(X*Na (λv e=>G.ag e v))) e e)^2/
   ((H.ab G t).card:JU))<=
   cz q L R α ε*(∑e,∑i,(X*Na (λv e=>G.ag e v)) i e^2):=by
 let Y:Kf n ->KI JU (Kf m):=λv=>Qt 2 (U*ᵥ (λi=>X i v))
 have hh:=jE hq hL hR hk (λv i=>hX i v) xo M Y hM xp
  hα zl he he1 hρ xv (mV X hX U hU)
  (λe=>by simpa only[Y,G.gj] using xx e)
  xF xR xy zL zK
 rw[LY M (λt=>(∑e∈H.ab G t,
  (U*(X*Na (λv e=>G.ag e v))) e e)^2/((H.ab G t).card:JU)),
  G.ob X hX]
 simpa only[Y,G.gj,cz] using hh
lemma kq {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (xo:H.ak G q)
  (M:JT (JT (Kf n))) (hM:M⊆H.nodes) (xp:∀t∈M,t≠Ka)
  {α ε ρ:JU} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:JU)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈M,(q:JU)*ρ*((G.cut Ka t).card:JU)<=(H.ab G t).card)
  (zL:Kv 2 (16/(α*au α))+1<L)
  (zK:Kv 2 (24/(ρ*(α*au α/32)^2))<R)
  {η:JU} (hη:0<η):
  ∃D:Ke (Kf n) (Kf n) JU,D.PosDef∧
   (∀t∈M,ye.bw G.ag (H.ab G) t D<
    cz q L R α ε+η)∧
   (∀S:JT (Kf n),S.Nonempty ->S≠Ka ->
    aN S⬝ᵥ (D*ᵥ aN S)<((G.cut Ka S).card:JU)):=by
 have hd (S:sf n):0<((G.cut Ka S).card:JU):=
  LR.mpr (hq.trans_le (hk S.val S.property.1 S.property.2))
 obtain ⟨D,hD,hb,hc⟩:=ye.ke G.ag
  (λt:M=>H.ab G t) (λS:sf n=>aN S.val)
  (λS:sf n=>((G.cut Ka S.val).card:JU))
  (λS v=>oI S.val v) hd (λS=>G.oH S.val)
  (iU q L R hα.le)
  (λ_ X hX U hU hp=>me hq hL hR hk xo M hM xp
   hα zl he he1 hρ xv xF xR xy zL zK X hX U hU hp) hη
 exact ⟨D,hD,λt ht=>hb ⟨t,ht⟩,λS hS hS'=>hc ⟨S,hS,hS'⟩⟩
end Hier
end Thin.MG
end OAI
namespace OAI
universe uι
open Matrix
namespace Thin
section Bn
variable {ι:Type uι} [Kd ι] [JV ι]
omit [JV ι]in
lemma dt {X:Ke ι ι JU} (hX:X.PosSemidef)
  (x y:ι ->JU):
  (x⬝ᵥ (X*ᵥ y))^2<=(x⬝ᵥ (X*ᵥ x))*(y⬝ᵥ (X*ᵥ y)):=by
 let:=X.toSeminormedAddCommGroup hX
 let:=X.toInnerProductSpace hX
 have h:=real_inner_mul_inner_self_le x y
 change ((X*ᵥ y)⬝ᵥ XB x)*((X*ᵥ y)⬝ᵥ XB x)<=
  ((X*ᵥ x)⬝ᵥ XB x)*((X*ᵥ y)⬝ᵥ XB y)at h
 simpa only[LJ,Lb,Sc] using h
omit [JV ι]in
lemma fI (b x:ι ->JU):
  x⬝ᵥ (JZ b b*ᵥ x)=(b⬝ᵥ x)^2:=by
 rw[Se]
 simp [PI,Lh,Sc,LQ,Rt]
lemma lK {X:Ke ι ι JU} (hX:X.PosDef) (b:ι ->JU):
  X*ᵥ (X⁻¹*ᵥ b)=b:=by
 rw[OD,ME X ((KM X).mp hX.isUnit),
  NL]
lemma kL {X:Ke ι ι JU} (hX:X.PosDef)
  (b:ι ->JU) {t:JU} (ht:0<t):
  b⬝ᵥ (X⁻¹*ᵥ b)<=t↔(t•X -JZ b b).PosSemidef:=by
 let y:=X⁻¹*ᵥ b
 have Be:X*ᵥ y=b:=lK hX b
 have hq (x:ι ->JU):0<=x⬝ᵥ (X*ᵥ x):=by
  simpa only[LJ] using hX.posSemidef.dotProduct_mulVec_nonneg x
 have hr:0<=b⬝ᵥ y:=by
  simpa only[Be,Lb] using hq y
 constructor
 ·intro h
  have hb:(JZ b b).IsHermitian:=by
   simpa only[LJ] using (Lv b).isHermitian
  refine LX
   ((hX.isHermitian.smul (isSelfAdjoint_iff.mpr (LJ t))).sub hb) ?_
  intro x
  have hcs:=dt hX.posSemidef x y
  rw [Be]at hcs
  have hm:(x⬝ᵥ (X*ᵥ x))*(b⬝ᵥ y)<=(x⬝ᵥ (X*ᵥ x))*t:=
   JX h (hq x)
  rw[Lb y b,Lb x b]at hcs
  simp only[LJ,Ro,OH,Pa,MK,
   KL,fI]
  nlinarith
 ·intro h
  have FT:=h.dotProduct_mulVec_nonneg y
  simp only[LJ,Ro,OH,Pa,MK,
   KL,fI,Be,Lb y b]at FT
  change b⬝ᵥ y<=t
  nlinarith
lemma eI {X Y:Ke ι ι JU}
  (hX:X.PosDef) (hY:Y.PosDef) (hXY:(X -Y).PosSemidef) (b:ι ->JU):
  b⬝ᵥ (X⁻¹*ᵥ b)<=b⬝ᵥ (Y⁻¹*ᵥ b):=by
 let x:=X⁻¹*ᵥ b
 let y:=Y⁻¹*ᵥ b
 have hx:X*ᵥ x=b:=lK hX b
 have hy:Y*ᵥ y=b:=lK hY b
 have hrX:0<=b⬝ᵥ x:=by
  simpa only[LJ,hx,Lb] using
   hX.posSemidef.dotProduct_mulVec_nonneg x
 have hrY:0<=b⬝ᵥ y:=by
  simpa only[LJ,hy,Lb] using
   hY.posSemidef.dotProduct_mulVec_nonneg y
 have hcomp:x⬝ᵥ (Y*ᵥ x)<=b⬝ᵥ x:=by
  have h:=hXY.dotProduct_mulVec_nonneg x
  simp only[LJ,Ro,OH,hx,Lb x b]at h
  linarith
 have hcs:=dt hY.posSemidef x y
 rw [hy,Lb x b,Lb y b]at hcs
 have hm:=Kb hcomp hrY
 change b⬝ᵥ x<=b⬝ᵥ y
 nlinarith
end Bn
end Thin
end OAI
namespace OAI
universe uV
open Matrix Finset
open scoped MatrixOrder
namespace Thin
variable {V:Type uV} [Kd V] [JV V]
def bn (X:Ke V V JU) (v:V ->JU):JU:=v⬝ᵥ (X*ᵥ v)
omit [JV V]in
lemma oh (X Y:Ke V V JU) (v:V ->JU):bn (X+Y) v=bn X v+bn Y v:=by
 simp[bn,add_mulVec,Uw]
omit [JV V]in
lemma og (X Y:Ke V V JU) (v:V ->JU):bn (X-Y) v=bn X v-bn Y v:=by
 simp[bn,Ro,OH]
omit [JV V]in
lemma fc (a:JU) (X:Ke V V JU) (v:V ->JU):bn (a•X) v=a*bn X v:=by
 simp[bn,Pa,MK]
omit [JV V]in
lemma fK {X:Ke V V JU} (hX:X.PosSemidef) (v:V ->JU):0<=bn X v:=by
 simpa only[bn,LJ] using hX.dotProduct_mulVec_nonneg v
omit [JV V]in
lemma pu {X Y:Ke V V JU} (h:X<=Y) (v:V ->JU):bn X v<=bn Y v:=by
 have hh:=fK (Pl.mp h) v
 rw [og]at hh
 linarith
omit [JV V]in
lemma gq (v:V ->JU):LD (λX:Ke V V JU=>bn X v):=by
 unfold bn mulVec PI
 fun_prop
lemma lH (X:Ke V V JU) (i:V):bn X (Ma i 1)=X i i:=by
 simp[bn]
omit [Kd V] [JV V]in
lemma vE {X Y:Ke V V JU} (hX:X.PosDef) (hXY:X<=Y):Y.PosDef:=by
 convert hX.add_posSemidef (Pl.mp hXY) using 1;abel
namespace MG
variable {n m:ℕ} (G:MG n m)
def laplacian (F:JT (Kf m)):Ke (Kf n) (Kf n) JU:=∑e∈F,JZ (G.ag e) (G.ag e)
def an (X:Ke (Kf n) (Kf n) JU) (e:Kf m):JU:=bn X⁻¹ (G.ag e)
lemma uY (F:JT (Kf m)):(G.laplacian F).PosSemidef:=by
 apply Lg
 intro e _
 simpa only[LJ] using Lv (G.ag e)
lemma mo (F:JT (Kf m)) (v:Kf n ->JU):
  bn (G.laplacian F) v=∑e∈F,(v (G.left e)-v (G.right e))^2:=by
 simp only[laplacian,bn,Sz,QN,fI]
 apply Ks rfl
 intro e _
 rw [Lb]
 congr 1
 exact G.er v e
lemma kl (F:JT (Kf m)) (S:JT (Kf n)):
  bn (G.laplacian F) (aN S)=(G.cut F S).card:=by
 rw[G.mo]
 simp only[cut,Nz,Oh,LP]
 apply Ks rfl
 intro e _
 by_cases hl:G.left e∈S<;>by_cases hr:G.right e∈S<;>simp[aN,hl,hr]
lemma tP (S:JT (Kf n)):bn (1:Ke (Kf n) (Kf n) JU) (aN S)=S.card:=by
 simp only[bn,NL,PI,aN]
 simp
def fk:Ke (Kf n) (Kf n) JU:=G.laplacian Ka+(n:JU)⁻¹•1
lemma kx (hn:0<n):G.fk.PosDef:=by
 exact Matrix.PosDef.posSemidef_add (G.uY Ka) (NB.smul (inv_pos.mpr (LR.mpr hn)))
lemma od (S:JT (Kf n)):
  bn G.fk (aN S)=(G.cut Ka S).card+S.card/(n:JU):=by
 rw[fk,oh,fc,G.kl,tP,LQ,<-MJ]
lemma qh {X:Ke (Kf n) (Kf n) JU} (hX:X.PosDef) (e:Kf m):0<=G.an X e:=
 fK hX.inv.posSemidef _
lemma eI {X Y:Ke (Kf n) (Kf n) JU} (hX:X.PosDef) (hY:Y.PosDef)
  (h:Y<=X) (e:Kf m):G.an X e<=G.an Y e:=
 Thin.eI hX hY (Pl.mp h) _
end MG
end Thin
end OAI
namespace OAI
universe uV
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.Elementwise
namespace Thin
variable {V:Type uV} [Kd V] [JV V]
omit [JV V]in
lemma vH:VA {X:Ke V V JU| X.PosSemidef}:=by
 have heq:{X:Ke V V JU| X.PosSemidef}=
   {X| X.IsHermitian}∩⋂v:V ->JU,{X| 0<=bn X v}:=by
  ext X
  simp only[Set.mem_ofPred,Set.mem_inter_iff,Uu]
  exact ⟨λh=>⟨h.isHermitian,fK h⟩,λh=>
   LX h.1 (by simpa only[LJ,bn] using h.2)⟩
 rw[heq]
 apply IsClosed.inter
 ·exact isClosed_eq Qb.matrix_conjTranspose Qb
 ·exact Ph (λv=>Uy La (gq v))
omit [JV V]in
lemma nI (A:Ke V V JU):VA {X:Ke V V JU| A<=X}:=
 vH.preimage (Qb.sub La)
lemma sL {X:Ke V V JU} (hX:X.PosSemidef) {C:JU} (hC:0<=C)
  (yX:∀i,X i i<=C) (i j:V):|X i j|<=C:=by
 have hi:0<=X i i:=by simpa only[lH] using fK hX (Ma i 1)
 have hj:0<=X j j:=by simpa only[lH] using fK hX (Ma j 1)
 have hh:=dt hX (Ma i 1) (Ma j 1)
 simp only[mulVec_single_one,single_one_dotProduct]at hh
 change (X i j)^2<=X i i*X j j at hh
 have hm:=Sw (yX i) (yX j) hj hC
 nlinarith [WV (X i j),Vl (X i j)]
namespace MG
variable {n m:ℕ} (G:MG n m)
def aA:PE (Ke (Kf n) (Kf n) JU):=
 {X| G.fk<=X∧∀S:JT (Kf n),S.Nonempty ->S≠Ka ->
  bn X (aN S)<=3*(G.cut Ka S).card}
lemma lf (hn:0<n) {X:Ke (Kf n) (Kf n) JU} (hX:X∈G.aA):X.PosDef:=
 vE (G.kx hn) hX.1
lemma vh:VA G.aA:=by
 simp only[aA,Set.ofPred_and,Set.ofPred_forall]
 exact (nI _).inter (Ph λS=>Ph λ_=>
  Ph λ_=>Uy (gq _) La)
lemma vg:TG JU G.aA:=by
 intro X hX Y hY a b ha hb hab
 refine ⟨?_,?_⟩
 ·have hh:=Pb (MS hX.1 ha) (MS hY.1 hb)
  simpa only[<-VK,hab,QR] using hh
 ·intro S hS hS'
  rw [oh,fc,fc]
  have hh:=Pb (JX (hX.2 S hS hS') ha)
   (JX (hY.2 S hS hS') hb)
  simpa only[<-UG,hab,ML] using hh
lemma sV (hn:0<n) (hc:G.aC 1):G.aA.Nonempty:=by
 refine ⟨G.fk,OZ,?_⟩
 intro S hS hS'
 rw [G.od]
 have xS:(1:JU)<=(G.cut Ka S).card:=by exact_mod_cast hc S hS hS'
 have xu:(S.card:JU)<=n:=by exact_mod_cast (show S.card<=n by simpa using QY S)
 have hdiv:(S.card:JU)/n<=1:=(PH (LR.mpr hn)).mpr xu
 linarith
lemma indicator_singleton (i:Kf n):aN {i}=Ma i 1:=by
 ext j
 simp [aN,NJ,eq_comm]
lemma qN (hn:2<=n) {X:Ke (Kf n) (Kf n) JU} (hX:X∈G.aA) (i:Kf n):
  X i i<=3*m:=by
 have Aj:({i}:JT (Kf n))≠Ka:=by
  intro he
  have hh:=KD card he
  simp only[QC,Mf,Ld]at hh
  omega
 have hh:=hX.2 {i} (NS _) Aj
 rw [indicator_singleton,lH]at hh
 have hm:((G.cut Ka {i}).card:JU)<=m:=by exact_mod_cast (show (G.cut Ka {i}).card<=m by simpa using QY (G.cut Ka {i}))
 linarith
lemma tV (hn:2<=n):Bornology.IsBounded G.aA:=by
 apply isBounded_iff_forall_norm_le.mpr
 refine ⟨3*m,λX hX=>?_⟩
 have hC:(0:JU)<=3*m:=by positivity
 apply (Tj hC).mpr
 intro i
 apply (Tj hC).mpr
 intro j
 simpa only[NQ] using sL (G.lf (by omega) hX).posSemidef hC
  (G.qN hn hX) i j
lemma tU (hn:2<=n):Tq G.aA:=
 Metric.isCompact_iff_isClosed_bounded.mpr ⟨G.vh,G.tV hn⟩
lemma kN {X:Ke (Kf n) (Kf n) JU} (hX:X.PosDef) (e:Kf m):
  Vu (λY=>G.an Y e) X:=by
 apply (gq (G.ag e)).continuousAt.comp
 apply continuousAt_matrix_inv
 simpa only[Ring.inverse_eq_inv'] using continuousAt_inv₀ hX.det_pos.ne'
lemma kM (hn:0<n) (e:Kf m):Xn (λX=>G.an X e) G.aA:=
 λ_ hX=>(G.kN (G.lf hn hX) e).continuousWithinAt
end MG
end Thin
end OAI
namespace OAI
open Finset Filter
open scoped Topology
namespace Thin.yE
open MG.Hier
lemma dE (a b:JU) {z:JU} (hz:0<z):
  ∀ᶠx:JU in Mh,a+b*Ny x<x^z:=by
 have hc:Lx (λx:JU=>a/x^z) Mh (𝓝 0):=by
  simpa only[MJ,Nk,Pi.inv_apply] using
   ((Vq hz).inv_tendsto_atTop.const_mul a)
 have hl:=(isLittleO_log_rpow_atTop hz).tendsto_div_nhds_zero.const_mul b
 have ht:Lx (λx:JU=>(a+b*Ny x)/x^z) Mh (𝓝 0):=by
  convert hc.add hl using 1<;>simp only[Nk,LZ,WI,Oq]
 filter_upwards [ht.eventually_lt_const (show (0:JU)<1 by norm_num),Lu (0:JU)]with x hx hxp
 exact (div_lt_one (KC hxp _)).mp hx
lemma ba (c:JU) {a b:JU} (hab:a<b):
  ∀ᶠx:JU in Mh,c*x^a<=x^b:=by
 have hh:=(Vq (PO.mpr hab)).eventually (Mg c)
 filter_upwards [hh,Lu (0:JU)]with x hx hxp
 calc
  c*x^a<=x^(b-a)*x^a:=Kb hx (Ln hxp.le _)
  _=x^b:=by rw[<-LN hxp];congr 1;ring
lemma ee (c a b:JU) (hc:0<c) {z:JU} (hz:0<z):
  ∀ᶠx:JU in Mh,Kv 2 (c*x^a)+b<x^z:=by
 filter_upwards [dE (Ny c/Ny 2+b) (a/Ny 2) hz,
  Lu (0:JU)]with x hx hxp
 rw[Kv,Xt hc.ne' (KC hxp a).ne',Xc hxp]
 convert hx using 1;ring
def alpha (x:JU):JU:=x^(-4/5:JU)
def gamma (x:JU):JU:=au (alpha x)
def scale (x:JU):JU:=alpha x*gamma x/32
def rho (x:JU):JU:=1/(2*x^2)
def count (x:JU):ℕ:=⌈x^(1/100:JU)⌉₊
lemma wk (x:JU) (hx:0<x):
  Kv 2 (256/(alpha x)^2)=Kv 2 256+(8/5:JU)/Ny 2*Ny x:=by
 have ha:0<alpha x:=KC hx _
 rw[Kv,Xs (by norm_num) (SX _ ha.ne'),Real.log_pow,
  alpha,Xc hx,Kv]
 ring
lemma pK:
  ∀ᶠx:JU in Mh,(bm (alpha x):JU)<=x^(1/1000:JU):=by
 filter_upwards [dE (Kv 2 256+2) ((8/5:JU)/Ny 2)
  (show 0<(1/1000:JU) by norm_num),Mg (1:JU)]with x hh hx
 have hxp:0<x:=Qu.trans_le hx
 have yC:0<=Kv 2 (256/alpha x^2):=by
  rw[wk x hxp]
  have Jl:=WC hx
  have GA:0<Ny 2:=Real.log_pos (by norm_num)
  have HJ:0<=Kv 2 256:=Ri (by norm_num) (by norm_num)
  positivity
 have hc:=US yC
 dsimp [bm]
 push_cast
 rw [wk x hxp]at hc⊢
 linarith
lemma gamma_pos {x:JU}:0<gamma x:=dH _
lemma rC {x:JU} (hx:0<x):0<scale x:=by
 have ha:0<alpha x:=KC hx _
 have hg:0<gamma x:=gamma_pos
 dsimp [scale];positivity
lemma vJ (x:JU):gamma x<=1:=by
 have hJ:1<=(bm (alpha x):JU):=by
  dsimp[bm]
  push_cast
  have hh:(0:JU)<=⌈Kv 2 (256/alpha x^2)⌉₊:=Km _
  linarith
 have hp:1<=(bm (alpha x):JU)^4:=one_le_pow₀ hJ
 change 1/(4*(bm (alpha x):JU)^4)<=1
 apply (PH (by positivity:(0:JU)<4*(bm (alpha x):JU)^4)).mpr
 linarith
lemma dK:
  ∀ᶠx:JU in Mh,x^(-1/100:JU)<=gamma x:=by
 filter_upwards [pK,
  ba 4 (show (1/250:JU)<1/100 by norm_num),
  Lu (0:JU)]with x hJ hc hx
 have hp:4*(bm (alpha x):JU)^4<=x^(1/100:JU):=by
  calc
   _<=4*(x^(1/1000:JU))^4:=JX
    (KU (Km _) hJ 4) (by norm_num)
   _=4*x^(1/250:JU):=by
    rw[<-SQ,<-Oo hx.le]
    norm_num
   _<=_:=hc
 have hJp:0<(bm (alpha x):JU):=by
  dsimp[bm]
  positivity
 rw[show (-1/100:JU)=-(1/100) by ring,Va hx.le]
 change (x^(1/100:JU))⁻¹<=1/(4*(bm (alpha x):JU)^4)
 simpa only[WK] using one_div_le_one_div_of_le (by positivity) hp
lemma tA {x:JU} (hx:0<x):scale x<=alpha x:=by
 have ha:0<alpha x:=KC hx _
 have hh:=JX (vJ x) ha.le
 dsimp [scale]
 apply (KS (by norm_num:(0:JU)<32)).mpr
 nlinarith
lemma dJ:
  ∀ᶠx:JU in Mh,x^(-41/50:JU)<=scale x:=by
 filter_upwards [dK,
  ba 32 (show (-41/50:JU)< -81/100 by norm_num),
  Lu (0:JU)]with x hg hc hx
 have ha:0<alpha x:=KC hx _
 have hh:=JX hg ha.le
 have heq:alpha x*x^(-1/100:JU)=x^(-81/100:JU):=by
  rw[alpha,<-LN hx]
  norm_num
 rw[heq]at hh
 dsimp [scale]
 apply (Li (by norm_num:(0:JU)<32)).mpr
 nlinarith
lemma count_pos {x:JU} (hx:0<x):0<count x:=
 Nat.ceil_pos.mpr (KC hx _)
lemma wg {x:JU} (hx:1<=x):(count x:JU)<=2*x^(1/100:JU):=by
 have hh:1<=x^(1/100:JU):=Real.one_le_rpow hx (by norm_num)
 have hc:=US (Ln (Wx.trans hx) (1/100:JU))
 change (⌈x^(1/100:JU)⌉₊:JU)<=_
 linarith
lemma rV:
  ∀ᶠx:JU in Mh,(scale x)^(1/10:JU)<=1/(1728*(1024/(1/10:JU)^2)):=by
 have ht:Lx (λx:JU=>x^(-2/25:JU)) Mh (𝓝 0):=by
  convert Mc (show (0:JU)<2/25 by norm_num) using 1;norm_num
 filter_upwards [ht.eventually_lt_const (show (0:JU)<1/(1728*(1024/(1/10:JU)^2)) by norm_num),
  Lu (0:JU)]with x hh hx
 have hl:=QH (rC hx).le (tA hx) (by norm_num:(0:JU)<=1/10)
 have heq:(alpha x)^(1/10:JU)=x^(-2/25:JU):=by
  rw[alpha,<-Oo hx.le]
  norm_num
 rw[heq]at hl
 exact hl.trans hh.le
lemma mR:
  ∀ᶠx:JU in Mh,6144/x<=(scale x)^(1+2*(1/10:JU)):=by
 filter_upwards [dJ,
  ba 6144 (show (-1:JU)< -123/125 by norm_num),
  Lu (0:JU)]with x hs hc hx
 have hh:=QH (Ln hx.le _) hs
  (by norm_num:(0:JU)<=1+2*(1/10:JU))
 rw[<-Oo hx.le]at hh
 norm_num at hh
 norm_num only at hc⊢
 simpa only[QJ,MJ] using hc.trans hh
lemma jF:
  ∀ᶠx:JU in Mh,Kv 2 (16/(alpha x*gamma x))+1<(count x:JU):=by
 filter_upwards [dK,
  ee 16 (81/100) 1 (by norm_num) (show (0:JU)<1/100 by norm_num),
  Lu (0:JU)]with x hg hh hx
 have hb:x^(-81/100:JU)<=alpha x*gamma x:=by
  have h:=JX hg (Ln hx.le (-4/5:JU))
  rw [<-LN hx]at h
  norm_num at h
  norm_num [alpha]at⊢
  exact h
 have CJ:16/(alpha x*gamma x)<=16*x^(81/100:JU):=by
  calc
   _<=16/x^(-81/100:JU):=SK (by norm_num) (KC hx _) hb
   _=_:=by rw[show (-81/100:JU)=-(81/100) by ring,Va hx.le,div_inv_eq_mul]
 have hp:0<16/(alpha x*gamma x):=by
  have ha:0<alpha x:=KC hx _
  have hg:0<gamma x:=gamma_pos
  positivity
 have hl:=(SP (by norm_num:(1:JU)<2) hp (hp.trans_le CJ)).mpr CJ
 have xL:=Wn (x^(1/100:JU))
 dsimp [count]
 linarith
lemma jk:
  ∀ᶠx:JU in Mh,Kv 2 (24/(rho x*(scale x)^2))<(count x:JU):=by
 filter_upwards [dJ,
  ee 48 (91/25) 0 (by norm_num) (show (0:JU)<1/100 by norm_num),
  Lu (0:JU)]with x hs hh hx
 have hs2:x^(-41/25:JU)<=(scale x)^2:=by
  have h:=KU (Ln hx.le _) hs 2
  rw [<-SQ,<-Oo hx.le]at h
  norm_num at h
  norm_num at⊢
  exact h
 have hr:0<rho x:=by dsimp[rho];positivity
 have hp:0<rho x*(scale x)^2:=Ow hr (Nw (rC hx))
 have CJ:24/(rho x*(scale x)^2)<=48*x^(91/25:JU):=by
  apply (KS hp).mpr
  calc
   24=(48*x^(91/25:JU)*rho x)*x^(-41/25:JU):=by
    rw[rho]
    have heq:x^(91/25:JU)*x^(-41/25:JU)=x^2:=by
     rw[<-LN hx]
     norm_num
    field_simp
    nlinarith only[heq]
   _<=(48*x^(91/25:JU)*rho x)*(scale x)^2:=
    JX hs2 (by positivity)
   _=_:=by ring
 have hl:=(SP (by norm_num:(1:JU)<2) (Ou (by norm_num) hp)
  ((Ou (by norm_num) hp).trans_le CJ)).mpr CJ
 exact hl.trans_lt (by simpa only[LZ,count] using hh.trans_le (Wn _))
def fq (x:JU):JU:=
 2*alpha x+2*(count x:JU)*(count x:JU)/
  ((x/8192)*((scale x)^(1/10:JU)/(6912*(1024/(1/10:JU)^2)))*gamma x)
def eP:JU:=8*8192*6912*102400
lemma tZ {x:JU} (hx:0<x):
  fq x=2*alpha x+(2*8192*6912*102400)*((count x:JU)^2)/(x*(scale x)^(1/10:JU)*gamma x):=by
 unfold fq
 norm_num
 field_simp
 ring
lemma ik:
  ∀ᶠx:JU in Mh,x^(227/250:JU)<=x*(scale x)^(1/10:JU)*gamma x:=by
 filter_upwards [dJ,dK,Lu (0:JU)]with x hs hg hx
 have hsp:=QH (Ln hx.le _) hs (by norm_num:(0:JU)<=1/10)
 rw [<-Oo hx.le]at hsp
 have hh:=Sw (JX hsp hx.le) hg (Ln hx.le _)
  (KO hx.le (Ln (rC hx).le _))
 have heq:x*x^((-41/50:JU)*(1/10))*x^(-1/100:JU)=x^(227/250:JU):=by
  calc
   _=x^((1:JU)+(-41/50:JU)*(1/10))*x^(-1/100:JU):=by
    rw[LN hx,Rp]
   _=_:=by rw[<-LN hx];norm_num
 rwa[heq]at hh
lemma ip:
  ∀ᶠx:JU in Mh,fq x<=2*x^(-4/5:JU)+eP*x^(-111/125:JU):=by
 filter_upwards [ik,Mg (1:JU)]with x hd hx
 have hxp:0<x:=Qu.trans_le hx
 have hc:(count x:JU)^2<=4*x^(1/50:JU):=by
  have hh:=KU (Km _) (wg hx) 2
  rw [TX,<-SQ (x^(1/100:JU)) 2,<-Oo hxp.le]at hh
  norm_num at hh
  exact hh
 rw[tZ hxp]
 apply Pb (Ml (2*alpha x))
 calc
  _<=(2*8192*6912*102400)*(4*x^(1/50:JU))/x^(227/250:JU):=
   div_le_div₀ (by positivity) (JX hc (by norm_num))
    (KC hxp _) hd
  _=eP*x^(-111/125:JU):=by
   calc
    _=eP*(x^(1/50:JU)/x^(227/250:JU)):=by unfold eP;ring
    _=_:=by rw[<-Xe hxp];norm_num
lemma il:
  ∀ᶠx:JU in Mh,fq x<=x^(-31/40:JU)/2:=by
 filter_upwards [ip,
  ba 8 (show (-4/5:JU)< -31/40 by norm_num),
  ba (4*eP) (show (-111/125:JU)< -31/40 by norm_num)]
  with x hb h1 h2
 nlinarith
lemma nQ:
  ∀ᶠx:JU in Mh,rho x<=1/1536:=by
 filter_upwards [Mg (100:JU)]with x hx
 have hp:0<2*x^2:=by positivity
 apply (KS hp).mpr
 nlinarith [LW (x-100)]
structure jw (x:JU):Prop where
 xl:2<=x
 small:(scale x)^(1/10:JU)<=1/(1728*(1024/(1/10:JU)^2))
 assignment:6144/x<=(scale x)^(1+2*(1/10:JU))
 wM:rho x<=1/1536
 wU:Kv 2 (16/(alpha x*gamma x))+1<(count x:JU)
 wP:Kv 2 (24/(rho x*(scale x)^2))<(count x:JU)
 qT:fq x<=x^(-31/40:JU)/2
lemma sT:∀ᶠx:JU in Mh,jw x:=by
 filter_upwards [Mg (2:JU),rV,mR,
  nQ,jF,jk,
  il]with x h1 h2 h3 h4 h5 h6 h7
 exact ⟨h1,h2,h3,h4,h5,h6,h7⟩
lemma ve:∃qH:ℕ,2<=qH∧∀q:ℕ,qH<=q ->jw q:=by
 have hh:∀ᶠq:ℕ in Mh,jw q:=
  (Mn:Lx (λq:ℕ=>(q:JU)) Mh Mh).eventually sT
 obtain ⟨qH,hqH⟩:=hh.exists_forall_of_atTop
 exact ⟨Ub 2 qH,Ll _ _,λq hq=>hqH q ((Mx _ _).trans hq)⟩
end Thin.yE
namespace Thin.MG.Hier
open Matrix Finset yE
open scoped Classical MatrixOrder
variable {n m:ℕ} {G:MG n m} {H:Hier n}
lemma eS {q:ℕ} (xo:H.ak G q):G.aC q:=by
 intro S hS hS'
 have hh:=xo Ka H.nh S hS (Kz.mpr ⟨Mo _,hS'⟩)
 have heq:G.ah Ka=Ka:=by ext e;simp[MG.ah]
 rw [heq]at hh
 exact_mod_cast hh
lemma ox:
  ∃qH:ℕ,2<=qH∧∀q:ℕ,qH<=q ->
   ∀(n m:ℕ) (G:MG n m) (H:Hier n),
   H.ak G q ->
   ∀M:JT (JT (Kf n)),M⊆H.nodes ->
   (∀t∈M,t≠Ka) ->
   (∀t∈M,((G.cut Ka t).card:JU)/q<=(H.ab G t).card) ->
   ∃D:Ke (Kf n) (Kf n) JU,D.PosDef∧
    (∀S:JT (Kf n),S.Nonempty ->S≠Ka ->
     aN S⬝ᵥ (D*ᵥ aN S)<=((G.cut Ka S).card:JU))∧
    (∀t∈M,ye.bw G.ag (H.ab G) t D<=
     (q:JU)^(-31/40:JU)):=by
 obtain ⟨qH,hqH,yM⟩:=ve
 refine ⟨qH,hqH,?_⟩
 intro q hq n m G H xo M hM xp xy
 have hg:=yM q hq
 have zX:0<q:=Lm (by omega:0<qH) hq
 have hqp:(0:JU)<q:=LR.mpr zX
 have hq1:(1:JU)<=q:=Sv (by norm_num) hg.xl
 have hα:0<alpha q:=KC hqp _
 have zl:alpha q<=1:=Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
 have hρ:0<rho q:=by dsimp[rho];positivity
 have hr:∀t∈M,(q:JU)*rho q*((G.cut Ka t).card:JU)<=(H.ab G t).card:=by
  intro t ht
  have heq:(q:JU)*rho q*((G.cut Ka t).card:JU)=((G.cut Ka t).card:JU)/q/2:=by
   unfold rho
   field_simp
  rw[heq]
  have hp:(0:JU)<=((G.cut Ka t).card:JU)/q:=LV (Km _) hqp.le
  exact (by linarith:((G.cut univ t).card:JU)/q/2<=((G.cut univ t).card:JU)/q).trans (xy t ht)
 have hη:0<(q:JU)^(-31/40:JU)/2:=by positivity
 obtain ⟨D,hD,hb,hc⟩:=kq zX (count_pos hqp) (count_pos hqp)
  (eS xo) xo M hM xp hα zl
  (by norm_num:(0:JU)<1/10) (by norm_num:(1/10:JU)<1/3)
  hρ hg.wM hg.small hg.assignment hr hg.wU hg.wP hη
 refine ⟨D,hD,λS hS hS'=>(hc S hS hS').le,?_⟩
 intro t ht
 have hh:=hb t ht
 have CF:cz q (count q) (count q) (alpha q) (1/10)=fq q:=rfl
 rw [CF]at hh
 linarith [hg.qT]
end Thin.MG.Hier
end OAI
namespace OAI
universe uE uI uV uI2
open Finset Submodule
namespace Thin.xm
variable {E:Type uE} {I:Type uI} {V:Type uV} [Kd E] [JV E] [Kd I] [JV I]
 [PJ V] [Wb JU V] [Kn JU V]
abbrev span (v:E ->V) (s:JT E):OG JU V:=
 MI JU (v '' (s:PE E))
omit [Kd E] [JV E] [Kn JU V]in
lemma span_mono (v:E ->V) {s t:JT E} (h:s⊆t):span v s<=span v t:=
 UW (Set.image_mono h)
omit [Kd E] [Kn JU V]in
lemma span_insert (v:E ->V) (s:JT E) (e:E):
  span v (MT e s)=MI JU (MT (v e) (v '' (s:PE E))):=by
 simp only[span,Ud,Set.image_insert_eq]
omit [Kd E] [JV E] [Kn JU V]in
lemma bK (v:E ->V) {s:JT E} {e:E} (he:e∈s):
 v e∈span v s:=Oa ⟨e,he,rfl⟩
omit [Kd E] [JV E] [Kn JU V]in
lemma bG (v:E ->V) {s:JT E} {W:OG JU V}:
  span v s<=W↔∀e∈s,v e∈W:=by
 rw[SS]
 constructor
 ·intro h e he;exact h ⟨e,he,rfl⟩
 ·rintro h x ⟨e,he,rfl⟩;exact h e he
omit [Kd E] [JV E] [Kn JU V]in
lemma eo (v:E ->V) {s:JT E} (hs:Mt JU v s):
  JY JU (span v s)=s.card:=by
 have heq:Tv (λe:(s:PE E)=>v e)=v '' (s:PE E):=by
  ext x;simp
 have h:=Ux hs.linearIndependent
 change JY JU (MI JU (Tv (λe:(s:PE E)=>v e)))=_ at h
 rw [heq]at h
 simpa using h
omit [Kd E] [Kn JU V]in
lemma rq (v:E ->V) {s:JT E}
  (hs:Mt JU v s) {x:V} {l:E→₀ JU}
  (hl:l∈Vy JU JU (s:PE E))
  (hx:Nh JU v l=x) {f:E} (hf:f∈l.support):
  x∉span v (s.erase f):=by
 intro h
 obtain ⟨l',hl',hx'⟩:=(MP JU).mp h
 have Iu:l'∈Vy JU JU (s:PE E):=by
  rw[Pp]at hl'⊢
  exact hl'.trans (LS _ _)
 have heq:l=l':=(linearIndepOn_iffₛ.mp hs) l hl l' Iu (hx.trans hx'.symm)
 have hz:l' f=0:=by
  apply Finsupp.notMem_support_iff.mp
  intro It
  have:=((Pp JU l').mp hl') It
  simp at this
 exact (Qo.mp hf) (heq▸hz)
def Valid (v:E ->V) (F:I ->JT E):Prop:=
 (∀i,Mt JU v (F i:PE E))∧VG (λi j=>Kr (F i) (F j))
abbrev State (v:E ->V) (I:Type uI2) [Kd I]:={F:I ->JT E//Valid v F}
def eV {v:E ->V} (F:State v I):ℕ:=∑i,(F.1 i).card
def unused {v:E ->V} (F:State v I) (e:E):Prop:=∀i,e∉F.1 i
omit [Kd E] [JV E] [Kd I] [JV I] [Kn JU V]in
lemma vN (v:E ->V):Valid v (λ_:I=>∅):=by
 constructor
 ·intro i;simp
 ·intro i j h;simp
omit [Kd E] [JV E] [Kn JU V]in
lemma pV {v:E ->V} (F:State v I) (i:I) (s:JT E)
  (hs:Mt JU v (s:PE E))
  (hd:∀j,j≠i ->Kr s (F.1 j)):Valid v (Kj F.1 i s):=by
 constructor
 ·intro j
  by_cases h:j=i
  ·subst j;simpa using hs
  ·simpa[Ku h] using F.2.1 j
 ·intro j k hjk
  by_cases hj:j=i
  ·subst j
   simpa [Ku (Nv hjk)] using hd k (Nv hjk)
  ·by_cases hk:k=i
   ·subst k
    simpa [Ku hj] using (hd j hj).symm
   ·simpa[Ku hj,Ku hk] using F.2.2 hjk
omit [Kd E] [JV I] [Kn JU V]in
lemma fS {v:E ->V} (F:State v I) {i:I} {s:JT E}
  (hs:s⊆F.1 i) {e:E} (he:unused F e):
  ∀j,j≠i ->Kr (MT e s) (F.1 j):=by
 intro j hj
 rw [Finset.disjoint_insert_left]
 exact ⟨he j,(F.2.2 (Nv hj)).mono_left hs⟩
omit [Kd E] [JV E] [Kn JU V]in
lemma sn {v:E ->V} (F:State v I) {i:I} {s:JT E}
  (h:Valid v (Kj F.1 i s)):
  eV (⟨Kj F.1 i s,h⟩:State v I)+(F.1 i).card=eV F+s.card:=by
 unfold eV
 have hsum:=Finset.sum_update_of_mem (Ki i) (λj=>(F.1 j).card) s.card
 have heq:(λj=>((Kj F.1 i s) j).card)=
   Kj (λj=>(F.1 j).card) i s.card:=by
  ext j;by_cases hj:j=i<;>simp[hj,Ku]
 rw[heq]
 rw [<-NP _ _ (Ki i)]
 rw [<-NP (Ka:JT I) _ (Ki i)]
 simp only[Mr]
 have he:∑j∈Ka.erase i,
   Kj (λj=>(F.1 j).card) i s.card j=
   ∑j∈Ka.erase i,(F.1 j).card:=by
  apply Ks rfl
  intro j hj
  exact Ku (LF.mp hj).1 _ _
 rw[he]
 omega
omit [JV E] [JV I] [Kn JU V]in
lemma gN (v:E ->V):
  ∃F:State v I,∀F':State v I,eV F'<=eV F:=by
 classical
 let:Kd (State v I):=Fintype.ofFinite _
 have hne:(Ka:JT (State v I)).Nonempty:=
  ⟨⟨λ_=>∅,vN v⟩,Ki _⟩
 obtain ⟨F,_,hF⟩:=Pj (Ka:JT (State v I)) eV hne
 exact ⟨F,λF'=>hF F' (Ki _)⟩
omit [Kd E] [Kn JU V]in
lemma kX {v:E ->V} {F:State v I}
  (hF:∀F':State v I,eV F'<=eV F) {e:E} (he:unused F e) (i:I):
  v e∈span v (F.1 i):=by
 by_contra h
 have hs:Mt JU v (MT e (F.1 i):JT E):=by
  simpa only[Ud] using (F.2.1 i).insert h
 have hv:=pV F i _ hs (fS F (LO _) he)
 have hc:=sn F hv
 have hu:=hF ⟨_,hv⟩
 rw [Ng (he i)]at hc
 omega
def uo {v:E ->V} (F F':State v I):Prop:=
 ∃i e f,unused F e∧f∈F.1 i∧
  F'.1=Kj F.1 i (MT e ((F.1 i).erase f))
omit [Kd E] [Kn JU V]in
lemma gb {v:E ->V} {F F':State v I} {i:I} {e f:E}
  (he:unused F e) (hf:f∈F.1 i)
  (h:F'.1=Kj F.1 i (MT e ((F.1 i).erase f))):unused F' f:=by
 intro j
 rw [h]
 by_cases hj:j=i
 ·subst j
  have hfe:f≠e:=by rintro rfl;exact he i hf
  simp [hfe]
 ·rw[Ku hj]
  exact λhfj=>Kp.mp (F.2.2 (Nv hj)) hf hfj
omit [Kd E] [Kn JU V]in
lemma uo.xc {v:E ->V} {F F':State v I} (h:uo F F'):eV F'=eV F:=by
 obtain ⟨i,e,f,he,hf,heq⟩:=h
 have hv:Valid v (Kj F.1 i (MT e ((F.1 i).erase f))):=heq▸F'.2
 have hc:=sn F hv
 have zx:(⟨_,hv⟩:State v I)=F':=MB heq.symm
 rw[zx,Ng (λhh=>he i (LF.mp hh).2),
  OM hf]at hc
 have DU:=Ly.mpr ⟨f,hf⟩
 omega
omit [Kd E] [Kn JU V]in
lemma qk {v:E ->V} {F F':State v I}
  (h:MD uo F F'):eV F'=eV F:=by
 induction h with
 | refl=>rfl
 | @tail F' F'' hr hm ih=>exact hm.xc.trans ih
omit [Kd E] [Kn JU V]in
lemma qj {v:E ->V} {F F':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (h:MD uo F F'):∀G:State v I,eV G<=eV F':=by
 intro G
 rw [qk h]
 exact hF G
def bc {v:E ->V} (F:State v I):JT E:=by
 classical
 exact Ka.filter λe=>∃F',MD uo F F'∧unused F' e
omit [Kn JU V]in
lemma iF {v:E ->V} {F:State v I} {e:E}:
  e∈bc F↔∃F',MD uo F F'∧unused F' e:=by
 classical
 simp[bc]
omit [Kn JU V]in
lemma ef {v:E ->V} {F F':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (hr:MD uo F F') {e:E} (he:unused F' e) (i:I):
  v e∈span v (F'.1 i∩bc F):=by
 have hsp:=kX (qj hF hr) he i
 obtain ⟨l,hl,hle⟩:=(MP JU).mp hsp
 apply (MP JU).mpr
 refine ⟨l,?_,hle⟩
 rw [Pp]
 intro f hf
 have hfi:f∈F'.1 i:=(Pp JU l).mp hl hf
 refine KH.mpr ⟨hfi,iF.mpr ?_⟩
 have hex:=rq v (F'.2.1 i) hl hle hf
 have hs:Mt JU v (MT e ((F'.1 i).erase f):JT E):=by
  simpa only[Ud] using
   ((F'.2.1 i).mono (LS _ _)).insert hex
 have hv:=pV F' i _ hs
  (fS F' (LS _ _) he)
 let F'':State v I:=⟨_,hv⟩
 have hm:uo F' F'':=⟨i,e,f,he,hfi,rfl⟩
 exact ⟨F'',hr.tail hm,gb he hfi rfl⟩
omit [Kn JU V]in
lemma mL {v:E ->V} {F F' F'':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (hr:MD uo F F') (hm:uo F' F'') (j:I):
  span v (F''.1 j∩bc F)=span v (F'.1 j∩bc F):=by
 obtain ⟨i,e,f,he,hf,hup⟩:=hm
 by_cases hji:j=i
 ·subst j
  have heU:v e∈span v (F'.1 i∩bc F):=ef hF hr he i
  have hfU:v f∈span v (F''.1 i∩bc F):=
   ef hF (hr.tail ⟨i,e,f,he,hf,hup⟩)
    (gb he hf hup) i
  apply LA
  ·apply (bG v).mpr
   intro g hg
   have hgU:=(KH.mp hg).2
   have hg':=(KH.mp hg).1
   rw [hup,Mr]at hg'
   rcases KQ.mp hg' with rfl| hg'
   ·exact heU
   ·exact bK v (KH.mpr ⟨(LF.mp hg').2,hgU⟩)
  ·apply (bG v).mpr
   intro g hg
   by_cases hgf:g=f
   ·subst g;exact hfU
   ·apply bK v
    apply KH.mpr
    refine ⟨?_,(KH.mp hg).2⟩
    rw [hup,Mr]
    exact Nd (LF.mpr ⟨hgf,(KH.mp hg).1⟩)
 ·rw[hup,Ku hji]
omit [Kn JU V]in
lemma iZ {v:E ->V} {F F':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (hr:MD uo F F') (i:I):
  span v (F'.1 i∩bc F)=span v (F.1 i∩bc F):=by
 induction hr with
 | refl=>rfl
 | @tail F' F'' hr hm ih=>exact (mL hF hr hm i).trans ih
omit [Kn JU V]in
lemma kG {v:E ->V} {F:State v I}
  (hF:∀G:State v I,eV G<=eV F) (i:I):
  span v (bc F)=span v (F.1 i∩bc F):=by
 apply LA
 ·apply (bG v).mpr
  intro e he
  obtain ⟨F',hr,he'⟩:=iF.mp he
  rw [<-iZ hF hr i]
  exact ef hF hr he' i
 ·exact span_mono v Pe
omit [Kn JU V]in
lemma jo {v:E ->V} {F:State v I}
  (hF:∀G:State v I,eV G<=eV F):
  eV F=(Ka\bc F).card+
   Kl I*JY JU (span v (bc F)):=by
 classical
 have xw:Ka\bc F=
   Ka.biUnion (λi=>F.1 i\bc F):=by
  ext e
  simp only[KA,Ki,Ms,KK]
  constructor
  ·intro he
   have FL:∃i,e∈F.1 i:=by
    by_contra h
    have hu:unused F e:=by simpa only[unused,not_exists] using h
    exact he (iF.mpr ⟨F,Ss,hu⟩)
   obtain ⟨i,hi⟩:=FL
   exact ⟨i,hi,he⟩
  ·rintro ⟨i,hi,he⟩;exact he
 have GV:(↑(Ka:JT I):PE I).PairwiseDisjoint
   (λi=>F.1 i\bc F):=by
  intro i _ j _ hij
  exact (F.2.2 hij).mono Lw Lw
 have yW (i:I):(F.1 i∩bc F).card=
   JY JU (span v (bc F)):=by
  rw[kG hF i]
  exact (eo v ((F.2.1 i).mono PU)).symm
 rw[xw,Qf GV]
 calc
  eV F=∑i,((F.1 i\bc F).card+(F.1 i∩bc F).card):=by
   apply Ks rfl
   intro i _
   exact (Finset.card_sdiff_add_card_inter _ _).symm
  _=(∑i,(F.1 i\bc F).card)+
    Kl I*JY JU (span v (bc F)):=by
   simp_rw[yW,KP]
   simp
lemma om (v:E ->V)
  (xS:∀U:JT E,
   Kl I*JY JU (span v Ka)<=
    (Ka\U).card+Kl I*JY JU (span v U)):
  ∃F:State v I,∀i,span v (F.1 i)=span v Ka:=by
 obtain ⟨F,hF⟩:=gN (I:=I) v
 have hle (i:I):(F.1 i).card<=JY JU (span v Ka):=by
  rw[<-eo v (F.2.1 i)]
  exact QL (span_mono v (Mo _))
 have yZ:eV F=Kl I*JY JU (span v Ka):=by
  apply LA
  ·calc
    eV F<=∑_i:I,JY JU (span v Ka):=
     Kq λi _=>hle i
    _=_:=by simp
  ·rw[jo hF]
   exact xS (bc F)
 have Aq (i:I):(F.1 i).card=JY JU (span v Ka):=by
  apply (PS (λi (_:i∈(Ka:JT I))=>hle i)).mp ?_ i
   (Ki i)
  simpa[eV] using yZ
 refine ⟨F,λi=>?_⟩
 apply Submodule.eq_of_le_of_finrank_eq (span_mono v (Mo _))
 rw [eo v (F.2.1 i),Aq]
omit [Kd E] [Kn JU V]in
lemma jS (v:E ->V) (T U:JT E):
  span (λe=>if e∈T then v e else 0) U=span v (U∩T):=by
 classical
 apply LA
 ·apply (bG _).mpr
  intro e he
  by_cases heT:e∈T
  ·simp only[NO heT]
   exact bK v (KH.mpr ⟨he,heT⟩)
  ·simp[heT]
 ·apply (bG _).mpr
  intro e he
  have hm:=bK (λe=>if e∈T then v e else 0) (KH.mp he).1
  simpa only[NO (KH.mp he).2] using hm
lemma fA (v:E ->V) (T:JT E)
  (xS:∀U:JT E,U⊆T ->
   Kl I*JY JU (span v T)<=
    (T\U).card+Kl I*JY JU (span v U)):
  ∃F:I ->JT E,Valid v F∧∀i,F i⊆T∧span v (F i)=span v T:=by
 classical
 let w:E ->V:=λe=>if e∈T then v e else 0
 have Cz:∀U:JT E,Kl I*JY JU (span w Ka)<=
   (Ka\U).card+Kl I*JY JU (span w U):=by
  intro U
  have hw (A:JT E):span w A=span v (A∩T):=jS v T A
  rw [hw,hw,Vx]
  have h:=xS (U∩T) Pe
  apply h.trans
  apply Og
  apply KG
  intro e he
  simp only[KA,KH,Ki,Ms]at he⊢
  tauto
 obtain ⟨F,hF⟩:=om (I:=I) w Cz
 have xC (i:I):F.1 i⊆T:=by
  intro e he
  have hz:=(F.2.1 i).ne_zero he
  by_contra h
  exact hz (by simp[w,h])
 refine ⟨F.1,⟨?_,F.2.2⟩,λi=>⟨xC i,?_⟩⟩
 ·intro i
  apply (F.2.1 i).congr
  intro e he
  simp [w,xC i he]
 ·have heq:=hF i
  simpa only[w,jS,Finset.inter_eq_left.mpr (xC i),Vx] using heq
end Thin.xm
namespace Thin.MG
variable {n m:ℕ} (G:MG n m)
abbrev aq (T:JT (Kf m)):=xm.span G.ag T
def iv (T:JT (Kf m)) (u v:Kf n):Prop:=
 point u -point v∈G.aq T
lemma rE (T:JT (Kf m)) (u:Kf n):G.iv T u u:=by
 simp[iv]
lemma kK {T:JT (Kf m)} {u v:Kf n} (h:G.iv T u v):G.iv T v u:=by
 change point v -point u∈G.aq T
 simpa only[neg_sub] using (G.aq T).neg_mem h
lemma iV {T:JT (Kf m)} {u v w:Kf n}
  (huv:G.iv T u v) (hvw:G.iv T v w):G.iv T u w:=by
 change point u -point w∈G.aq T
 simpa only[Vp] using (G.aq T).add_mem huv hvw
def components (T:JT (Kf m)):Setoid (Kf n)where
 r:=G.iv T
 iseqv:=⟨G.rE T,G.kK,G.iV⟩
def rep (T:JT (Kf m)) (u:Kf n):Kf n:=(Quotient.mk (G.components T) u).out
lemma kO (T:JT (Kf m)) (u:Kf n):G.iv T (G.rep T u) u:=
 Quotient.mk_out (s:=G.components T) u
lemma gp (T:JT (Kf m)) (u v:Kf n):G.rep T u=G.rep T v↔G.iv T u v:=by
 constructor
 ·intro h
  exact G.iV (G.kK (G.kO T u)) (h▸G.kO T v)
 ·intro h
  exact KD Quotient.out (Quotient.sound h)
lemma iX (T:JT (Kf m)) (u:Kf n):G.rep T (G.rep T u)=G.rep T u:=
 (G.gp T _ _).mpr (G.kO T u)
lemma iW {T:JT (Kf m)} {e:Kf m} (he:e∈T):
 G.iv T (G.left e) (G.right e):=xm.bK G.ag he
lemma gC {T:JT (Kf m)} {e:Kf m} (he:e∈T):
  G.rep T (G.left e)=G.rep T (G.right e):=
 (G.gp T _ _).mpr (G.iW he)
abbrev ca (T:JT (Kf m)) (u:Kf n):Kf n ->JU:=
 point u -point (G.rep T u)
lemma qi (T:JT (Kf m)) (u:Kf n):G.ca T u∈G.aq T:=
 G.kK (G.kO T u)
lemma jA (T:JT (Kf m)):
  VB JU (λu:{u:Kf n//G.rep T u≠u}=>G.ca T u):=by
 apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (λu=>Lj u.1)
 ·intro u v huv
  have HT:u.1≠v.1:=λh=>huv (MB h)
  have hru:u.1≠G.rep T v.1:=by
   intro h
   have:=G.iX T v.1
   rw [<-h]at this
   exact u.2 this
  simp[ca,point,HT,hru]
 ·intro u
  simp [ca,point,(Nv u.2)]
lemma oE (T:JT (Kf m)):
  G.aq T=MI JU
   (Tv (λu:{u:Kf n//G.rep T u≠u}=>G.ca T u)):=by
 classical
 apply LA
 ·apply (xm.bG G.ag).mpr
  intro e he
  have Ad (u:Kf n):G.ca T u∈MI JU
    (Tv (λu:{u:Kf n//G.rep T u≠u}=>G.ca T u)):=by
   by_cases hu:G.rep T u=u
   ·simp[ca,hu]
   ·exact Oa ⟨⟨u,hu⟩,rfl⟩
  have h:=(MI JU _).sub_mem (Ad (G.left e)) (Ad (G.right e))
  have heq:G.ca T (G.left e) -G.ca T (G.right e)=G.ag e:=by
   dsimp[ca,ag]
   rw [G.gC he]
   abel
  rwa[heq]at h
 ·apply SS.mpr
  rintro x ⟨u,rfl⟩
  exact G.qi T u
def bo (T:JT (Kf m)):ℕ:=(Ka.image (G.rep T)).card
lemma dh (T:JT (Kf m)):
  JY JU (G.aq T)=n -G.bo T:=by
 classical
 rw[G.oE,Ux (G.jA T),
  Fintype.card_subtype_compl]
 have heq:Ka.image (G.rep T)=Ka.filter (λu=>G.rep T u=u):=by
  ext u
  simp only[Ko,Ki,Ms,JW]
  constructor
  ·rintro ⟨v,rfl⟩
   exact G.iX T v
  ·intro hu
   exact ⟨u,hu⟩
 simp only[bo,heq,Ld,Fintype.card_subtype]
lemma fm (S:JT (Kf n)) (v:Kf n):
  (∑u∈S,Lj u:(Kf n ->JU)→ₗ[JU] JU) (point v)=
   if v∈S then 1 else 0:=by
 simp[UO,point,NJ,Vg]
lemma cK (T:JT (Kf m)):
  G.Connected T↔∀u v,G.iv T u v:=by
 classical
 constructor
 ·intro xo u v
  by_contra huv
  let S:=Ka.filter (λw=>G.iv T w v)
  have hS:S.Nonempty:=⟨v,by simp[S,G.rE]⟩
  have zU:S≠Ka:=by
   intro heq
   have hu:u∈S:=heq▸Ki u
   exact huv (by simpa[S] using hu)
  obtain ⟨e,he⟩:=xo S hS zU
  obtain ⟨heT,GQ⟩:=JW.mp he
  rcases GQ with ⟨hl,hr⟩| ⟨hr,hl⟩
  ·have hl':G.iv T (G.left e) v:=by simpa[S] using hl
   have hr':=G.iV (G.kK (G.iW heT)) hl'
   exact hr (by simpa[S] using hr')
  ·have hr':G.iv T (G.right e) v:=by simpa[S] using hr
   have hl':=G.iV (G.iW heT) hr'
   exact hl (by simpa[S] using hl')
 ·intro zx S hS zU
  by_contra xS
  have yd:G.cut T S=∅:=MU.mp xS
  let f:(Kf n ->JU)→ₗ[JU] JU:=∑u∈S,Lj u
  have Bh:G.aq T<=Ta f:=by
   apply (xm.bG G.ag).mpr
   intro e he
   have EJ:G.left e∈S↔G.right e∈S:=by
    have h:¬((G.left e∈S∧G.right e∉S)∨
      (G.right e∈S∧G.left e∉S)):=by
     intro hc
     have:e∈G.cut T S:=JW.mpr ⟨he,hc⟩
     simp [yd]at this
    tauto
   change f (G.ag e)=0
   rw [ag,Oj]
   change (∑u∈S,Lj u:(Kf n ->JU)→ₗ[JU] JU) (point (G.left e)) -
    (∑u∈S,Lj u:(Kf n ->JU)→ₗ[JU] JU) (point (G.right e))=0
   simp only[fm]
   simp only[EJ,TC]
  obtain ⟨u,hu⟩:=hS
  have hv:∃v,v∉S:=by
   by_contra h
   push Not at h
   exact zU (Ug h)
  obtain ⟨v,hv⟩:=hv
  have hz:=Bh (zx u v)
  change f (point u -point v)=0 at hz
  rw [Oj]at hz
  change (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point u) -
   (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point v)=0 at hz
  simp[fm,hu,hv]at hz
lemma gO {T U:JT (Kf m)}
  (h:G.aq T=G.aq U) (hT:G.Connected T):G.Connected U:=by
 rw[G.cK]at hT⊢
 intro u v
 change point u -point v∈G.aq U
 rw [<-h]
 exact hT u v
lemma aG (T:JT (Kf m)):
  G.SpanningTree T↔G.Connected T∧Mt JU G.ag (T:PE (Kf m)):=by
 constructor
 ·rintro ⟨xo,yf⟩
  refine ⟨xo,RF.mpr ?_⟩
  intro e he Iz
  have hd:G.ag e∈G.aq (T.erase e):=by
   simpa only[aq,xm.span,VW] using Iz
  have heq:G.aq T=G.aq (T.erase e):=by
   calc
    G.aq T=G.aq (MT e (T.erase e)):=by rw[UL he]
    _=G.aq (T.erase e):=by
     change xm.span G.ag (MT e (T.erase e))=_
     rw [xm.span_insert,Submodule.span_insert_eq_span hd]
  exact yf e he (G.gO heq xo)
 ·rintro ⟨xo,EI⟩
  refine ⟨xo,λe he IA=>?_⟩
  have hnot:=RF.mp EI e he
  apply hnot
  have zx:=(G.cK (T.erase e)).mp IA (G.left e) (G.right e)
  simpa only[iv,ag,aq,xm.span,VW] using zx
lemma di (hn:0<n) (T:JT (Kf m)):0<G.bo T:=by
 apply Ly.mpr
 exact ⟨G.rep T ⟨0,hn⟩,Ko.mpr ⟨⟨0,hn⟩,Ki _,rfl⟩⟩
lemma fT (T:JT (Kf m)):G.bo T<=n:=by
 exact (Oy).trans_eq (Mf.trans (Ld n))
lemma ks {T:JT (Kf m)} (hn:0<n) (hc:G.Connected T):
  G.bo T=1:=by
 apply TD.mpr
 let u:Kf n:=⟨0,hn⟩
 refine ⟨G.rep T u,?_⟩
 ext v
 constructor
 ·intro hv
  obtain ⟨w,_,rfl⟩:=Ko.mp hv
  exact KF.mpr ((G.gp T w u).mpr ((G.cK T).mp hc w u))
 ·intro hv
  have hv':=KF.mp hv
  subst v
  exact Ko.mpr ⟨u,Ki _,rfl⟩
lemma jq {T:JT (Kf m)} (hn:0<n) (hc:G.Connected T):
  JY JU (G.aq T)=n -1:=by
 rw[G.dh,G.ks hn hc]
lemma jM {T:JT (Kf m)} (hn:0<n) (hT:G.SpanningTree T):T.card=n -1:=by
 rw[<-xm.eo G.ag ((G.aG T).mp hT).2]
 exact G.jq hn hT.1
def aj (T:JT (Kf m)) (p:Kf n ->Kf n):JT (Kf m):=
 T.filter λe=>p (G.left e)≠p (G.right e)
def aZ (p:Kf n ->Kf n):ℕ:=(Ka.image p).card
def ar (T:JT (Kf m)) (r:ℕ):Prop:=
 ∃F:Kf r ->JT (Kf m),
  (∀i,F i⊆T∧G.SpanningTree (F i))∧VG (λi j=>Kr (F i) (F j))
lemma cj {T:JT (Kf m)}
  (hc:G.bo T=1):G.Connected T:=by
 rw[G.cK]
 have ⟨v,hv⟩:=TD.mp hc
 intro a b
 have ha:G.rep T a∈Ka.image (G.rep T):=
  Ko.mpr ⟨a,Ki _,rfl⟩
 have hb:G.rep T b∈Ka.image (G.rep T):=
  Ko.mpr ⟨b,Ki _,rfl⟩
 rw[hv,KF]at ha hb
 exact (G.gp T a b).mp (ha.trans hb.symm)
lemma es (T U:JT (Kf m)):
  G.aj T (G.rep U)⊆T\U:=by
 intro e he
 obtain ⟨heT,hec⟩:=JW.mp he
 exact KA.mpr ⟨heT,λheU=>hec (G.gC heU)⟩
lemma kr (T:JT (Kf m)):G.aj T (G.rep T)=∅:=by
 apply RH
 intro e he
 have:=G.es T T he
 simp at this
lemma gr (T:JT (Kf m)) {r:ℕ} (hr:0<r) (hn:0<n)
  (hp:∀p:Kf n ->Kf n,r*(aZ p -1)<=(G.aj T p).card):
  G.ar T r:=by
 have hc:G.Connected T:=by
  have h:=hp (G.rep T)
  rw [G.kr,SB]at h
  change r*(G.bo T -1)<=0 at h
  have xB:=G.di hn T
  have hz:G.bo T -1=0:=by nlinarith
  exact G.cj (by omega)
 have Cz:∀U:JT (Kf m),U⊆T ->
   Kl (Kf r)*JY JU (xm.span G.ag T)<=
    (T\U).card+Kl (Kf r)*JY JU (xm.span G.ag U):=by
  intro U hUT
  change Kl (Kf r)*JY JU (G.aq T)<=
   (T\U).card+Kl (Kf r)*JY JU (G.aq U)
  rw[Ld,G.jq hn hc,G.dh]
  have DQ:=hp (G.rep U)
  have xZ:=KG (G.es T U)
  have hcp:=G.di hn U
  have JO:=G.fT U
  change r*(G.bo U -1)<=(G.aj T (G.rep U)).card at DQ
  have Iq:n -1=(G.bo U -1)+(n -G.bo U):=by omega
  rw [Iq,Wo]
  exact Og (DQ.trans xZ) _
 obtain ⟨F,hv,hF⟩:=xm.fA G.ag T Cz
 refine ⟨F,λi=>?_,hv.2⟩
 refine ⟨(hF i).1,(G.aG (F i)).mpr ⟨?_,hv.1 i⟩⟩
 exact G.gO (hF i).2.symm hc
lemma pe (T:JT (Kf m)) (p:Kf n ->Kf n):
  (∑c∈Ka.image p,(G.cut T (Ka.filter (p ·=c))).card)=
   2*(G.aj T p).card:=by
 classical
 simp only[cut,aj,Nz,LP,
  JW,Ki,Ms]
 rw[NA]
 calc
  _=∑e∈T,if p (G.left e)≠p (G.right e)then 2 else 0:=by
   apply Ks rfl
   intro e he
   by_cases h:p (G.left e)=p (G.right e)
   ·simp[h]
   ·rw[NO h]
    have hl:p (G.left e)∈Ka.image p:=Ko.mpr ⟨_,Ki _,rfl⟩
    have hr:p (G.right e)∈Ka.image p:=Ko.mpr ⟨_,Ki _,rfl⟩
    rw [Finset.sum_eq_add (p (G.left e)) (p (G.right e)) h]
    ·simp[h,Nv h]
    ·intro c hc hh
     simp [Nv hh.1,Nv hh.2]
    ·exact λhh=>(hh hl).elim
    ·exact λhh=>(hh hr).elim
  _=_:=by rw[Lh];apply Ks rfl;intros;split_ifs<;>omega
lemma lL (p:Kf n ->Kf n) (hp:1<aZ p) (c:Kf n):
  Ka.filter (p ·=c)≠Ka:=by
 intro h
 have him:Ka.image p⊆{c}:=by
  intro d hd
  obtain ⟨v,hv,rfl⟩:=Ko.mp hd
  have hv':v∈Ka.filter (p ·=c):=by rw[h];exact Ki v
  simpa using hv'
 have:aZ p<=1:=by simpa[aZ] using KG him
 omega
lemma jm {r:ℕ} (hr:0<r) (hn:0<n)
  (hc:G.aC (2*r)):G.ar Ka r:=by
 apply G.gr _ hr hn
 intro p
 by_cases hp:aZ p<=1
 ·have:aZ p -1=0:=by omega
  simp [this]
 have hp':1<aZ p:=by omega
 have hsum:(∑c∈Ka.image p,2*r)<=
   ∑c∈Ka.image p,(G.cut Ka (Ka.filter (p ·=c))).card:=by
  apply Kq
  intro c hc'
  obtain ⟨v,hv,rfl⟩:=Ko.mp hc'
  exact hc _ ⟨v,by simp⟩ (lL p hp' _)
 rw[G.pe]at hsum
 simp only[LG,KL]at hsum
 change aZ p*(2*r)<=_ at hsum
 have:r*aZ p<=(G.aj Ka p).card:=by nlinarith
 exact (Nat.mul_le_mul_left r (Nat.sub_le _ _)).trans this
lemma gJ {U:JT (Kf m)} {p:Kf n ->Kf n}
  (hp:∀e∈U,p (G.left e)=p (G.right e)) {u v:Kf n}
  (huv:G.iv U u v):p u=p v:=by
 classical
 by_contra h
 let S:=Ka.filter (λw=>p w=p u)
 let f:(Kf n ->JU)→ₗ[JU] JU:=∑w∈S,Lj w
 have Bh:G.aq U<=Ta f:=by
  apply (xm.bG G.ag).mpr
  intro e he
  change f (G.ag e)=0
  rw [ag,Oj]
  change (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point (G.left e)) -
   (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point (G.right e))=0
  simp[fm,S,hp e he]
 have hz:=Bh huv
 change f (point u -point v)=0 at hz
 rw [Oj]at hz
 change (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point u) -
  (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point v)=0 at hz
 simp[fm,S,Nv h]at hz
lemma iD {U:JT (Kf m)} {p:Kf n ->Kf n}
  (hp:∀e∈U,p (G.left e)=p (G.right e)):
  aZ p<=G.bo U:=by
 apply Finset.card_le_card_of_surjOn p
 intro c hc
 obtain ⟨v,hv,rfl⟩:=Ko.mp hc
 exact ⟨G.rep U v,Ko.mpr ⟨v,Ki _,rfl⟩,
  G.gJ hp (G.kO U v)⟩
lemma mB {T:JT (Kf m)} (hn:0<n)
  (hT:G.SpanningTree T) (p:Kf n ->Kf n):
  aZ p -1<=(G.aj T p).card:=by
 classical
 let U:=T\G.aj T p
 have hUT:U⊆T:=Lw
 have hUi:=((G.aG T).mp hT).2.mono hUT
 have yW:=xm.eo G.ag hUi
 change JY JU (G.aq U)=U.card at yW
 rw [G.dh]at yW
 have hc:=G.iD (U:=U) (p:=p) (by
  intro e he
  obtain ⟨heT,hec⟩:=KA.mp he
  by_contra h
  exact hec (JW.mpr ⟨heT,h⟩))
 have xu:U.card+(G.aj T p).card=T.card:=
  OJ (KE _ _)
 rw[G.jM hn hT]at xu
 have hle:=G.fT U
 omega
lemma gL {T:JT (Kf m)} {r:ℕ} (hn:0<n)
  (yI:G.ar T r) (p:Kf n ->Kf n):
  r*(aZ p -1)<=(G.aj T p).card:=by
 classical
 obtain ⟨F,hF,hd⟩:=yI
 have xE:(↑(Ka:JT (Kf r)):PE (Kf r)).PairwiseDisjoint
   (λi=>G.aj (F i) p):=by
  intro i hi j hj hij
  exact Nn (KE _ _)
   (Nf (KE _ _) (hd hij))
 have xC:Ka.biUnion (λi=>G.aj (F i) p)⊆G.aj T p:=by
  apply Tk.mpr
  intro i hi
  exact Qx _ (hF i).1
 have hc:=KG xC
 rw [Qf xE]at hc
 have ht:(∑i:Kf r,(aZ p -1))<=
   ∑i:Kf r,(G.aj (F i) p).card:=
  Kq (λi hi=>G.mB hn (hF i).2 p)
 simpa using ht.trans hc
end Thin.MG
end OAI
namespace OAI
universe uE uI uV uE2 uV2
namespace Thin.MG
open Finset Submodule
variable {n m:ℕ} (G:MG n m)
def internal (F:JT (Kf m)) (A:JT (Kf n)):JT (Kf m):=
 F.filter (λe=>G.left e∈A∧G.right e∈A)
def cr (A:JT (Kf n)) (F:JT (Kf m)):Prop:=
 ∀u∈A,∀v∈A,G.iv F u v
def xh (A:JT (Kf n)) (F:JT (Kf m)):Prop:=
 F⊆G.internal Ka A∧G.cr A F∧Mt JU G.ag (F:PE (Kf m))
def bE (F:JT (Kf m)) (q:ℕ) (A:JT (Kf n)):Prop:=
 ∃T:Kf q ->JT (Kf m),
  (∀i,T i⊆G.internal F A∧G.cr A (T i))∧
  ∀⦃i j⦄,i≠j ->Kr (T i) (T j)
lemma dX {A:JT (Kf n)} {F T:JT (Kf m)}
  (h:G.aq F<=G.aq T) (hc:G.cr A F):G.cr A T:=by
 intro u hu v hv
 exact h (hc u hu v hv)
lemma rZ {A:JT (Kf n)} {F T:JT (Kf m)}
  (h:F⊆T) (hc:G.cr A F):G.cr A T:=
 G.dX (xm.span_mono G.ag h) hc
lemma iG (F:JT (Kf m)):
  ∃T⊆F,Mt JU G.ag (T:PE (Kf m))∧G.aq T=G.aq F:=by
 classical
 let h:Mt JU G.ag (∅:PE (Kf m)):=linearIndepOn_empty JU G.ag
 let U:=h.extend (Rj (F:PE (Kf m)))
 refine ⟨U.toFinset,?_,?_,?_⟩
 ·intro e he
  exact h.extend_subset (Rj (F:PE (Kf m))) (Set.mem_toFinset.mp he)
 ·simpa only[Wf] using h.linearIndepOn_extend (Rj (F:PE (Kf m)))
 ·simpa only[aq,xm.span,Wf] using
   h.span_image_extend_eq_span_image (Rj (F:PE (Kf m)))
lemma nA (F:JT (Kf m)) (q:ℕ) (A:JT (Kf n)):
  G.bE F q A↔∃T:Kf q ->JT (Kf m),
   (∀i,T i⊆F∧G.xh A (T i))∧
   ∀⦃i j⦄,i≠j ->Kr (T i) (T j):=by
 classical
 constructor
 ·rintro ⟨T,hT,hd⟩
  choose U hU hi hs using λi=>G.iG (T i)
  refine ⟨U,λi=>⟨?_,?_,?_,hi i⟩,λi j hij=>
   Nn (hU i) (Nf (hU j) (hd hij))⟩
  ·exact (hU i).trans ((hT i).1.trans (KE _ _))
  ·intro e he
   exact JW.mpr ⟨Ki _,(JW.mp ((hT i).1 (hU i he))).2⟩
  ·exact G.dX (le_of_eq (hs i).symm) (hT i).2
 ·rintro ⟨T,hT,hd⟩
  refine ⟨T,λi=>⟨?_,(hT i).2.2.1⟩,hd⟩
  intro e he
  exact JW.mpr ⟨(hT i).1 he,(JW.mp ((hT i).2.1 he)).2⟩
lemma ej (F:JT (Kf m)) (q:ℕ) (u:Kf n):
  G.bE F q {u}:=by
 refine ⟨λ_=>∅,λi=>⟨OP _,?_⟩,λ_ _ _=>UK _⟩
 intro v hv w hw
 simp only[KF]at hv hw
 subst v;subst w
 exact G.rE _ _
lemma mJ {F F':JT (Kf m)} {q:ℕ} {A:JT (Kf n)}
  (h:F⊆F') (hp:G.bE F q A):G.bE F' q A:=by
 obtain ⟨T,hT,hd⟩:=hp
 exact ⟨T,λi=>⟨(hT i).1.trans (Qx _ h),(hT i).2⟩,hd⟩
lemma vQ {A:JT (Kf n)} {T U:JT (Kf m)}
  (hT:G.cr A T):G.aq U<=G.aq (T∪(U\G.internal Ka A)):=by
 apply (xm.bG G.ag).mpr
 intro e he
 by_cases ha:e∈G.internal Ka A
 ·have heA:=(JW.mp ha).2
  exact xm.span_mono G.ag Pu (hT _ heA.1 _ heA.2)
 ·exact xm.bK G.ag (NH _ (KA.mpr ⟨he,ha⟩))
lemma kS {F:JT (Kf m)} {q:ℕ} {A B:JT (Kf n)}
  (hA:G.bE F q A) (hB:G.bE F q B) (hAB:(A∩B).Nonempty):
  G.bE F q (A∪B):=by
 classical
 obtain ⟨T,hT,hdT⟩:=hA
 obtain ⟨U,hU,hdU⟩:=hB
 obtain ⟨w,hw⟩:=hAB
 obtain ⟨hwA,hwB⟩:=KH.mp hw
 let W:=λi=>T i∪(U i\G.internal Ka A)
 have xo (i:Kf q):G.cr (A∪B) (W i):=by
  have h1:G.cr A (W i):=G.rZ Pu (hT i).2
  have h2:G.cr B (W i):=G.dX (G.vQ (hT i).2) (hU i).2
  have hs:∀v∈A∪B,G.iv (W i) v w:=by
   intro v hv
   rcases KT.mp hv with hv| hv
   ·exact h1 v hv w hwA
   ·exact h2 v hv w hwB
  intro u hu v hv
  exact G.iV (hs u hu) (G.kK (hs v hv))
 refine ⟨W,λi=>⟨?_,xo i⟩,?_⟩
 ·intro e he
  rcases KT.mp he with he| he
  ·obtain ⟨heF,hl,hr⟩:=JW.mp ((hT i).1 he)
   exact JW.mpr ⟨heF,MV _ hl,MV _ hr⟩
  ·obtain ⟨heF,hl,hr⟩:=JW.mp ((hU i).1 (KA.mp he).1)
   exact JW.mpr ⟨heF,NH _ hl,NH _ hr⟩
 ·intro i j hij
  apply Kp.mpr
  intro e he hi
  rcases KT.mp he with he| he<;>rcases KT.mp hi with hi| hi
  ·exact Kp.mp (hdT hij) he hi
  ·exact (KA.mp hi).2 (JW.mpr ⟨Ki _,(JW.mp ((hT i).1 he)).2⟩)
  ·exact (KA.mp he).2 (JW.mpr ⟨Ki _,(JW.mp ((hT j).1 hi)).2⟩)
  ·exact Kp.mp (hdU hij) (KA.mp he).1 (KA.mp hi).1
def cq (F:JT (Kf m)) (q:ℕ) (A:JT (Kf n)):Prop:=
 A.Nonempty∧G.bE F q A∧
  ∀B,A⊆B ->G.bE F q B ->B=A
def av (F:JT (Kf m)) (q:ℕ):JT (JT (Kf n)):=
 by classical exact Ka.filter (G.cq F q)
lemma dI {F:JT (Kf m)} {q:ℕ} {A:JT (Kf n)}
  (hA:A.Nonempty) (hp:G.bE F q A):
  ∃B,A⊆B∧G.cq F q B:=by
 classical
 let C:JT (JT (Kf n)):=Ka.filter (λB=>A⊆B∧G.bE F q B)
 have hC:A∈C:=by simp[C,hp]
 obtain ⟨B,hB,xN⟩:=Pj C card ⟨A,hC⟩
 obtain ⟨hAB,hpB⟩:=(JW.mp hB).2
 refine ⟨B,hAB,hA.mono hAB,hpB,?_⟩
 intro D hBD hpD
 have hD:D∈C:=JW.mpr ⟨Ki _,hAB.trans hBD,hpD⟩
 exact (PK hBD (xN D hD)).symm
lemma cn {F:JT (Kf m)} {q:ℕ} {A B:JT (Kf n)}
  (hA:G.cq F q A) (hB:G.cq F q B):A=B∨Kr A B:=by
 classical
 by_cases h:Kr A B
 ·exact KN h
 ·have hne:(A∩B).Nonempty:=QU.mp h
  have hp:=G.kS hA.2.1 hB.2.1 hne
  exact KR ((hA.2.2 _ Pu hp).symm.trans (hB.2.2 _ Sn hp))
lemma nF {F:JT (Kf m)} {q:ℕ} {A B:JT (Kf n)}
  (hA:G.cq F q A) (hB:G.bE F q B) (hAB:(A∩B).Nonempty):B⊆A:=by
 have heq:=hA.2.2 _ Pu (G.kS hA.2.1 hB hAB)
 exact heq▸Sn
lemma cy (F:JT (Kf m)) (q:ℕ):
  (∀A∈G.av F q,A.Nonempty∧G.bE F q A)∧
  ((G.av F q:JT (JT (Kf n))):PE (JT (Kf n))).Pairwise Kr∧
  (G.av F q).biUnion id=Ka:=by
 classical
 refine ⟨?_,?_,?_⟩
 ·intro A hA
  exact ⟨(JW.mp hA).2.1,(JW.mp hA).2.2.1⟩
 ·intro A hA B hB hne
  exact (G.cn (JW.mp hA).2 (JW.mp hB).2).resolve_left hne
 ·apply Ug
  intro v
  obtain ⟨B,hvB,hB⟩:=G.dI (NS v) (G.ej F q v)
  exact KK.mpr ⟨B,JW.mpr ⟨Ki _,hB⟩,hvB (No v)⟩
lemma mH {F F':JT (Kf m)} {q:ℕ} (h:F⊆F'):
  ∀A∈G.av F q,∃B∈G.av F' q,A⊆B:=by
 classical
 intro A hA
 obtain ⟨hne,hp,xN⟩:=(JW.mp hA).2
 obtain ⟨B,hAB,hB⟩:=G.dI hne (G.mJ h hp)
 exact ⟨B,JW.mpr ⟨Ki _,hB⟩,hAB⟩
lemma lg (T:JT (Kf m)):G.cr Ka T↔G.Connected T:=by
 rw[G.cK]
 simp only[cr,Ki,forall_const]
lemma eX (F:JT (Kf m)) (q:ℕ):
  G.bE F q Ka↔G.ar F q:=by
 rw[G.nA]
 constructor
 ·rintro ⟨T,hT,hd⟩
  refine ⟨T,λi=>⟨(hT i).1,?_⟩,hd⟩
  exact (G.aG _).mpr
   ⟨(G.lg _).mp (hT i).2.2.1,(hT i).2.2.2⟩
 ·rintro ⟨T,hT,hd⟩
  refine ⟨T,λi=>⟨(hT i).1,?_,?_,?_⟩,hd⟩
  ·simp[internal]
  ·exact (G.lg _).mpr (hT i).2.1
  ·exact ((G.aG _).mp (hT i).2).2
def gl (A:JT (Kf n)):(Kf n ->JU)→ₗ[JU] (Kf n ->JU)where
 toFun x v:=if v∈A then x v else 0
 map_add' x y:=by ext v;by_cases hv:v∈A<;>simp[hv]
 map_smul' c x:=by ext v;by_cases hv:v∈A<;>simp[hv]
lemma dG (A:JT (Kf n)) (u:Kf n):
  gl A (point u)=if u∈A then point u else 0:=by
 ext v
 by_cases hu:u∈A<;>by_cases hv:v∈A<;>by_cases h:v=u<;>
  simp_all[gl,point]
lemma uG {F:JT (Kf m)} {A:JT (Kf n)}
  (h:∀e∈F,G.left e∈A↔G.right e∈A) {x:Kf n ->JU}
  (hx:x∈G.aq F):gl A x∈G.aq (G.internal F A):=by
 induction hx using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨e,he,rfl⟩:=hx
  have he':e∈F:=he
  rw [ag,Oj,dG,dG]
  by_cases hl:G.left e∈A
  ·simp only[NO hl,NO ((h e he').mp hl)]
   exact xm.bK G.ag (JW.mpr ⟨he',hl,(h e he').mp hl⟩)
  ·simp[hl,not_congr (h e he')|>.mp hl]
 | zero=>simp
 | add x y hx hy ihx ihy=>simpa only[QO] using add_mem ihx ihy
 | smul c x hx ih=>simpa only[QP] using Rz _ c ih
lemma uK {F:JT (Kf m)} {A:JT (Kf n)}
  (h:∀e∈F,G.left e∈A↔G.right e∈A) {u v:Kf n}
  (hu:u∈A) (hv:v∈A) (hs:G.iv F u v):G.iv (G.internal F A) u v:=by
 have hp:=G.uG h hs
 change point u -point v∈G.aq (G.internal F A)
 simpa only[Oj,dG,NO hu,NO hv] using hp
end Thin.MG
namespace Thin.xm
open Finset Submodule
variable {E:Type uE} {I:Type uI} {V:Type uV} [Kd E] [JV E] [Kd I] [JV I]
 [PJ V] [Wb JU V] [Kn JU V]
omit [Kn JU V]in
lemma lM (v:E ->V) (T:JT E):
  ∃(F:I ->JT E) (U:JT E),Valid v F∧
   (∀i,F i⊆T)∧U⊆T∧
   (∀i,span v U=span v (F i∩U))∧
   (∑i,(F i).card)=(T\U).card+Kl I*JY JU (span v U):=by
 classical
 let w:E ->V:=λe=>if e∈T then v e else 0
 obtain ⟨F,hF⟩:=gN (I:=I) w
 have xC (i:I):F.1 i⊆T:=by
  intro e he
  have hz:=(F.2.1 i).ne_zero he
  by_contra h
  exact hz (by simp[w,h])
 let U:=bc F∩T
 have AI {e:E} (he:e∉T):e∈bc F:=by
  apply iF.mpr
  refine ⟨F,Ss,?_⟩
  intro i hi
  exact he (xC i hi)
 have Ad:Ka\bc F=T\U:=by
  ext e
  simp only[KA,Ki,Ms,U,KH]
  constructor
  ·intro h;exact ⟨by_contra (λhe=>h (AI he)),λhe=>h he.1⟩
  ·rintro ⟨hT,h⟩ hr;exact h ⟨hr,hT⟩
 refine ⟨F.1,U,⟨?_,F.2.2⟩,xC,Pe,?_,?_⟩
 ·intro i
  apply (F.2.1 i).congr
  intro e he;simp[w,xC i he]
 ·intro i
  have hs:=kG hF i
  change span v (bc F∩T)=span v (F.1 i∩(bc F∩T))
  rw [<-inter_assoc]
  simpa only[w,jS] using hs
 ·have hc:=jo hF
  rw [Ad]at hc
  change eV F=(T\U).card+Kl I*
   JY JU (span (λe=>if e∈T then v e else 0) (bc F))at hc
  rw[jS]at hc
  exact hc
end Thin.xm
namespace Thin.MG
open Finset Submodule
variable {n m:ℕ} (G:MG n m)
lemma fw {F U:JT (Kf m)} {q:ℕ}
  {T:Kf q ->JT (Kf m)} (hT:∀i,T i⊆F)
  (hd:∀⦃i j⦄,i≠j ->Kr (T i) (T j))
  (hs:∀i,G.aq U=G.aq (T i∩U)) (v:Kf n):
  G.bE F q (Ka.filter (λw=>G.rep U w=G.rep U v)):=by
 let A:=Ka.filter (λw=>G.rep U w=G.rep U v)
 refine ⟨λi=>G.internal (T i∩U) A,λi=>⟨?_,?_⟩,?_⟩
 ·exact Qx _ (PU.trans (hT i))
 ·intro u hu w hw
  have hu':G.rep U u=G.rep U v:=(JW.mp hu).2
  have hw':G.rep U w=G.rep U v:=(JW.mp hw).2
  have hh:G.iv (T i∩U) u w:=by
   rw[iv,<-hs i]
   exact (G.gp U u w).mp (hu'.trans hw'.symm)
  refine G.uK ?_ hu hw hh
  intro e he
  simp only[A,JW,Ki,Ms,G.gC (KH.mp he).2]
 ·intro i j hij
  exact Nn (KE _ _|>.trans PU)
   (Nf (KE _ _|>.trans PU) (hd hij))
def partOf (F:JT (Kf m)) (q:ℕ) (v:Kf n):JT (Kf n):=
 Ox (G.dI (NS v) (G.ej F q v))
lemma aU (F:JT (Kf m)) (q:ℕ) (v:Kf n):
  v∈G.partOf F q v∧G.cq F q (G.partOf F q v):=by
 have h:=Ni (G.dI (NS v) (G.ej F q v))
 exact ⟨h.1 (No _),h.2⟩
lemma kg (F:JT (Kf m)) (q:ℕ) (u v:Kf n):
  G.partOf F q u=G.partOf F q v↔u∈G.partOf F q v:=by
 constructor
 ·intro h;rw[<-h];exact (G.aU F q u).1
 ·intro h
  rcases G.cn (G.aU F q u).2 (G.aU F q v).2 with heq| hd
  ·exact heq
  ·exact Sj (Kp.mp hd (G.aU F q u).1 h)
lemma gs {F:JT (Kf m)} {q:ℕ} {A:JT (Kf n)}
  (hA:G.cq F q A) {v:Kf n} (hv:v∈A):G.partOf F q v=A:=by
 rcases G.cn (G.aU F q v).2 hA with heq| hd
 ·exact heq
 ·exact Sj (Kp.mp hd (G.aU F q v).1 hv)
def aW (F:JT (Kf m)) (q:ℕ) (v:Kf n):Kf n:=
 (G.partOf F q v).min' (G.aU F q v).2.1
lemma gD (F:JT (Kf m)) (q:ℕ) (v:Kf n):
 G.aW F q v∈G.partOf F q v:=min'_mem _ _
lemma cI (F:JT (Kf m)) (q:ℕ) (u v:Kf n):
  G.aW F q u=G.aW F q v↔G.partOf F q u=G.partOf F q v:=by
 constructor
 ·intro h
  rcases G.cn (G.aU F q u).2 (G.aU F q v).2 with heq| hd
  ·exact heq
  ·exact Sj (Kp.mp hd (G.gD F q u) (h▸G.gD F q v))
 ·intro h
  unfold aW
  congr 1
lemma nv (F:JT (Kf m)) (q:ℕ) (v:Kf n):
  G.aW F q (G.aW F q v)=G.aW F q v:=by
 apply (G.cI F q _ _).mpr
 exact (G.kg F q _ _).mpr (G.gD F q v)
lemma fL (F:JT (Kf m)) (q:ℕ):
  aZ (G.aW F q)=(G.av F q).card:=by
 classical
 apply card_bij (λv _=>G.partOf F q v)
 ·intro v hv
  exact JW.mpr ⟨Ki _,(G.aU F q v).2⟩
 ·intro u hu v hv heq
  obtain ⟨a,ha,rfl⟩:=Ko.mp hu
  obtain ⟨b,hb,rfl⟩:=Ko.mp hv
  have h:=(G.cI F q _ _).mpr heq
  simpa only[G.nv] using h
 ·intro A hA
  have hm:G.cq F q A:=(JW.mp hA).2
  obtain ⟨v,hv⟩:=hm.1
  refine ⟨G.aW F q v,Ko.mpr ⟨v,Ki _,rfl⟩,?_⟩
  have heq:=G.gs hm hv
  exact (G.kg F q _ _).mpr (G.gD F q v)|>.trans heq
end Thin.MG
namespace Thin.xm
open Finset Submodule
variable {E:Type uE2} {V:Type uV2} [Kd E] [JV E]
 [PJ V] [Wb JU V] [Kn JU V]
omit [Kd E] [JV E] [Kn JU V]in
lemma qb (v:E ->V) (T:JT E):
  JY JU (span v T)<=T.card:=by
 classical
 have h:=Sb (R:=JU) (T.image v)
 rw [coe_image]at h
 exact h.trans Oy
omit [Kd E]in
lemma lF (v:E ->V) (T U:JT E):
  JY JU (span v T)<=(T\U).card+JY JU (span v U):=by
 have xC:span v T<=span v (T\U)⊔span v U:=by
  apply (bG v).mpr
  intro e he
  by_cases h:e∈U
  ·exact (show span v U<=span v (T\U)⊔span v U from le_sup_right) (bK v h)
  ·exact (show span v (T\U)<=span v (T\U)⊔span v U from le_sup_left) (bK v (KA.mpr ⟨he,h⟩))
 exact (QL xC).trans
  ((show JY JU (span v (T\U)⊔span v U:OG JU V)<=
   JY JU (span v (T\U))+JY JU (span v U) by
   have h:=Submodule.finrank_sup_add_finrank_inf_eq (span v (T\U)) (span v U)
   omega).trans (Og (qb v _) _))
end Thin.xm
namespace Thin.MG
open Finset Submodule
variable {n m:ℕ} (G:MG n m)
def bX (F:JT (Kf m)) (q:ℕ):JT (Kf m):=
 F.filter (λe=>G.aW F q (G.left e)=G.aW F q (G.right e))
lemma ec {F:JT (Kf m)} {q:ℕ} {A:JT (Kf n)}
  (hA:G.cq F q A):G.internal F A⊆G.bX F q:=by
 intro e he
 obtain ⟨heF,hl,hr⟩:=JW.mp he
 exact JW.mpr ⟨heF,(G.cI F q _ _).mpr
  ((G.gs hA hl).trans (G.gs hA hr).symm)⟩
lemma rD {F:JT (Kf m)} {q:ℕ} (hq:0<q) (u v:Kf n):
  G.iv (G.bX F q) u v↔G.aW F q u=G.aW F q v:=by
 constructor
 ·exact G.gJ (λe he=>(JW.mp he).2)
 ·intro h
  let A:=G.partOf F q u
  have hA:G.cq F q A:=(G.aU F q u).2
  have hu:u∈A:=(G.aU F q u).1
  have hv:v∈A:=by
   change v∈G.partOf F q u
   rw [(G.cI F q u v).mp h]
   exact (G.aU F q v).1
  obtain ⟨T,hT,hd⟩:=hA.2.1
  let i:Kf q:=⟨0,hq⟩
  exact xm.span_mono G.ag
   ((hT i).1.trans (G.ec hA)) ((hT i).2 u hu v hv)
lemma ga {T:JT (Kf m)} {p:Kf n ->Kf n}
  (h:∀u v,G.iv T u v↔p u=p v):G.bo T=aZ p:=by
 classical
 apply card_bij (λv _=>p v)
 ·intro v hv;exact Ko.mpr ⟨v,Ki _,rfl⟩
 ·intro u hu v hv hp
  have hr:=(G.gp T u v).mpr ((h u v).mpr hp)
  obtain ⟨a,ha,rfl⟩:=Ko.mp hu
  obtain ⟨b,hb,rfl⟩:=Ko.mp hv
  simpa only[G.iX] using hr
 ·intro c hc
  obtain ⟨v,hv,rfl⟩:=Ko.mp hc
  exact ⟨G.rep T v,Ko.mpr ⟨v,Ki _,rfl⟩,
   (h _ _).mp (G.kO T v)⟩
lemma rj {F:JT (Kf m)} {q:ℕ} (hq:0<q):
  JY JU (G.aq (G.bX F q))=
   n -(G.av F q).card:=by
 rw[G.dh,G.ga (G.rD hq),G.fL]
lemma gQ (F:JT (Kf m)) (q:ℕ):
  ∃S:Kf q ->JT (Kf m),
   (∀i,S i⊆G.bX F q∧G.aq (S i)=G.aq (G.bX F q))∧
   ∀⦃i j⦄,i≠j ->Kr (S i) (S j):=by
 classical
 let P:=G.av F q
 have hp (A:↥P):G.bE F q A.val:=(JW.mp A.property).2.2.1
 choose T hT hd using hp
 let S:=λi=>Ka.biUnion (λA:↥P=>T A i)
 have xN (A:↥P):G.cq F q A.val:=(JW.mp A.property).2
 have xC (i:Kf q):S i⊆G.bX F q:=by
  apply Tk.mpr
  intro A hA
  exact (hT A i).1.trans (G.ec (xN A))
 refine ⟨S,λi=>⟨xC i,?_⟩,?_⟩
 ·apply LA (xm.span_mono G.ag (xC i))
  apply (xm.bG G.ag).mpr
  intro e he
  have heq:=(G.cI F q _ _).mp (JW.mp he).2
  let A:↥P:=⟨G.partOf F q (G.left e),JW.mpr ⟨Ki _,(G.aU F q _).2⟩⟩
  have hl:G.left e∈A.val:=(G.aU F q _).1
  have hr:G.right e∈A.val:=by
   change G.right e∈G.partOf F q (G.left e)
   rw [heq]
   exact (G.aU F q _).1
  exact xm.span_mono G.ag (subset_biUnion_of_mem (λA:↥P=>T A i) (Ki A))
   ((hT A i).2 _ hl _ hr)
 ·intro i j hij
  apply Kp.mpr
  intro e he hi
  obtain ⟨A,hA,heA⟩:=KK.mp he
  obtain ⟨B,hB,heB⟩:=KK.mp hi
  have hlA:=(JW.mp ((hT A i).1 heA)).2.1
  have hlB:=(JW.mp ((hT B j).1 heB)).2.1
  have hab:A=B:=by
   apply MB
   rcases G.cn (xN A) (xN B)with heq| hd
   ·exact heq
   ·exact Sj (Kp.mp hd hlA hlB)
  subst B
  exact Kp.mp (hd A hij) heA heB
lemma iB {F U:JT (Kf m)} {q:ℕ}
  {T:Kf q ->JT (Kf m)} (hT:∀i,T i⊆F) (hUF:U⊆F)
  (hd:∀⦃i j⦄,i≠j ->Kr (T i) (T j))
  (hs:∀i,G.aq U=G.aq (T i∩U)):U⊆G.bX F q:=by
 intro e he
 let A:=G.partOf F q (G.left e)
 let B:=Ka.filter (λw=>G.rep U w=G.rep U (G.left e))
 have hpB:G.bE F q B:=G.fw hT hd hs (G.left e)
 have xC:=G.nF (G.aU F q (G.left e)).2 hpB
  (show (A∩B).Nonempty from ⟨G.left e,KH.mpr ⟨(G.aU F q _).1,by simp[B]⟩⟩)
 have hr:G.right e∈A:=xC (by simp only[B,JW,Ki,Ms];exact (G.gC he).symm)
 have zq:=(G.cI F q (G.right e) (G.left e)).mpr ((G.kg F q _ _).mpr hr)
 exact JW.mpr ⟨hUF he,zq.symm⟩
end Thin.MG
namespace Thin.MG
open Finset Submodule
variable {n m:ℕ} (G:MG n m)
lemma mK {F:JT (Kf m)} {q:ℕ}
  (Ak:1<(G.av F q).card):¬G.ar F q:=by
 classical
 intro hp
 have hull:=(G.eX F q).mpr hp
 have xC:G.av F q⊆{Ka}:=by
  intro A hA
  have hm:G.cq F q A:=(JW.mp hA).2
  exact KF.mpr (hm.2.2 _ (Mo _) hull).symm
 have hc:=KG xC
 simp only[QC]at hc
 omega
lemma tS {T:JT (Kf m)} (hn:0<n)
  (hi:Mt JU G.ag (T:PE (Kf m))):T.card<=n -1:=by
 have hr:=xm.eo G.ag hi
 change JY JU (G.aq T)=T.card at hr
 rw [G.dh]at hr
 have hp:=G.di hn T
 omega
lemma sP {F:JT (Kf m)} {q:ℕ} (hn:0<n)
  (hp:¬G.ar F q) {T:Kf q ->JT (Kf m)}
  (hv:xm.Valid G.ag T) (hs:∀i,T i⊆F):
  (∑i,(T i).card)<q*(n -1):=by
 classical
 have hle (i:Kf q):(T i).card<=n -1:=G.tS hn (hv.1 i)
 have ht:(∑i,(T i).card)<=q*(n -1):=by
  calc
   _<=∑_i:Kf q,(n -1):=Kq (λi _=>hle i)
   _=_:=by simp
 by_contra h
 have heq:(∑i,(T i).card)=∑_i:Kf q,(n -1):=by simpa using (WA ht (by omega))
 have hi:=(PS (λi (_:i∈(Ka:JT (Kf q)))=>hle i)).mp heq
 apply hp
 refine ⟨T,λi=>⟨hs i,(G.aG _).mpr ⟨?_,hv.1 i⟩⟩,hv.2⟩
 apply G.cj
 have hc:=hi i (Ki i)
 have hr:=xm.eo G.ag (hv.1 i)
 change JY JU (G.aq (T i))=(T i).card at hr
 rw [G.dh,hc]at hr
 have hp:=G.di hn (T i)
 have hnz:0<n:=hn
 have hcn:=G.fT (T i)
 omega
lemma ln {F U:JT (Kf m)} {q:ℕ}:
  q*JY JU (G.aq (G.bX F q))<=
   (G.bX F q\U).card+q*JY JU (G.aq U):=by
 classical
 obtain ⟨S,hS,hd⟩:=G.gQ F q
 have hi (i:Kf q):JY JU (G.aq (G.bX F q))<=
   (S i\U).card+JY JU (G.aq U):=by
  rw[<-(hS i).2]
  exact xm.lF G.ag (S i) U
 have hsum:=Kq (λi (_:i∈(Ka:JT (Kf q)))=>hi i)
 simp only[KP,LG,Mf,Ld,KL]at hsum
 have xu:(∑i,(S i\U).card)<=(G.bX F q\U).card:=by
  rw[<-Qf]
  ·apply KG
   intro e he
   obtain ⟨i,hi,he⟩:=KK.mp he
   exact KA.mpr ⟨(hS i).1 (KA.mp he).1,(KA.mp he).2⟩
  ·intro i hi j hj hij
   exact Nn Lw (Nf Lw (hd hij))
 exact hsum.trans (Og xu _)
lemma kh {F:JT (Kf m)} {q:ℕ} (hq:0<q)
  (Ak:1<(G.av F q).card):
  (G.aj F (G.aW F q)).card<q*((G.av F q).card -1):=by
 classical
 have hn:0<n:=by
  have hsz:=G.fL F q
  have hc:aZ (G.aW F q)<=n:=
   Oy.trans_eq (Mf.trans (Ld n))
  omega
 obtain ⟨T,U,hv,hs,hUF,heq,Ae⟩:=
  xm.lM (I:=Kf q) G.ag F
 simp only[Ld]at Ae
 have hlt:=G.sP hn (G.mK Ak) hv hs
 have hUJ:=G.iB hs hUF hv.2 heq
 have hJ:=G.ln (F:=F) (U:=U) (q:=q)
 rw [G.rj hq]at hJ
 have hd:(G.bX F q\U).card+(G.aj F (G.aW F q)).card=(F\U).card:=by
  have xE:Kr (G.bX F q\U) (G.aj F (G.aW F q)):=by
   apply Kp.mpr
   intro e he hc
   exact (JW.mp hc).2 (JW.mp (KA.mp he).1).2
  rw[<-Mu xE]
  congr 1
  ext e
  simp only[KT,KA,bX,aj,JW]
  constructor
  ·rintro (⟨⟨heF,hp⟩,heU⟩| ⟨heF,hp⟩)
   ·exact ⟨heF,heU⟩
   ·exact ⟨heF,λheU=>hp (JW.mp (hUJ heU)).2⟩
  ·rintro ⟨heF,heU⟩
   by_cases hp:G.aW F q (G.left e)=G.aW F q (G.right e)
   ·exact KR ⟨⟨heF,hp⟩,heU⟩
   ·exact KN ⟨heF,hp⟩
 have hsz:(G.av F q).card<=n:=by
  rw[<-G.fL F q]
  exact Oy.trans_eq (Mf.trans (Ld n))
 have hid:n -1=(n -(G.av F q).card)+((G.av F q).card -1):=by omega
 rw [hid,Wo,Ae,<-hd]at hlt
 change q*(n -(G.av F q).card)<=_+q*JY JU (xm.span G.ag U)at hJ
 omega
end Thin.MG
end OAI
namespace OAI
namespace Thin.MG
open Finset
variable {n:ℕ}
namespace Hier
lemma rT (N:JT (JT (Kf n)))
  (hne:∀A∈N,A.Nonempty) (xp:Ka∈N)
  (GC:∀v,{v}∈N)
  (yx:∀A∈N,∀B∈N,A⊆B∨B⊆A∨Kr A B):
  ∃H:Hier n,H.nodes=N:=by
 classical
 have hp (A:JT (Kf n)) (hA:A∈N) (hAr:A≠Ka):
   ∃B∈N,A⊂B∧∀C∈N,A⊂C ->B⊆C:=by
  let U:=N.filter (λB=>A⊂B)
  have hu:Ka∈U:=JW.mpr ⟨xp,
   Kz.mpr ⟨Mo _,hAr⟩⟩
  obtain ⟨B,hB,yf⟩:=Tn U card ⟨Ka,hu⟩
  obtain ⟨hBN,hAB⟩:=JW.mp hB
  refine ⟨B,hBN,hAB,?_⟩
  intro C hCN hAC
  rcases yx B hBN C hCN with hBC| hCB| hd
  ·exact hBC
  ·have hc:C∈U:=JW.mpr ⟨hCN,hAC⟩
   exact (PK hCB (yf C hc)).symm.subset
  ·obtain ⟨a,ha⟩:=hne A hA
   exact Sj (Kp.mp hd (hAB.subset ha) (hAC.subset ha))
 let par (A:JT (Kf n)):=if h:A∈N∧A≠Ka then (hp A h.1 h.2).choose else Ka
 have hs (A:JT (Kf n)) (hA:A∈N) (hAr:A≠Ka):
   par A∈N∧A⊂par A∧∀C∈N,A⊂C ->par A⊆C:=by
  dsimp[par]
  rw [UH ⟨hA,hAr⟩]
  exact (hp A hA hAr).choose_spec
 exact ⟨⟨N,hne,xp,GC,yx,par,
  λA hA hAr=>(hs A hA hAr).1,
  λA hA hAr=>(hs A hA hAr).2.1,
  λA hA hAr=>(hs A hA hAr).2.2⟩,rfl⟩
end Hier
structure bx (n:ℕ)where
 parts:ℕ ->JT (JT (Kf n))
 partition:∀i,bP Ka (parts i)
 wh:∀i j,i<=j ->∀A∈parts i,∃B∈parts j,A⊆B
namespace bx
variable (P:bx n)
lemma parts_nonempty {i:ℕ} {A:JT (Kf n)} (hA:A∈P.parts i):A.Nonempty:=
 ((P.partition i).1 A hA).1
lemma tI {i:ℕ} {A B:JT (Kf n)}
  (hA:A∈P.parts i) (hB:B∈P.parts i) (hne:A≠B):Kr A B:=
 (P.partition i).2.1 hA hB hne
lemma nt (i:ℕ) (v:Kf n):∃A∈P.parts i,v∈A:=by
 have hv:v∈(P.parts i).biUnion id:=(P.partition i).2.2.symm▸Ki v
 exact KK.mp hv
lemma qD {i:ℕ} {A B:JT (Kf n)}
  (hA:A∈P.parts i) (hB:B∈P.parts i) (hab:(A∩B).Nonempty):A=B:=by
 by_contra h
 exact hab.ne_empty (Om.mp (P.tI hA hB h))
lemma cX {i j:ℕ} (hij:i<=j) {A B:JT (Kf n)}
  (hA:A∈P.parts i) (hB:B∈P.parts j) (hab:(A∩B).Nonempty):A⊆B:=by
 obtain ⟨C,hC,hAC⟩:=P.wh i j hij A hA
 have hCB:(C∩B).Nonempty:=by
  obtain ⟨v,hv⟩:=hab
  exact ⟨v,KH.mpr ⟨hAC (KH.mp hv).1,(KH.mp hv).2⟩⟩
 exact P.qD hC hB hCB▸hAC
lemma qB {i j:ℕ} {A B:JT (Kf n)}
  (hA:A∈P.parts i) (hB:B∈P.parts j):
  A⊆B∨B⊆A∨Kr A B:=by
 by_cases hd:Kr A B
 ·exact KN (KN hd)
 have he:=QU.mp hd
 rcases le_total i j with hij| hji
 ·exact KR (P.cX hij hA hB he)
 ·exact KN (KR (P.cX hji hB hA (by simpa[inter_comm] using he)))
def nodes (I:JT ℕ):JT (JT (Kf n)):=
 I.biUnion P.parts∪Ka.image (λv:Kf n=>{v})
lemma dP {I:JT ℕ} {A:JT (Kf n)}:
  A∈P.nodes I↔(∃i∈I,A∈P.parts i)∨∃v,A={v}:=by
 simp only[nodes,KT,KK,Ko,Ki,Ms]
 constructor
 ·rintro (h| ⟨v,hv⟩)
  ·exact KR h
  ·exact KN ⟨v,hv.symm⟩
 ·rintro (h| ⟨v,hv⟩)
  ·exact KR h
  ·exact KN ⟨v,hv.symm⟩
lemma tJ {I:JT ℕ} {A:JT (Kf n)} (hA:A∈P.nodes I):A.Nonempty:=by
 rcases P.dP.mp hA with ⟨i,_,hi⟩| ⟨v,rfl⟩
 ·exact P.parts_nonempty hi
 ·exact NS _
lemma uP (I:JT ℕ):∀A∈P.nodes I,∀B∈P.nodes I,
  A⊆B∨B⊆A∨Kr A B:=by
 intro A hA B hB
 rcases P.dP.mp hA with ⟨i,_,hi⟩| ⟨v,rfl⟩<;>
  rcases P.dP.mp hB with ⟨j,_,hj⟩| ⟨w,rfl⟩
 ·exact P.qB hi hj
 ·by_cases h:w∈A
  ·exact KN (KR (Pz.mpr h))
  ·exact KN (KN (disjoint_singleton_right.mpr h))
 ·by_cases h:v∈B
  ·exact KR (Pz.mpr h)
  ·exact KN (KN (disjoint_singleton_left.mpr h))
 ·by_cases h:v=w
  ·exact KR (h▸Subset.rfl)
  ·exact KN (KN (disjoint_singleton.mpr h))
lemma rU (I:JT ℕ) (xp:∃i∈I,Ka∈P.parts i):
  ∃H:Hier n,H.nodes=P.nodes I:=by
 apply Hier.rT (P.nodes I)
 ·exact λA hA=>P.tJ hA
 ·exact P.dP.mpr (KR xp)
 ·intro v;exact P.dP.mpr (KN ⟨v,rfl⟩)
 ·exact P.uP I
lemma nw {I:JT ℕ} {H:Hier n} (hH:H.nodes=P.nodes I)
  {i j:ℕ} (hi:i∈I) (hj:j∈I) (_hij:i<j)
  (yo:∀k∈I,i<k ->j<=k)
  {A B:JT (Kf n)} (hA:A∈P.parts i) (hB:B∈P.parts j) (hAB:A⊂B):
  H.parent A=B:=by
 have hAN:A∈H.nodes:=hH▸P.dP.mpr (KR ⟨i,hi,hA⟩)
 have hBN:B∈H.nodes:=hH▸P.dP.mpr (KR ⟨j,hj,hB⟩)
 have hAr:A≠Ka:=λh=>(Rc (Mo _)) (h▸hAB)
 have hpB:=H.fM A hAN hAr B hBN hAB
 have hAp:=H.gE A hAN hAr
 apply Pc hpB
 have hpN:H.parent A∈P.nodes I:=hH▸H.py A hAN hAr
 rcases P.dP.mp hpN with ⟨k,hk,hp⟩| ⟨v,hp⟩
 ·have hik:i<k:=by
   by_contra h
   have hki:k<=i:=by omega
   have hin:(H.parent A∩A).Nonempty:=by
    obtain ⟨v,hv⟩:=P.parts_nonempty hA
    exact ⟨v,KH.mpr ⟨hAp.subset hv,hv⟩⟩
   have he:=P.cX hki hp hA hin
   exact (Rc he) hAp
  apply P.cX (yo k hk hik) hB hp
  obtain ⟨v,hv⟩:=P.parts_nonempty hA
  exact ⟨v,KH.mpr ⟨hAB.subset hv,hAp.subset hv⟩⟩
 ·have hc:=TH hAp
  rw [hp,QC]at hc
  have hn:=Ly.mpr (P.parts_nonempty hA)
  omega
end bx
end Thin.MG
end OAI
namespace OAI
namespace Thin.MG.bx
open Finset
variable {n m:ℕ} (P:bx n) (G:MG n m)
def block (i:ℕ) (v:Kf n):JT (Kf n):=(P.nt i v).choose
lemma dS (i:ℕ) (v:Kf n):P.block i v∈P.parts i:=(P.nt i v).choose_spec.1
lemma ez (i:ℕ) (v:Kf n):v∈P.block i v:=(P.nt i v).choose_spec.2
lemma cW {i:ℕ} {A:JT (Kf n)} (hA:A∈P.parts i) {v:Kf n} (hv:v∈A):
 P.block i v=A:=P.qD (P.dS i v) hA ⟨v,KH.mpr ⟨P.ez i v,hv⟩⟩
lemma qY {i j:ℕ} (hij:i<=j) (v:Kf n):P.block i v⊆P.block j v:=
 P.cX hij (P.dS i v) (P.dS j v)
  ⟨v,KH.mpr ⟨P.ez i v,P.ez j v⟩⟩
def aj (i:ℕ):JT (Kf m):=Ka.filter (λe=>P.block i (G.left e)≠P.block i (G.right e))
lemma cM (i:ℕ) (e:Kf m):e∈P.aj G i↔P.block i (G.left e)≠P.block i (G.right e):=by
 simp[aj]
lemma jX:WL (P.aj G):=by
 intro i j hij e he
 rw [P.cM]at he⊢
 intro h
 apply he
 apply P.cW (P.dS j (G.right e))
 exact P.qY hij (G.right e) (h▸P.ez i (G.left e))
lemma pb {z:ℕ} (hz:P.parts z={Ka}):P.aj G z=∅:=by
 apply Sk.mpr
 intro e he
 have hl:P.block z (G.left e)=Ka:=KF.mp (hz▸P.dS z (G.left e))
 have hr:P.block z (G.right e)=Ka:=KF.mp (hz▸P.dS z (G.right e))
 exact (P.cM G z e).mp he (hl.trans hr.symm)
lemma qQ {i:ℕ} {A:JT (Kf n)} (hA:A∈P.parts i):
  G.cut Ka A⊆P.aj G i:=by
 intro e he
 rw [P.cM]
 intro h
 have hc:=(JW.mp he).2
 rcases hc with ⟨hl,hr⟩| ⟨hr,hl⟩
 ·have hla:=P.cW hA hl
  exact hr ((h.symm.trans hla)▸P.ez i (G.right e))
 ·have hra:=P.cW hA hr
  exact hl ((h.trans hra)▸P.ez i (G.left e))
lemma te (i:ℕ):
  ∑A∈P.parts i,(G.cut Ka A).card<=2*(P.aj G i).card:=by
 classical
 let C (e:Kf m):=(P.parts i).filter (λA=>e∈G.cut Ka A)
 have hC (e:Kf m):C e⊆{P.block i (G.left e),P.block i (G.right e)}:=by
  intro A hA
  obtain ⟨hAP,he⟩:=JW.mp hA
  rcases (JW.mp he).2 with ⟨hl,_⟩| ⟨hr,_⟩
  ·exact KQ.mpr (KR (P.cW hAP hl).symm)
  ·exact KQ.mpr (KN (KF.mpr (P.cW hAP hr).symm))
 have hc (e:Kf m):(C e).card<=if e∈P.aj G i then 2 else 0:=by
  split_ifs with he
  ·exact (KG (hC e)).trans (by simpa using card_insert_le (P.block i (G.left e)) {P.block i (G.right e)})
  ·have hem:C e=∅:=by
    apply Sk.mpr
    intro A hA
    obtain ⟨hAP,heA⟩:=JW.mp hA
    exact he (P.qQ G hAP heA)
   simp[hem]
 have heq:(∑A∈P.parts i,(G.cut Ka A).card)=∑e:Kf m,(C e).card:=by
  simp only[C,Nz,LP]
  rw [NA]
  apply Ks rfl
  intro e _
  simp [cut]
 rw[heq]
 calc
  (∑e:Kf m,(C e).card)<=∑e:Kf m,if e∈P.aj G i then 2 else 0:=Kq (λe _=>hc e)
  _=2*(P.aj G i).card:=by rw[<-LP];simp[LQ]
lemma gx {I:JT ℕ} {H:Hier n} (hH:H.nodes=P.nodes I)
  {i j:ℕ} (hi:i∈I) (hj:j∈I) (hij:i<j)
  (yo:∀k∈I,i<k ->j<=k) {e:Kf m}
  (he:e∈P.aj G i\P.aj G j):
  ∃A∈P.parts i,e∈H.ab G A:=by
 have he1:=(P.cM G i e).mp (KA.mp he).1
 have he2:P.block j (G.left e)=P.block j (G.right e):=by
  by_contra h
  exact (KA.mp he).2 ((P.cM G j e).mpr h)
 have hr:G.right e∉P.block i (G.left e):=by
  intro hr
  exact he1 (P.cW (P.dS i (G.left e)) hr).symm
 have hrB:G.right e∈P.block j (G.left e):=he2▸P.ez j (G.right e)
 have yq:P.block i (G.left e)⊂P.block j (G.left e):=by
  apply Kz.mpr
  refine ⟨P.qY hij.le _,?_⟩
  intro hh
  exact hr (hh▸hrB)
 have zA:=P.nw hH hi hj hij yo (P.dS i (G.left e)) (P.dS j (G.left e)) yq
 refine ⟨P.block i (G.left e),P.dS i _,?_⟩
 change e∈G.cut (G.ah (H.parent (P.block i (G.left e)))) (P.block i (G.left e))
 rw [zA]
 exact JW.mpr ⟨(G.ay _ e).mpr ⟨P.ez j _,hrB⟩,KR ⟨P.ez i _,hr⟩⟩
end Thin.MG.bx
end OAI
namespace OAI
namespace Thin.MG
open Finset
variable {n m:ℕ} (G:MG n m)
lemma tc {A S:JT (Kf n)} {T:JT (Kf m)}
  (hc:G.cr A T) (hS:S.Nonempty) (hSA:S⊂A):(G.cut T S).Nonempty:=by
 classical
 by_contra xS
 have yd:G.cut T S=∅:=MU.mp xS
 let f:(Kf n ->JU)→ₗ[JU] JU:=∑u∈S,Lj u
 have Bh:G.aq T<=Ta f:=by
  apply (xm.bG G.ag).mpr
  intro e he
  have EJ:G.left e∈S↔G.right e∈S:=by
   have hh:¬((G.left e∈S∧G.right e∉S)∨(G.right e∈S∧G.left e∉S)):=by
    intro h
    have hm:e∈G.cut T S:=JW.mpr ⟨he,h⟩
    simp [yd]at hm
   tauto
  change f (G.ag e)=0
  rw [ag,Oj]
  change (∑u∈S,Lj u:(Kf n ->JU)→ₗ[JU] JU) (point (G.left e)) -
   (∑u∈S,Lj u:(Kf n ->JU)→ₗ[JU] JU) (point (G.right e))=0
  simp only[fm,EJ,TC]
 obtain ⟨u,hu⟩:=hS
 have hv:(A\S).Nonempty:=Sm.mpr (not_subset.mpr (by
  by_contra h
  push Not at h
  exact (Rc h) hSA))
 obtain ⟨v,hv⟩:=hv
 obtain ⟨hvA,hvS⟩:=KA.mp hv
 have hz:=Bh (hc u (hSA.subset hu) v hvA)
 change f (point u-point v)=0 at hz
 rw [Oj]at hz
 change (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point u) -
  (∑w∈S,Lj w:(Kf n ->JU)→ₗ[JU] JU) (point v)=0 at hz
 simp[fm,hu,hvS]at hz
lemma dL {F:JT (Kf m)} {q:ℕ} {A:JT (Kf n)}
  (hp:G.bE F q A):G.aF A q:=by
 classical
 obtain ⟨T,hT,hd⟩:=hp
 intro S hS hSA
 have hne (i:Kf q):=G.tc (hT i).2 hS hSA
 have xE:(↑(Ka:JT (Kf q)):PE (Kf q)).PairwiseDisjoint (λi=>G.cut (T i) S):=by
  intro i _ j _ hij
  exact Nn (KE _ _) (Nf (KE _ _) (hd hij))
 have xC:Ka.biUnion (λi:Kf q=>G.cut (T i) S)⊆G.cut (G.ah A) S:=by
  apply Tk.mpr
  intro i _ e he
  obtain ⟨het,hes⟩:=JW.mp he
  have hh:=(JW.mp ((hT i).1 het)).2
  exact JW.mpr ⟨(G.ay A e).mpr hh,hes⟩
 have hh:=KG xC
 rw [Qf xE]at hh
 have hl:q<=∑i:Kf q,(G.cut (T i) S).card:=by
  simpa using Kq (s:=(Ka:JT (Kf q))) (f:=λ_=>1)
   (g:=λi=>(G.cut (T i) S).card) (λi _=>Ly.mpr (hne i))
 exact_mod_cast hl.trans hh
lemma gZ (F:JT (Kf m)) (q:ℕ):
  bP Ka (G.av F q):=by
 obtain ⟨hn,hd,hc⟩:=G.cy F q
 exact ⟨λA hA=>⟨(hn A hA).1,Mo _⟩,hd,hc⟩
lemma pA (F:JT (Kf m)) (q:ℕ):
  ∀A∈G.av F q,G.aF A q:=by
 intro A hA
 exact G.dL ((G.cy F q).1 A hA).2
lemma ny {F:JT (Kf m)} {q:ℕ} (hn:0<n)
  (hp:G.ar F q):G.av F q={Ka}:=by
 classical
 have hu:(Ka:JT (Kf n)).Nonempty:=⟨⟨0,hn⟩,Ki _⟩
 have xN:G.cq F q Ka:=⟨hu,(G.eX F q).mpr hp,
  λB hB _=>(Pc (Mo _) hB)⟩
 have hr:Ka∈G.av F q:=JW.mpr ⟨Ki _,xN⟩
 apply Pc
 ·intro A hA
  apply KF.mpr
  rcases G.cn (JW.mp hA).2 xN with h| h
  ·exact h
  ·obtain ⟨v,hv⟩:=((G.cy F q).1 A hA).1
   exact Sj (Kp.mp h hv (Ki _))
 ·exact Pz.mpr hr
end Thin.MG
end OAI
namespace OAI
namespace Thin.MG
open Finset
variable {n m:ℕ} (G:MG n m)
def aB (_G:MG n m) (R:Kf m ->JU) (s:JU):JT (Kf m):=Ka.filter (λe=>R e<=s)
def dC (R:Kf m ->JU) (i:ℕ):JT (Kf m):=Ka.filter (λe=>(G.aB R (R e)).card<=i)
lemma rI (R:Kf m ->JU):Monotone (G.dC R):=by
 intro i j hij e he
 exact JW.mpr ⟨Ki _,(JW.mp he).2.trans hij⟩
lemma rJ (R:Kf m ->JU):G.dC R m=Ka:=by
 ext e
 simp only[dC,JW,Ki,Ms,iff_true]
 exact (KG (Mo _)).trans_eq (by simp)
lemma mF (R:Kf m ->JU) (s:JU):
  G.dC R (G.aB R s).card=G.aB R s:=by
 ext e
 change (e∈Ka.filter (λf=>(Ka.filter (λg=>R g<=R f)).card<=(Ka.filter (λg=>R g<=s)).card))↔e∈Ka.filter (λf=>R f<=s)
 simp only[JW,Ki,Ms]
 constructor
 ·intro h
  by_contra he
  have hlt:s<R e:=Mm he
  have xC:(Ka.filter (λf=>R f<=s))⊂(Ka.filter (λf=>R f<=R e)):=by
   apply Kz.mpr
   refine ⟨(by intro f hf;exact JW.mpr ⟨Ki _,(JW.mp hf).2.trans hlt.le⟩),?_⟩
   intro hh
   have he':e∈Ka.filter (λf=>R f<=s):=hh▸JW.mpr ⟨Ki _,OZ⟩
   exact he (JW.mp he').2
  have hh:=TH xC
  omega
 ·intro he
  exact KG ((by intro f hf;exact JW.mpr ⟨Ki _,(JW.mp hf).2.trans he⟩))
def ey (R:Kf m ->JU) (q:ℕ):bx n where
 parts i:=G.av (G.dC R i) q
 partition _i:=G.gZ _ q
 wh _i _j hij:=G.mH (G.rI R hij)
lemma pB (R:Kf m ->JU) (q:ℕ) (i:ℕ):
 ∀A∈(G.ey R q).parts i,G.aF A q:=G.pA _ q
lemma mI (R:Kf m ->JU) (q i:ℕ):
  (G.ey R q).aj G i=G.aj Ka (G.aW (G.dC R i) q):=by
 classical
 ext e
 rw [bx.cM]
 simp only[MG.aj,JW,Ki,Ms]
 rw [Ne,Ne,G.cI]
 have he (v:Kf n):(G.ey R q).block i v=G.partOf (G.dC R i) q v:=by
  apply (G.ey R q).cW
  ·exact JW.mpr ⟨Ki _,(G.aU _ q v).2⟩
  ·exact (G.aU _ q v).1
 rw[he,he]
lemma kA {F F':JT (Kf m)} {q:ℕ}
  (h:F⊆F') (hp:G.ar F q):G.ar F' q:=by
 obtain ⟨T,hT,hd⟩:=hp
 exact ⟨T,λi=>⟨(hT i).1.trans h,(hT i).2⟩,hd⟩
lemma fl {F:JT (Kf m)} {q r:ℕ}
  (h:q<=r) (hp:G.ar F r):G.ar F q:=by
 obtain ⟨T,hT,hd⟩:=hp
 exact ⟨λi=>T (Fin.castLE h i),λi=>hT _,λi j hij=>hd (λhe=>hij (Fin.castLE_injective h he))⟩
lemma qr (R:Kf m ->JU) {q:ℕ} (hn:0<n) (hp:G.ar Ka q):
  (G.ey R q).parts m={Ka}:=by
 change G.av (G.dC R m) q={Ka}
 rw [G.rJ]
 exact G.ny hn hp
end Thin.MG
end OAI
namespace OAI
namespace Thin.Dyadic
open Finset
def dx (M:ℕ ->ℕ) (z:ℕ):JT ℕ:=
 ((Sl (z+1)).filter (λi=>0<M i)).filter
  (λi=>∀j≤z,0<M j ->OU 2 (M j)=OU 2 (M i) ->i<=j)
lemma gB {M:ℕ ->ℕ} {z i:ℕ} (hi:i∈dx M z):
  i<=z∧0<M i∧∀j≤z,0<M j ->OU 2 (M j)=OU 2 (M i) ->i<=j:=by
 simp only[dx,JW,PL]at hi
 exact ⟨by omega,hi.1.2,hi.2⟩
lemma pl (M:ℕ ->ℕ) (z:ℕ):
  NR (λi=>OU 2 (M i)) (dx M z):=by
 intro i hi j hj h
 obtain ⟨hiz,hip,GH⟩:=gB hi
 obtain ⟨hjz,hjp,GF⟩:=gB hj
 exact WA (GH j hjz hjp h.symm) (GF i hiz hip h)
lemma representative {M:ℕ ->ℕ} {z i:ℕ} (hiz:i<=z) (hip:0<M i):
  ∃j∈dx M z,j<=i∧OU 2 (M j)=OU 2 (M i):=by
 classical
 let C:=(Sl (z+1)).filter (λj=>0<M j∧OU 2 (M j)=OU 2 (M i))
 have hi:i∈C:=JW.mpr ⟨PL.mpr (by omega),hip,rfl⟩
 let j:=C.min' ⟨i,hi⟩
 have hj:j∈C:=min'_mem _ _
 obtain ⟨hjz,hjp,yC⟩:=JW.mp hj
 refine ⟨j,?_,min'_le _ _ hi,yC⟩
 apply JW.mpr
 refine ⟨JW.mpr ⟨hjz,hjp⟩,?_⟩
 intro k hk hkp hkl
 exact min'_le C k (JW.mpr ⟨PL.mpr (by omega),hkp,hkl.trans yC⟩)
lemma tB {a b:ℕ} (hb:0<b) (h:OU 2 a=OU 2 b):a<2*b:=by
 have ha:=Tc (by decide:1<2) a
 have hl:=UT 2 (VF hb)
 rw [h,UB]at ha
 omega
lemma wx {M:ℕ ->ℕ} {z:ℕ} (Bu:WL M) {i:ℕ}
  (hi:i∈dx M z):
  (∑j∈(dx M z).filter (λj=>i<=j),(M j:JU))<=4*(M i:JU):=by
 classical
 let J:=(dx M z).filter (λj=>i<=j)
 let a:=OU 2 (M i)
 have hinj:NR (λj=>OU 2 (M j)) J:=
  (pl M z).mono (KE _ _)
 have xC:J.image (λj=>OU 2 (M j))⊆Sl (a+1):=by
  intro b hb
  obtain ⟨j,hj,rfl⟩:=Ko.mp hb
  exact PL.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Bu (JW.mp hj).2)))
 have hpow:(2:JU)^a<=(M i:JU):=by
  exact_mod_cast UT 2 (VF (gB hi).2.1)
 calc
  (∑j∈J,(M j:JU))<=∑j∈J,(2:JU)^(OU 2 (M j)+1):=by
   apply Kq
   intro j _
   exact_mod_cast (Tc (by decide:1<2) (M j)).le
  _=∑b∈J.image (λj=>OU 2 (M j)),(2:JU)^(b+1):=
   (Re (f:=λb=>(2:JU)^(b+1)) hinj).symm
  _<=∑b∈Sl (a+1),(2:JU)^(b+1):=
   KY xC (by intros;positivity)
  _=2*((2:JU)^(a+1)-1):=by
   simp_rw[UB]
   rw [<-Ot,geom_sum_eq (by norm_num:(2:JU)≠1) (a+1)]
   ring
  _<=4*(M i:JU):=by rw[UB];nlinarith
end Thin.Dyadic
end OAI
namespace OAI
namespace Thin.MG.bx
open Finset
variable {n m:ℕ} (P:bx n) (G:MG n m)
def nextIndex (I:JT ℕ) (i z:ℕ):ℕ:=
 if h:(I.filter (λj=>i<j)).Nonempty then (I.filter (λj=>i<j)).min' h else z
lemma tK {I:JT ℕ} {i z:ℕ} (hz:z∈I) (hiz:i<z):
  nextIndex I i z∈I∧i<nextIndex I i z∧∀j∈I,i<j ->nextIndex I i z<=j:=by
 classical
 have h:(I.filter (λj=>i<j)).Nonempty:=⟨z,JW.mpr ⟨hz,hiz⟩⟩
 rw [nextIndex,UH h]
 have hm:=min'_mem _ h
 exact ⟨(JW.mp hm).1,(JW.mp hm).2,λj hj hij=>min'_le _ _ (JW.mpr ⟨hj,hij⟩)⟩
lemma mY {I:JT ℕ} {H:Hier n} (hH:H.nodes=P.nodes I)
  {i j:ℕ} (hi:i∈I) (hj:j∈I) (hij:i<j)
  (yo:∀k∈I,i<k ->j<=k) (Bad:JT (Kf m)) {c:JU} (hc:0<=c)
  (zJ:∀A∈H.nodes,((Bad∩H.ab G A).card:JU)<=c*(G.cut Ka A).card):
  ((Bad∩(P.aj G i\P.aj G j)).card:JU)<=2*c*(P.aj G i).card:=by
 classical
 have hs:Bad∩(P.aj G i\P.aj G j)⊆
   (P.parts i).biUnion (λA=>Bad∩H.ab G A):=by
  intro e he
  obtain ⟨Fv,hc⟩:=KH.mp he
  obtain ⟨A,hA,heA⟩:=P.gx G hH hi hj hij yo hc
  exact KK.mpr ⟨A,hA,KH.mpr ⟨Fv,heA⟩⟩
 have hh:=(KG hs).trans (Pd)
 calc
  ((Bad∩(P.aj G i\P.aj G j)).card:JU)<=
    ∑A∈P.parts i,((Bad∩H.ab G A).card:JU):=by exact_mod_cast hh
  _<=∑A∈P.parts i,c*(G.cut Ka A).card:=by
   apply Kq
   intro A hA
   exact zJ A (hH▸P.dP.mpr (KR ⟨i,hi,hA⟩))
  _=c*(∑A∈P.parts i,(G.cut Ka A).card:ℕ):=by rw[Oh,Lh]
  _<=c*(2*(P.aj G i).card):=by
   apply JX _ hc
   exact_mod_cast P.te G i
  _=_:=by ring
lemma sJ {z i:ℕ} (hz:P.parts z={Ka})
  (hi:i∈Dyadic.dx (λj=>(P.aj G j).card) z):i<z:=by
 obtain ⟨hiz,hip,_⟩:=Dyadic.gB hi
 have hzero:(P.aj G z).card=0:=by rw[P.pb G hz,SB]
 apply MX hiz
 intro he
 subst i
 omega
lemma kJ {z:ℕ} (hz:P.parts z={Ka})
  {H:Hier n}
  (hH:H.nodes=P.nodes (MT z (Dyadic.dx (λj=>(P.aj G j).card) z)))
  (Bad:JT (Kf m)) {c:JU} (hc:0<=c)
  (zJ:∀A∈H.nodes,((Bad∩H.ab G A).card:JU)<=c*(G.cut Ka A).card)
  {i:ℕ} (hi:i∈Dyadic.dx (λj=>(P.aj G j).card) z):
  ((Bad∩P.aj G i).card:JU)<=8*c*(P.aj G i).card:=by
 classical
 let J:=Dyadic.dx (λj=>(P.aj G j).card) z
 let I:=MT z J
 let K:=J.filter (λj=>i<=j)
 let nx:=λj=>nextIndex I j z
 have hn (j:ℕ) (hj:j∈J):nx j∈I∧j<nx j∧∀k∈I,j<k ->nx j<=k:=
  tK (QT _ _) (P.sJ G hz hj)
 have xw:Bad∩P.aj G i⊆K.biUnion (λj=>Bad∩(P.aj G j\P.aj G (nx j))):=by
  intro e he
  obtain ⟨Fv,hei⟩:=KH.mp he
  let E:=J.filter (λj=>i<=j∧e∈P.aj G j)
  have Iy:i∈E:=JW.mpr ⟨hi,OZ,hei⟩
  let j:=E.max' ⟨i,Iy⟩
  have hjE:j∈E:=max'_mem _ _
  obtain ⟨hjJ,hij,hej⟩:=JW.mp hjE
  have hen:e∉P.aj G (nx j):=by
   intro hen
   rcases KQ.mp (hn j hjJ).1 with xp| hJ
   ·rw[xp,P.pb G hz]at hen
    exact notMem_empty e hen
   ·have hnx:nx j∈E:=JW.mpr ⟨hJ,hij.trans (hn j hjJ).2.1.le,hen⟩
    have xN:=le_max' E (nx j) hnx
    have hlt:=(hn j hjJ).2.1
    omega
  exact KK.mpr ⟨j,JW.mpr ⟨hjJ,hij⟩,KH.mpr ⟨Fv,KA.mpr ⟨hej,hen⟩⟩⟩
 have xL:=(KG xw).trans (Pd)
 calc
  ((Bad∩P.aj G i).card:JU)<=∑j∈K,((Bad∩(P.aj G j\P.aj G (nx j))).card:JU):=by
   exact_mod_cast xL
  _<=∑j∈K,2*c*(P.aj G j).card:=by
   apply Kq
   intro j hj
   have hjJ:=(JW.mp hj).1
   exact P.mY G hH (Nd hjJ) (hn j hjJ).1
    (hn j hjJ).2.1 (hn j hjJ).2.2 Bad hc zJ
  _=2*c*(∑j∈K,((P.aj G j).card:JU)):=by rw[Lh]
  _<=2*c*(4*(P.aj G i).card):=by
   apply JX _ (by positivity)
   exact Dyadic.wx (λ_ _ hij=>KG (P.jX G hij)) hi
  _=_:=by ring
lemma lA {z:ℕ} (hz:P.parts z={Ka})
  {H:Hier n}
  (hH:H.nodes=P.nodes (MT z (Dyadic.dx (λj=>(P.aj G j).card) z)))
  (Bad:JT (Kf m)) {c:JU} (hc:0<=c)
  (zJ:∀A∈H.nodes,((Bad∩H.ab G A).card:JU)<=c*(G.cut Ka A).card)
  (i:ℕ) (hiz:i<=z):
  ((Bad∩P.aj G i).card:JU)<=16*c*(P.aj G i).card:=by
 classical
 by_cases hzero:(P.aj G i).card=0
 ·have hz':P.aj G i=∅:=Vv.mp hzero
  simp [hz']
 have hip:0<(P.aj G i).card:=Qj hzero
 obtain ⟨j,hj,hji,yC⟩:=Dyadic.representative (M:=λj=>(P.aj G j).card) hiz hip
 have xy:=Dyadic.tB hip yC
 calc
  ((Bad∩P.aj G i).card:JU)<=((Bad∩P.aj G j).card:JU):=by
   exact_mod_cast KG (inter_subset_inter_left (P.jX G hji))
  _<=8*c*(P.aj G j).card:=P.kJ G hz hH Bad hc zJ hj
  _<=8*c*(2*(P.aj G i).card):=by
   apply JX _ (by positivity)
   exact_mod_cast xy.le
  _=_:=by ring
end Thin.MG.bx
end OAI
namespace OAI
universe uE
open Matrix Finset
open scoped MatrixOrder
namespace Thin
lemma pa {E:Type uE} [JV E] (B:JT E) (R:E ->JU)
  (hR:∀e∈B,0<=R e) {t a:JU} (ht:0<t)
  (AU:(B.card:JU)⁻¹*(∑e∈B,R e)<=a):
  ((B.filter (λe=>t<R e)).card:JU)<=a/t*B.card:=by
 classical
 by_cases hz:B=∅
 ·simp[hz]
 have hc:(0:JU)<B.card:=LR.mpr (Ly.mpr (LB.mpr hz))
 have hs:(∑e∈B,R e)<=a*B.card:=by
  rw[LQ,<-MJ]at AU
  exact (KS hc).mp AU
 have hm:((B.filter (λe=>t<R e)).card:JU)*t<=∑e∈B,R e:=by
  calc
   _=∑e∈B.filter (λe=>t<R e),t:=by simp
   _<=∑e∈B.filter (λe=>t<R e),R e:=Kq (λe he=>(JW.mp he).2.le)
   _<=_:=KY (KE _ _) (λe he _=>hR e he)
 have hh:=(Li ht).mpr (hm.trans hs)
 calc
  _<=(a*(B.card:JU))/t:=hh
  _=_:=by ring
namespace MG
variable {n m:ℕ} (G:MG n m)
lemma pz (H:Hier n) (A:JT (Kf n)):H.ab G A⊆G.cut Ka A:=by
 intro e he
 exact JW.mpr ⟨Ki _,(JW.mp he).2⟩
lemma qc (v:Kf n) (q:JU):G.aF {v} q:=by
 intro S hS hS'
 have hlt:=TH hS'
 simp only[QC]at hlt
 have hp:=Ly.mpr hS
 omega
lemma vl (P:bx n) (I:JT ℕ) (H:Hier n) (hH:H.nodes=P.nodes I)
  {q:JU} (Am:∀i∈I,∀A∈P.parts i,G.aF A q):H.ak G q:=by
 intro A hA
 rw [hH]at hA
 rcases P.dP.mp hA with ⟨i,hi,hA⟩| ⟨v,rfl⟩
 ·exact Am i hi A hA
 ·exact G.qc v q
lemma qe {H:Hier n} {q:ℕ} (hq:0<q) (hn:0<n)
  (hc:G.aC 1) {a t:JU} (ha:0<=a) (ht:0<t)
  (D:Ke (Kf n) (Kf n) JU) (hD:D.PosDef)
  (xS:∀S:JT (Kf n),S.Nonempty ->S≠Ka ->bn D (aN S)<=(G.cut Ka S).card)
  (AU:∀A∈H.nodes,A≠Ka ->((G.cut Ka A).card:JU)/q<=(H.ab G A).card ->
   ye.bw G.ag (H.ab G) A D<=a):
  ∃Y∈G.aA,∀A∈H.nodes,
   (((Ka.filter (λe=>t<G.an Y e))∩H.ab G A).card:JU)<=
   (a/t+1/(q:JU))*(G.cut Ka A).card:=by
 let Y:=G.fk+D
 have hY:Y.PosDef:=(G.kx hn).add hD
 have hYm:Y∈G.aA:=by
  refine ⟨OY (NI.mpr hD.posSemidef),?_⟩
  intro S hS hS'
  rw [oh,G.od]
  have h1:(1:JU)<=(G.cut Ka S).card:=by exact_mod_cast hc S hS hS'
  have xu:(S.card:JU)<=n:=by exact_mod_cast (show S.card<=n by simpa using QY S)
  have hdiv:=(PH (LR.mpr hn)).mpr xu
  linarith [xS S hS hS']
 have hRY (e:Kf m):G.an Y e<=G.an D e:=by
  apply G.eI hY hD
  have hb:=NI.mpr (G.kx hn).posSemidef
  exact le_add_of_nonneg_left hb
 have zc:0<=a/t:=LV ha ht.le
 have hqR:(0:JU)<q:=LR.mpr hq
 refine ⟨Y,hYm,λA hA=>?_⟩
 have xC:=G.pz H A
 have xu:((H.ab G A).card:JU)<=(G.cut Ka A).card:=by exact_mod_cast KG xC
 have Dx:(Ka.filter (λe=>t<G.an Y e))∩H.ab G A⊆
   (H.ab G A).filter (λe=>t<G.an D e):=by
  intro e he
  obtain ⟨hb,heA⟩:=KH.mp he
  exact JW.mpr ⟨heA,(JW.mp hb).2.trans_le (hRY e)⟩
 by_cases xp:A=Ka
 ·subst A
  have he:G.cut Ka Ka=∅:=by ext e;simp[cut]
  have ho:H.ab G Ka=∅:=subset_empty.mp (he▸xC)
  simp [ho,he]
 by_cases DS:((G.cut Ka A).card:JU)/q<=(H.ab G A).card
 ·have hm:=pa (H.ab G A) (G.an D) (λe _=>G.qh hD e)
   ht (AU A hA xp DS)
  calc
   _<=(((H.ab G A).filter (λe=>t<G.an D e)).card:JU):=by exact_mod_cast KG Dx
   _<=a/t*(H.ab G A).card:=hm
   _<=a/t*(G.cut Ka A).card:=JX xu zc
   _<=_:=by
    have Dh:0<=1/(q:JU)*(G.cut Ka A).card:=by positivity
    nlinarith
 ·have hb:(((Ka.filter (λe=>t<G.an Y e))∩H.ab G A).card:JU)<=
    (H.ab G A).card:=by exact_mod_cast KG (Pe)
  have hm:=(Mm DS).le
  have Dh:0<=a/t*(G.cut Ka A).card:=KO zc (Km _)
  calc
   _<=((H.ab G A).card:JU):=hb
   _<=((G.cut Ka A).card:JU)/q:=hm
   _<=_:=by nlinarith[show ((G.cut Ka A).card:JU)/q=(1/(q:JU))*(G.cut Ka A).card by ring]
end MG
end Thin
end OAI
namespace OAI
open Matrix Finset
open scoped MatrixOrder Classical
namespace Thin.MG
lemma gT:∃qH:ℕ,2<=qH∧∀q:ℕ,qH<=q ->
  ∀(n m:ℕ) (G:MG n m),0<n ->G.ar Ka q ->
  ∀(R:Kf m ->JU) (t:JU),0<t ->∃Y∈G.aA,∀s:JU,
   (((Ka.filter (λe=>t<G.an Y e))∩
    G.aj Ka (G.aW (G.aB R s) q)).card:JU)<=
   16*((q:JU)^(-31/40:JU)/t+1/(q:JU))*
    (G.aj Ka (G.aW (G.aB R s) q)).card:=by
 obtain ⟨qH,hqH,BE⟩:=Hier.ox
 refine ⟨qH,hqH,?_⟩
 intro q hq n m G hn yI R t ht
 have hqp:0<q:=by omega
 let P:=G.ey R q
 let I:=MT m (Dyadic.dx (λj=>(P.aj G j).card) m)
 have xp:P.parts m={Ka}:=G.qr R hn yI
 obtain ⟨H,hH⟩:=P.rU I ⟨m,QT _ _,xp▸No _⟩
 have Am:H.ak G q:=G.vl P I H hH (λi _=>G.pB R q i)
 let M:=H.nodes.filter (λA=>A≠Ka∧((G.cut Ka A).card:JU)/q<=(H.ab G A).card)
 obtain ⟨D,hD,xS,AU⟩:=BE q hq n m G H Am M (KE _ _)
  (λA hA=>(JW.mp hA).2.1) (λA hA=>(JW.mp hA).2.2)
 have hc:G.aC 1:=λS hS hS'=>(by omega:1<=q).trans (Hier.eS Am S hS hS')
 obtain ⟨Y,hYm,zJ⟩:=G.qe hqp hn hc (Ln (Km q) _) ht D hD xS
  (λA hA hA' hr=>AU A (JW.mpr ⟨hA,hA',hr⟩))
 refine ⟨Y,hYm,λs=>?_⟩
 have hz:(G.aB R s).card<=m:=by simpa using QY (G.aB R s)
 have hh:=P.lA G xp hH (Ka.filter (λe=>t<G.an Y e))
  (by positivity:0<=(q:JU)^(-31/40:JU)/t+1/(q:JU)) zJ (G.aB R s).card hz
 have heq:P.aj G (G.aB R s).card=G.aj Ka (G.aW (G.aB R s) q):=by
  rw[G.mI,G.mF]
 simpa only[heq] using hh
end Thin.MG
end OAI
namespace OAI
universe uV uV2 uW uI uV3 uV4 uV5 uE
namespace Thin.FixedPoint
open Finset
abbrev Chain (V:Type uV):=JT V→₀ St 2
variable {V:Type uV2} {W:Type uW} [JV V] [JV W]
def face (s:JT V):Chain V:=Finsupp.single s 1
def boundary:Chain V→ₗ[St 2] Chain V:=
 Nh (St 2) (λs:JT V=>∑v∈s,face (s.erase v))
lemma cv (s:JT V):boundary (face s)=∑v∈s,face (s.erase v):=by
 simp[face,boundary]
lemma jt:boundary (face (∅:JT V))=0:=by
 simp[cv]
def cone (v:V):Chain V→ₗ[St 2] Chain V:=
 Nh (St 2) (λs:JT V=>
  if v∈s then 0 else face (MT v s))
lemma dd (v:V) (s:JT V):
  cone v (face s)=if v∈s then 0 else face (MT v s):=by
 simp[cone,face]
omit [JV V]in
lemma add_self (c:Chain V):c+c=0:=by
 ext s
 exact CharTwo.add_self_eq_zero (c s)
lemma pO (v:V) (s:JT V):
  boundary (cone v (face s))+cone v (boundary (face s))=face s:=by
 classical
 by_cases hv:v∈s
 ·rw[dd,NO hv,TA,NY,cv,ND]
  rw [RS v hv]
  ·rw[dd,NK (by simp),UL hv]
  ·intro w hw hwv
   rw [dd,NO (LF.mpr ⟨Nv hwv,hv⟩)]
 ·rw[dd,NK hv,cv,Pk hv,Finset.erase_insert hv,
   cv,ND]
  simp only[dd]
  have heq:(∑w∈s,face ((MT v s).erase w))=
    ∑w∈s,if v∈s.erase w then 0 else face (MT v (s.erase w)):=by
   apply Ks rfl
   intro w hw
   rw[NK (λh=>hv (KJ h)),
    Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hw hv).symm]
  rw[heq,Tw,add_self,LZ]
lemma vq (v:V) (c:Chain V):
  boundary (cone v c)+cone v (boundary c)=c:=by
 have h:boundary.comp (cone v)+(cone v).comp boundary=
   (TK:Chain V→ₗ[St 2] Chain V):=by
  apply Pv
  intro s
  apply OS
  simpa [face] using pO v s
 exact KD (λf:Chain V→ₗ[St 2] Chain V=>f c) h
lemma dA (v:V) (c:Chain V):
  boundary (cone v c)=c+cone v (boundary c):=by
 have h:=KD (λz=>z+cone v (boundary c)) (vq v c)
 simpa only[Tw,add_self,LZ] using h
lemma mc (s:JT V):boundary (boundary (face s))=0:=by
 induction s using NM with
 | empty=>simp[jt]
 | @insert v s hv ih=>
  have hs:face (MT v s)=cone v (face s):=by simp[dd,hv]
  rw[hs,dA,QO,dA,ih,TA,LZ,
   add_self]
lemma boundary_boundary (c:Chain V):boundary (boundary c)=0:=by
 have h:boundary.comp boundary=(0:Chain V→ₗ[St 2] Chain V):=by
  apply Pv
  intro s
  apply OS
  simpa [face] using mc s
 exact KD (λf:Chain V→ₗ[St 2] Chain V=>f c) h
def df (s:JT V):Chain (JT V):=
 if _hs:s=∅then face ∅else
  cone s (∑v:s,df (s.erase v.1))
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem v.2
def bk:Chain V→ₗ[St 2] Chain (JT V):=
 Nh (St 2) df
lemma db (s:JT V):bk (face s)=df s:=by
 simp[bk,face]
lemma lv:df (∅:JT V)=face ∅:=by rw[df,UH rfl]
lemma mi (s:JT V) (hs:s.Nonempty):
  df s=cone s (bk (boundary (face s))):=by
 rw[df,dif_neg hs.ne_empty,cv]
 simp only[ND,db]
 exact LY s (λv=>cone s (df (s.erase v)))
lemma oQ (s:JT V):
  boundary (df s)=bk (boundary (face s)):=by
 induction s using Nu with
 | _ s ih=>
  by_cases hs:s=∅
  ·subst s
   simp [lv,jt]
  ·rw[mi s (LB.mpr hs),dA]
   suffices boundary (bk (boundary (face s)))=0 by simp[this]
   rw [cv,ND,ND]
   simp only[db]
   have heq:(∑v∈s,boundary (df (s.erase v)))=
     bk (boundary (boundary (face s))):=by
    rw[cv,ND,ND]
    apply Ks rfl
    intro v hv
    exact ih (s.erase v) (Po hv)
   rw[heq,boundary_boundary,TA]
lemma nX (c:Chain V):
  boundary (bk c)=bk (boundary c):=by
 have h:(boundary:Chain (JT V)→ₗ[St 2] Chain (JT V)).comp bk=
   (bk:Chain V→ₗ[St 2] _).comp boundary:=by
  apply Pv
  intro s
  apply OS
  change boundary (bk (face s))=bk (boundary (face s))
  rw [db]
  exact oQ s
 exact KD (λf:Chain V→ₗ[St 2] Chain (JT V)=>f c) h
def rename (f:V ->W):Chain V→ₗ[St 2] Chain W:=by
 classical
 exact Nh (St 2) (λs:JT V=>
  if NR f (s:PE V)then face (s.image f)else 0)
omit [JV V]in
lemma ei (f:V ->W) (s:JT V):
  rename f (face s)=if NR f (s:PE V)then face (s.image f)else 0:=by
 classical
 simp[rename,face]
lemma rH (f:V ->W) (v:V) (s:JT V):
  rename f (cone v (face s))=cone (f v) (rename f (face s)):=by
 classical
 by_cases hv:v∈s
 ·rw[dd,NO hv,TA,ei]
  split_ifs with h
  ·simp[dd,Qn f hv]
  ·simp
 ·rw[dd,NK hv,ei,ei]
  have hinj:NR f (↑(MT v s):PE V)↔
    NR f (s:PE V)∧f v∉s.image f:=by
   simpa using (Set.injOn_insert (f:=f) (s:=(s:PE V)) hv)
  simp only[hinj]
  by_cases hs:NR f (s:PE V)
  ·by_cases hf:f v∈s.image f
   ·simp[hs,hf,dd]
   ·simp[hs,hf,dd,Finset.image_insert]
  ·simp[hs]
lemma sj (f:V ->W) (v:V) (c:Chain V):
  rename f (cone v c)=cone (f v) (rename f c):=by
 have h:(rename f).comp (cone v)=(cone (f v)).comp (rename f):=by
  apply Pv
  intro s
  apply OS
  simpa [face] using rH f v s
 exact KD (λg:Chain V→ₗ[St 2] Chain W=>g c) h
lemma nY (f:V ->W) (s:JT V):
  boundary (rename f (face s))=rename f (boundary (face s)):=by
 classical
 induction s using NM with
 | empty=>simp[ei,jt]
 | @insert v s hv ih=>
  have heq:face (MT v s)=cone v (face s):=by simp[dd,hv]
  rw [heq,sj,dA,dA,QO,sj,ih]
lemma tf (f:V ->W) (c:Chain V):
  boundary (rename f c)=rename f (boundary c):=by
 have h:boundary.comp (rename f)=(rename f).comp boundary:=by
  apply Pv
  intro s
  apply OS
  simpa [face] using nY f s
 exact KD (λg:Chain V→ₗ[St 2] Chain W=>g c) h
def Supported (P:JT V ->Prop) (c:Chain V):Prop:=
 ∀s,¬P s ->c s=0
omit [JV V]in
lemma iS (P:JT V ->Prop):Supported P 0:=by
 intro s hs;rfl
omit [JV V]in
lemma fC {P:JT V ->Prop} {s:JT V} (hs:P s):
  Supported P (face s):=by
 intro t ht
 have hne:s≠t:=λh=>ht (h▸hs)
 simp [face,Nv hne]
omit [JV V]in
lemma uu {P:JT V ->Prop} {c d:Chain V}
  (hc:Supported P c) (hd:Supported P d):Supported P (c+d):=by
 intro s hs
 simp [hc s hs,hd s hs]
omit [JV V]in
lemma ts {P:JT V ->Prop} {c:Chain V}
  (hc:Supported P c) (a:St 2):Supported P (a•c):=by
 intro s hs
 simp [hc s hs]
omit [JV V]in
lemma oT {I:Type uI} (s:JT I) (f:I ->Chain V)
  {P:JT V ->Prop} (h:∀i∈s,Supported P (f i)):
  Supported P (∑i∈s,f i):=by
 classical
 induction s using NM with
 | empty=>simpa using iS P
 | @insert i s hi ih=>
  rw[Pk hi]
  exact uu (h i (QT ..))
   (ih (λj hj=>h j (Nd hj)))
omit [JV V]in
lemma ms (c:Chain V):c=∑s∈c.support,c s•face s:=by
 simpa[Finsupp.sum,face] using (Finsupp.sum_single c).symm
omit [JV V]in
omit [JV W]in
lemma kc (L:Chain V→ₗ[St 2] Chain W)
  {P:JT V ->Prop} {Q:JT W ->Prop} {c:Chain V}
  (hc:Supported P c) (hL:∀s,P s ->Supported Q (L (face s))):
  Supported Q (L c):=by
 classical
 rw[ms c,ND]
 apply oT
 intro s hs
 rw [QP]
 apply ts
 apply hL s
 by_contra hn
 exact (Qo.mp hs) (hc s hn)
lemma tu (v:V) {P Q:JT V ->Prop} {c:Chain V}
  (hc:Supported P c) (h:∀s,P s ->v∉s ->Q (MT v s)):
  Supported Q (cone v c):=by
 apply kc (cone v) hc
 intro s hs
 rw [dd]
 split_ifs with hv
 ·exact iS Q
 ·exact fC (h s hs hv)
omit [JV V]in
lemma supported_mono {P Q:JT V ->Prop} {c:Chain V}
  (hc:Supported P c) (h:∀s,P s ->Q s):Supported Q c:=by
 intro s hs
 exact hc s (λhp=>hs (h s hp))
def Flag (s:JT V) (t:JT (JT V)):Prop:=
 t.card=s.card∧(∀a∈t,a.Nonempty∧a⊆s)∧
  ∀a∈t,∀b∈t,a⊆b∨b⊆a
lemma rr (s:JT V):Supported (Flag s) (df s):=by
 induction s using Nu with
 | _ s ih=>
  by_cases hs:s=∅
  ·subst s
   rw [lv]
   apply fC
   simp [Flag]
  ·rw[mi s (LB.mpr hs),cv]
   simp only[ND,db]
   apply oT
   intro v hv
   apply tu s (ih (s.erase v) (Po hv))
   intro t ht hst
   rcases ht with ⟨xu,xC,Gp⟩
   refine ⟨?_,?_,?_⟩
   ·rw[Ng hst,xu,OM hv]
    have xB:0<s.card:=Ly.mpr ⟨v,hv⟩
    omega
   ·intro a ha
    rcases KQ.mp ha with ha| ha
    ·subst a
     exact ⟨LB.mpr hs,LO s⟩
    ·exact ⟨(xC a ha).1,(xC a ha).2.trans (LS v s)⟩
   ·intro a ha b hb
    rcases KQ.mp ha with ha| ha
    ·subst a
     rcases KQ.mp hb with hb| hb
     ·subst b
      exact KR (LO s)
     ·exact KN ((xC b hb).2.trans (LS v s))
    ·rcases KQ.mp hb with hb| hb
     ·subst b
      exact KR ((xC a ha).2.trans (LS v s))
     ·exact Gp a ha b hb
omit [JV V]in
lemma rp (f:V ->W) {P:JT V ->Prop} {Q:JT W ->Prop}
  {c:Chain V} (hc:Supported P c)
  (h:∀s,P s ->NR f (s:PE V) ->Q (s.image f)):
  Supported Q (rename f c):=by
 classical
 apply kc (rename f) hc
 intro s hs
 rw [ei]
 split_ifs with hf
 ·exact fC (h s hs hf)
 ·exact iS Q
lemma oR {s:JT V} {v:V} (hv:v∈s):
  boundary (face s) (s.erase v)=1:=by
 classical
 rw[cv,Tp]
 rw [RS v hv]
 ·simp[face]
 ·intro w hw hwv
  have hne:s.erase w≠s.erase v:=λh=>hwv ((Finset.erase_inj s hw).mp h)
  simp [face,Nv hne]
lemma lr {c:Chain V} {s:JT V}
  (hc:Supported (λt=>t=s) c):c=c s•face s:=by
 ext t
 by_cases ht:t=s
 ·subst t;simp[face]
 ·simp[hc t ht,face,ht]
lemma uw (F:Chain V→ₗ[St 2] Chain W) (f:W ->V)
  (xM:∀c,boundary (F c)=F (boundary c))
  (yd:F (face ∅)=face ∅) (s:JT V)
  (yB:∀u⊆s,Supported
   (λt=>t.card=u.card∧∀w∈t,f w∈u) (F (face u))):
  rename f (F (face s))=face s:=by
 classical
 induction s using Nu with
 | _ s ih=>
  by_cases hs:s=∅
  ·subst s
   rw [yd]
   simp [ei]
  ·have BW:Supported (λt=>t=s) (rename f (F (face s))):=by
    apply rp f (yB s (LO s))
    intro t ht hf
    apply PK
    ·intro v hv
     obtain ⟨w,hw,rfl⟩:=Ko.mp hv
     exact ht.2 w hw
    ·rw[Finset.card_image_of_injOn hf,ht.1]
   have hb:boundary (rename f (F (face s)))=boundary (face s):=by
    rw[tf,xM,cv]
    simp only[ND]
    apply Ks rfl
    intro v hv
    exact ih (s.erase v) (Po hv)
     (λu hu=>yB u (hu.trans (LS v s)))
   obtain ⟨v,hv⟩:=LB.mpr hs
   have heq:=lr BW
   rw [heq,QP]at hb
   have zc:=KD (λc:Chain V=>c (s.erase v)) hb
   simp only[Finsupp.smul_apply,KL,oR hv,Mq]at zc
   rw [heq,zc,QR]
omit [JV W]in
omit [JV V]in
lemma kY (L:Chain V→ₗ[St 2] Chain W)
  (c:Chain V) (s:JT W) (hs:(L c) s≠0):
  ∃t∈c.support,(L (face t)) s≠0:=by
 classical
 by_contra! hn
 apply hs
 conv_lhs=>rw[ms c]
 rw [ND,Tp]
 apply Oc
 intro t ht
 simp [QP,hn t ht]
lemma sH (F:Chain V→ₗ[St 2] Chain W) (f:W ->V)
  (xM:∀c,boundary (F c)=F (boundary c))
  (yd:F (face ∅)=face ∅) (s:JT V)
  (yB:∀u⊆s,Supported
   (λt=>t.card=u.card∧∀w∈t,f w∈u) (F (face u))):
  ∃t∈(F (face s)).support,NR f (t:PE W)∧t.image f=s:=by
 classical
 have Ck:=uw F f xM yd s yB
 have zc:(rename f (F (face s))) s≠0:=by rw[Ck];simp[face]
 obtain ⟨t,ht,hn⟩:=kY (rename f) (F (face s)) s zc
 rw [ei]at hn
 split_ifs at hn with hf
 ·refine ⟨t,ht,hf,?_⟩
  by_contra heq
  exact hn (by simp[face,Nv heq])
 ·exact (hn rfl).elim
def rh (V:Type uV3):ℕ ->Type _
 | 0=>V
 | k+1=>JT (rh V k)
instance rP (V:Type uV4) [JV V]:
  (k:ℕ) ->JV (rh V k)
 | 0=>inferInstanceAs (JV V)
 | k+1=>letI:=rP V k
   inferInstanceAs (JV (JT (rh V k)))
def bu:(k:ℕ) ->Chain V→ₗ[St 2] Chain (rh V k)
 | 0=>TK
 | k+1=>bk.comp (bu k)
lemma kv (k:ℕ) (c:Chain V):
  boundary (bu k c)=bu k (boundary c):=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  change boundary (bk (bu k c))=
   bk (bu k (boundary c))
  rw[nX,ih]
lemma mP (k:ℕ):
  bu k (face (∅:JT V))=face ∅:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  change bk (bu k (face (∅:JT V)))=face ∅
  rw [ih,db,lv]
def mean (z:V ->JU) (s:JT V):JU:=(∑v∈s,z v)/s.card
omit [JV V]in
lemma vY {z:V ->JU} {s:JT V} (h:∀v∈s,0<=z v):
 0<=mean z s:=LV (KW h) (Km _)
omit [JV V]in
lemma wN {z:V ->JU} {s:JT V} (h:∀v∈s,z v=0):
 mean z s=0:=by simp[mean,Oc h]
omit [JV V]in
lemma sQ (z:V ->JU) (a b:JT V) (ha:a.Nonempty)
  (hb:b.Nonempty):
  mean z a -mean z b=
   (∑w∈a×ˢb,(z w.1 -z w.2))/((a.card:JU)*b.card):=by
 have hac:(a.card:JU)≠0:=by exact_mod_cast ha.card_ne_zero
 have hbc:(b.card:JU)≠0:=by exact_mod_cast hb.card_ne_zero
 have hsum:(∑w∈a×ˢb,(z w.1 -z w.2))=
   (b.card:JU)*(∑v∈a,z v) -(a.card:JU)*(∑v∈b,z v):=by
  rw[Finset.sum_product]
  simp only[Lf,LG,LL]
  simp only[Lh]
 rw[hsum]
 unfold mean
 field_simp
lemma wO {z:V ->JU} {a b t:JT V} {N:ℕ} {D:JU}
  (ha:a⊆t) (hb:b⊆t) (hab:(a∩b).Nonempty)
  (ht:t.card<=N) (hD:0<=D)
  (hz:∀u∈t,∀v∈t,|z u -z v|<=D):
  |mean z a -mean z b|<=(1 -1/(N:JU)^2)*D:=by
 classical
 obtain ⟨w,hw⟩:=hab
 obtain ⟨hwa,hwb⟩:=KH.mp hw
 have Fe:a.Nonempty:=⟨w,hwa⟩
 have Hf:b.Nonempty:=⟨w,hwb⟩
 have hac:0<(a.card:JU):=by exact_mod_cast Fe.card_pos
 have hbc:0<(b.card:JU):=by exact_mod_cast Hf.card_pos
 have Cc:0<(a.card:JU)*b.card:=Ow hac hbc
 have hN:0<(N:JU):=by
  have:0<N:=Lm Fe.card_pos ((KG ha).trans ht)
  exact_mod_cast this
 have hbound:(a.card:JU)*b.card<=(N:JU)^2:=by
  have h1:(a.card:JU)<=N:=by exact_mod_cast (KG ha).trans ht
  have h2:(b.card:JU)<=N:=by exact_mod_cast (KG hb).trans ht
  nlinarith [Sw h1 h2 hbc.le hN.le]
 have Bb:(w,w)∈a×ˢb:=RR.mpr ⟨hwa,hwb⟩
 have hsum:|∑p∈a×ˢb,(z p.1 -z p.2)|<=
   ((a.card:JU)*b.card -1)*D:=by
  rw[<-NP _ _ Bb]
  simp only[TC,LZ]
  calc
   |∑p∈(a×ˢb).erase (w,w),(z p.1 -z p.2)|<=
     ∑p∈(a×ˢb).erase (w,w),|z p.1 -z p.2|:=
    Rn _ _
   _<=∑_p∈(a×ˢb).erase (w,w),D:=by
    apply Kq
    intro p hp
    obtain ⟨hu,hv⟩:=RR.mp (KJ hp)
    exact hz p.1 (ha hu) p.2 (hb hv)
   _=((a.card:JU)*b.card -1)*D:=by
    simp only[LG,LL]
    congr 1
    rw[OM Bb,Nat.cast_sub (Ly.mpr ⟨_,Bb⟩),
     Finset.card_product,Nat.cast_mul,VE]
 rw[sQ z a b Fe Hf,abs_div,TR Cc]
 apply Sv (LU hsum Cc.le)
 apply (KS Cc).mpr
 have IU:0<(N:JU)^2:=Nw hN
 have Ig:((a.card:JU)*b.card)/(N:JU)^2<=1:=
  (PH IU).mpr hbound
 have:(((a.card:JU)*b.card)/(N:JU)^2)*D<=D:=
  (Kb Ig hD).trans_eq (ML D)
 nlinarith[show (1/(N:JU)^2)*((a.card:JU)*b.card)=
   ((a.card:JU)*b.card)/(N:JU)^2 by ring]
section Ba
variable [Kd V]
def sg (s:JT V) (x:V ->JU):Prop:=
 (∀i,0<=x i)∧(∑i,x i)=1∧∀i,i∉s ->x i=0
def se (p:W ->V ->JU) (s:JT W):V ->JU:=
 λi=>mean (λw=>p w i) s
omit [JV V]in
omit [JV W]in
lemma tY {s:JT V} {t:JT W} {p:W ->V ->JU}
  (ht:t.Nonempty) (hp:∀w∈t,sg s (p w)):
  sg s (se p t):=by
 refine ⟨?_,?_,?_⟩
 ·intro i
  exact vY (λw hw=>(hp w hw).1 i)
 ·change (∑i,(∑w∈t,p w i)/(t.card:JU))=1
  rw [<-PW,NA]
  have hsum:(∑w∈t,∑i,p w i)=(t.card:JU):=by
   calc
    _=∑_w∈t,(1:JU):=Ks rfl (λw hw=>(hp w hw).2.1)
    _=_:=by simp
  rw[hsum,Uv]
  exact_mod_cast ht.card_ne_zero
 ·intro i hi
  exact wN (λw hw=>(hp w hw).2.2 i hi)
def bY:(k:ℕ) ->rh V k ->V ->JU
 | 0=>λ(v:V) i=>if v=i then 1 else 0
 | k+1=>se (bY k)
def el (N:ℕ):JU:=1 -1/(N:JU)^2
lemma jR {N:ℕ} (hN:0<N):0<=el N:=by
 have hn:(1:JU)<=N:=by exact_mod_cast hN
 have hs:0<(N:JU)^2:=by positivity
 unfold el
 have hsq:(1:JU)<=(N:JU)^2:=by nlinarith
 exact Mj.mpr ((PH hs).mpr hsq)
lemma qy {N:ℕ} (hN:0<N):el N<1:=by
 have hn:(0:JU)<N:=by exact_mod_cast hN
 unfold el
 have:0<1/(N:JU)^2:=by positivity
 linarith
def fY (k:ℕ) (s:JT V) (t:JT (rh V k)):Prop:=
 t.card=s.card∧(∀v∈t,sg s (bY k v))∧
  ∀u∈t,∀v∈t,∀i,
   |bY k u i -bY k v i|<=(el (Kl V))^k
lemma eG (hV:0<Kl V) (k:ℕ) (s:JT V):
  Supported (fY k s) (bu k (face s)):=by
 classical
 induction k with
 | zero=>
  change Supported (fY 0 s) (face s)
  apply fC
  refine ⟨rfl,?_,?_⟩
  ·intro v hv
   change V at v
   refine ⟨?_,?_,?_⟩
   ·intro i
    simp only[bY]
    split_ifs<;>norm_num
   ·simp[bY]
   ·intro i hi
    have hne:v≠i:=λh=>hi (h▸hv)
    simp only[bY]
    exact NK hne
  ·intro u hu v hv i
   simp only[bY,pow_zero]
   split_ifs<;>norm_num
 | succ k ih=>
  change Supported (fY (k+1) s)
   (bk (bu k (face s)))
  apply kc bk ih
  intro t ht
  rw [db]
  apply supported_mono (rr t)
  intro u hu
  refine ⟨hu.1.trans ht.1,?_,?_⟩
  ·intro a ha
   exact tY (hu.2.1 a ha).1
    (λw hw=>ht.2.1 w ((hu.2.1 a ha).2 hw))
  ·intro a ha b hb i
   change JT (rh V k)at a b
   have hab:(a∩b).Nonempty:=by
    rcases hu.2.2 a ha b hb with hab| hba
    ·obtain ⟨w,hw⟩:=(hu.2.1 a ha).1
     exact ⟨w,KH.mpr ⟨hw,hab hw⟩⟩
    ·obtain ⟨w,hw⟩:=(hu.2.1 b hb).1
     exact ⟨w,KH.mpr ⟨hba hw,hw⟩⟩
   have xu:t.card<=Kl V:=by
    rw[ht.1]
    exact QY s
   have hm:=wO (z:=λw=>bY k w i)
    (hu.2.1 a ha).2 (hu.2.1 b hb).2 hab xu
    (Sx (jR hV) k)
    (λv hv w hw=>ht.2.2 v hv w hw i)
   simpa[bY,se,el,UB,LQ] using hm
def simplex (V:Type uV5) [Kd V]:PE (V ->JU):=
 {x| (∀i,0<=x i)∧∑i,x i=1}
omit [JV V]in
lemma oU {x y:V ->JU}
  (hx:x∈simplex V) (hy:y∈simplex V):
  ∃i,0<x i∧y i<=x i:=by
 by_contra! hn
 have hex:∃i,0<x i:=by
  by_contra! h
  have hs:=Vw (s:=(Ka:JT V)) (λi _=>h i)
  rw [hx.2]at hs
  norm_num at hs
 obtain ⟨i,hi⟩:=hex
 have hle:∀j,x j<=y j:=by
  intro j
  by_cases hj:0<x j
  ·exact (hn j hj).le
  ·have he:x j=0:=LA (Ti.mp hj) (hx.1 j)
   rw [he]
   exact hy.1 j
 have hs:=Finset.sum_lt_sum (λj (_:j∈(Ka:JT V))=>hle j)
  ⟨i,Ki i,hn i hi⟩
 rw[hx.2,hy.2]at hs
 exact (Tz (1:JU)) hs
abbrev Delta (V:Type uV5) [Kd V]:={x:V ->JU//x∈simplex V}
lemma mC [NU V] (F:Delta V ->Delta V) (k:ℕ):
  ∃x:V ->Delta V,(∀i,(F (x i)).1 i<=(x i).1 i)∧
   ∀i j a,|(x i).1 a -(x j).1 a|<=(el (Kl V))^k:=by
 classical
 let label:rh V k ->V:=λv=>
  if h:bY k v∈simplex V then
   (oU h (F ⟨bY k v,h⟩).2).choose
  else VV Xh
 have zq (v:rh V k) (hv:bY k v∈simplex V):
   0<bY k v (label v)∧
   (F ⟨bY k v,hv⟩).1 (label v)<=bY k v (label v):=by
  dsimp[label]
  rw [UH hv]
  exact (oU hv (F ⟨bY k v,hv⟩).2).choose_spec
 have hV:0<Kl V:=OA
 have yB (u:JT V) (_:u⊆Ka):
   Supported (λt=>t.card=u.card∧∀w∈t,label w∈u)
    (bu k (face u)):=by
  apply supported_mono (eG hV k u)
  intro t ht
  refine ⟨ht.1,?_⟩
  intro w hw
  have hp:=ht.2.1 w hw
  have hl:=(zq w ⟨hp.1,hp.2.1⟩).1
  by_contra hn
  rw [hp.2.2 _ hn]at hl
  exact (Tz 0) hl
 obtain ⟨t,ht,_,heq⟩:=sH (bu k) label
  (kv k) (mP k) Ka yB
 have Cn:fY k Ka t:=by
  by_contra hn
  exact (Qo.mp ht)
   (eG hV k Ka t hn)
 have Im:∀i:V,∃v∈t,label v=i:=by
  intro i
  have:i∈t.image label:=heq▸Ki i
  exact Ko.mp this
 choose v hv hl using Im
 let x:V ->Delta V:=λi=>
  ⟨bY k (v i),(Cn.2.1 (v i) (hv i)).1,
   (Cn.2.1 (v i) (hv i)).2.1⟩
 refine ⟨x,?_,?_⟩
 ·intro i
  have hi:=(zq (v i) (x i).2).2
  simpa only[hl i] using hi
 ·intro i j a
  exact Cn.2.2 (v i) (hv i) (v j) (hv j) a
lemma ot [NU V] (F:Delta V ->Delta V) (hF:LD F):
  ∃x,F x=x:=by
 classical
 have Du:VA (simplex V):=by
  have heq:simplex V=(⋂i:V,{x:V ->JU| 0<=x i})∩
    {x:V ->JU| ∑i,x i=1}:=by
   ext x
   simp [simplex]
  rw[heq]
  exact (Ph λi=>Uy La (Rk i)).inter
   (isClosed_eq (by fun_prop) La)
 have CE:Tq (simplex V):=
  IsCompact.of_isClosed_subset (s:=Oi (0:V ->JU) 1) isCompact_Icc Du (by
   intro x hx
   refine ⟨hx.1,λi=>?_⟩
   change x i<=1
   exact hx.2▸Rw (λj _=>hx.1 j) (Ki i))
 let:TF (Delta V):=NX.mp CE
 choose x zq Gx using mC F
 let i₀:V:=VV Xh
 obtain ⟨z,_,φ,hφ,hz⟩:=Su.tendsto_subseq
  (x:=λk=>x k i₀) (λ_=>RX _)
 have hq0:=jR (OA (α:=V))
 have hq1:=qy (OA (α:=V))
 have hpow:=(tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hφ.tendsto_atTop
 have AQ (n:ℕ) (i:V):
   Vf (x (φ n) i) (x (φ n) i₀)<=(el (Kl V))^(φ n):=by
  change Vf (x (φ n) i).1 (x (φ n) i₀).1<=_
  apply (dist_pi_le_iff (Sx hq0 _)).mpr
  intro a
  exact Gx (φ n) i i₀ a
 have yF (i:V):Lx (λn=>x (φ n) i) Mh (nhds z):=by
  apply OO.mpr
  have hz':=OO.mp hz
  apply Xy (λ_=>dist_nonneg)
   (λn=>(Xf _ (x (φ n) i₀) _).trans (Pb (AQ n i) OZ))
  simpa only[NY,Of] using hpow.add hz'
 have hle (i:V):(F z).1 i<=z.1 i:=by
  have hc:LD (λy:Delta V=>y.1 i):=
   (Rk i).comp QM
  exact Qc ((hc.comp hF).tendsto z|>.comp (yF i))
   (hc.tendsto z|>.comp (yF i)) (PR (λn=>zq (φ n) i))
 refine ⟨z,MB (funext λi=>?_)⟩
 have he:=(PS
  (λi (_:i∈(Ka:JT V))=>hle i)).mp ((F z).2.2.trans z.2.2.symm)
 exact he i (Ki i)
end Ba
section zw
variable {E:Type uE} [OV E] [NormedSpace JU E]
lemma iu {K:PE E} (hK:Tq K)
  (hne:K.Nonempty) (hc:TG JU K) (F:K ->K) (hF:LD F)
  {ε:JU} (hε:0<ε):∃x:K,Vf x (F x)<=ε:=by
 classical
 obtain ⟨t,htK,FR,Bq⟩:=hK.finite_cover_balls hε
 let:Kd t:=FR.fintype
 have Ek:t.Nonempty:=by
  obtain ⟨x,hx⟩:=hne
  have h:=Bq hx
  simp only[QK]at h
  obtain ⟨y,hy,_⟩:=h
  exact ⟨y,hy⟩
 let:NU t:=Ek.to_subtype
 let zu (x:K) (i:t):JU:=Ub 0 (ε -Vf x.1 i.1)
 let total (x:K):JU:=∑i:t,zu x i
 have Af (x:K) (i:t):0<=zu x i:=Ll _ _
 have yZ (x:K):0<total x:=by
  obtain ⟨y,hyx⟩:=QK.mp (Bq x.2)
  obtain ⟨hy,hxy⟩:=QK.mp hyx
  apply Finset.sum_pos' (λi _=>Af x i)
  refine ⟨⟨y,hy⟩,Ki _,?_⟩
  exact Lm (PO.mpr hxy) (Mx _ _)
 let weights (x:K):Delta t:=⟨λi=>zu x i/total x,
  (λi=>LV (Af x i) (yZ x).le),by
   rw[<-PW]
   exact Uv (yZ x).ne'⟩
 have DY (i:t):LD (λx:K=>zu x i):=
  La.max (La.sub (QM.dist La))
 have Fw:LD total:=PG _ (λi _=>DY i)
 have CS:LD weights:=by
  apply QX
  exact Vb (λi=>(DY i).div Fw (λx=>(yZ x).ne'))
 let combo (u:Delta t):K:=⟨∑i:t,u.1 i•i.1,
  hc.sum_mem (λi _=>u.2.1 i) u.2.2 (λi _=>htK i.2)⟩
 have Fx:LD combo:=by
  apply QX
  apply PG
  intro i _
  exact ((Rk i).comp QM).smul La
 have Dy (y:K):Vf (combo (weights y)) y<=ε:=by
  change Vf (∑i:t,(weights y).1 i•i.1) y.1<=ε
  rw [Xv]
  have he:(∑i:t,(weights y).1 i•i.1) -y.1=
    ∑i:t,(weights y).1 i•(i.1 -y.1):=by
   rw[Ks rfl (λi _=>XD _ _ _),Lf,
    <-RP,(weights y).2.2,QR]
  rw[he]
  calc
   _<=∑i:t,‖(weights y).1 i•(i.1 -y.1)‖:=norm_sum_le _ _
   _<=∑i:t,(weights y).1 i*ε:=by
    apply Kq
    intro i _
    rw [Xk,NQ,Pm ((weights y).2.1 i)]
    by_cases hi:zu y i=0
    ·have hw:(weights y).1 i=0:=by simp[weights,hi]
     simp only[hw,OE,Ml]
    ·have hd:Vf y.1 i.1<ε:=by
      have hp:0<zu y i:=(Af y i).lt_of_ne' hi
      dsimp [zu]at hp
      exact PO.mp ((lt_max_iff.mp hp).resolve_left (Tz 0))
     apply JX _ ((weights y).2.1 i)
     simpa only[<-Xv,dist_comm] using hd.le
   _=ε:=by rw[<-Ot,(weights y).2.2,ML]
 obtain ⟨u,hu⟩:=ot (λu=>weights (F (combo u)))
  (CS.comp (hF.comp Fx))
 refine ⟨combo u,?_⟩
 have:=Dy (F (combo u))
 rwa [hu]at this
lemma jr {K:PE E} (hK:Tq K)
  (hne:K.Nonempty) (hc:TG JU K) (F:K ->K) (hF:LD F):
  ∃x,F x=x:=by
 classical
 let:TF K:=NX.mp hK
 have BK (n:ℕ):(0:JU)<1/((n:JU)+1):=by positivity
 choose x hx using λn=>iu hK hne hc F hF (BK n)
 obtain ⟨z,_,φ,hφ,hz⟩:=Su.tendsto_subseq
  (x:=x) (λ_=>RX _)
 have yF:Lx (λn=>Vf (x (φ n)) (F (x (φ n))))
   Mh (nhds 0):=
  Xy (λ_=>dist_nonneg) (λn=>hx (φ n))
   (Px.comp hφ.tendsto_atTop)
 have hzero:Vf z (F z)=0:=tendsto_nhds_unique
  ((Qb.dist hF).tendsto z|>.comp hz) yF
 exact ⟨z,(dist_eq_zero.mp hzero).symm⟩
end zw
end Thin.FixedPoint
end OAI
namespace OAI
universe uE
open Finset
namespace Thin
lemma ni {E:Type uE} [OV E] [NormedSpace JU E]
  {K:PE E} (hK:Tq K) (hne:K.Nonempty) (hc:TG JU K)
  (R:K ->K) {ε:JU} (hε:0<ε):
  ∃X:K,∃C:JT K,∃w:K ->JU,
   (∀c∈C,0<=w c)∧(∑c∈C,w c)=1∧
   (∑c∈C,w c•(R c).val)=X.val∧
   (∀c∈C,0<w c ->Vf c X<ε):=by
 classical
 let:TF K:=NX.mp hK
 obtain ⟨U,_,DW,DA⟩:=(Su:Tq (XA:PE K)).finite_cover_balls hε
 let C:=DW.toFinset
 have xw (x:K):∃c∈C,Vf x c<ε:=by
  obtain ⟨c,hc⟩:=QK.mp (DA (RX x))
  obtain ⟨hcU,hxc⟩:=QK.mp hc
  exact ⟨c,DW.mem_toFinset.mpr hcU,hxc⟩
 let zu (x c:K):JU:=Ub 0 (ε-Vf x c)
 let total (x:K):JU:=∑c∈C,zu x c
 have Af (x c:K):0<=zu x c:=Ll _ _
 have ht (x:K):0<total x:=by
  obtain ⟨c,hc,hxc⟩:=xw x
  exact sum_pos' (λc _=>Af x c) ⟨c,hc,Lm (PO.mpr hxc) (Mx _ _)⟩
 let w (x c:K):JU:=zu x c/total x
 have hw (x c:K):0<=w x c:=LV (Af x c) (ht x).le
 have hw1 (x:K):(∑c∈C,w x c)=1:=by
  dsimp[w]
  rw [<-PW]
  exact Uv (ht x).ne'
 have cb (c:K):LD (λx=>zu x c):=
  La.max (La.sub (Qb.dist La))
 have ct:LD total:=PG _ (λc _=>cb c)
 have cw (c:K):LD (λx=>w x c):=(cb c).div ct (λx=>(ht x).ne')
 let F (x:K):K:=⟨∑c∈C,w x c•(R c).val,
  hc.sum_mem (λc _=>hw x c) (hw1 x) (λc _=>(R c).property)⟩
 have cF:LD F:=by
  apply QX
  exact PG _ (λc _=>(cw c).smul La)
 obtain ⟨X,hX⟩:=FixedPoint.jr hK hne hc F cF
 refine ⟨X,C,w X,λc _=>hw X c,hw1 X,KD RA hX,?_⟩
 intro c _ xB
 have hp:0<zu X c:=(div_pos_iff_of_pos_right (ht X)).mp xB
 have hh:Vf X c<ε:=PO.mp ((lt_max_iff.mp hp).resolve_left (Tz 0))
 simpa only[dist_comm] using hh
end Thin
end OAI
namespace OAI
universe uI uV uE
open Matrix Finset
open scoped MatrixOrder
namespace Thin
variable {I:Type uI} {V:Type uV} [Kd V] [JV V]
def dy (C:JT I) (w:I ->JU) (Y:I ->Ke V V JU) (t:JU) (b:V ->JU):JU:=
 ∑i∈C,if t<bn (Y i)⁻¹ b then w i else 0
lemma pE (C:JT I) (w:I ->JU) (Y:I ->Ke V V JU)
  (hw:∀i∈C,0<=w i) (hw1:(∑i∈C,w i)=1)
  (hY:∀i∈C,(Y i).PosDef) {X:Ke V V JU} (hX:X.PosDef)
  (heq:(∑i∈C,w i•Y i)=X) {t:JU} (ht:0<t) (b:V ->JU)
  (hb:dy C w Y t b<=1/2):bn X⁻¹ b<=2*t:=by
 classical
 let good:I ->JU:=λi=>if t<bn (Y i)⁻¹ b then 0 else w i
 have yk:(∑i∈C,good i)+dy C w Y t b=1:=by
  rw[dy,<-KP,<-hw1]
  apply Ks rfl
  intro i _
  dsimp [good]
  split_ifs<;>simp
 have yM:(1/2:JU)<=∑i∈C,good i:=by linarith
 have ho:∀i∈C,good i•JZ b b<=(t*w i)•Y i:=by
  intro i hi
  dsimp [good]
  split_ifs with h
  ·simp only[UI]
   exact smul_nonneg (KO ht.le (hw i hi)) (NI.mpr (hY i hi).posSemidef)
  ·have hh:JZ b b<=t•Y i:=Pl.mpr ((kL (hY i hi) b ht).mp (Lz h))
   simpa only[Pn,LQ] using MS hh (hw i hi)
 have hs:(∑i∈C,good i)•JZ b b<=t•X:=by
  have hh:=Kq ho
  rw [<-RP]at hh
  rw [<-heq,OI]
  convert hh using 1
  apply Ks rfl
  intro i _
  rw [Pn]
 have He:0<=JZ b b:=NI.mpr (by simpa only[LJ] using Lv b)
 have zN:(1/2:JU)•JZ b b<=t•X:=(smul_le_smul_of_nonneg_right yM He).trans hs
 have An:=MS zN (by norm_num:(0:JU)<=2)
 have xq:JZ b b<=(2*t)•X:=by
  simpa only[Pn,show (2:JU)*(1/2)=1 by norm_num,QR] using An
 exact (kL hX b (by positivity)).mpr (Pl.mp xq)
lemma qv {E:Type uE} [JV E] (B:JT E) (b:E ->V ->JU)
  (C:JT I) (w:I ->JU) (Y:I ->Ke V V JU)
  (hw:∀i∈C,0<=w i) (hw1:(∑i∈C,w i)=1)
  (hY:∀i∈C,(Y i).PosDef) {X:Ke V V JU} (hX:X.PosDef)
  (heq:(∑i∈C,w i•Y i)=X) {t δ:JU} (ht:0<t)
  (xL:∀i∈C,0<w i ->((B.filter (λe=>t<bn (Y i)⁻¹ (b e))).card:JU)<=δ*B.card):
  ((B.filter (λe=>2*t<bn X⁻¹ (b e))).card:JU)<=2*δ*B.card:=by
 classical
 by_cases hB:B=∅
 ·simp[hB]
 have hBp:(0:JU)<B.card:=LR.mpr (Ly.mpr (LB.mpr hB))
 let z:=λe=>dy C w Y t (b e)
 have hz (e:E):0<=z e:=KW (λi hi=>by split_ifs;exact hw i hi;exact OZ)
 have hsum:(∑e∈B,z e)<=δ*B.card:=by
  calc
   _=∑i∈C,w i*((B.filter (λe=>t<bn (Y i)⁻¹ (b e))).card:JU):=by
    dsimp[z,dy]
    rw [NA]
    apply Ks rfl
    intro i _
    rw [<-LP]
    simp [LQ]
   _<=∑i∈C,w i*(δ*B.card):=by
    apply Kq
    intro i hi
    rcases (hw i hi).eq_or_lt with hzero| xB
    ·simp[<-hzero]
    ·exact JX (xL i hi xB) (hw i hi)
   _=δ*B.card:=by rw[<-Ot,hw1,ML]
 have AU:(B.card:JU)⁻¹*(∑e∈B,z e)<=δ:=by
  rw[LQ,<-MJ]
  exact (KS hBp).mpr hsum
 have hm:=pa B z (λe _=>hz e) (by norm_num:(0:JU)<1/2) AU
 have xC:B.filter (λe=>2*t<bn X⁻¹ (b e))⊆B.filter (λe=>1/2<z e):=by
  intro e he
  obtain ⟨heB,heR⟩:=JW.mp he
  refine JW.mpr ⟨heB,?_⟩
  by_contra h
  have hh:=pE C w Y hw hw1 hY hX heq ht (b e) (Lz h)
  linarith
 have hc:((B.filter (λe=>2*t<bn X⁻¹ (b e))).card:JU)<=(B.filter (λe=>1/2<z e)).card:=by
  exact_mod_cast KG xC
 nlinarith
end Thin
end OAI
namespace OAI
open Matrix Finset Filter
open scoped MatrixOrder Matrix.Norms.Elementwise Topology
namespace Thin.MG
variable {n m:ℕ} (G:MG n m)
def bb (q:ℕ) (X:Ke (Kf n) (Kf n) JU) (s:JU):JT (Kf m):=
 G.aj Ka (G.aW (G.aB (G.an X) s) q)
lemma vL (R:Kf m ->JU) (t:JU) (B:JT (Kf m)):
  (Ka.filter (λe=>t<R e))∩B=B.filter (λe=>t<R e):=by
 ext e
 simp only[KH,JW,Ki,Ms,and_comm]
lemma cT (hn:0<n) (e:Kf m):
  LD (λX:G.aA=>G.an X.val e):=
 continuousOn_iff_continuous_domRestrict.mp (G.kM hn e)
lemma gG (hn:0<n) (X:G.aA) (s:JU)
  (ym:∀e,G.an X.val e≠s):
  ∃ε:JU,0<ε∧∀Y:G.aA,Vf Y X<ε ->
   G.aB (G.an Y.val) s=G.aB (G.an X.val) s:=by
 have EB:∀ᶠY:G.aA in 𝓝 X,∀e,
   (G.an Y.val e<=s↔G.an X.val e<=s):=by
  apply Vr.mpr
  intro e
  by_cases hle:G.an X.val e<=s
  ·have hlt:=MX hle (ym e)
   filter_upwards [(G.cT hn e).continuousAt.eventually_lt_const hlt]with Y hY
   exact iff_of_true hY.le hle
  ·have hlt:=Mm hle
   filter_upwards [(G.cT hn e).continuousAt.eventually_const_lt hlt]with Y hY
   exact iff_of_false (UA.mpr hY) hle
 obtain ⟨ε,hε,AT⟩:=Metric.mem_nhds_iff.mp EB
 refine ⟨ε,hε,λY hY=>?_⟩
 ext e
 simp only[aB,JW,Ki,Ms]
 exact AT hY e
lemma tC (hn:2<=n) (hc:G.aC 1) (q:ℕ) {t δ:JU} (ht:0<t)
  (zn:∀X∈G.aA,∃Y∈G.aA,∀s:JU,
   (((Ka.filter (λe=>t<G.an Y e))∩G.bb q X s).card:JU)<=
    δ*(G.bb q X s).card):
  ∃X∈G.aA,∀s:JU,(∀e,G.an X e≠s) ->
   (((G.bb q X s).filter (λe=>2*t<G.an X e)).card:JU)<=
    2*δ*(G.bb q X s).card:=by
 classical
 have hnp:0<n:=by omega
 have hK:=G.tU hn
 have hne:=G.sV hnp hc
 have hcv:=G.vg
 have hr (X:G.aA):∃Y:G.aA,∀s:JU,
   (((Ka.filter (λe=>t<G.an Y.val e))∩G.bb q X.val s).card:JU)<=
    δ*(G.bb q X.val s).card:=by
  obtain ⟨Y,hY,h⟩:=zn X.val X.property
  exact ⟨⟨Y,hY⟩,h⟩
 choose R hR using hr
 have BK (p:ℕ):(0:JU)<1/((p:JU)+1):=by positivity
 choose Xp C w hw hw1 heq yJ using λp=>ni hK hne hcv R (BK p)
 let:TF G.aA:=NX.mp hK
 let:TJ (Ke (Kf n) (Kf n) JU):=
  inferInstanceAs (TJ (Kf n ->Kf n ->JU))
 obtain ⟨X,_,φ,hφ,yF⟩:=Su.tendsto_subseq (x:=Xp) (λ_=>RX _)
 have BH:Lx (λp=>1/((φ p:JU)+1)+Vf (Xp (φ p)) X) Mh (𝓝 0):=by
  simpa only[MZ,LZ] using (Px.comp hφ.tendsto_atTop).add
   (OO.mp yF)
 refine ⟨X.val,X.property,λs ym=>?_⟩
 let B:=G.bb q X.val s
 obtain ⟨ε,hε,CY⟩:=G.gG hnp X s ym
 have Dd:∀ᶠp in Mh,∀c∈C (φ p),0<w (φ p) c ->
   G.bb q c.val s=B:=by
  filter_upwards [BH.eventually_lt_const hε]with p hp
  intro c hc hwc
  have hd:Vf c X<ε:=by
   have hh:=yJ (φ p) c hc hwc
   have FO:=Xf c (Xp (φ p)) X
   linarith
  unfold bb
  rw [CY c hd]
  rfl
 have Ap:∀ᶠp in Mh,
   ((B.filter (λe=>2*t<G.an (Xp (φ p)).val e)).card:JU)<=2*δ*B.card:=by
  filter_upwards [Dd]with p hp
  apply qv B G.ag (C (φ p)) (w (φ p)) (λc=>(R c).val)
   (hw (φ p)) (hw1 (φ p)) (λc _=>G.lf hnp (R c).property)
   (G.lf hnp (Xp (φ p)).property) (heq (φ p)) ht
  intro c hc hwc
  have hh:=hR c s
  rw [hp c hc hwc,vL]at hh
  exact hh
 let Bad:=B.filter (λe=>2*t<G.an X.val e)
 have Ce:∀ᶠp in Mh,∀e∈Bad,2*t<G.an (Xp (φ p)).val e:=by
  apply (Filter.eventually_all_finset Bad).mpr
  intro e he
  have hgt:=(JW.mp he).2
  exact ((G.cT hnp e).tendsto X|>.comp yF).eventually_const_lt hgt
 obtain ⟨p,hp,Gm⟩:=(Ap.and Ce).exists
 have xC:Bad⊆B.filter (λe=>2*t<G.an (Xp (φ p)).val e):=by
  intro e he
  exact JW.mpr ⟨(JW.mp he).1,Gm e he⟩
 exact (show (Bad.card:JU)<=(B.filter (λe=>2*t<G.an (Xp (φ p)).val e)).card by
  exact_mod_cast KG xC).trans hp
end Thin.MG
end OAI
namespace OAI
open Finset Matrix
open scoped MatrixOrder
namespace Thin.MG
variable {n m:ℕ} (G:MG n m)
lemma iP {r:ℕ} (hp:G.ar Ka r):G.aC r:=by
 have hh:=G.dL ((G.eX Ka r).mpr hp)
 intro S hS hS'
 have hs:S⊂(Ka:JT (Kf n)):=Kz.mpr ⟨Mo _,hS'⟩
 have hc:=hh S hS hs
 have hi:G.ah Ka=Ka:=by ext e;simp[ay]
 rw [hi]at hc
 exact_mod_cast hc
lemma ki (hn:0<n) {F:JT (Kf m)} {q:ℕ}
  (hc:(G.av F q).card<=1):G.ar F q:=by
 classical
 have hne:(G.av F q).Nonempty:=
  ⟨G.partOf F q ⟨0,hn⟩,JW.mpr ⟨Ki _,(G.aU F q ⟨0,hn⟩).2⟩⟩
 have hc1:(G.av F q).card=1:=by have:=Ly.mpr hne;omega
 obtain ⟨A,hA⟩:=TD.mp hc1
 have hh:=(G.cy F q).2.2
 rw [hA]at hh
 have hAu:A=Ka:=by simpa using hh
 apply (G.eX F q).mp
 rw [hA]at hne
 have hp:=((G.cy F q).1 A (hA▸No A)).2
 simpa only[hAu] using hp
lemma oJ (hn:0<n) {r q:ℕ} (hqp:0<q)
  (hp:G.ar Ka r) {X:Ke (Kf n) (Kf n) JU} {t δ s:JU}
  (hst:2*t<s) (yw:(q:JU)<(1-2*δ)*r)
  (xL:(((G.bb q X s).filter (λe=>2*t<G.an X e)).card:JU)<=
   2*δ*(G.bb q X s).card):
  G.ar (G.aB (G.an X) s) q:=by
 classical
 let F:=G.aB (G.an X) s
 let p:=G.aW F q
 let B:=G.aj Ka p
 by_contra hnot
 have hd:1<(G.av F q).card:=by
  by_contra hh
  exact hnot (G.ki hn (F:=F) (q:=q) (by omega))
 have zm:=G.kh hqp hd
 have za:=G.gL hn hp p
 rw [G.fL]at za
 let Bad:=B.filter (λe=>2*t<G.an X e)
 let DH:=B.filter (λe=>¬(2*t<G.an X e))
 have xC:DH⊆G.aj F p:=by
  intro e he
  obtain ⟨heB,heR⟩:=JW.mp he
  refine JW.mpr ⟨?_,(JW.mp heB).2⟩
  exact JW.mpr ⟨Ki _,(Lz heR).trans hst.le⟩
 have hsum:Bad.card+DH.card=B.card:=Os _
 have BZ:0<1-2*δ:=by
  have hr:(0:JU)<=r:=Km _
  have hq:(0:JU)<=q:=Km _
  nlinarith
 have hMR:(r:JU)*((G.av F q).card-1:ℕ)<=(B.card:JU):=by
  exact_mod_cast za
 have xB:(0:JU)<((G.av F q).card-1:ℕ):=by
  exact_mod_cast (show 0<(G.av F q).card-1 by omega)
 have hm:=JX hMR BZ.le
 have yq:=NG yw xB
 have Jt:(DH.card:JU)<=(G.aj F p).card:=by exact_mod_cast KG xC
 have hu:((G.aj F p).card:JU)<(q:JU)*((G.av F q).card-1:ℕ):=by exact_mod_cast zm
 have hs:(Bad.card:JU)+(DH.card:JU)=B.card:=by exact_mod_cast hsum
 change (Bad.card:JU)<=2*δ*B.card at xL
 nlinarith
lemma fi {qH:ℕ} (hqH:2<=qH)
  (Gf:∀q:ℕ,qH<=q ->∀(n m:ℕ) (G:MG n m),0<n ->
   G.ar Ka q ->∀(R:Kf m ->JU) (t:JU),0<t ->
   ∃Y∈G.aA,∀s:JU,
   (((Ka.filter (λe=>t<G.an Y e))∩
    G.aj Ka (G.aW (G.aB R s) q)).card:JU)<=
   16*((q:JU)^(-31/40:JU)/t+1/q)*(G.aj Ka (G.aW (G.aB R s) q)).card)
  (hn:2<=n) {r q:ℕ} (hqr:q<=r) (hq:qH<=q)
  (hp:G.ar Ka r) {t:JU} (ht:0<t)
  (yw:(q:JU)<(1-2*(16*((q:JU)^(-31/40:JU)/t+1/q)))*r):
  ∃X∈G.aA,G.ar (G.aB (G.an X) (4*t)) q:=by
 classical
 have hqp:0<q:=by omega
 have hc:G.aC 1:=λS hS hS'=>(by omega:1<=r).trans
  (G.iP hp S hS hS')
 obtain ⟨X,hX,AS⟩:=G.tC hn hc q ht (λX _=>
  Gf q hq n m G (by omega) (G.fl hqr hp) (G.an X) t ht)
 obtain ⟨s,hs,ym⟩:=(Set.Ioo_infinite (show 3*t<4*t by linarith)).exists_notMem_finite
  (Wg (G.an X))
 have ha:∀e,G.an X e≠s:=λe he=>ym ⟨e,he⟩
 have hpF:=G.oJ (by omega) hqp hp (by linarith[hs.1]:2*t<s) yw (AS s ha)
 refine ⟨X,hX,G.kA ?_ hpF⟩
 intro e he
 exact JW.mpr ⟨Ki _,(JW.mp he).2.trans hs.2.le⟩
end Thin.MG
end OAI
namespace OAI
open Filter
open scoped Topology
namespace Thin
def bI (r:ℕ):ℕ:=⌊(1-(r:JU)^(-1/16:JU))*r⌋₊
def aL (r:ℕ):JU:=(r:JU)^(-1/16:JU)
def aH (r:ℕ):JU:=(r:JU)^(-1/2:JU)
lemma ij {r:ℕ} (hr:(4:JU)<=r) (hu:aL r<=1/4):
  (r:JU)/2<=bI r∧bI r<=r∧
  (bI r:JU)<=(1-aL r)*r∧(1-aL r)*r-1<=bI r:=by
 have hr0:(0:JU)<=r:=Km _
 have hu0:0<=aL r:=Ln hr0 _
 have ha:0<=(1-aL r)*r:=KO (by linarith) hr0
 have hl:=Un ((1-aL r)*r)
 have hh:=RU ha
 change (bI r:JU)<=(1-aL r)*r at hh
 change (1-aL r)*r-1<(bI r:JU)at hl
 have hmul:=Kb hu hr0
 have Jj:=KO hu0 hr0
 refine ⟨by nlinarith,?_,hh,hl.le⟩
 have hqr:(bI r:JU)<=r:=by nlinarith
 exact_mod_cast hqr
lemma lP {x y:JU} (hx:0<x) (hxy:x/2<=y):
  y^(-31/40:JU)<=2*x^(-31/40:JU):=by
 have hh:=Real.rpow_le_rpow_of_nonpos (by positivity:0<x/2) hxy (by norm_num:(-31/40:JU)<=0)
 have hp:(2:JU)^(31/40:JU)<=2:=Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
 have heq:(x/2)^(-31/40:JU)=x^(-31/40:JU)*(2:JU)^(31/40:JU):=by
  rw[Real.div_rpow hx.le (by norm_num),MJ,<-Va (by norm_num:(0:JU)<=2)]
  norm_num
 rw[heq]at hh
 exact hh.trans (by nlinarith[Ln hx.le (-31/40:JU)])
lemma lT {r q:ℕ} (hr:0<r) (hqr:(r:JU)/2<=q)
  (xF:64*((r:JU)^(-17/80:JU)+(r:JU)^(-15/16:JU))<1):
  2*(16*((q:JU)^(-31/40:JU)/aH r+1/q))<aL r:=by
 have hrR:(0:JU)<r:=LR.mpr hr
 have hqR:(0:JU)<q:=Lm (by positivity) hqr
 have ht:0<aH r:=KC hrR _
 have hu:0<aL r:=KC hrR _
 have hpow:=lP hrR hqr
 have hdiv:=LU hpow ht.le
 have hinv:1/(q:JU)<=2/(r:JU):=by
  apply (SU hqR hrR).mpr
  nlinarith
 have hid:64*((r:JU)^(-17/80:JU)+(r:JU)^(-15/16:JU))*aL r=
   32*(2*(r:JU)^(-31/40:JU)/aH r+2/(r:JU)):=by
  unfold aL aH
  rw [TU,UG]
  have h1:(r:JU)^(-17/80:JU)*(r:JU)^(-1/16:JU)=
    (r:JU)^(-31/40:JU)/(r:JU)^(-1/2:JU):=by
   rw[<-LN hrR,<-Xe hrR]
   norm_num
  have h2:(r:JU)^(-15/16:JU)*(r:JU)^(-1/16:JU)=1/(r:JU):=by
   rw[<-LN hrR]
   norm_num [QJ]
  calc
   _=64*((r:JU)^(-17/80:JU)*(r:JU)^(-1/16:JU))+
     64*((r:JU)^(-15/16:JU)*(r:JU)^(-1/16:JU)):=by ring
   _=_:=by rw[h1,h2];ring
 have hh:=NG xF hu
 rw [ML,hid]at hh
 nlinarith
lemma iJ (qH:ℕ):∃R:ℕ,4<=R∧∀r:ℕ,R<=r ->
  qH<=bI r∧bI r<=r∧
  (bI r:JU)<(1-2*(16*((bI r:JU)^(-31/40:JU)/aH r+1/bI r)))*r:=by
 have hu:Lx (λr:ℕ=>aL r) Mh (𝓝 0):=by
  simpa[aL,Of,VR] using (Mc (by norm_num:(0:JU)<1/16)).comp Mn
 have xF:Lx (λr:ℕ=>64*((r:JU)^(-17/80:JU)+(r:JU)^(-15/16:JU))) Mh (𝓝 0):=by
  simpa[Of,VR] using (((Mc (by norm_num:(0:JU)<17/80)).add
   (Mc (by norm_num:(0:JU)<15/16))).const_mul 64).comp Mn
 have ER:∀ᶠr:ℕ in Mh,4<=r∧2*qH<=r∧aL r<=1/4∧
   64*((r:JU)^(-17/80:JU)+(r:JU)^(-15/16:JU))<1:=by
  filter_upwards [Mg 4,Mg (2*qH),
   hu.eventually_lt_const (by norm_num:(0:JU)<1/4),
   xF.eventually_lt_const (by norm_num:(0:JU)<1)]with r hr hq hu hs
  exact ⟨hr,hq,hu.le,hs⟩
 obtain ⟨R,hR⟩:=eventually_atTop.mp ER
 refine ⟨Ub R 4,Mx _ _,λr hr=>?_⟩
 obtain ⟨hr4,hqr,hu,hs⟩:=hR r ((Ll _ _).trans hr)
 have hrR:(4:JU)<=r:=by exact_mod_cast hr4
 obtain ⟨Gg,Ij,Ik,_⟩:=ij hrR hu
 have zf:=lT (by omega:0<r) Gg hs
 have hqH:(qH:JU)<=bI r:=by
  have hh:(2:JU)*qH<=r:=by exact_mod_cast hqr
  linarith
 refine ⟨by exact_mod_cast hqH,Ij,?_⟩
 have hh:=NG zf (show (0:JU)<r by exact_mod_cast (by omega:0<r))
 nlinarith
end Thin
end OAI
namespace OAI
open Finset Matrix
open scoped MatrixOrder
namespace Thin.MG
lemma extraction:∃R:ℕ,4<=R∧∀r:ℕ,R<=r ->
  ∀(n m:ℕ) (G:MG n m),2<=n ->G.ar Ka r ->
  ∃X∈G.aA,
   G.ar (G.aB (G.an X) (4*aH r)) (bI r):=by
 obtain ⟨qH,hqH,zn⟩:=gT
 obtain ⟨R,hR,yw⟩:=iJ qH
 refine ⟨R,hR,λr hr n m G hn hp=>?_⟩
 obtain ⟨hq,hqr,yq⟩:=yw r hr
 have ht:0<aH r:=KC
  (by exact_mod_cast (show 0<r by omega)) _
 exact G.fi hqH zn hn hqr hq hp ht yq
end Thin.MG
end OAI
namespace OAI
universe uD uR uS
open Matrix Polynomial Finset
namespace Thin.MSS
variable {D:Type uD} {R:Type uR} {S:Type uS} [Kd D] [JV D] [Me R] [Me S]
def dk (M:Ke D D R):Ke D D R→ₗ[R] R:=
 PY.toMultilinearMap.linearDeriv M
lemma sZ (M A:Ke D D R):
  dk M A=∑i,(Wa M i (A i)).det:=by
 exact MultilinearMap.linearDeriv_apply _ M A
lemma vi (f:R→+*S) (M A:Ke D D R):
  dk (M.map f) (A.map f)=f (dk M A):=by
 simp only[sZ,ND]
 apply Ks rfl
 intro i _
 rw [f.map_det]
 congr 1
 ext a b
 by_cases h:a=i<;>simp[Wa,KZ,Kj,h]
lemma jW (s:JT D) (c:D ->R) (A M:Ke D D R):
  Lk (s.piecewise (λi j=>c i*A i j) M)=
   (∏i∈s,c i)*Lk (s.piecewise A M):=by
 have he:s.piecewise (λi j=>c i*A i j) M=
   Na (λi j=>(if i∈s then c i else 1)*(s.piecewise A M) i j):=by
  ext i j
  by_cases hi:i∈s<;>simp[VX,hi]
 rw[he]
 have hh:=Matrix.det_mul_column (λi=>if i∈s then c i else 1)
  (Na (s.piecewise A M))
 convert hh using 1<;>try rfl
 exact KD (λz=>z*Lk (s.piecewise A M)) (Finset.prod_ite_mem_eq s c).symm
lemma sY (M:Ke D D R) (u v:D ->R):
  (M+JZ u v).det=M.det+dk M (JZ u v):=by
 have he:=PY.toMultilinearMap.map_add_eq_map_add_linearDeriv_add
  M (JZ u v)
 change (M+JZ u v).det=M.det+dk M (JZ u v)+
  ∑s:JT D with 2<=s.card,Lk (s.piecewise (JZ u v) M)at he
 rw[he]
 suffices hh:∑s:JT D with 2<=s.card,Lk (s.piecewise (JZ u v) M)=0 by
  rw[hh,LZ]
 apply Oc
 intro s hs
 have hc:1<s.card:=by have hh:=(JW.mp hs).2;omega
 obtain ⟨i,hi,j,hj,hij⟩:=Finset.one_lt_card.mp hc
 change Lk (s.piecewise (λi j=>u i*v j) M)=0
 rw [jW s u (λ_=>v) M]
 have hz:Lk (s.piecewise (λ_:D=>v) M)=0:=by
  apply Matrix.det_zero_of_row_eq hij
  simp [VX,hi,hj]
 rw[hz,Nk]
lemma iL (M A:Ke D D R):
  ((M.map Kx+(Ql:R[X])•A.map Kx).det).coeff 1=dk M A:=by
 have he:=PY.toMultilinearMap.map_add_eq_map_add_linearDeriv_add
  (M.map Kx) ((Ql:R[X])•A.map Kx)
 change (M.map Kx+(Ql:R[X])•A.map Kx).det=
  (M.map Kx).det+dk (M.map Kx) ((Ql:R[X])•A.map Kx)+
  ∑s:JT D with 2<=s.card,
   Lk (s.piecewise ((Ql:R[X])•A.map Kx) (M.map Kx))at he
 rw[he,UD,UD]
 have hc:(M.map Kx).det=Kx M.det:=(Kx.map_det M).symm
 rw [hc,QP,vi,KL,coeff_X_mul,coeff_C_zero,coeff_C]
 simp only[SV,ite_false,NY]
 suffices hz:(∑s:JT D with 2<=s.card,
   Lk (s.piecewise ((Ql:R[X])•A.map Kx) (M.map Kx))).coeff 1=0 by
  rw[hz,LZ]
 rw[finsetSum_coeff]
 apply Oc
 intro s hs
 have hc:2<=s.card:=(JW.mp hs).2
 have hp:Lk (s.piecewise ((Ql:R[X])•A.map Kx) (M.map Kx))=
   (Ql:R[X])^s.card*Lk (s.piecewise (A.map Kx) (M.map Kx)):=by
  rw[show (Ql:R[X])•A.map Kx=λi j=>Ql*(A.map Kx) i j from rfl,
   jW]
  simp
 rw[hp,coeff_X_pow_mul']
 simp [show¬s.card<=1 by omega]
end Thin.MSS
end OAI
namespace OAI
universe uI uI2 uA uD uI3 uD2
namespace Thin.MSS
open Finset Polynomial
open scoped Classical ComplexOrder
def Stable {I:Type uI} (p:Kc I ℂ):Prop:=
 ∀z:I ->ℂ,(∀i,0<(z i).im) ->Kh z p≠0
variable {I:Type uI2} [JV I]
def slice (p:Kc I ℂ) (z:I ->ℂ) (i:I):OW ℂ:=
 PC Kx (λj=>if j=i then Ql else Kx (z j)) p
lemma gm (p:Kc I ℂ) (z:I ->ℂ) (i:I) (w:ℂ):
  (slice p z i).eval w=Kh (Kj z i w) p:=by
 induction p using KB with
 | C a=>simp[slice]
 | add p q hp hq=>simpa[slice,LM] using PF (·+·) hp hq
 | mul_X p j hp=>
  simp only[slice]at hp
  by_cases hji:j=i
  ·subst j
   simp [slice,Lc,hp]
  ·simp[slice,Lc,hji,hp]
lemma ru (p:Kc I ℂ) (z:I ->ℂ) (i:I):
  (slice p z i).derivative=slice (Kk i p) z i:=by
 induction p using KB with
 | C a=>simp[slice]
 | add p q hp hq=>
  simp only[slice]at hp hq
  simp [slice,LM,hp,hq]
 | mul_X p j hp=>
  simp only[slice]at hp
  rw [Mp]
  by_cases hji:j=i
  ·subst j
   simp [slice,Lc,LM,Mz,hp]
  ·simp[slice,Lc,Mz,
    NZ,hji,hp]
lemma eW (p:Kc I ℂ) (z:I ->ℂ) (i:I):
  (slice p z i).eval (z i)=Kh z p:=by
 simpa using gm p z i (z i)
lemma eh (p:Kc I ℂ) (z:I ->ℂ) (i:I):
  (slice p z i).derivative.eval (z i)=Kh z (Kk i p):=by
 rw[ru,eW]
lemma jD {z a:ℂ} (hz:0<z.im) (ha:a.im<=0):
  (1/(z-a)).im<0:=by
 have hd:0<(z-a).im:=by simp only[WO];linarith
 have hd0:z-a≠0:=λh=>by simpa[h] using hd.ne'
 simp only[WK,Complex.inv_im]
 exact div_neg_of_neg_of_pos (neg_neg_of_pos hd) (Complex.normSq_pos.mpr hd0)
lemma eF {p:OW ℂ} {z:ℂ}
  (hz:0<z.im) (hp:∀w:ℂ,0<w.im ->p.eval w≠0):
  p.derivative.eval z/p.eval z=0∨(p.derivative.eval z/p.eval z).im<0:=by
 have hp0:p≠0:=λh=>by simpa[h] using hp z hz
 have hr:∀a∈p.roots,a.im<=0:=by
  intro a ha
  by_contra h
  exact hp a (Mm h) ((MF hp0).mp ha)
 rw[(OR p).eval_derivative_div_eval_of_ne_zero (hp z hz)]
 by_cases yd:p.roots=0
 ·left
  simp [yd]
 ·right
  have hsum:∀s:WR ℂ,(∀a∈s,a.im<=0) ->s≠0 ->
    ((s.map (λa=>1/(z-a))).sum).im<0:=by
   intro s
   induction s using Rb with
   | empty=>simp
   | @cons a s ih=>
    intro hs _
    have ha:=jD hz (hs a (by simp))
    have hsn:∀b∈s,b.im<=0:=λb hb=>hs b (by simp[hb])
    by_cases he:s=0
    ·simp only[he,QF,VC,VD,Multiset.sum_zero,LZ]
     exact ha
    ·have hh:=ih hsn he
     simp only[QF,VD,Sh]
     linarith
  exact hsum _ hr yd
lemma Stable.lx {p:Kc I ℂ} (hp:Stable p) (i:I):
  Stable (p-Kk i p):=by
 intro z hz
 have Ep:∀w:ℂ,0<w.im ->(slice p z i).eval w≠0:=by
  intro w hw
  rw [gm]
  apply hp
  intro j
  by_cases hji:j=i
  ·subst j
   simpa using hw
  ·simpa[Ku hji] using hz j
 have hh:=eF (hz i) Ep
 rw [eh,eW]at hh
 intro heq
 have ET:Kh z (Kk i p)=Kh z p:=by
  exact (Ww.mp (by simpa only[MvPolynomial.eval_sub] using heq)).symm
 rw[ET,Uv (hp z hz)]at hh
 rcases hh with hh| hh
 ·exact SV hh
 ·simp at hh
lemma qL {z a r:ℂ} (hz:0<z.im) (hr:r.im<=0):
  ‖a-r‖<=(1+‖a-z‖/z.im)*‖z-r‖:=by
 have hzr:z.im<=‖z-r‖:=by
  have hh:=Complex.abs_im_le_norm (z-r)
  have hh':=Wt (z-r).im
  simp only[WO]at hh hh'
  linarith
 have BD:‖a-r‖<=‖a-z‖+‖z-r‖:=by
  simpa only[Vp] using norm_add_le (a-z) (z-r)
 have hh:=JX hzr (LV (LK (a-z)) hz.le)
 have he:(‖a-z‖/z.im)*z.im=‖a-z‖:=MC _ hz.ne'
 nlinarith only[hh,he,BD]
lemma ly {p:OW ℂ} {z:ℂ} (hz:0<z.im)
  (hp:∀w:ℂ,0<w.im ->p.eval w≠0) (a:ℂ) {D:ℕ}
  (hD:p.natDegree<=D):
  ‖p.eval a‖<=‖p.eval z‖*(1+‖a-z‖/z.im)^D:=by
 have hp0:p≠0:=λh=>by simpa[h] using hp z hz
 have hr:∀r∈p.roots,r.im<=0:=by
  intro r hr
  by_contra hh
  exact hp r (Mm hh) ((MF hp0).mp hr)
 let C:=1+‖a-z‖/z.im
 have hC:1<=C:=OY (LV (LK _) hz.le)
 have hg:∀s:WR ℂ,(∀r∈s,r.im<=0) ->
   ‖(s.map (λr=>a-r)).prod‖<=C^s.card*‖(s.map (λr=>z-r)).prod‖:=by
  intro s
  induction s using Rb with
  | empty=>simp
  | @cons r s ih=>
   intro hrs
   have h1:=qL (a:=a) hz (hrs r (by simp))
   have h2:=ih (λu hu=>hrs u (by simp[hu]))
   have hm:=Sw h1 h2 (LK _) (KO (Wx.trans hC) (LK _))
   simpa only[QF,Vk,Vj,norm_mul,UB,
    Lq,Rt,LQ] using hm
 have xp:=hg p.roots hr
 have Cw:C^p.roots.card<=C^D:=by
  rw[<-(OR p).natDegree_eq_card_roots]
  exact pow_le_pow_right₀ hC hD
 rw[(OR p).eval_eq_prod_roots a,(OR p).eval_eq_prod_roots z]
 simp only[norm_mul]
 have h1:=JX xp (LK p.leadingCoeff)
 have h2:=JX Cw
  (KO (LK p.leadingCoeff) (LK ((p.roots.map (λr=>z-r)).prod)))
 nlinarith only[h1,h2]
lemma jb {A:Type uA} {L:XE A} [L.NeBot]
  (f:A ->OW ℂ) (p:OW ℂ) {D:ℕ}
  (hD:∀ᶠa in L,(f a).natDegree<=D)
  (hf:∀ᶠa in L,∀z:ℂ,0<z.im ->(f a).eval z≠0)
  (yF:∀z:ℂ,Lx (λa=>(f a).eval z) L (nhds (p.eval z)))
  (hp:p≠0):∀z:ℂ,0<z.im ->p.eval z≠0:=by
 intro z hz hzero
 have Da:∀w:ℂ,0<w.im ->p.eval w=0:=by
  intro w hw
  have hb:‖p.eval w‖<=‖p.eval z‖*(1+‖w-z‖/z.im)^D:=
   Qc (yF w).norm ((yF z).norm.mul_const _) (by
    filter_upwards [hD,hf]with a hDa hfa
    exact ly hz hfa w hDa)
  rw[hzero,Xl,OE]at hb
  exact norm_eq_zero.mp (LA hb (LK _))
 have hinj:MN (λk:ℕ=>(k:ℂ)+Nm):=by
  intro k l h
  have hh:=KD Complex.re h
  simpa only[Complex.add_re,Complex.natCast_re,Vt,LZ,Nat.cast_inj] using hh
 have Iw:=Set.infinite_range_of_injective hinj
 have Bf:Tv (λk:ℕ=>(k:ℂ)+Nm)⊆{w| p.IsRoot w}:=by
  rintro w ⟨k,rfl⟩
  exact Da _ (by simp)
 exact hp (p.eq_zero_of_infinite_isRoot (Iw.mono Bf))
lemma ph (p:Kc I ℂ):
  ∃D:ℕ,∀z i,(slice p z i).natDegree<=D:=by
 induction p using KB with
 | C a=>exact ⟨0,λz i=>by simp[slice]⟩
 | add p q hp hq=>
  obtain ⟨P,hP⟩:=hp
  obtain ⟨Q,hQ⟩:=hq
  refine ⟨Ub P Q,λz i=>?_⟩
  have he:slice (p+q) z i=slice p z i+slice q z i:=by simp[slice,LM]
  rw [he]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hP z i) (hQ z i))
 | mul_X p j hp=>
  obtain ⟨P,hP⟩:=hp
  refine ⟨P+1,λz i=>?_⟩
  have he:slice (p*Kt j) z i=slice p z i*(if j=i then Ql else Kx (z j)):=by
   simp[slice,Lc]
  rw[he]
  calc
   _<=(slice p z i).natDegree+(if j=i then Ql else Kx (z j)).natDegree:=Polynomial.natDegree_mul_le
   _<=P+1:=by have hh:=hP z i;split_ifs<;>simp only[Polynomial.natDegree_X,Polynomial.natDegree_C]<;>omega
lemma Stable.nd {p:Kc I ℂ} (hp:Stable p)
  (z:I ->ℂ) (hz:∀j,0<=(z j).im) (i:I)
  (h0:slice p z i≠0):
  ∀w:ℂ,0<w.im ->(slice p z i).eval w≠0:=by
 obtain ⟨D,hD⟩:=ph p
 let f:JU ->OW ℂ:=λt=>slice p (λj=>z j+(t:ℂ)*Nm) i
 apply jb (L:=nhdsWithin (0:JU) (Xu 0)) f (slice p z i)
  (D:=D) (PR (λt=>hD _ _)) _ _ h0
 ·filter_upwards [Nb]with t ht
  intro w hw
  rw [gm]
  apply hp
  intro j
  by_cases hji:j=i
  ·subst j
   simpa using hw
  ·simp only[Ku hji,Sh,Qy,
    Oe,Xm,Mq,Pt,
    Vt,Nk,LZ]
   exact Tf (hz j) ht
 ·intro w
  have hc:LD (λt:JU=>
    Kh (Kj (λj=>z j+(t:ℂ)*Nm) i w) p):=by
   apply (Pg p).comp
   apply Vb
   intro j
   by_cases hji:j=i
   ·subst j
    simpa using (La:LD (λ_:JU=>w))
   ·simp only[Ku hji]
    fun_prop
  have hh:=(hc.tendsto 0).mono_left (Nt (s:=Xu 0))
  simpa only[f,gm,PQ,OE,LZ] using hh
lemma eg (p:OW JU)
  (hp:∀w:ℂ,0<w.im ->(p.map (LC JU ℂ)).eval w≠0):p.Splits:=by
 apply Polynomial.Splits.of_splits_map (LC JU ℂ) (OR _)
 intro a ha
 have xp:=Polynomial.isRoot_of_mem_roots ha
 have Ff:Polynomial.aeval a p=0:=by
  simpa only[Polynomial.IsRoot,SH,RW] using xp
 have hle:a.im<=0:=by
  by_contra hh
  exact hp a (Mm hh) xp
 have hge:0<=a.im:=by
  by_contra hh
  have CD:(p.map (LC JU ℂ)).eval (starRingEnd ℂ a)=0:=by
   simp only[SH,<-RW,Polynomial.aeval_conj,Ff,TA]
  exact hp _ (by simpa only[Complex.conj_im] using XH.mpr (Mm hh)) CD
 refine ⟨a.re,?_⟩
 apply Complex.ext
 ·rfl
 ·change 0=a.im
  exact (LA hle hge).symm
section Determinant
open Matrix
variable {D:Type uD} [Kd D] [JV D] [Kd I]
omit [JV I]in
lemma na (A:I ->Ke D D ℂ)
  (hA:∀i,(A i).PosSemidef) (Fj:(∑i,A i).PosDef) (z:I ->ℂ)
  (hz:∀i,0<(z i).im):(∑i,z i•A i).det≠0:=by
 let M:=∑i,z i•A i
 have Bh:∀x:D ->ℂ,M*ᵥx=0 ->x=0:=by
  intro x hx
  by_contra hx0
  let a:I ->ℂ:=λi=>XB x⬝ᵥ (A i)*ᵥx
  have ha:∀i,0<=a i:=λi=>(hA i).dotProduct_mulVec_nonneg x
  have haR:∀i,0<=(a i).re:=λi=>(Ve.mp (ha i)).1
  have haI:∀i,(a i).im=0:=λi=>(Ve.mp (ha i)).2.symm
  have hs:0<∑i,(a i).re:=by
   have hh:=(Complex.pos_iff.mp (Fj.dotProduct_mulVec_pos hx0)).1
   simpa only[Sz,QN,Complex.re_sum] using hh
  obtain ⟨j,hj,AM⟩:=(Ra (λi _=>haR i)).mp hs
  have xB:0<∑i,(z i).im*(a i).re:=
   (Ra (λi _=>KO (hz i).le (haR i))).mpr
    ⟨j,Ki _,Ow (hz j) AM⟩
  have hzero:∑i,z i*a i=0:=by
   have hh:=KD (λy=>XB x⬝ᵥ y) hx
   simpa only[M,Sz,Pa,QN,MK,
    KL,dotProduct_zero] using hh
  have him:(∑i,(z i).im*(a i).re)=0:=by
   have hh:=KD Complex.im hzero
   simpa only[Complex.im_sum,Qy,haI,Nk,NY,Complex.zero_im] using hh
  linarith only[xB,him]
 have hinj:MN M.mulVec:=by
  intro x y hxy
  apply Ww.mp
  apply Bh
  rw [mulVec_sub,hxy,TC]
 exact Vo.mp ((KM M).mp (OL.mp hinj))
def jV (A:I ->Ke D D ℂ):Kc I ℂ:=
 Lk (λa b=>∑i,Kt i*Kg (A i a b))
omit [JV I]in
lemma lZ (A:I ->Ke D D ℂ) (z:I ->ℂ):
  Kh z (jV A)=(∑i,z i•A i).det:=by
 let M:Ke D D (Kc I ℂ):=λa b=>∑i,Kt i*Kg (A i a b)
 change (Kh z) M.det=_
 rw [(Kh z).map_det M]
 congr 1
 ext a b
 change (Kh z) (∑i,Kt i*Kg (A i a b))=_
 simp [KV,KX]
omit [JV I]in
lemma eU (A:I ->Ke D D ℂ)
  (hA:∀i,(A i).PosSemidef) (Fj:(∑i,A i).PosDef):Stable (jV A):=by
 intro z hz
 rw [lZ]
 exact na A hA Fj z hz
end Determinant
end Thin.MSS
namespace Thin.MSS
open Finset Polynomial
open scoped Classical ComplexOrder
variable {I:Type uI3} [JV I]
def eL (xt:OB I) (p:Kc I ℂ):Kc I ℂ:=
 xt.foldl (λq i=>q-Kk i q) p
lemma Stable.eL {p:Kc I ℂ} (hp:Stable p) (xt:OB I):
  Stable (eL xt p):=by
 induction xt generalizing p with
 | nil=>exact hp
 | cons i xt ih=>exact ih (hp.lx i)
open Matrix
variable {D:Type uD2} [Kd D] [JV D] [Kd I]
end Thin.MSS
end OAI
namespace OAI
open Polynomial Filter Finset
open scoped Topology
namespace Thin.MSS.xX
lemma pW {k:ℕ} (hk:0<k):
  ∃w:ℂ,0<w.im∧w^k=Nm:=by
 let θ:JU:=UE/(2*k)
 let w:=Ui ((θ:ℂ)*Nm)
 have hkp:(0:JU)<k:=LR.mpr hk
 have hθ:0<θ:=by dsimp[θ];positivity
 have BQ:θ<UE:=by
  dsimp[θ]
  apply (Rs (by positivity:(0:JU)<2*k)).mpr
  have hk1:(1:JU)<=k:=by exact_mod_cast hk
  nlinarith [Real.pi_pos]
 refine ⟨w,?_,?_⟩
 ·simpa[w,WN] using RJ hθ BQ
 ·rw[show w^k=Ui ((k:ℂ)*((θ:ℂ)*Nm))from (UJ _ _).symm]
  have heq:(k:ℂ)*((θ:ℂ)*Nm)=(UE:ℂ)/2*Nm:=by
   dsimp[θ]
   push_cast
   have hkc:(k:ℂ)≠0:=by exact_mod_cast (by omega:k≠0)
   field_simp [hkc]
  rw[heq,RI]
lemma kz {k:ℕ} (hk:2<=k):
  ∃w:ℂ,0<w.im∧w^k=-Nm:=by
 let θ:JU:=3*UE/(2*k)
 let w:=Ui ((θ:ℂ)*Nm)
 have hkp:(0:JU)<k:=by exact_mod_cast (by omega:0<k)
 have hθ:0<θ:=by dsimp[θ];positivity
 have BQ:θ<UE:=by
  dsimp[θ]
  apply (Rs (by positivity:(0:JU)<2*k)).mpr
  have hk2:(2:JU)<=k:=by exact_mod_cast hk
  nlinarith [Real.pi_pos]
 refine ⟨w,?_,?_⟩
 ·simpa[w,WN] using RJ hθ BQ
 ·rw[show w^k=Ui ((k:ℂ)*((θ:ℂ)*Nm))from (UJ _ _).symm]
  have heq:(k:ℂ)*((θ:ℂ)*Nm)=(UE:ℂ)*Nm+(UE:ℂ)/2*Nm:=by
   dsimp[θ]
   push_cast
   have hkc:(k:ℂ)≠0:=by exact_mod_cast (by omega:k≠0)
   field_simp [hkc]
   norm_num
  rw[heq,Complex.exp_add,Complex.exp_pi_mul_I,RI]
  simp
lemma np {c:JU} (hc:c≠0) {k:ℕ} (hk:0<k)
  (h:∀w:ℂ,0<w.im ->((c:ℂ)/w^k).im<=0):k=1∧0<c:=by
 obtain ⟨u,hu,BU⟩:=pW hk
 have hc0:0<=c:=by
  have hh:=h u hu
  rw [BU]at hh
  simpa [WM] using hh
 have hk1:k=1:=by
  by_contra hn
  obtain ⟨v,hv,BS⟩:=kz (by omega:2<=k)
  have hh:=h v hv
  rw [BS]at hh
  have hc1:c<=0:=by simpa[WM] using hh
  exact hc (LA hc1 hc0)
 exact ⟨hk1,MX hc0 (Nv hc)⟩
lemma mG {c:JU} (hc:c≠0) {k:ℕ} (hk:0<k)
  (h:∀w:ℂ,0<w.im ->((c:ℂ)*w^k).im<=0):k=1∧c<0:=by
 obtain ⟨u,hu,BU⟩:=pW hk
 have hc0:c<=0:=by simpa[BU] using h u hu
 have hk1:k=1:=by
  by_contra hn
  obtain ⟨v,hv,BS⟩:=kz (by omega:2<=k)
  have hc1:0<=c:=by simpa[BS] using h v hv
  exact hc (LA hc0 hc1)
 exact ⟨hk1,MX hc0 hc⟩
def cC (p:JU[X]) (z:ℂ):ℂ:=(p.map (LC JU ℂ)).eval z
@[simp] lemma oi (p:JU[X]) (x:JU):cC p x=((p.eval x:JU):ℂ):=by
 exact Polynomial.eval_map_apply (LC JU ℂ) x
lemma eY (p:JU[X]):LD (cC p):=(p.map (LC JU ℂ)).continuous
lemma vx (a b:JU[X]) {x:JU} {k:ℕ} (hk:0<k)
  (ha:a.eval x≠0) (hb:b.eval x≠0)
  (h:∀z:ℂ,0<z.im ->(cC a z/((z-(x:ℂ))^k*cC b z)).im<=0):
  k=1∧0<a.eval x/b.eval x:=by
 apply np (Wr ha hb) hk
 intro w hw
 have hw0:w≠0:=by intro hh;simp[hh]at hw
 have hb0:cC b x≠0:=by simpa using hb
 have hd:w^k*cC b x≠0:=Wu (SX _ hw0) hb0
 have ht:Lx (λr:JU=>cC a ((x:ℂ)+r*w)/(w^k*cC b ((x:ℂ)+r*w)))
   (𝓝[>] 0) (𝓝 (((a.eval x/b.eval x:JU):ℂ)/w^k)):=by
  have hc:Vu (λr:JU=>(x:ℂ)+(r:ℂ)*w) 0:=by fun_prop
  have hta:=(eY a).continuousAt.comp hc
  have htb:=(eY b).continuousAt.comp hc
  have htt:=hta.tendsto.div (htb.tendsto.const_mul (w^k)) (by simpa using hd)
  dsimp only[MZ,Pi.div_apply]at htt
  simp only[PQ]at htt
  have heq:cC a ((x:ℂ)+(0:ℂ)*w)/(w^k*cC b ((x:ℂ)+(0:ℂ)*w))=
    ((a.eval x/b.eval x:JU):ℂ)/w^k:=by simp only[OE,LZ,oi,Qe];ring
  rw[heq]at htt
  exact htt.mono_left Nt
 have him:=QW.continuousAt.tendsto.comp ht
 apply Vd him
 filter_upwards [Nb]with r hr
 have hrp:0<r:=hr
 have hrc:(r:ℂ)≠0:=by exact_mod_cast hrp.ne'
 have hzr:0<((x:ℂ)+(r:ℂ)*w).im:=by simpa using Ow hrp hw
 have hh:=h _ hzr
 have heq:cC a ((x:ℂ)+r*w)/(w^k*cC b ((x:ℂ)+r*w))=
   (r:ℂ)^k*(cC a ((x:ℂ)+r*w)/(((x:ℂ)+r*w-x)^k*cC b ((x:ℂ)+r*w))):=by
  rw[add_sub_cancel_left,TX]
  field_simp [hrc]
 dsimp only[MZ]
 rw [heq,<-Si,Qy]
 simp only[Oe,Pt,OE,LZ]
 exact Ns (Sx hrp.le _) hh
@[simp] lemma qO (p q:JU[X]) (z:ℂ):cC (p*q) z=cC p z*cC q z:=by
 simp[cC]
@[simp] lemma wV (p:JU[X]) (n:ℕ) (z:ℂ):cC (p^n) z=(cC p z)^n:=by
 simp[cC]
@[simp] lemma qP (x:JU) (z:ℂ):cC (Ql-Kx x) z=z-x:=by
 simp[cC]
lemma vB (a b:JU[X]) (hb:b≠0) (hab:IsCoprime a b)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0):b.roots.Nodup:=by
 classical
 apply Multiset.nodup_iff_count_le_one.mpr
 intro x
 rw [count_roots]
 by_cases hx:b.IsRoot x
 ·have ha:a.eval x≠0:=by
   have ht:=Sq hab x
   simpa [RW,eval₂_at_apply,hx.eq_zero] using ht
  obtain ⟨q,hq,hq0⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd b hb x
  have hqx:q.eval x≠0:=by simpa[dvd_iff_isRoot,IsRoot] using hq0
  have hh:=vx a q ((rootMultiplicity_pos hb).mpr hx) ha hqx
   (λz hz=>by
    have he:=KD (λp=>cC p z) hq
    simp only[qO,wV,qP]at he
    rw [<-he]
    exact h z hz)
  omega
 ·have hh:rootMultiplicity x b=0:=by
   exact Nat.eq_zero_of_not_pos (λhp=>hx ((rootMultiplicity_pos hb).mp hp))
  omega
lemma wd (p:JU[X]) {w r:ℂ} (hw:w≠0) (hr:r≠0):
  cC p (w/r)=cC p.reverse (r/w)*(w/r)^p.natDegree:=by
 let:Invertible (w/r):=invertibleOfNonzero (Wr hw hr)
 have h:=eval₂_reverse_mul_pow (LC JU ℂ) (w/r) p
 simpa only[cC,SH,<-eval₂_eq_eval_map,invOf_eq_inv,inv_div] using h.symm
lemma mj (p:JU[X]):cC p.reverse 0=((p.leadingCoeff:JU):ℂ):=by
 simp[cC,SH,coeff_reverse]
lemma vw (a b:JU[X]) (hb:b≠0) (Cw:b.natDegree<=a.natDegree)
  {w:ℂ} (hw:w≠0):
  Lx (λr:JU=>(r:ℂ)^(a.natDegree-b.natDegree)*
   (cC a (w/r)/cC b (w/r))) (𝓝[>] 0)
   (𝓝 (((a.leadingCoeff/b.leadingCoeff:JU):ℂ)*w^(a.natDegree-b.natDegree))):=by
 have hc:Vu (λr:JU=>(r:ℂ)/w) 0:=by fun_prop
 have ha:=(eY a.reverse).continuousAt.comp hc
 have hb':=(eY b.reverse).continuousAt.comp hc
 have hlc:cC b.reverse ((0:ℂ)/w)≠0:=by
  simp only[zero_div,mj,ne_eq,Complex.ofReal_eq_zero]
  exact Ry.mpr hb
 have ht:=(ha.tendsto.div hb'.tendsto hlc).mul_const (w^(a.natDegree-b.natDegree))
 simp only[MZ,zero_div,PQ,mj,<-Qe]at ht
 apply (ht.mono_left Nt).congr'
 filter_upwards [Nb]with r hr
 have hr0:(r:ℂ)≠0:=by exact_mod_cast (show r≠0 from QQ hr)
 rw [wd a hw hr0,wd b hw hr0]
 rw [show a.natDegree=b.natDegree+(a.natDegree-b.natDegree)from (Nat.add_sub_of_le Cw).symm]
 simp only[Nat.add_sub_cancel_left,pow_add,div_pow]
 field_simp
 rfl
lemma degree_le (a b:JU[X]) (hb:b≠0)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0)
  (xB:∀t:JU,0<=t ->0<=a.eval t/b.eval t):a.natDegree<=b.natDegree:=by
 by_contra Cw
 have hlt:b.natDegree<a.natDegree:=Nat.lt_of_not_ge Cw
 have ha:a≠0:=by intro hh;simp[hh]at hlt
 have hc:a.leadingCoeff/b.leadingCoeff≠0:=
  Wr (Ry.mpr ha) (Ry.mpr hb)
 have ht:=mG hc (Nat.sub_pos_of_lt hlt) (by
  intro w hw
  have hw0:w≠0:=by intro hh;simp[hh]at hw
  have hh:=QW.continuousAt.tendsto.comp (vw a b hb hlt.le hw0)
  apply Vd hh
  filter_upwards [Nb]with r hr
  have hrp:0<r:=hr
  have hz:0<(w/(r:ℂ)).im:=by
   simpa[Complex.div_ofReal_im] using Ou hw hrp
  have hi:=h _ hz
  dsimp only[MZ]
  simp only[<-Si,Qy,Oe,Pt,OE,LZ]
  exact Ns (Sx hrp.le _) hi)
 have hc0:0<=a.leadingCoeff/b.leadingCoeff:=by
  have hh:=Complex.continuous_re.continuousAt.tendsto.comp (vw a b hb hlt.le (SV:(1:ℂ)≠0))
  simp only[SW,Mq,Oe]at hh
  apply Xg hh
  filter_upwards [Nb]with r hr
  have hrp:0<r:=hr
  dsimp only[MZ]
  have he:(1:ℂ)/(r:ℂ)=((1/r:JU):ℂ):=by push_cast;rfl
  rw [he,oi,oi,<-Qe,<-Si,<-Complex.ofReal_mul,Oe]
  exact KO (Sx hrp.le _) (xB _ (by positivity))
 linarith[ht.2]
lemma ix (b:JU[X]) (hm:b.Monic) (hs:b.Splits)
  (hn:b.roots.Nodup):b=∏x∈b.roots.toFinset,(Ql-Kx x):=by
 classical
 conv_lhs=>rw[hs.eq_prod_roots,hm.leadingCoeff,C_1,ML,Finset.prod_multiset_map_count]
 apply Finset.prod_congr rfl
 intro x hx
 rw [Multiset.count_eq_one_of_mem hn (Ps.mp hx),pow_one]
lemma nf (a b:JU[X]) (hm:b.Monic) (hs:b.Splits)
  (hn:b.roots.Nodup) (hd:a.natDegree<=b.natDegree):
  ∃c:JU,∃d:JU ->JU,a=Kx c*b+∑x∈b.roots.toFinset,Kx (d x)*∏y∈b.roots.toFinset.erase x,(Ql-Kx y):=by
 classical
 let s:=b.roots.toFinset
 have hb:b=∏x∈s,(Ql-Kx x):=ix b hm hs hn
 obtain ⟨q,r,hr,he⟩:=eq_quo_mul_prod_add_sum_rem_mul_prod (s:=s) a
  (g:=λx:JU=>Ql-Kx x) (λ_ _=>monic_X_sub_C _)
  (λ_ _ _ _ hxy=>isCoprime_X_sub_C_of_isUnit_sub (Vo.mpr (SY.mpr hxy)))
 have hrC:∀x∈s,r x=Kx ((r x).coeff 0):=by
  intro x hx
  by_cases h0:r x=0
  ·simp[h0]
  apply SG
  have hh:=hr x hx
  rw [degree_X_sub_C,degree_eq_natDegree h0]at hh
  have hh':(r x).natDegree<1:=WithBot.coe_lt_coe.mp hh
  omega
 have hR:(∑x∈s,r x*∏y∈s.erase x,(Ql-Kx y)).degree<b.degree:=by
  apply (degree_sum_le _ _).trans_lt
  apply Finset.sup_lt_iff (by simpa only[bot_lt_iff_ne_bot,UZ] using hm.ne_zero)|>.mpr
  intro x hx
  rw [hb,<-QZ s (λx:JU=>Ql-Kx x) hx]
  rw [degree_mul,degree_mul]
  apply Te
  ·rw[UZ]
   exact (monic_prod_of_monic (s.erase x) _ (λy _=>monic_X_sub_C y)).ne_zero
  ·exact hr x hx
 have hq:q.natDegree=0:=by
  by_contra hq
  have hqp:0<q.degree:=natDegree_pos_iff_degree_pos.mp (Qj hq)
  have hqb:b.degree<(q*b).degree:=by
   rw[degree_mul]
   simpa using Te (by simpa[UZ] using hm.ne_zero) hqp
  have hda:a.degree<=b.degree:=by
   exact degree_le_of_natDegree_le hd|>.trans (le_of_eq (degree_eq_natDegree hm.ne_zero).symm)
  have he':a=q*b+∑x∈s,r x*∏y∈s.erase x,(Ql-Kx y):=by simpa only[<-hb] using he
  rw [he',degree_add_eq_left_of_degree_lt (hR.trans hqb)]at hda
  exact (VS hqb) hda
 refine ⟨q.coeff 0,λx=>(r x).coeff 0,?_⟩
 calc
  a=q*b+∑x∈s,r x*∏y∈s.erase x,(Ql-Kx y):=by simpa only[<-hb] using he
  _=Kx (q.coeff 0)*b+∑x∈s,Kx ((r x).coeff 0)*∏y∈s.erase x,(Ql-Kx y):=by
   apply PF (·+·)
   ·exact KD (·*b) (SG hq)
   ·exact Ks rfl (λx hx=>KD (·*∏y∈s.erase x,(Ql-Kx y)) (hrC x hx))
lemma oG (a b:JU[X]) (s:JT JU) (c:JU) (d:JU ->JU)
  (hb:b=∏x∈s,(Ql-Kx x))
  (he:a=Kx c*b+∑x∈s,Kx (d x)*∏y∈s.erase x,(Ql-Kx y))
  {t:JU} (ht:∀x∈s,t≠x):
  a.eval t/b.eval t=c+∑x∈s,d x/(t-x):=by
 classical
 have hb0:b.eval t≠0:=by
  rw[hb,Sg]
  simp only[VI,eval_X,Tl]
  exact Oz.mpr (λx hx=>SY.mpr (ht x hx))
 have he':=KD (λp:JU[X]=>p.eval t) he
 simp only[eval_add,TE,Tl,Uq,Sg,VI,eval_X]at he'
 rw [he',WI,TB _ hb0,PW]
 congr 1
 apply Ks rfl
 intro x hx
 have hh:=KD (λp:JU[X]=>p.eval t) (hb.trans (QZ s (λy:JU=>Ql-Kx y) hx).symm)
 simp only[TE,VI,eval_X,Tl,Sg]at hh
 have hpr:(∏y∈s.erase x,(t-y))≠0:=by
  exact Oz.mpr (λy hy=>SY.mpr (ht y (KJ hy)))
 rw[hh]
 field_simp
lemma uL (a b:JU[X]) (s:JT JU) (c:JU) (d:JU ->JU)
  (hb:b=∏x∈s,(Ql-Kx x))
  (he:a=Kx c*b+∑x∈s,Kx (d x)*∏y∈s.erase x,(Ql-Kx y))
  {x:JU} (hx:x∈s):
  a.eval x/(∏y∈s.erase x,(Ql-Kx y)).eval x=d x:=by
 classical
 have hb0:b.eval x=0:=by
  rw[hb,Sg]
  exact UM hx (by simp)
 have he':=KD (λp:JU[X]=>p.eval x) he
 simp only[eval_add,TE,Tl,Uq,hb0,Nk,NY]at he'
 rw [QV x]at he'
 ·rw[he',TB]
  rw [Sg]
  simp only[VI,eval_X,Tl]
  apply Oz.mpr
  intro y hy
  exact SY.mpr (LF.mp hy).1.symm
 ·intro y hy hxy
  suffices h0:(∏z∈s.erase y,(Ql-Kx z)).eval x=0 by rw[h0,Nk]
  rw [Sg]
  exact UM (LF.mpr ⟨hxy.symm,hx⟩) (by simp)
 ·exact λhn=>(hn hx).elim
lemma gY (a b:JU[X]) (hm:b.Monic) (hs:b.Splits)
  (hn:∀x∈b.roots,x<0) (hab:IsCoprime a b)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0)
  (xB:∀t:JU,0<=t ->0<=a.eval t/b.eval t):
  ∃c:JU,∃d:JU ->JU,0<=c∧(∀x∈b.roots.toFinset,0<d x)∧
   ∀t:JU,0<=t ->a.eval t/b.eval t=c+∑x∈b.roots.toFinset,d x/(t-x):=by
 classical
 have Ch:=vB a b hm.ne_zero hab h
 obtain ⟨c,d,he⟩:=nf a b hm hs Ch (degree_le a b hm.ne_zero h xB)
 let s:=b.roots.toFinset
 have hb:b=∏x∈s,(Ql-Kx x):=ix b hm hs Ch
 have hv:∀t:JU,0<=t ->a.eval t/b.eval t=c+∑x∈s,d x/(t-x):=by
  intro t ht
  exact oG a b s c d hb he (λx hx=>QQ ((hn x (Ps.mp hx)).trans_le ht))
 have hd:∀x∈s,0<d x:=by
  intro x hx
  have hx0:b.eval x=0:=(MF hm.ne_zero).mp (Ps.mp hx)
  have ha:a.eval x≠0:=by
   simpa[RW,eval₂_at_apply,hx0] using Sq hab x
  let q:JU[X]:=∏y∈s.erase x,(Ql-Kx y)
  have hqx:q.eval x≠0:=by
   dsimp[q]
   rw [Sg]
   simp only[VI,eval_X,Tl]
   exact Oz.mpr (λy hy=>SY.mpr (LF.mp hy).1.symm)
  have hbe:b=(Ql-Kx x)*q:=hb.trans (QZ s (λy:JU=>Ql-Kx y) hx).symm
  have hp:=vx a q (k:=1) (by omega) ha hqx (by
   intro z hz
   simpa only[hbe,qO,qP,pow_one] using h z hz)
  have hr:=uL a b s c d hb he hx
  exact hr▸hp.2
 have hc:0<=c:=by
  have yF:Lx (λt:JU=>c+∑x∈s,d x/(t-x)) Mh (𝓝 c):=by
   simpa using Qm.add (SZ s (λx _=>
    (Qm:Lx (λ_:JU=>d x) Mh (𝓝 (d x))).div_atTop (by simpa only[WW,id_eq] using tendsto_atTop_add_const_right Mh (-x) tendsto_id)))
  apply Xg yF
  filter_upwards [Mg (0:JU)]with t ht
  rw [<-hv t ht]
  exact xB t ht
 exact ⟨c,d,hc,hd,hv⟩
lemma lJ (a b:JU[X]) (hb:b≠0) (hs:b.Splits)
  (BY:∀t:JU,0<=t ->b.eval t≠0)
  (zm:∀z:ℂ,0<z.im ->cC b z≠0)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0)
  (xB:∀t:JU,0<=t ->0<=a.eval t/b.eval t):
  ∃s:JT JU,∃c:JU,∃d:JU ->JU,0<=c∧
   (∀x∈s,x<0∧0<d x)∧
   ∀t:JU,0<=t ->a.eval t/b.eval t=c+∑x∈s,d x/(t-x):=by
 classical
 let f:XF JU:=LC JU[X] (XF JU) a/LC JU[X] (XF JU) b
 have hf:f.num*b=a*f.denom:=(RatFunc.num_mul_eq_mul_denom_iff hb).mpr rfl
 obtain ⟨g,hg⟩:=RatFunc.denom_div_dvd a b
 change b=f.denom*g at hg
 have hcf (z:ℂ) (hz:cC b z≠0):cC f.num z/cC f.denom z=cC a z/cC b z:=by
  have hd:cC f.denom z≠0:=by
   rw[hg,qO]at hz
   exact (mul_ne_zero_iff.mp hz).1
  apply (div_eq_div_iff hd hz).mpr
  simpa only[qO] using KD (λp=>cC p z) hf
 have hrf (t:JU) (ht:b.eval t≠0):f.num.eval t/f.denom.eval t=a.eval t/b.eval t:=by
  have hh:=hcf (t:ℂ) (by simpa using ht)
  simpa only[oi,<-Qe,Complex.ofReal_inj] using hh
 have hds:f.denom.Splits:=hs.of_dvd hb ⟨g,hg⟩
 have hdn:∀x∈f.denom.roots,x<0:=by
  intro x hx
  by_contra hx0
  have hd0:f.denom.eval x=0:=(MF (RatFunc.denom_ne_zero f)).mp hx
  have hb0:b.eval x=0:=by rw[hg,TE,hd0,OE]
  exact BY x (Lz hx0) hb0
 have hdh:∀z:ℂ,0<z.im ->(cC f.num z/cC f.denom z).im<=0:=by
  intro z hz
  rw [hcf z (zm z hz)]
  exact h z hz
 have hdp:∀t:JU,0<=t ->0<=f.num.eval t/f.denom.eval t:=by
  intro t ht
  rw [hrf t (BY t ht)]
  exact xB t ht
 obtain ⟨c,d,hc,hd,Ie⟩:=gY f.num f.denom (RatFunc.monic_denom f)
  hds hdn (RatFunc.isCoprime_num_denom f) hdh hdp
 refine ⟨f.denom.roots.toFinset,c,d,hc,λx hx=>⟨hdn x (Ps.mp hx),hd x hx⟩,?_⟩
 intro t ht
 rw [<-hrf t (BY t ht)]
 exact Ie t ht
end Thin.MSS.xX
end OAI
namespace OAI
universe uI uR uR2 uR3 uR4 uS uR5 uS2 uR6
open Polynomial Finset Filter
open scoped Topology
namespace Thin.MSS
variable {I:Type uI} [JV I]
def ray {R:Type uR} [Me R] (p:Kc I R) (z:I ->R) (i:I):R[X]:=
 PC Kx (λj=>Kx (z j)+if j=i then Ql else 0) p
lemma eN {R:Type uR2} [Me R] (p:Kc I R) (z:I ->R) (i:I) (t:R):
  (ray p z i).eval t=Kh (Kj z i (z i+t)) p:=by
 induction p using KB with
 | C a=>simp[ray]
 | add p q hp hq=>simpa[ray,LM] using PF (·+·) hp hq
 | mul_X p j hp=>
  simp only[ray]at hp
  by_cases hji:j=i
  ·subst j
   simp [ray,Lc,hp]
  ·simp[ray,Lc,hji,hp]
lemma ja {R:Type uR3} [Me R] (p:Kc I R) (z:I ->R) (i:I):
  (ray p z i).derivative=ray (Kk i p) z i:=by
 induction p using KB with
 | C a=>simp[ray]
 | add p q hp hq=>
  simp only[ray]at hp hq
  simp [ray,LM,hp,hq]
 | mul_X p j hp=>
  simp only[ray]at hp
  rw [Mp]
  by_cases hji:j=i
  ·subst j
   simp [ray,Lc,LM,Mz,hp]
  ·simp[ray,Lc,Mz,NZ,hji,hp]
lemma wG {R:Type uR4} {S:Type uS} [Me R] [Me S] (f:R→+*S)
  (p:Kc I R) (z:I ->R) (i:I):
  (ray p z i).map f=ray (p.map f) (λj=>f (z j)) i:=by
 induction p using KB with
 | C a=>simp[ray]
 | add p q hp hq=>simpa[ray,LM] using PF (·+·) hp hq
 | mul_X p j hp=>
  simp only[ray]at hp
  by_cases hji:j=i
  ·subst j
   simp [ray,Lc,hp]
  ·simp[ray,Lc,hp,hji]
omit [JV I]in
lemma rW {R:Type uR5} {S:Type uS2} [Me R] [Me S] (f:R→+*S)
  (p:Kc I R) (z:I ->R):
  Kh (λj=>f (z j)) (p.map f)=f (Kh z p):=by
 induction p using KB with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p j hp=>simp[hp]
def bD (p:Kc I JU):Prop:=Stable (p.map (LC JU ℂ))
def ew (p:Kc I JU) (z:I ->JU):Prop:=
 ∀s:I ->JU,(∀i,0<=s i) ->0<Kh (z+s) p
def aM (p:Kc I JU) (z:I ->JU) (i:I):JU:=
 Kh z (Kk i p)/Kh z p
omit [JV I]in
lemma ew.pos {p:Kc I JU} {z:I ->JU} (hz:ew p z):
  0<Kh z p:=by
 simpa using hz 0 (λ_=>OZ)
omit [JV I]in
lemma ew.add {p:Kc I JU} {z s:I ->JU} (hz:ew p z) (hs:∀i,0<=s i):
  ew p (z+s):=by
 intro t ht
 simpa [Tw] using hz (s+t) (λi=>add_nonneg (hs i) (ht i))
lemma ew.update {p:Kc I JU} {z:I ->JU} (hz:ew p z) (i:I) {t:JU} (ht:0<=t):
  ew p (Kj z i (z i+t)):=by
 have he:Kj z i (z i+t)=z+Ma i t:=by
  ext j
  by_cases hj:j=i
  ·subst j;simp
  ·simp[Ku hj,NV hj]
 rw[he]
 exact hz.add (λj=>by by_cases hj:j=i;subst j;simp[ht];simp[NV hj])
lemma ql (p:Kc I JU) (z:I ->JU) (i:I):
 (ray p z i).eval 0=Kh z p:=by simp[eN]
lemma iY {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (i:I):
  ∀w:ℂ,0<w.im ->xX.cC (ray p z i) w≠0:=by
 have hs0:slice (p.map (LC JU ℂ)) (λj=>(z j:ℂ)) i≠0:=by
  intro he
  have hh:=eW (p.map (LC JU ℂ)) (λj=>(z j:ℂ)) i
  rw [he]at hh
  have hm:=rW (LC JU ℂ) p z
  change Kh (λj=>(z j:ℂ)) (p.map (LC JU ℂ))=(Kh z p:ℂ)at hm
  rw [hm]at hh
  simp only[Ur]at hh
  exact hz.pos.ne' (by exact_mod_cast hh.symm)
 intro w hw
 have hh:=hp.nd (λj=>(z j:ℂ)) (λ_=>by simp) i hs0 ((z i:ℂ)+w)
  (by simpa using hw)
 rw[gm]at hh
 unfold xX.cC
 rw [wG,eN]
 exact hh
lemma ml {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (i:I):(ray p z i).Splits:=
 eg _ (iY hp hz i)
lemma ug {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (i:I):0<=aM p z i:=by
 let g:=ray p z i
 have hg0:g.eval 0≠0:=by simpa[g,ql] using hz.pos.ne'
 have hg:g.Splits:=ml hp hz i
 have EM:∀x∈g.roots,x<0:=by
  intro x hx
  by_contra hx0
  have he:g.eval x=0:=(MF (by intro h0;simp[h0]at hg0)).mp hx
  have hp0:=(hz.update i (Lz hx0)).pos
  rw [<-eN]at hp0
  exact hp0.ne' he
 have he:aM p z i=g.derivative.eval 0/g.eval 0:=by
  simp[g,ja,ql,aM]
 rw[he,hg.eval_derivative_div_eval_of_ne_zero hg0]
 apply Multiset.sum_nonneg
 intro r hr
 obtain ⟨x,hx,rfl⟩:=Multiset.mem_map.mp hr
 exact LV Wx (by linarith[EM x hx])
lemma Stable.qz {p:Kc I ℂ} (hp:Stable p)
  (z:I ->ℂ) (hz:∀j,0<(z j).im) (i:I):
  (Kh z (Kk i p)/Kh z p).im<=0:=by
 have hs:∀w:ℂ,0<w.im ->(slice p z i).eval w≠0:=by
  intro w hw
  rw [gm]
  apply hp
  intro j
  by_cases hji:j=i
  ·subst j;simpa using hw
  ·simpa[Ku hji] using hz j
 have hh:=eF (hz i) hs
 rw [eh,eW]at hh
 rcases hh with hh| hh
 ·simp[hh]
 ·exact hh.le
lemma mE {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (i j:I) (w:ℂ) (hw:0<w.im):
  (xX.cC (ray (Kk i p) z j) w/xX.cC (ray p z j) w).im<=0:=by
 let P:=p.map (LC JU ℂ)
 let Z:JU ->I ->ℂ:=λt=>Kj (λk=>(z k:ℂ)+(t:ℂ)*Nm) j ((z j:ℂ)+w)
 have hZ:LD Z:=by
  apply Vb
  intro k
  by_cases hkj:k=j
  ·subst k;simp only[Z,Mr];fun_prop
  ·simp only[Z,Ku hkj];fun_prop
 have he (q:Kc I JU):
   xX.cC (ray q z j) w=Kh (Z 0) (q.map (LC JU ℂ)):=by
  unfold xX.cC
  rw [wG,eN]
  simp only[Z,PQ,OE,LZ]
  rfl
 have hD:Kh (Z 0) P≠0:=by
  exact (he p).symm▸iY hp hz j w hw
 have hA:=((Pg (Kk i P)).comp hZ).continuousAt (x:=0)
 have hB:=((Pg P).comp hZ).continuousAt (x:=0)
 have yF:=QW.continuousAt.tendsto.comp (hA.tendsto.div hB.tendsto hD)
 have heq:(Kh (Z 0) (Kk i P)/Kh (Z 0) P).im=
   (xX.cC (ray (Kk i p) z j) w/xX.cC (ray p z j) w).im:=by
  dsimp[P]
  rw [Qr,<-he,<-he]
 dsimp only[MZ]at yF
 rw [heq]at yF
 apply Vd (yF.mono_left (Nt (s:=Xu 0)))
 filter_upwards [Nb]with t ht
 apply hp.qz
 intro k
 by_cases hkj:k=j
 ·subst k;simpa only[Z,Mr,Sh,Pt,NY] using hw
 ·simpa only[Z,Ku hkj,Sh,Pt,Qy,
   Oe,Xm,Mq,Vt,Nk,NY,LZ,Set.mem_Ioi] using ht
lemma eu {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (i j:I):
  ∃s:JT JU,∃c:JU,∃d:JU ->JU,0<=c∧
   (∀x∈s,x<0∧0<d x)∧
   ∀t:JU,0<=t ->aM p (Kj z j (z j+t)) i=c+∑x∈s,d x/(t-x):=by
 have hb:ray p z j≠0:=by
  intro h0
  have hh:=hz.pos
  rw [<-ql p z j,h0,Ur]at hh
  exact Tz _ hh
 have hr:∀t:JU,0<=t ->(ray p z j).eval t≠0:=by
  intro t ht
  rw [eN]
  exact (hz.update j ht).pos.ne'
 obtain ⟨s,c,d,hc,hd,he⟩:=xX.lJ (ray (Kk i p) z j)
  (ray p z j) hb (ml hp hz j) hr (iY hp hz j)
  (mE hp hz i j) (λt ht=>by
   simpa only[eN,aM] using ug hp (hz.update j ht) i)
 refine ⟨s,c,d,hc,hd,?_⟩
 intro t ht
 simpa only[aM,eN] using he t ht
lemma jY {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (i j:I) {t:JU} (ht:0<=t):
  aM p (Kj z j (z j+t)) i<=aM p z i:=by
 obtain ⟨s,c,d,_,hd,he⟩:=eu hp hz i j
 have he0:=he 0 OZ
 simp only[LZ,Qp]at he0
 rw [he t ht,he0]
 apply Pb OZ
 apply Kq
 intro x hx
 exact SK (hd x hx).2.le (by linarith[(hd x hx).1]) (by linarith)
lemma jJ (z:I ->JU) (i:I) (t:JU):
  Kj z i (z i+t)=z+Ma i t:=by
 ext j
 by_cases hj:j=i
 ·subst j;simp
 ·simp[Ku hj,NV hj]
lemma uh [Kd I] {p:Kc I JU} (hp:bD p) {z s:I ->JU}
  (hz:ew p z) (hs:∀i,0<=s i) (i:I):aM p (z+s) i<=aM p z i:=by
 have hh:∀T:JT I,aM p (z+∑j∈T,Ma j (s j)) i<=aM p z i:=by
  intro T
  induction T using NM with
  | empty=>simp
  | @insert j T hj ih=>
   have hn:∀k,0<=(∑j∈T,Ma j (s j)) k:=by
    intro k
    rw [To]
    exact KW (λl _=>by by_cases hl:k=l;subst l;simp[hs];simp[NV hl])
   have hu:=jY hp (hz.add hn) i j (hs j)
   rw [jJ]at hu
   rw [Pk hj]
   simpa only[add_left_comm,Tw,RD] using hu.trans ih
 simpa only[Finset.univ_sum_single] using hh Ka
def cN (p:Kc I JU) (z:I ->JU) (i j:I):JU:=
 (Kh z (Kk j (Kk i p))*Kh z p-
  Kh z (Kk i p)*Kh z (Kk j p))/(Kh z p)^2
lemma lQ (p:Kc I JU) (z:I ->JU) (i j:I) {t:JU}
  (ht:Kh (Kj z j (z j+t)) p≠0):
  Rg (λu=>aM p (Kj z j (z j+u)) i)
   (cN p (Kj z j (z j+t)) i j) t:=by
 have hh:=((ray (Kk i p) z j).hasDerivAt t).div ((ray p z j).hasDerivAt t)
  (by simpa only[eN] using ht)
 convert hh using 1<;>first| rfl| (simp [eN,ja,aM,cN]<;>rfl)
lemma qK {x d t:JU} (hx:x<0) (hd:0<=d) (ht:0<=t):
  d/(t-x)+t*(d/(t-x)^2)<=d/(0-x):=by
 have hb:0<t-x:=by linarith
 calc
  d/(t-x)+t*(d/(t-x)^2)=d*(t-x+t)/(t-x)^2:=by field_simp
  _<=d/(0-x):=by
   rw[SU (Nw hb) (by linarith)]
   nlinarith [KO hd (LW t)]
lemma oS {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (i j:I) {t:JU} (ht:0<t):
  cN p (Kj z j (z j+t)) i j<=0∧
   aM p (Kj z j (z j+t)) i-t*cN p (Kj z j (z j+t)) i j<=aM p z i:=by
 obtain ⟨s,c,d,_,hd,he⟩:=eu hp hz i j
 have EY:Rg (λu:JU=>c+∑x∈s,d x/(u-x))
   (-(∑x∈s,d x/(t-x)^2)) t:=by
  have hh:∀x∈s,Rg (λu:JU=>d x/(u-x)) (-(d x/(t-x)^2)) t:=by
   intro x hx
   have hu:=(Tx t (d x)).div ((Vc t).sub_const x) (by linarith[(hd x hx).1]:t-x≠0)
   convert hu using 1<;>first| rfl| simp[VR]
  simpa only[Finset.sum_neg_distrib] using
   (HasDerivAt.fun_sum hh).const_add c
 have GY:Rg (λu=>aM p (Kj z j (z j+u)) i)
   (-(∑x∈s,d x/(t-x)^2)) t:=by
  apply EY.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht]with u hu
  exact he u hu.le
 have GR:=(lQ p z i j (hz.update j ht.le).pos.ne').unique GY
 rw [GR]
 constructor
 ·exact neg_nonpos.mpr (KW (λx hx=>LV (hd x hx).2.le (LW _)))
 ·have he0:=he 0 OZ
  simp only[LZ,Qp]at he0
  rw [he t ht.le,he0,mul_neg,sub_neg_eq_add,Tw,Lh,<-KP]
  exact Pb OZ (Kq (λx hx=>qK (hd x hx).1 (hd x hx).2.le ht.le))
lemma nr {R:Type uR6} [Me R] (p:Kc I R) (i j:I):
  Kk i (Kk j p)=Kk j (Kk i p):=by
 by_cases hij:i=j
 ·subst j;rfl
 induction p using KB with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>
  by_cases hki:k=i
  ·subst k
   simp [NZ,hij,hp,RD]
  ·by_cases hkj:k=j
   ·subst k
    simp [NZ,Nv hij,hp,RD]
   ·simp[NZ,hki,hkj,hp]
omit [JV I]in
lemma bD.lx {p:Kc I JU} (hp:bD p) (j:I):
  bD (p-Kk j p):=by
 classical
 simpa only[bD,Oj,Qr] using Stable.lx hp j
omit [JV I]in
lemma sU {p:Kc I JU} {w:I ->JU}
  (hw:Kh w p≠0) (j:I):
  Kh w (p-Kk j p)=Kh w p*(1-aM p w j):=by
 simp only[Oj,aM]
 field_simp
lemma pR {p:Kc I JU} {w:I ->JU}
  (hw:Kh w p≠0) (i j:I) (hj:1-aM p w j≠0):
  aM (p-Kk j p) w i=
   aM p w i-cN p w i j/(1-aM p w j):=by
 have hne:Kh w p-Kh w (Kk j p)≠0:=by
  intro he
  have he':=Ww.mp he
  apply hj
  simp [aM,<-he',hw]
 simp only[aM,cN,Oj,nr p i j]
 field_simp
 ring
lemma vt [Kd I] {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) (j:I) {δ:JU} (hδ:0<δ) (hh:aM p z j+1/δ<=1):
  ew (p-Kk j p) (Kj z j (z j+δ))∧
   ∀i,aM (p-Kk j p) (Kj z j (z j+δ)) i<=aM p z i:=by
 have hzq:ew (p-Kk j p) z:=by
  intro s hs
  rw [sU (hz.add hs).pos.ne']
  apply Ow (hz.add hs).pos
  have hm:=uh hp hz hs j
  have xB:=one_div_pos.mpr hδ
  linarith
 refine ⟨hzq.update j hδ.le,λi=>?_⟩
 let w:=Kj z j (z j+δ)
 have hw:=(hz.update j hδ.le).pos
 have hm:1/δ<=1-aM p w j:=by
  have hu:=jY hp hz j j hδ.le
  change aM p w j<=_ at hu
  linarith
 have xB:0<1-aM p w j:=Lm (one_div_pos.mpr hδ) hm
 obtain ⟨hf,ht⟩:=oS hp hz i j hδ
 change cN p w i j<=0 at hf
 change aM p w i-δ*cN p w i j<=aM p z i at ht
 rw [pR hw.ne' i j xB.ne']
 apply Sv _ ht
 change aM p w i-cN p w i j/(1-aM p w j)<=aM p w i-δ*cN p w i j
 apply sub_le_sub_left
 rw [Li xB]
 have he:1<=δ*(1-aM p w j):=by
  simpa only[LQ] using (KS hδ).mp hm
 have hm':=mul_le_mul_of_nonpos_left he hf
 nlinarith
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR
open Matrix Polynomial Finset
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} [JV I] [Kd I] [Kd D] [JV D] [Me R]
def bt (M:Ke D D R) (A:I ->Ke D D R):Kc I R:=
 (M.map Kg+∑i,(Kt i:Kc I R)•(A i).map Kg).det
def fx (j:I):Kc I R→+*Kc I R:=
 NC Kg (Kj Kt j 0)
def fy (j:I) (p:Kc I R):Kc I R:=
 fx j (p-Kk j p)
def view (j:I):Kc I R→+*(Kc I R)[X]:=
 NC (Kx.comp Kg)
  (Kj (λi=>Kx (Kt i)) j Ql)
omit [Kd I] [Kd D] [JV D]in
@[simp] lemma xe (j:I) (r:R):view j (Kg r)=Kx (Kg r):=by
 simp[view]
omit [Kd I] [Kd D] [JV D]in
@[simp] lemma xd (j i:I):view (R:=R) j (Kt i)=
  if i=j then Ql else Kx (Kt i):=by
 simp[view,Ue]
omit [Kd I] [Kd D] [JV D]in
@[simp] lemma xj (j:I) (r:R):fx j (Kg r)=Kg r:=by
 simp[fx]
omit [Kd I] [Kd D] [JV D]in
@[simp] lemma xi (j i:I):fx (R:=R) j (Kt i)=
  if i=j then 0 else Kt i:=by
 simp[fx,Ue]
omit [Kd I] [Kd D] [JV D]in
lemma sw (j:I) (p:Kc I R):
  (view j p).derivative=view j (Kk j p):=by
 induction p using KB with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p i hp=>
  rw[Ov,Mz,Mp,QO,Ov,Ov,hp]
  by_cases hi:i=j
  ·subst i;simp
  ·simp[hi]
omit [Kd I] [Kd D] [JV D]in
lemma vv (j:I) (p:Kc I R):
  (view j p).eval 0=fx j p:=by
 induction p using KB with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p i hp=>
  by_cases hi:i=j
  ·subst i;simp
  ·simp[hi,hp]
omit [Kd I] [Kd D] [JV D]in
lemma tn (j:I) (p:Kc I R):
  fy j p=(view j p).coeff 0-(view j p).coeff 1:=by
 rw[fy,Oj,<-vv,<-vv,<-sw]
 simp [<-OF,coeff_derivative]
omit [Kd D] [JV D]in
lemma pU (j:I) (c:R) (a:I ->R):
  view j (Kg c+∑i,Kt i*Kg (a i))=
  Kx (Kg c+∑i∈Ka.erase j,Kt i*Kg (a i))+
   Ql*Kx (Kg (a j)):=by
 simp only[QO,ND,Ov,xe,xd]
 rw[<-Ru Ka
  (λi=>(if i=j then Ql else Kx (Kt i))*Kx (Kg (a i))) (Ki j)]
 simp only[ite_true]
 have hh:∑i∈Ka.erase j,
   (if i=j then Ql else Kx (Kt i))*Kx (Kg (a i))=
   ∑i∈Ka.erase j,Kx (Kt i)*Kx (Kg (a i)):=by
  apply Ks rfl
  intro i hi
  rw [NK (LF.mp hi).1]
 rw[hh]
 abel
omit [Kd D] [JV D]in
lemma sy (j:I) (M:Ke D D R) (A:I ->Ke D D R):
  (M.map Kg+∑i,(Kt i:Kc I R)•
   (A i).map Kg).map (view j)=
   (M.map Kg+∑i∈Ka.erase j,
    (Kt i:Kc I R)•(A i).map Kg).map Kx+
    (Ql:(Kc I R)[X])•((A j).map Kg).map Kx:=by
 apply Mi
 intro a b
 simp only[KZ,Np,KV,KX,KL]
 exact pU j (M a b) (λi=>A i a b)
lemma sx (j:I) (M:Ke D D R) (A:I ->Ke D D R):
  view j (bt M A)=
   ((M.map Kg+∑i∈Ka.erase j,
    (Kt i:Kc I R)•(A i).map Kg).map Kx+
    (Ql:(Kc I R)[X])•((A j).map Kg).map Kx).det:=by
 unfold bt
 rw [(view j).map_det]
 exact KD Lk (sy j M A)
lemma iw (j:I) (M:Ke D D R) (A:I ->Ke D D R):
  fy j (bt M A)=
   (M.map Kg+∑i∈Ka.erase j,
    (Kt i:Kc I R)•(A i).map Kg).det-
   dk (M.map Kg+∑i∈Ka.erase j,
    (Kt i:Kc I R)•(A i).map Kg) ((A j).map Kg):=by
 rw[tn,sx,iL]
 congr 1
 rw[OF,show WB (0:Kc I R)=NN 0 from rfl,
  (NN (0:Kc I R)).map_det]
 congr 1
 apply Mi
 intro a b
 simp
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR
open Matrix Polynomial Finset
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} [JV I] [Kd I] [Kd D] [JV D] [Me R]
def aQ (xt:OB I):Kc I R→ₗ[R] Kc I R:=
 xt.foldr (λj f=>f.comp (TK-(Kk j).toLinearMap)) TK
omit [Kd I] [Kd D] [JV D]in
omit [JV I]in
@[simp] lemma sW (p:Kc I R):aQ [] p=p:=rfl
omit [Kd I] [Kd D] [JV D]in
omit [JV I]in
@[simp] lemma cJ (j:I) (xt:OB I) (p:Kc I R):
 aQ (j::xt) p=aQ xt (p-Kk j p):=rfl
omit [Kd I] [Kd D] [JV D]in
omit [JV I]in
lemma jU (xt:OB I) (p:Kc I R):
  aQ xt p=xt.foldl (λq j=>q-Kk j q) p:=by
 induction xt generalizing p with
 | nil=>rfl
 | cons j xt ih=>exact ih _
omit [Kd I] [Kd D] [JV D]in
lemma rY {s t:OB I} (h:s.Perm t) (p:Kc I R):
  aQ s p=aQ t p:=by
 induction h generalizing p with
 | nil=>rfl
 | cons j h ih=>simpa only[cJ] using ih _
 | swap i j s=>
  simp only[cJ]
  apply KD (aQ s)
  simp only[Oj]
  rw [nr p i j]
  abel
 | trans h₁ h₂ FD FB=>exact (FD p).trans (FB p)
omit [Kd I] [Kd D] [JV D]in
lemma qM (j:I) (p:Kc I R):
  Kh (λ_=>0) (fx j p)=Kh (λ_=>0) p:=by
 induction p using KB with
 | C r=>simp
 | add p q hp hq=>simpa only[QO] using PF (·+·) hp hq
 | mul_X p i hp=>
  by_cases hi:i=j
  ·subst i;simp
  ·simp[hi]
omit [Kd I] [Kd D] [JV D]in
lemma tl {j i:I} (h:i≠j) (p:Kc I R):
  fx j (Kk i p)=Kk i (fx j p):=by
 induction p using KB with
 | C r=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>
  by_cases hk:k=j
  ·subst k;simp[Nv h]
  ·by_cases hki:k=i
   ·subst k;simp[h,hp]
   ·simp[hk,hki,hp]
omit [Kd I] [Kd D] [JV D]in
lemma oF (j:I) (xt:OB I) (h:j∉xt) (p:Kc I R):
  aQ xt (fx j p)=fx j (aQ xt p):=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>
  have hi:i≠j:=λhe=>h (by simp[he])
  have hj:j∉xt:=λhj=>h (Uk _ hj)
  simp only[cJ]
  rw [<-tl hi,<-Oj,ih hj]
omit [Kd I] [Kd D] [JV D]in
lemma ep (j:I) (xt:OB I) (h:j∉xt) (p:Kc I R):
  Kh (λ_=>0) (aQ (j::xt) p)=
   Kh (λ_=>0) (aQ xt (fy j p)):=by
 rw[cJ,fy,oF j xt h,qM]
def bA (xt:OB I) (M:Ke D D R) (A:I ->Ke D D R):R:=
 Kh (λ_=>0) (aQ xt (bt M A))
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR uO uO2 uO3
open Matrix Polynomial Finset
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} [JV I] [Kd I] [Kd D] [JV D] [Me R]
lemma su (j:I) (M B:Ke D D R) (A:I ->Ke D D R):
  fy j (bt M (Kj A j B))=
   (M.map (Kg:R→+*Kc I R)+∑i∈Ka.erase j,
    (Kt i:Kc I R)•(A i).map (Kg:R→+*Kc I R)).det-
   dk (M.map (Kg:R→+*Kc I R)+∑i∈Ka.erase j,
    (Kt i:Kc I R)•(A i).map (Kg:R→+*Kc I R)) (B.map (Kg:R→+*Kc I R)):=by
 rw[iw,Mr]
 have hh:∑i∈Ka.erase j,(Kt i:Kc I R)•
   ((Kj A j B) i).map (Kg:R→+*Kc I R)=
   ∑i∈Ka.erase j,(Kt i:Kc I R)•(A i).map (Kg:R→+*Kc I R):=by
  apply Ks rfl
  intro i hi
  rw [Ku (LF.mp hi).1]
 rw[hh]
omit [JV I] [Kd I] [Kd D] [JV D]in
lemma sR {O:Type uO} [Kd O] (w:O ->R) (B:O ->Ke D D R):
  (∑o,w o•B o).map (Kg:R→+*Kc I R)=
   ∑o,(Kg (w o):Kc I R)•(B o).map (Kg:R→+*Kc I R):=by
 apply Mi
 intro a b
 simp [KZ,KV,KX]
lemma sv {O:Type uO2} [Kd O] (j:I) (M:Ke D D R)
  (A:I ->Ke D D R) (w:O ->R) (B:O ->Ke D D R) (hw:∑o,w o=1):
  fy j (bt M (Kj A j (∑o,w o•B o)))=
   ∑o,w o•fy j (bt M (Kj A j (B o))):=by
 simp only[su]
 let N:=M.map (Kg:R→+*Kc I R)+∑i∈Ka.erase j,
  (Kt i:Kc I R)•(A i).map (Kg:R→+*Kc I R)
 change N.det-dk N ((∑o,w o•B o).map (Kg:R→+*Kc I R))=
  ∑o,w o•(N.det-dk N ((B o).map (Kg:R→+*Kc I R)))
 rw[sR,ND]
 simp only[QP,XD,Lf,<-RP,hw,QR]
 congr 1
 apply Ks rfl
 intro o _
 exact UQ
lemma mM {O:Type uO3} [Kd O] (j:I) (xt:OB I) (hj:j∉xt)
  (M:Ke D D R) (A:I ->Ke D D R) (w:O ->R) (B:O ->Ke D D R)
  (hw:∑o,w o=1):
  bA (j::xt) M (Kj A j (∑o,w o•B o))=
   ∑o,w o*bA (j::xt) M (Kj A j (B o)):=by
 simp only[bA,ep j xt hj]
 rw [sv j M A w B hw,ND,ND]
 apply Ks rfl
 intro o _
 rw [QP]
 simp only[<-UQ,Ov,RQ]
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR
open Matrix Polynomial Finset
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} [JV I] [Kd I] [Kd D] [JV D] [Me R]
lemma sX (M:Ke D D R) (u v:D ->R):
  (M-JZ u v).det=M.det-dk M (JZ u v):=by
 simpa only[Matrix.neg_vecMulVec,WW,map_neg] using sY M (-u) v
omit [Kd D] [JV D]in
lemma lu (A:I ->Ke D D R) (j:I):
  ∑i,(Kt i:Kc I R)•((Kj A j 0) i).map (Kg:R→+*Kc I R)=
  ∑i∈Ka.erase j,(Kt i:Kc I R)•(A i).map (Kg:R→+*Kc I R):=by
 rw[<-Ru Ka _ (Ki j)]
 simp only[Mr,Matrix.map_zero,TA,smul_zero,NY]
 apply Ks rfl
 intro i hi
 rw [Ku (LF.mp hi).1]
lemma ri (M:Ke D D R) (A:I ->Ke D D R) (j:I)
  (u v:D ->R) (h:A j=JZ u v):
  fy j (bt M A)=bt (M-A j) (Kj A j 0):=by
 rw[iw,bt,lu]
 have hm:(A j).map (Kg:R→+*Kc I R)=
   JZ (λa=>Kg (u a)) (λa=>Kg (v a)):=by
  rw[h]
  apply Mi
  intro a b
  simp [JZ,KZ]
 rw[hm,<-sX]
 apply KD Lk
 rw [<-hm]
 apply Mi
 intro a b
 simp only[VY,KZ,Np,Oj]
 abel
omit [JV I]in
lemma tk (M:Ke D D R) (A:I ->Ke D D R) (z:I ->R):
  Kh z (bt M A)=(M+∑i,z i•A i).det:=by
 unfold bt
 rw [(Kh z).map_det]
 apply KD Lk
 apply Mi
 intro a b
 change Kh z ((M.map (Kg:R→+*Kc I R)+∑i,
  (Kt i:Kc I R)•(A i).map (Kg:R→+*Kc I R)) a b)=_
 simp[KZ,Np,KV,KX]
omit [JV I]in
lemma uQ (M:Ke D D R) (A:I ->Ke D D R):bA [] M A=M.det:=by
 rw[bA,sW,tk]
 simp
lemma qw (xt:OB I) (hd:xt.Nodup) (M:Ke D D R)
  (A:I ->Ke D D R) (hA:∀i∈xt,∃u v,A i=JZ u v):
  bA xt M A=(M-(xt.map A).sum).det:=by
 induction xt generalizing M A with
 | nil=>simp[uQ]
 | cons j xt ih=>
  have hj:j∉xt:=(Ua.mp hd).1
  obtain ⟨u,v,hjv⟩:=hA j (List.mem_cons_self)
  have he:bA (j::xt) M A=bA xt (M-A j) (Kj A j 0):=by
   rw[bA,ep j xt hj,ri M A j u v hjv]
   rfl
  rw[he,ih (Ua.mp hd).2]
  ·have hu:xt.map (Kj A j 0)=xt.map A:=by
    apply List.map_congr_left
    intro i hi
    exact Ku (show i≠j from λhe=>hj (he▸hi)) _ _
   rw[hu,UY,WZ]
   apply KD Lk
   abel
  ·intro i hi
   rw [Ku (show i≠j from λhe=>hj (he▸hi))]
   exact hA i (Uk _ hi)
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR uS
open Polynomial Finset Matrix
open scoped MatrixOrder ComplexOrder
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} [JV I] [Kd I] [Kd D] [JV D]
def dW [Me R] (A:I ->Ke D D R):Kc I R:=
 Lk (λa b=>∑i,Kt i*Kg (A i a b))
omit [JV I]in
lemma nq [Me R] (A:I ->Ke D D R) (z:I ->R):
  Kh z (dW A)=(∑i,z i•A i).det:=by
 let M:Ke D D (Kc I R):=λa b=>∑i,Kt i*Kg (A i a b)
 change (Kh z) M.det=_
 rw [(Kh z).map_det M]
 congr 1
 ext a b
 change (Kh z) (∑i,Kt i*Kg (A i a b))=_
 simp [KV,KX]
omit [JV I]in
lemma tG {S:Type uS} [Me R] [Me S] (f:R→+*S) (A:I ->Ke D D R):
  (dW A).map f=dW (λi=>(A i).map f):=by
 let M:Ke D D (Kc I R):=λa b=>∑i,Kt i*Kg (A i a b)
 change (Rh f) M.det=_
 rw [(Rh f).map_det M]
 unfold dW
 congr 1
 apply Mi
 intro a b
 change (Rh f) (∑i,Kt i*Kg (A i a b))=_
 simp [KZ]
lemma fe {A:Ke D D JU} (hA:A.PosSemidef):
  (A.map (LC JU ℂ)).PosSemidef:=by
 let S:=Ky A
 have hS:S.IsHermitian:=(Md A).posSemidef.isHermitian
 have he:Sᴴ*S=A:=by rw[hS.eq];exact Mb A hA.nonneg
 rw [<-he]
 have hm:(Sᴴ*S).map (LC JU ℂ)=(S.map (LC JU ℂ))ᴴ*S.map (LC JU ℂ):=by
  rw[Matrix.map_mul]
  congr 1
  ext i j
  simp
 rw[hm]
 exact My _
omit [JV I]in
lemma pq (A:I ->Ke D D JU) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1):bD (dW A):=by
 unfold bD
 rw [tG]
 apply eU _ (λi=>fe (hA i))
 have he:∑i,(A i).map (LC JU ℂ)=(1:Ke D D ℂ):=by
  ext a b
  simp only[KV,KZ]
  rw [<-ND]
  rw [<-KV,hsum]
  simp [Tr]
 rw[he]
 exact NB
omit [JV I]in
lemma vF (A:I ->Ke D D JU) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1) {t:JU} (ht:0<t):ew (dW A) (λ_=>t):=by
 intro s hs
 rw [nq]
 have he:∑i,((λ_:I=>t)+s) i•A i=t•(1:Ke D D JU)+∑i,s i•A i:=by
  simp only[RV,VK,KP,<-OI,hsum]
 rw[he]
 exact ((NB.smul ht).add_posSemidef
  (Lg _ (λi _=>(hA i).smul (hs i)))).det_pos
omit [Kd D] [JV D]in
lemma sG [Me R] (A:I ->Ke D D R) (z:I ->R) (j:I) (u:R):
  ∑i,(Kj z j (z j+u)) i•A i=(∑i,z i•A i)+u•A j:=by
 classical
 have he:Kj z j (z j+u)=z+Ma j u:=by
  ext i
  by_cases hi:i=j
  ·subst i;simp
  ·simp[Ku hi,NV hi]
 rw[he]
 simp only[RV,VK,KP]
 congr 1
 rw [QV j]
 ·simp
 ·intro i _ hi;simp[NV hi]
 ·simp
lemma ou (A:I ->Ke D D JU) (hsum:∑i,A i=1) (j:I) (t:JU):
  ray (dW A) (λ_=>t) j=((Kx t:JU[X])•(1:Ke D D JU[X])+(Ql:JU[X])•(A j).map Kx).det:=by
 apply Polynomial.funext
 intro u
 rw [eN,nq,sG,<-OI,hsum]
 rw [show WB u=NN u from rfl,(NN u).map_det]
 congr 1
 ext a b
 simp [Np,KX,KL,Tr,apply_ite]
 ring
lemma qm (A:I ->Ke D D JU) (hsum:∑i,A i=1) (j:I) {t:JU} (ht:t≠0):
  ray (dW A) (λ_=>t) j=Kx (t^(Kl D))*(1+(Ql:JU[X])•((t⁻¹)•A j).map Kx).det:=by
 rw[ou A hsum]
 have he:(Kx t:JU[X])•(1:Ke D D JU[X])+(Ql:JU[X])•(A j).map Kx=
   (Kx t:JU[X])•(1+(Ql:JU[X])•((t⁻¹)•A j).map Kx):=by
  ext a b
  simp only[Np,KX,KZ,KL,Ov]
  rw [TU]
  congr 1
  rw [<-Lq,<-Lq,LQ (Kx t) Ql,Lq Ql,<-Ov,mul_inv_cancel₀ ht,map_one,Mq]
 rw[he,Wy,map_pow]
lemma tH (A:I ->Ke D D JU) (hsum:∑i,A i=1) (j:I) {t:JU} (ht:t≠0):
  aM (dW A) (λ_=>t) j=(A j).trace/t:=by
 have yw:Kh (λ_=>t) (Kk j (dW A))=
   t^(Kl D)*((t⁻¹)•A j).trace:=by
  rw[<-ql,<-ja,qm A hsum j ht,Mz]
  simp only[Polynomial.derivative_C,OE,NY,TE,Tl,
   Matrix.derivative_det_one_add_X_smul]
 have EZ:Kh (λ_=>t) (dW A)=t^(Kl D):=by
  rw[nq,<-OI,hsum,Wy,Matrix.det_one,Mq]
 rw[aM,yw,EZ,Ob]
 simp only[KL]
 field_simp
def bF (xt:OB I) (p:Kc I JU):Kc I JU:=
 xt.foldl (λq j=>q-Kk j q) p
def dB (xt:OB I) (δ:JU):I ->JU:=
 (xt.map (λj=>Ma j δ)).sum
omit [Kd I]in
lemma rz (j:I) (xt:OB I) (δ:JU):
  dB (j::xt) δ=Ma j δ+dB xt δ:=by
 simp[dB]
lemma oz {p:Kc I JU} (hp:bD p) {z:I ->JU}
  (hz:ew p z) {δ φ:JU} (hδ:0<δ) (hφ:φ+1/δ<=1)
  (hb:∀i,aM p z i<=φ) (xt:OB I):
  ew (bF xt p) (z+dB xt δ)∧
   ∀i,aM (bF xt p) (z+dB xt δ) i<=φ:=by
 induction xt generalizing p z with
 | nil=>simpa[bF,dB] using And.intro hz hb
 | cons j xt ih=>
  obtain ⟨hw,hb'⟩:=vt hp hz j hδ (by linarith[hb j])
  have hh:=ih (hp.lx j) hw (λi=>(hb' i).trans (hb i))
  simpa only[bF,List.foldl_cons,rz,jJ,Tw] using hh
lemma ry (δ:JU):dB (Ka.toList:OB I) δ=λ_=>δ:=by
 ext i
 simp [dB,To,NJ]
lemma sI (A:I ->Ke D D JU) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1) {ε:JU} (hε:0<ε) (htr:∀i,(A i).trace<=ε):
  ew (bF Ka.toList (dW A)) (λ_=>(1+Kw ε)^2):=by
 let t:=ε+Kw ε
 let δ:=1+Kw ε
 have ht:0<t:=Tg hε (Mw _)
 have hδ:0<δ:=Tg Qu (Mw _)
 have hid:ε/t+1/δ=1:=by
  have hsq:=Mk hε.le
  dsimp [t,δ]at*
  field_simp
  nlinarith
 have hb:∀i,aM (dW A) (λ_=>t) i<=ε/t:=by
  intro i
  rw [tH A hsum i ht.ne']
  exact LU (htr i) ht.le
 have hh:=(oz (pq A hA hsum) (vF A hA hsum ht)
  hδ hid.le hb (Ka.toList:OB I)).1
 rw[ry]at hh
 have he:(λ_:I=>t)+(λ_=>δ)=λ_=>(1+Kw ε)^2:=by
  ext i
  simp only[RV]
  dsimp [t,δ]
  nlinarith [Mk hε.le]
 rwa[he]at hh
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR uS
open Matrix Polynomial Finset
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} {S:Type uS} [JV I] [Kd I] [Kd D] [JV D]
 [Me R] [Me S]
def bQ:Kc (QG I) R→+*Kc I R[X]:=
 NC (Kg.comp Kx)
  (λo=>o.elim (Kg Ql) Kt)
def fB:Kc (QG I) R→+*R[X]:=
 NC Kx (λo=>o.elim Ql (λ_=>0))
omit [Kd I] [Kd D] [JV D] [JV I]in
@[simp] lemma wW (r:R):bQ (I:=I) (Kg r)=
 Kg (Kx r):=by simp[bQ]
omit [Kd I] [Kd D] [JV D] [JV I]in
@[simp] lemma ua (i:QG I):bQ (R:=R) (Kt i)=
 i.elim (Kg Ql) Kt:=by simp[bQ]
omit [Kd I] [Kd D] [JV D] [JV I]in
@[simp] lemma xf (r:R):fB (I:=I) (Kg r)=Kx r:=by
 simp[fB]
omit [Kd I] [Kd D] [JV D] [JV I]in
@[simp] lemma wt (i:QG I):fB (R:=R) (Kt i)=
 i.elim Ql (λ_=>0):=by simp[fB]
omit [Kd I] [Kd D] [JV D]in
lemma oM (i:I) (p:Kc (QG I) R):
  bQ (Kk (some i) p)=Kk i (bQ p):=by
 induction p using KB with
 | C r=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>
  rw[Mp,QO,Ov,Ov,Ov,Mp,hp]
  cases k with
  | none=>simp
  | some k=>by_cases hk:k=i<;>simp[hk]
omit [Kd I] [Kd D] [JV D]in
lemma ku (xt:OB I) (p:Kc (QG I) R):
  bQ (aQ (xt.map some) p)=aQ xt (bQ p):=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>
  simp only[UY,cJ,ih,Oj,oM]
omit [Kd I] [Kd D] [JV D] [JV I]in
lemma lV (p:Kc (QG I) R):
  Kh (λ_=>0) (bQ p)=fB p:=by
 induction p using KB with
 | C r=>simp
 | add p q hp hq=>simpa only[QO] using PF (·+·) hp hq
 | mul_X p k hp=>
  cases k<;>simp only[Ov,ua,wt,Wq,
   RQ,UR,Nk,hp]
omit [Kd I] [Kd D] [JV D] [JV I]in
lemma pX (f:R→+*S) (p:Kc (QG I) R):
  fB (p.map f)=(fB p).map f:=by
 induction p using KB with
 | C r=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>cases k<;>simp[hp]
omit [Kd I] [Kd D] [JV D] [JV I]in
lemma iq (f:R→+*S) (xt:OB I) (p:Kc I R):
  aQ xt (p.map f)=(aQ xt p).map f:=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>
  simp only[cJ,Qr,<-Oj,ih]
omit [Kd I] [Kd D] [JV D]in
lemma jK (p:Kc (QG I) ℂ):
  fB p=slice p (λ_=>0) Qk:=by
 change PC Kx (λo:QG I=>o.elim Ql (λ_=>0)) p=_
 unfold slice
 apply KD (λz=>PC Kx z p)
 funext i
 cases i<;>simp
end Thin.MSS
end OAI
namespace OAI
universe uα uι BP DZ
open Polynomial Finset Set
open scoped Topology
namespace Thin.MSS.zv
lemma oN (s:WR JU) (hs:∀r∈s,r<0):
  (∀k,0<=((s.map (λr=>(Ql-Kx r:JU[X]))).prod).coeff k)∧
   ∀k≤ s.card,0<((s.map (λr=>(Ql-Kx r:JU[X]))).prod).coeff k:=by
 induction s using Rb with
 | empty=>
  simp only[VC,Multiset.prod_zero,Multiset.card_zero]
  constructor
  ·intro k;simp only[coeff_one];split_ifs<;>norm_num
  ·intro k hk
   have:k=0:=by omega
   subst k
   simp
 | @cons r s ih=>
  have hr:r<0:=hs r (Multiset.mem_cons_self _ _)
  obtain ⟨hn,hp⟩:=ih (λa ha=>hs a (Multiset.mem_cons_of_mem ha))
  simp only[QF,Vk,Vj]
  constructor
  ·intro k
   cases k with
   | zero=>simpa only[Xz,Wd,coeff_X_mul_zero,Up,zero_sub,neg_mul] using KO (neg_nonneg.mpr hr.le) (hn 0)
   | succ k=>
    simp only[Xz,Wd,coeff_X_mul,Up]
    exact Mj.mpr (Sv (Rl hr.le (hn _)) (hn _))
  ·intro k hk
   cases k with
   | zero=>simpa only[Xz,Wd,coeff_X_mul_zero,Up,zero_sub,neg_mul] using Ow (XH.mpr hr) (hp 0 (Wp _))
   | succ k=>
    simp only[Xz,Wd,coeff_X_mul,Up]
    exact PO.mpr (MW (Rl hr.le (hn _)) (hp k (by omega)))
lemma cs {p:JU[X]} (hm:p.Monic) (hs:p.Splits)
  (hr:∀r∈p.roots,r<0):∀k≤p.natDegree,0<p.coeff k:=by
 have hh:=(oN p.roots hr).2
 rw [<-hs.eq_prod_roots_of_monic hm]at hh
 simpa only[<-hs.natDegree_eq_card_roots] using hh
lemma eQ {p:JU[X]} (hp:∀k,0<=p.coeff k) (h0:0<p.coeff 0)
  {x:JU} (hx:0<=x):0<p.eval x:=by
 rw[Polynomial.eval_eq_sum]
 apply Lm h0
 have hm:0∈p.support:=Polynomial.mem_support_iff.mpr h0.ne'
 simpa only[Polynomial.sum,pow_zero,Mq] using Rw
  (λk _=>KO (hp k) (Sx hx k)) hm
lemma oO {p:JU[X]} (hm:p.Monic) (hs:p.Splits)
  (hp:∀k,0<=p.coeff k) (h0:0<p.coeff 0):
  ∀k≤p.natDegree,0<p.coeff k:=by
 apply cs hm hs
 intro r hr
 by_contra hh
 exact (eQ hp h0 (Lz hh)).ne'
  ((MF hm.ne_zero).mp hr)
lemma ow {α:Type uα} [TopologicalSpace α] [VJ α]
  (p:α ->JU[X]) (d:ℕ) (hc:∀k,LD (λt=>(p t).coeff k))
  (hm:∀t,(p t).Monic) (hs:∀t,(p t).Splits) (hd:∀t,(p t).natDegree=d)
  (h0:∀t,0<(p t).coeff 0) {a:α} (ha:∀k≤d,0<(p a).coeff k):
  ∀t k,k<=d ->0<(p t).coeff k:=by
 let C:PE α:={t| ∀k≤d,0<=(p t).coeff k}
 let G:PE α:={t| ∀k≤d,0<(p t).coeff k}
 have he:C=G:=by
  ext t
  constructor
  ·intro ht k hk
   have hp:∀k,0<=(p t).coeff k:=by
    intro k
    by_cases hk':k<=d
    ·exact ht k hk'
    ·rw[Qd (by rw[hd];omega)]
   exact oO (hm t) (hs t) hp (h0 t) k (by rwa[hd])
  ·exact λht k hk=>(ht k hk).le
 have hC:VA C:=by
  have hh:C=⋂k:Kf (d+1),{t| 0<=(p t).coeff k}:=by
   ext t
   simp only[C,SR,Uu]
   exact ⟨λh k=>h k (by omega),λh k hk=>h ⟨k,by omega⟩⟩
  rw[hh]
  exact Ph (λk=>Uy La (hc k))
 have hG:IsOpen G:=by
  have hh:G=⋂k:Kf (d+1),{t| 0<(p t).coeff k}:=by
   ext t
   simp only[G,SR,Uu]
   exact ⟨λh k=>h k (by omega),λh k hk=>h ⟨k,by omega⟩⟩
  rw[hh]
  exact Ty (λk=>isOpen_lt La (hc k))
 have heq:G=XA:=(IsClopen.eq_univ ⟨he▸hC,hG⟩ ⟨a,ha⟩)
 intro t
 have ht:t∈G:=heq.symm▸RX t
 exact ht
lemma oX {p q:JU[X]} {d:ℕ}
  (hp:p.IsMonicOfDegree d) (hq:q.IsMonicOfDegree d) (t:JU):
  ((1-t)•p+t•q).IsMonicOfDegree d:=by
 rw[isMonicOfDegree_iff]
 constructor
 ·exact natDegree_add_le_of_degree_le
   ((SO _ _).trans hp.natDegree_eq.le)
   ((SO _ _).trans hq.natDegree_eq.le)
 ·rw[UD,TO,TO]
  have hp':p.coeff d=1:=hp.natDegree_eq▸hp.monic.coeff_natDegree
  have hq':q.coeff d=1:=hq.natDegree_eq▸hq.monic.coeff_natDegree
  simp only[hp',hq',KL,Mq]
  ring
lemma lO {p q:JU[X]} {d:ℕ}
    (hp:p.IsMonicOfDegree d) (hq:q.IsMonicOfDegree d)
    (hs:∀t∈Oi (0:JU) 1,((1-t)•p+t•q).Splits)
    (hr:∀r∈p.roots,r<0) (h0p:0<p.coeff 0) (h0q:0<q.coeff 0):
    ∀r∈q.roots,r<0:=by
  let:VJ (Oi (0:JU) 1):=Subtype.preconnectedSpace isPreconnected_Icc
  let f:Oi (0:JU) 1 ->JU[X]:=λt=>(1-t.val)•p+t.val•q
  have hh:=ow f d
    (λk=>by
      simp only[f,UD,TO,KL]
      fun_prop)
    (λt=>(oX hp hq t).monic)
    (λt=>hs t t.property)
    (λt=>(oX hp hq t).natDegree_eq)
    (λt=>by
      simp only[f,UD,TO,KL]
      have ht:=t.property
      have hh:0<(1-t.val)*p.coeff 0+t.val*q.coeff 0:=by
        by_cases ht0:t.val=0
        ·simp[ht0,h0p]
        ·exact Tf (KO (Mj.mpr ht.2) h0p.le)
            (Ow (MX ht.1 (Nv ht0)) h0q)
      exact hh)
    (a:=⟨0,by simp⟩)
    (by
      simpa only[f,RG,QR,UI,LZ,hp.natDegree_eq] using
        cs hp.monic (by simpa using hs 0 (by simp)) hr)
  have zX:∀k≤d,0<q.coeff k:=by
    simpa only[f,TC,UI,QR,NY] using hh ⟨1,by simp⟩
  intro r hrq
  by_contra hnr
  have hn:∀k,0<=q.coeff k:=by
    intro k
    by_cases hk:k<=d
    ·exact (zX k hk).le
    ·rw[Qd (by rw[hq.natDegree_eq];omega)]
  exact (eQ hn h0q (Lz hnr)).ne'
    ((MF hq.ne_zero).mp hrq)
lemma gU {p:JU[X]} (hp:p≠0) (x r:JU):
  r∈(p.comp (Ql+Kx x)).roots↔r+x∈p.roots:=by
 rw[MF (comp_X_add_C_ne_zero_iff.mpr hp),MF hp]
 simp [IsRoot,eval_comp]
lemma rF {p q:JU[X]} {d:ℕ}
  (hp:p.IsMonicOfDegree d) (hq:q.IsMonicOfDegree d)
  (hs:∀t∈Oi (0:JU) 1,((1-t)•p+t•q).Splits)
  {x:JU} (hr:∀r∈p.roots,r<x) (hxq:0<q.eval x):
  ∀r∈q.roots,r<x:=by
 have hp':(p.comp (Ql+Kx x)).IsMonicOfDegree d:=by
  simpa using hp.comp SV (SI x)
 have hq':(q.comp (Ql+Kx x)).IsMonicOfDegree d:=by
  simpa using hq.comp SV (SI x)
 have hrp:∀r∈(p.comp (Ql+Kx x)).roots,r<0:=by
  intro r h
  have hh:=hr (r+x) ((gU hp.ne_zero x r).mp h)
  linarith
 have hps:p.Splits:=by simpa using hs 0 (by simp)
 have hp0:=cs hp'.monic (hps.comp_X_add_C x) hrp 0 (Wp _)
 have hq0:0<(q.comp (Ql+Kx x)).coeff 0:=by
  rw[OF,eval_comp]
  simpa using hxq
 have hsr:∀t∈Oi (0:JU) 1,
   ((1-t)•p.comp (Ql+Kx x)+t•q.comp (Ql+Kx x)).Splits:=by
  intro t ht
  simpa only[add_comp,smul_comp] using (hs t ht).comp_X_add_C x
 have hh:=lO hp' hq' hsr hrp hp0 hq0
 intro r h
 have hm:r-x∈(q.comp (Ql+Kx x)).roots:=by
  rw[gU hq.ne_zero]
  simpa using h
 have hh':=hh _ hm
 linarith
lemma nR {p:JU[X]} (hp:p.Monic) (hs:p.Splits)
  {x:JU} (hr:∀r∈p.roots,r<x):0<p.eval x:=by
 have Es:∀r∈(p.comp (Ql+Kx x)).roots,r<0:=by
  intro r h
  have hh:=hr (r+x) ((gU hp.ne_zero x r).mp h)
  linarith
 have hh:=cs (hp.comp_X_add_C x) (hs.comp_X_add_C x)
  Es 0 (Wp _)
 simpa only[OF,eval_comp,eval_add,eval_X,Tl,NY] using hh
lemma tL {ι:Type uι} [Kd ι] (p:ι ->JU[X]) {d:ℕ}
  (hp:∀i,(p i).IsMonicOfDegree d) (w:ι ->JU) (hw:∑i,w i=1):
  (∑i,w i•p i).IsMonicOfDegree d:=by
 rw[isMonicOfDegree_iff]
 constructor
 ·exact natDegree_sum_le_of_forall_le _ _ (λi _=>
   (SO _ _).trans (hp i).natDegree_eq.le)
 ·simp only[finsetSum_coeff,TO,KL]
  have hh:∀i,(p i).coeff d=1:=λi=>(hp i).natDegree_eq▸(hp i).monic.coeff_natDegree
  simpa only[hh,Mq] using hw
lemma rB {ι:Type BP} [Kd ι] (p:ι ->JU[X]) {d:ℕ}
  (hp:∀i,(p i).IsMonicOfDegree d) (w:ι ->JU) (hw:∀i,0<w i)
  (hsum:∑i,w i=1)
  (hs:∀i t,t∈Oi (0:JU) 1 ->
   ((1-t)•(∑j,w j•p j)+t•p i).Splits)
  {x:JU} (xp:∀r∈(∑i,w i•p i).roots,r<x):
  ∃i,∀r∈(p i).roots,r<x:=by
 have hne:NU ι:=by
  by_contra hn
  have:IsEmpty ι:=Wj.mp hn
  simp at hsum
 let:=hne
 have hm:=tL p hp w hsum
 have yk:(∑i,w i•p i).Splits:=by
  simpa using hs (Classical.arbitrary ι) 0 (by simp)
 have he:=nR hm.monic yk xp
 have hei:∃i,0<(p i).eval x:=by
  by_contra! hh
  have hn:∑i,w i*(p i).eval x<=0:=
   Vw (λi _=>Ns (hw i).le (hh i))
  simp only[Uq,eval_smul,KL]at he
  linarith
 obtain ⟨i,hi⟩:=hei
 exact ⟨i,rF hm (hp i) (hs i) xp hi⟩
lemma selection {ι:Type DZ} [Kd ι] (p:ι ->JU[X]) {d:ℕ}
  (hp:∀i,(p i).IsMonicOfDegree d) (w:ι ->JU) (hw:∀i,0<w i)
  (hsum:∑i,w i=1)
  (hs:∀i t,t∈Oi (0:JU) 1 ->
   ((1-t)•(∑j,w j•p j)+t•p i).Splits)
  {b:JU} (xp:∀r∈(∑i,w i•p i).roots,r<=b):
  ∃i,∀r∈(p i).roots,r<=b:=by
 classical
 by_contra! hn
 choose r hr hbr using hn
 have hne:NU ι:=by
  by_contra hn
  have:IsEmpty ι:=Wj.mp hn
  simp at hsum
 let:=hne
 have yf:b<Ka.inf' Sy r:=
  (Finset.lt_inf'_iff _).mpr (λi _=>hbr i)
 obtain ⟨x,hbx,FJ⟩:=WT yf
 obtain ⟨i,hi⟩:=rB p hp w hw hsum hs (λa ha=>(xp a ha).trans_lt hbx)
 have hxi:x<r i:=FJ.trans_le (Finset.inf'_le _ (Ki i))
 exact (hi (r i) (hr i)).not_gt hxi
end Thin.MSS.zv
end OAI
namespace OAI
universe uI uD uR uO uO2
open Matrix Polynomial Finset
open scoped MatrixOrder
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} [JV I] [Kd I] [Kd D] [JV D] [Me R]
lemma tp (j:I):(Ka.toList:OB I).Perm (j::(Ka.erase j).toList):=by
 apply (List.perm_ext_iff_of_nodup (RO _) (Ua.mpr
  ⟨by simp,RO _⟩)).mpr
 intro i
 simp
 tauto
lemma rL {O:Type uO} [Kd O] (j:I) (M:Ke D D R)
  (A:I ->Ke D D R) (w:O ->R) (B:O ->Ke D D R) (hw:∑o,w o=1):
  bA Ka.toList M (Kj A j (∑o,w o•B o))=
   ∑o,w o*bA Ka.toList M (Kj A j (B o)):=by
 have hh:∀A:I ->Ke D D R,bA Ka.toList M A=
   bA (j::(Ka.erase j).toList) M A:=by
  intro A
  unfold bA
  rw [rY (tp j)]
 simp only[hh]
 exact mM j _ (by simp) M A w B hw
def aS (A:I ->Ke D D R):R[X]:=
 bA Ka.toList ((Ql:R[X])•(1:Ke D D R[X]))
  (λi=>(A i).map Kx)
omit [Kd I] [Kd D] [JV D]in
lemma map_update (A:I ->Ke D D R) (j:I) (B:Ke D D R):
  (λi=>((Kj A j B) i).map Kx)=
   Kj (λi=>(A i).map Kx) j (B.map Kx):=by
 funext i
 by_cases hi:i=j<;>simp[hi]
lemma rN {O:Type uO2} [Kd O] (j:I)
  (A:I ->Ke D D R) (w:O ->R) (B:O ->Ke D D R) (hw:∑o,w o=1):
  aS (Kj A j (∑o,w o•B o))=
   ∑o,Kx (w o)*aS (Kj A j (B o)):=by
 have hm:(∑o,w o•B o).map Kx=
   ∑o,Kx (w o)•(B o).map Kx:=by
  apply Mi
  intro a b
  simp [KZ,KV,KX]
 simp only[aS,map_update,hm]
 exact rL j _ _ (λo=>Kx (w o)) _ (by simpa using KD Kx hw)
lemma jQ (A:I ->Ke D D R) (hA:∀i,∃u v,A i=JZ u v):
  aS A=(∑i,A i).charpoly:=by
 unfold aS
 rw [qw _ (RO _)]
 ·rw[Finset.sum_map_toList]
  have he:(∑i,(A i).map Kx)=(∑i,A i).map Kx:=by
   apply Mi
   intro a b
   simp [KV,KZ]
  rw[he]
  unfold Matrix.charpoly
  apply KD Lk
  apply Mi
  intro a b
  by_cases hab:a=b<;>simp[VY,KX,KZ,hab]
 ·intro i _
  obtain ⟨u,v,h⟩:=hA i
  refine ⟨λa=>Kx (u a),λa=>Kx (v a),?_⟩
  rw [h]
  apply Mi
  intro a b
  simp [JZ,KZ]
end Thin.MSS
end OAI
namespace OAI
universe uI uD uO
open Matrix Polynomial Finset
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {O:Type uO} [JV I] [Kd I] [Kd D] [JV D] [Kd O]
lemma jd (j:I) (A:I ->Ke D D JU) (w:O ->JU)
  (B:O ->Ke D D JU) (hw:∑o,w o=1):
  aS (Kj A j (∑o,w o•B o))=
   ∑o,w o•aS (Kj A j (B o)):=by
 simpa only[Polynomial.smul_eq_C_mul] using rN j A w B hw
lemma kU (s:JT I) (A:I ->Ke D D JU)
  (w:I ->O ->JU) (u v:I ->O ->D ->JU) (hw:∀i,∑o,w i o=1)
  (hA:∀i∈s,A i=∑o,w i o•JZ (u i o) (v i o))
  (yN:∀i,i∉s ->∃a b,A i=JZ a b):
  (aS A).IsMonicOfDegree (Kl D):=by
 induction s using NM generalizing A with
 | empty=>
  rw[jQ A (λi=>yN i (by simp))]
  exact ⟨Matrix.charpoly_natDegree_eq_dim _,Uf _⟩
 | @insert j s hj ih=>
  let B:O ->Ke D D JU:=λo=>JZ (u j o) (v j o)
  have hAj:A j=∑o,w j o•B o:=hA j (by simp)
  have he:aS A=∑o,w j o•aS (Kj A j (B o)):=by
   rw[<-jd j A (w j) B (hw j)]
   congr 1
   rw [<-hAj]
   simp
  rw[he]
  apply zv.tL _ _ (w j) (hw j)
  intro o
  apply ih
  ·intro i hi
   rw [Ku (show i≠j from λhe=>hj (he▸hi))]
   exact hA i (Nd hi)
  ·intro i hi
   by_cases hij:i=j
   ·subst i
    exact ⟨u j o,v j o,by simp[B]⟩
   ·rw[Ku hij]
    exact yN i (by simp[hij,hi])
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR uS
open Matrix Polynomial Finset
open scoped MatrixOrder ComplexOrder
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} [JV I] [Kd I] [Kd D] [JV D] [Me R]
def fh (A:I ->Ke D D R):Kc (QG I) R:=
 dW (λo=>o.elim 1 A)
omit [JV I]in
lemma lh (A:I ->Ke D D R):
  bQ (fh A)=bt ((Ql:R[X])•(1:Ke D D R[X]))
   (λi=>(A i).map Kx):=by
 let N:Ke D D (Kc (QG I) R):=λa b=>
  ∑i:QG I,Kt i*Kg ((i.elim (1:Ke D D R) A) a b)
 change bQ N.det=_
 unfold bt
 rw [(bQ (I:=I) (R:=R)).map_det N]
 apply KD Lk
 apply Mi
 intro a b
 change bQ (∑i:QG I,Kt i*Kg ((i.elim 1 A) a b))=_
 simp only[Vh,Wq]
 simp only[Np,KV,KZ,KX,KL,Ov]
 by_cases h:a=b<;>simp[Tr,h]
lemma jc (A:I ->Ke D D R):aS A=
  fB (aQ ((Ka.toList:OB I).map some) (fh A)):=by
 rw[<-lV,ku,lh]
 rfl
omit [JV I]in
lemma tQ {S:Type uS} [Me S] (f:R→+*S) (A:I ->Ke D D R):
  (fh A).map f=fh (λi=>(A i).map f):=by
 unfold fh
 rw [tG]
 congr 1
 funext i
 cases i with
 | none=>simp
 | some i=>rfl
omit [JV I]in
lemma qG (A:I ->Ke D D JU) (hA:∀i,(A i).PosSemidef):
  bD (fh A):=by
 unfold bD
 rw [tQ]
 apply eU
 ·intro i
  cases i with
  | none=>exact Pr
  | some i=>exact fe (hA i)
 ·rw[Vh]
  simpa only[Wq] using (NB.add_posSemidef
   (Lg Ka (λi _=>fe (hA i))))
lemma rM (A:I ->Ke D D JU) (hA:∀i,(A i).PosSemidef):
  (aS A).Splits:=by
 by_cases h0:aS A=0
 ·rw[h0];simp
 apply eg
 rw [jc,<-pX,<-iq]
 have hs:Stable (aQ ((Ka.toList:OB I).map some)
   ((fh A).map (LC JU ℂ))):=by
  rw[jU]
  exact (qG A hA).eL _
 rw[jK]
 apply hs.nd _ (by simp) Qk
 rw [<-jK,iq,pX,<-jc]
 exact Polynomial.map_ne_zero h0
end Thin.MSS
end OAI
namespace OAI
universe uI uD uO
open Matrix Polynomial Finset
open scoped MatrixOrder
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {O:Type uO} [JV I] [Kd I] [Kd D] [JV D] [Kd O]
omit [JV D]in
lemma cH (v:D ->JU):(JZ v v).PosSemidef:=by
 simpa using Lv v
lemma qx (j:I) (A:I ->Ke D D JU) (B:Ke D D JU) (t:JU):
  (1-t)•aS A+t•aS (Kj A j B)=
   aS (Kj A j ((1-t)•A j+t•B)):=by
 have hh:=jd (O:=Qv) j A (λb=>if b then t else 1-t)
  (λb=>if b then B else A j) (by simp)
 have hm:(∑b:Qv,(if b then t else 1-t)•(if b then B else A j))=
   (1-t)•A j+t•B:=by
  rw[PM]
  simp only[MM,↓Rm]
  exact RD _ _
 rw[hm,PM]at hh
 simp only[MM,↓Rm]at hh
 rw [Qp]at hh
 rw [hh]
 exact RD _ _
omit [Kd I]in
omit [JV D]in
lemma px (s:JT I) (A:I ->Ke D D JU)
  (w:I ->O ->JU) (v:I ->O ->D ->JU) (hw:∀i o,0<=w i o)
  (hA:∀i∈s,A i=∑o,w i o•JZ (v i o) (v i o))
  (yN:∀i,i∉s ->∃o,A i=JZ (v i o) (v i o)):
  ∀i,(A i).PosSemidef:=by
 intro i
 by_cases hi:i∈s
 ·rw[hA i hi]
  exact Lg _ (λo _=>(cH _).smul (hw i o))
 ·obtain ⟨o,ho⟩:=yN i hi
  rw [ho]
  exact cH _
lemma ko (s:JT I) (A:I ->Ke D D JU)
  (w:I ->O ->JU) (v:I ->O ->D ->JU) (hw:∀i o,0<w i o)
  (hsum:∀i,∑o,w i o=1)
  (hA:∀i∈s,A i=∑o,w i o•JZ (v i o) (v i o))
  (yN:∀i,i∉s ->∃o,A i=JZ (v i o) (v i o))
  {b:JU} (xp:∀r∈(aS A).roots,r<=b):
  ∃f:I ->O,∀r∈(∑i,JZ (v i (f i)) (v i (f i))).charpoly.roots,r<=b:=by
 induction s using NM generalizing A with
 | empty=>
  have hh:∀i,∃o,A i=JZ (v i o) (v i o):=λi=>yN i (by simp)
  choose f hf using hh
  refine ⟨f,?_⟩
  have yW:∀i,∃a c,A i=JZ a c:=λi=>⟨_,_,hf i⟩
  rw [jQ A yW]at xp
  simpa only[hf] using xp
 | @insert j s hj ih=>
  let B:O ->Ke D D JU:=λo=>JZ (v j o) (v j o)
  let child:O ->I ->Ke D D JU:=λo=>Kj A j (B o)
  have BA:∀o i,i∈s ->child o i=∑a,w i a•JZ (v i a) (v i a):=by
   intro o i hi
   dsimp only[child]
   rw [Ku (show i≠j from λhe=>hj (he▸hi))]
   exact hA i (Nd hi)
  have zy:∀o i,i∉s ->∃a,child o i=JZ (v i a) (v i a):=by
   intro o i hi
   by_cases hij:i=j
   ·subst i;exact ⟨o,by simp[child,B]⟩
   ·dsimp only[child]
    rw [Ku hij]
    exact yN i (by simp[hij,hi])
  have Ir:∀o,(aS (child o)).IsMonicOfDegree (Kl D):=by
   intro o
   apply kU s _ w v v hsum (BA o)
   intro i hi
   obtain ⟨a,ha⟩:=zy o i hi
   exact ⟨_,_,ha⟩
  have AK:(∑o,w j o•aS (child o))=aS A:=by
   rw[<-jd j A (w j) B (hsum j),<-hA j (by simp)]
   simp
  have Gi:=px (MT j s) A w v (λi o=>(hw i o).le) hA yN
  have yk:∀o t,t∈Oi (0:JU) 1 ->
    ((1-t)•(∑a,w j a•aS (child a))+t•aS (child o)).Splits:=by
   intro o t ht
   rw [AK,qx]
   apply rM
   intro i
   by_cases hij:i=j
   ·subst i
    simp only[Mr]
    exact ((Gi j).smul (Mj.mpr ht.2)).add ((cH _).smul ht.1)
   ·rw[Ku hij]
    exact Gi i
  obtain ⟨o,ho⟩:=zv.selection (λo=>aS (child o)) Ir (w j) (hw j) (hsum j)
   yk (by simpa only[AK] using xp)
  exact ih (child o) (BA o) (zy o) ho
lemma rR (w:I ->O ->JU) (v:I ->O ->D ->JU)
  (hw:∀i o,0<w i o) (hsum:∀i,∑o,w i o=1)
  {b:JU} (xp:∀r∈(aS (λi=>∑o,w i o•JZ (v i o) (v i o))).roots,r<=b):
  ∃f:I ->O,∀r∈(∑i,JZ (v i (f i)) (v i (f i))).charpoly.roots,r<=b:=
 ko Ka _ w v hw hsum (by intros;rfl) (by simp) xp
end Thin.MSS
end OAI
namespace OAI
universe uI uD uR uS
open Matrix Polynomial Finset
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {R:Type uR} {S:Type uS} [JV I] [Kd I] [Kd D] [JV D]
 [Me R] [Me S]
omit [JV I]in
lemma uf (f:R→+*S) (M:Ke D D R) (A:I ->Ke D D R):
  (bt M A).map f=bt (M.map f) (λi=>(A i).map f):=by
 unfold bt
 rw [(Rh f).map_det]
 apply KD Lk
 apply Mi
 intro a b
 simp [KZ,Np,KV,KX]
omit [JV I] [Kd I]in
lemma eval_zero_map (f:R→+*S) (p:Kc I R):
  Kh (λ_=>0) (p.map f)=f (Kh (λ_=>0) p):=by
 induction p using KB with
 | C r=>simp
 | add p q hp hq=>simp[]
 | mul_X p k hp=>simp
omit [JV I]in
lemma uX (f:R→+*S) (xt:OB I) (M:Ke D D R) (A:I ->Ke D D R):
  f (bA xt M A)=bA xt (M.map f) (λi=>(A i).map f):=by
 unfold bA
 rw [<-eval_zero_map,<-iq,uf]
omit [JV I]in
lemma tM (A:I ->Ke D D R) (x:R):
  (aS A).eval x=bA Ka.toList (x•(1:Ke D D R)) A:=by
 unfold aS
 change NN x (bA _ _ _)=_
 rw [uX]
 congr 1
 ·apply Mi
  intro a b
  by_cases h:a=b<;>simp[KZ,KX,h]
 ·funext i
  apply Mi
  intro a b
  simp [KZ]
def translate (x:R):Kc I R→+*Kc I R:=
 NC Kg (λi=>Kt i+Kg x)
omit [Kd I] [Kd D] [JV D] [JV I]in
@[simp] lemma vO (x r:R):translate (I:=I) x (Kg r)=Kg r:=by
 simp[translate]
omit [Kd I] [Kd D] [JV D] [JV I]in
@[simp] lemma sh (x:R) (i:I):translate x (Kt i)=
  Kt i+Kg x:=by
 simp[translate]
omit [Kd I] [Kd D] [JV D]in
lemma ro (x:R) (i:I) (p:Kc I R):
  translate x (Kk i p)=Kk i (translate x p):=by
 induction p using KB with
 | C r=>simp[translate]
 | add p q hp hq=>simpa only[QO] using PF (·+·) hp hq
 | mul_X p k hp=>
  by_cases hk:k=i
  ·subst k
   simp only[Mp,QO,Ov,MvPolynomial.pderiv_X_self,
    Mq,hp]
   simp[translate]
  ·simp only[Mp,Ov,MvPolynomial.pderiv_X_of_ne hk,
    Nk,LZ,hp]
   simp[translate,hk]
omit [Kd I] [Kd D] [JV D]in
lemma my (x:R) (xt:OB I) (p:Kc I R):
  translate x (aQ xt p)=aQ xt (translate x p):=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>simp only[cJ,ih,Oj,ro]
omit [Kd I] [Kd D] [JV D]in
omit [JV I]in
lemma oC (x:R) (p:Kc I R):
  Kh (λ_=>0) (translate x p)=Kh (λ_=>x) p:=by
 induction p using KB with
 | C r=>simp[translate]
 | add p q hp hq=>simpa only[QO] using PF (·+·) hp hq
 | mul_X p k hp=>simpa only[Ov,sh,
   MvPolynomial.eval_add,UR,RQ,NY] using KD (·*x) hp
omit [Kd D] [JV D]in
omit [JV I]in
lemma mX (a:I ->R) (x:R):
  translate x (∑i,Kt i*Kg (a i))=
   (∑i,Kt i*Kg (a i))+Kg x*Kg (∑i,a i):=by
 simp only[ND,Ov,sh,vO,UG,KP]
 rw [<-Lh,<-ND]
omit [JV I]in
lemma rn (A:I ->Ke D D R) (hsum:∑i,A i=1) (x:R):
  translate x (dW A)=bt (x•(1:Ke D D R)) A:=by
 let N:Ke D D (Kc I R):=λa b=>∑i,Kt i*Kg (A i a b)
 change translate x N.det=_
 rw [(translate x).map_det]
 unfold bt
 apply KD Lk
 apply Mi
 intro a b
 change translate x (∑i,Kt i*Kg (A i a b))=_
 rw [mX]
 have hab:=KD (λM:Ke D D R=>M a b) hsum
 simp only[KV]at hab
 rw [hab]
 simp only[Np,KZ,KV,KX,KL,Ov]
 exact RD _ _
lemma kV (A:I ->Ke D D R) (hsum:∑i,A i=1) (x:R):
  (aS A).eval x=Kh (λ_=>x) (aQ Ka.toList (dW A)):=by
 rw[tM,bA,<-rn A hsum x,<-my,oC]
end Thin.MSS
end OAI
namespace OAI
universe uI uD uO
open Matrix Polynomial Finset
open scoped MatrixOrder
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} {O:Type uO} [JV I] [Kd I] [Kd D] [JV D] [Kd O]
lemma mN (A:I ->Ke D D JU) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1) {ε:JU} (hε:0<ε) (htr:∀i,(A i).trace<=ε):
  ∀r∈(aS A).roots,r<=(1+Kw ε)^2:=by
 intro r hr
 by_contra! hlt
 have hp:=sI A hA hsum hε htr (λ_=>r-(1+Kw ε)^2)
  (λ_=>Mj.mpr hlt.le)
 have he:(λ_:I=>(1+Kw ε)^2)+(λ_=>r-(1+Kw ε)^2)=(λ_=>r):=by
  funext i
  simp only[RV]
  ring
 rw[he]at hp
 have hev:=(MF (by intro h;simp[h]at hr)).mp hr
 have hd:bF Ka.toList (dW A)=aQ Ka.toList (dW A):=
  (jU _ _).symm
 rw[hd,<-kV A hsum r,hev]at hp
 exact Tz _ hp
lemma pF {A:Ke D D JU} (hA:A.IsHermitian) {b:JU}
  (hr:∀r∈A.charpoly.roots,r<=b):A<=b•(1:Ke D D JU):=by
 have hh:A<=LC JU (Ke D D JU) b:=by
  apply le_algebraMap_of_spectrum_le (ha:=Matrix.isHermitian_iff_isSelfAdjoint.mp hA)
  intro r hr'
  exact hr r ((MF (Uf A).ne_zero).mpr
   (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hr'))
 simpa only[Algebra.algebraMap_eq_smul_one] using hh
lemma ux (w:I ->O ->JU) (v:I ->O ->D ->JU)
  (hw:∀i o,0<w i o) (Cd:∀i,∑o,w i o=1)
  (AN:∑i,∑o,w i o•JZ (v i o) (v i o)=1)
  {ε:JU} (hε:0<ε)
  (yH:∀i,(∑o,w i o•JZ (v i o) (v i o)).trace<=ε):
  ∃f:I ->O,(∑i,JZ (v i (f i)) (v i (f i)))<=
   (1+Kw ε)^2•(1:Ke D D JU):=by
 have hA:∀i,(∑o,w i o•JZ (v i o) (v i o)).PosSemidef:=
  λi=>Lg _ (λo _=>(cH _).smul (hw i o).le)
 obtain ⟨f,hf⟩:=rR w v hw Cd (mN _ hA AN hε yH)
 exact ⟨f,pF (Lg _ (λi _=>cH _)).isHermitian hf⟩
end Thin.MSS
end OAI
namespace OAI
universe uD
open Matrix Finset
open scoped MatrixOrder
namespace Thin.MSS
variable {D:Type uD} [Kd D] [JV D]
omit [Kd D] [JV D]in
lemma qn (c:JU) (v:D ->JU):
  JZ (c•v) (c•v)=c^2•JZ v v:=by
 apply Mi
 intro a b
 simp [JZ,KX,Xb]
 ring
omit [JV D]in
lemma pg (M:Ke D D JU):
  ∑d,JZ (λa=>M a d) (λa=>M a d)=M*Mᵀ:=by
 apply Mi
 intro a b
 simp [KV,Matrix.mul_apply,JZ,Matrix.transpose_apply]
omit [JV D]in
lemma nm (v:D ->JU):0<=(JZ v v).trace:=by
 exact (cH v).trace_nonneg
lemma mU (R:Ke D D JU) (hR:R.PosSemidef) {ε:JU} (hε:0<ε):
  ∃N:ℕ,∃u:Kf N×D ->D ->JU,
   (∑p,JZ (u p) (u p))=R∧
   ∀p,(JZ (u p) (u p)).trace<=ε:=by
 let S:=Ky R
 have hS:S.IsHermitian:=(Md R).posSemidef.isHermitian
 have hsum:(∑d,JZ (λa=>S a d) (λa=>S a d))=R:=by
  rw[pg]
  have ht:Sᵀ=S:=by simpa only[Nq] using hS.eq
  rw [ht]
  exact Mb R hR.nonneg
 have htr:∀d,(JZ (λa=>S a d) (λa=>S a d)).trace<=R.trace:=by
  intro d
  rw [<-hsum,VZ]
  exact Rw (λe _=>nm (λa=>S a e)) (Ki d)
 obtain ⟨N,hN⟩:=exists_nat_gt (Ub 0 (R.trace/ε))
 have DX:0<(N:JU):=(Ll _ _).trans_lt hN
 have IT:R.trace/(N:JU)<=ε:=by
  have hh:R.trace/ε<=N:=(Mx _ _).trans hN.le
  apply (KS DX).mpr
  simpa only[LQ] using (KS hε).mp hh
 let c:JU:=Kw (1/(N:JU))
 have hc:c^2=1/(N:JU):=Mk (by positivity)
 let u:Kf N×D ->D ->JU:=λp=>c•(λa=>S a p.2)
 refine ⟨N,u,?_,?_⟩
 ·simp only[u,qn,hc,Pq,<-OI,hsum]
  simp only[LG,Mf,Ld]
  rw [<-Nat.cast_smul_eq_nsmul JU,Pn]
  simp [DX.ne']
 ·intro p
  simp only[u,qn,hc,Ob,KL]
  calc
   (1/(N:JU))*(JZ (λa=>S a p.2) (λa=>S a p.2)).trace
    <=(1/(N:JU))*R.trace:=JX (htr p.2) (by positivity)
   _=R.trace/(N:JU):=by ring
   _<=ε:=IT
end Thin.MSS
end OAI
namespace OAI
universe uI uD
open Matrix Finset
open scoped MatrixOrder
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} [Kd I] [Kd D] [JV D]
lemma os (v:I ->Qv ->D ->JU) {ε:JU} (hε:0<ε)
  (AN:(∑i,∑b:Qv,(1/2:JU)•JZ (v i b) (v i b))<=1)
  (yH:∀i,(∑b:Qv,(1/2:JU)•JZ (v i b) (v i b)).trace<=ε):
  ∃f:I ->Qv,(∑i,JZ (v i (f i)) (v i (f i)))<=
   (∑i,∑b:Qv,(1/2:JU)•JZ (v i b) (v i b))+
   (2*Kw ε+ε)•(1:Ke D D JU):=by
 classical
 let M:=∑i,∑b:Qv,(1/2:JU)•JZ (v i b) (v i b)
 have hR:(1-M).PosSemidef:=(Mj.mpr AN).posSemidef
 obtain ⟨N,u,hu,HU⟩:=mU (1-M) hR hε
 let V:I⊕(Kf N×D) ->Qv ->D ->JU:=RB v (λp _=>u p)
 have Cd:∀i:I⊕(Kf N×D),∑_b:Qv,(1/2:JU)=1:=by
  intro i
  norm_num [PM]
 have Dq (p:Kf N×D):
   (∑b:Qv,(1/2:JU)•JZ (V (.inr p) b) (V (.inr p) b))=
    JZ (u p) (u p):=by
  simp only[V,RZ,PM,<-VK]
  norm_num
 have GG:(∑i,∑b:Qv,(1/2:JU)•JZ (V i b) (V i b))=1:=by
  rw[Nx]
  simp only[Dq,V,RY]
  change M+(∑p,JZ (u p) (u p))=1
  rw [hu]
  abel
 have Er:∀i,(∑b:Qv,(1/2:JU)•JZ (V i b) (V i b)).trace<=ε:=by
  intro i
  cases i with
  | inl i=>exact yH i
  | inr p=>rw[Dq];exact HU p
 obtain ⟨f,hf⟩:=ux (λ_ _=>(1/2:JU)) V (by intros;norm_num) Cd GG hε Er
 rw [Nx]at hf
 simp only[V,RY,RZ]at hf
 rw [hu]at hf
 refine ⟨λi=>f (.inl i),?_⟩
 change (∑i,JZ (v i (f (.inl i))) (v i (f (.inl i))))<=
  M+(2*Kw ε+ε)•(1:Ke D D JU)
 have hβ:(1+Kw ε)^2=1+(2*Kw ε+ε):=by
  nlinarith[Mk hε.le]
 have he:(1+Kw ε)^2•(1:Ke D D JU)=
   (M+(2*Kw ε+ε)•(1:Ke D D JU))+(1-M):=by
  rw[hβ,VK,QR]
  abel
 rw[he]at hf
 exact (add_le_add_iff_right (1-M)).mp hf
end Thin.MSS
end OAI
namespace OAI
universe uD uO uI uI2
open Matrix Finset
open scoped MatrixOrder
namespace Thin.MSS
variable {D:Type uD} {O:Type uO} [Kd D] [JV D] [Kd O] [JV O]
lemma oa (A:O ->Ke D D JU) (hA:∀o,0<=A o):
  0<=LI A:=by
 let S:O ->Ke D D JU:=λo=>Ky (A o)
 have hf:∀o,(S o)ᴴ*S o=A o:=by
  intro o
  rw [(Md (A o)).posSemidef.isHermitian.eq]
  exact Mb (A o) (hA o)
 have he:(LI S)ᴴ*LI S=LI A:=by
  rw[Matrix.blockDiagonal_conjTranspose,<-Matrix.blockDiagonal_mul]
  simp only[hf]
 rw[<-he]
 exact (My _).nonneg
lemma pP (A B:O ->Ke D D JU) (h:∀o,A o<=B o):
  LI A<=LI B:=by
 apply Mj.mp
 rw [<-Matrix.blockDiagonal_sub]
 exact oa _ (λo=>Mj.mpr (h o))
omit [Kd D] [JV D] [Kd O] [JV O]in
lemma ue {A B:Ke (D×O) (D×O) JU} (h:A<=B) (o:O):
  OC A o<=OC B o:=by
 have hh:=(Mj.mpr h).posSemidef.submatrix (λd:D=>(d,o))
 change (OC (B-A) o).PosSemidef at hh
 simpa only[Matrix.blockDiag_sub,VH,Mj] using hh.nonneg
omit [Kd O] [JV O] [Kd D] [JV D]in
lemma vr {I:Type uI} (s:JT I) (A:I ->Ke (D×O) (D×O) JU) (o:O):
  OC (∑i∈s,A i) o=∑i∈s,OC (A i) o:=by
 ext a b
 simp [TL,KV]
omit [Kd D] [JV D]in
def bW (v:D ->JU) (b:Qv):D×Qv ->JU:=
 λp=>if p.2=b then v p.1 else 0
omit [JV D]in
lemma sb (v:D ->JU) (b:Qv):
  (JZ (bW v b) (bW v b)).trace=(JZ v v).trace:=by
 cases b<;>simp[Xr,Matrix.diag,JZ,bW,Pq]
omit [Kd D] [JV D]in
lemma tg (v:D ->JU):
  (∑b:Qv,(1/2:JU)•JZ (bW v b) (bW v b))=
   LI (λ_:Qv=>(1/2:JU)•JZ v v):=by
 ext ⟨a,c⟩ ⟨d,b⟩
 cases c<;>cases b<;>
  simp[JZ,bW,So]
omit [Kd D] [JV D]in
lemma nZ (v:D ->JU) (b c:Qv):
  OC (JZ (bW v b) (bW v b)) c=
   if b=c then JZ v v else 0:=by
 cases b<;>cases c<;>ext a d<;>
  simp[TL,JZ,bW]
omit [Kd O] [JV O] [Kd D] [JV D]in
lemma qZ {I:Type uI2} (s:JT I) (A:I ->O ->Ke D D JU) [JV O]:
  LI (λo=>∑i∈s,A i o)=∑i∈s,LI (A i):=by
 ext ⟨a,b⟩ ⟨c,d⟩
 by_cases h:b=d<;>simp[So,h,KV]
end Thin.MSS
end OAI
namespace OAI
universe uI uD
open Matrix Finset
open scoped MatrixOrder
namespace Thin.MSS
variable {I:Type uI} {D:Type uD} [Kd I] [JV I] [Kd D] [JV D]
omit [JV I]in
lemma sE (w:I ->D ->JU) {ε:JU} (hε:0<ε)
  (AN:(∑i,JZ (w i) (w i))<=(2:JU)•(1:Ke D D JU))
  (yH:∀i,(JZ (w i) (w i)).trace<=ε):
  ∃A:JT I,
   (1/2:JU)•(∑i,JZ (w i) (w i)) -
    (2*Kw ε+ε)•(1:Ke D D JU)<=∑i∈A,JZ (w i) (w i)∧
   (∑i∈A,JZ (w i) (w i))<=
    (1/2:JU)•(∑i,JZ (w i) (w i))+
    (2*Kw ε+ε)•(1:Ke D D JU):=by
 let zV:=∑i,JZ (w i) (w i)
 let τ:=2*Kw ε+ε
 have zN:(1/2:JU)•zV<=(1:Ke D D JU):=by
  have hh:=MS AN (by norm_num:(0:JU)<=1/2)
  simpa only[Pn,show (1/2:JU)*2=1 by norm_num,QR] using hh
 have AK:(∑i,∑b:Qv,(1/2:JU)•JZ (bW (w i) b) (bW (w i) b))=
   LI (λ_:Qv=>(1/2:JU)•zV):=by
  simp_rw[tg]
  rw [<-qZ]
  simp only[zV,OI]
 have Gw:(∑i,∑b:Qv,(1/2:JU)•JZ (bW (w i) b) (bW (w i) b))<=1:=by
  rw[AK]
  simpa only[Matrix.blockDiagonal_one] using pP
   (λ_:Qv=>(1/2:JU)•zV) (1:Qv ->Ke D D JU) (λ_=>zN)
 have ED:∀i,(∑b:Qv,(1/2:JU)•JZ (bW (w i) b) (bW (w i) b)).trace<=ε:=by
  intro i
  rw [PM,Matrix.trace_add]
  simp only[Ob,KL,sb]
  linarith [yH i]
 obtain ⟨f,hf⟩:=os (λi b=>bW (w i) b) hε Gw ED
 rw [AK]at hf
 have hb (b:Qv):(∑i,if f i=b then JZ (w i) (w i)else 0)<=
   (1/2:JU)•zV+τ•(1:Ke D D JU):=by
  have hh:=ue hf b
  simpa only[vr,nZ,Matrix.blockDiag_add,RV,
   Matrix.blockDiag_blockDiagonal,Matrix.blockDiag_smul,Xb,Matrix.blockDiag_one,Pi.one_apply] using hh
 let A:JT I:=Ka.filter (λi=>f i=PV)
 have hA:(∑i∈A,JZ (w i) (w i))=
   ∑i,if f i=PV then JZ (w i) (w i)else 0:=by
  simp only[A,LP]
 have hcomp:(∑i,if f i=PV then JZ (w i) (w i)else 0)+
   (∑i,if f i=SM then JZ (w i) (w i)else 0)=zV:=by
  rw[<-KP]
  apply Ks rfl
  intro i _
  cases f i<;>simp
 refine ⟨A,?_,?_⟩
 ·rw[hA]
  have hh:=hb SM
  rw [RD ((1/2:JU)•zV),<-VT]at hh
  have he:(∑i,if f i=SM then JZ (w i) (w i)else 0) -
    (1/2:JU)•zV=(1/2:JU)•zV -(∑i,if f i=PV then JZ (w i) (w i)else 0):=by
   have hc:(∑i,if f i=SM then JZ (w i) (w i)else 0)=
     zV-(∑i,if f i=PV then JZ (w i) (w i)else 0):=by
    rw[<-hcomp];abel
   rw[hc]
   module
  rw[he]at hh
  exact (sub_le_comm.mp hh)
 ·rw[hA]
  exact hb PV
end Thin.MSS
end OAI
namespace OAI
universe uI uD uE
open Matrix Finset
open scoped MatrixOrder
namespace Thin
variable {I:Type uI} {D:Type uD} {E:Type uE} [Kd I] [Kd D] [Kd E]
 [JV I] [JV D] [JV E]
omit [Kd I] [JV I] [JV D] [Kd E] [JV E]in
lemma dc (v:I ->D ->JU) (A:JT I) (x:D ->JU):
  bn (∑i∈A,JZ (v i) (v i)) x=∑i∈A,(x⬝ᵥ v i)^2:=by
 simp only[bn,Sz,QN]
 apply Ks rfl
 intro i _
 rw [Se,MK,Lb (v i) x]
 simp [Sc]
omit [Kd I] [JV I] [JV D] [JV E]in
lemma cB (a x:D ->JU) (b y:E ->JU):
  (RB a b)⬝ᵥ (RB x y)=a⬝ᵥ x+b⬝ᵥ y:=by
 simp[PI,Nx]
omit [JV I]in
lemma qa (a:I ->D ->JU) (z:I ->E ->JU) {ε:JU}
  (hε:0<ε)
  (ha:∀x:D ->JU,(∑i,(x⬝ᵥ a i)^2)<=x⬝ᵥ x)
  (hz:∀y:E ->JU,(∑i,(y⬝ᵥ z i)^2)=y⬝ᵥ y)
  (yH:∀i,a i⬝ᵥ a i+z i⬝ᵥ z i<=ε):
  ∃A:JT I,
   (∀x:D ->JU,(∑i∈A,(x⬝ᵥ a i)^2)<=
    (1/2:JU)*(∑i,(x⬝ᵥ a i)^2)+(2*Kw ε+ε)*(x⬝ᵥ x))∧
   (∀y:E ->JU,(1/2-(2*Kw ε+ε))*(y⬝ᵥ y)<=
    ∑i∈A,(y⬝ᵥ z i)^2):=by
 let w:I ->D⊕E ->JU:=λi=>RB (a i) (z i)
 let C:Ke (D⊕E) (D⊕E) JU:=∑i,JZ (w i) (w i)
 have hC:C.PosSemidef:=Lg _ (λi _=>by
  simpa only[LJ] using Lv (w i))
 have ID:C<=(2:JU)•(1:Ke (D⊕E) (D⊕E) JU):=by
  apply Pl.mpr
  apply LX
   ((Pr.smul (by norm_num:(0:JU)<=2)).isHermitian.sub hC.isHermitian)
  intro v
  have hv:v=RB (λi=>v (.inl i)) (λj=>v (.inr j)):=by ext i;cases i<;>rfl
  rw [show XB v=v by rfl]
  change 0<=bn ((2:JU)•(1:Ke (D⊕E) (D⊕E) JU)-C) v
  rw [og,fc]
  have hc:bn C v=∑i,(v⬝ᵥ w i)^2:=dc w Ka v
  rw [hc]
  have FU:=Kq (s:=Ka) (λi (_:i∈(Ka:JT I))=>
   show (v⬝ᵥ w i)^2<=2*((λj=>v (.inl j))⬝ᵥ a i)^2+
     2*((λj=>v (.inr j))⬝ᵥ z i)^2 by
    rw[hv]
    simp only[w,cB,RY,RZ]
    nlinarith [LW (((λj=>v (.inl j))⬝ᵥ a i)-((λj=>v (.inr j))⬝ᵥ z i))])
  rw[KP,<-Lh,<-Lh,hz]at FU
  have hh:=ha (λj=>v (.inl j))
  have hn:bn (1:Ke (D⊕E) (D⊕E) JU) v=
    ((λj=>v (.inl j))⬝ᵥ (λj=>v (.inl j)))+
    ((λj=>v (.inr j))⬝ᵥ (λj=>v (.inr j))):=by
   rw[bn,NL,hv,cB]
   rfl
  rw[hn]
  linarith
 have Ec:∀i,(JZ (w i) (w i)).trace<=ε:=by
  intro i
  simpa only[SD,w,cB] using yH i
 obtain ⟨A,hlo,hhi⟩:=MSS.sE w hε ID Ec
 have heq (x:D ->JU) (y:E ->JU):
   bn (1:Ke (D⊕E) (D⊕E) JU) (RB x y)=x⬝ᵥ x+y⬝ᵥ y:=by
  rw[bn,NL,cB]
 refine ⟨A,?_,?_⟩
 ·intro x
  have hh:=pu hhi (RB x (0:E ->JU))
  simp only[oh,fc,dc,heq,w,cB,WG,LZ]at hh
  exact hh
 ·intro y
  have hh:=pu hlo (RB (0:D ->JU) y)
  simp only[og,fc,dc,heq,w,cB,WG,NY,hz]at hh
  nlinarith
end Thin
end OAI
namespace OAI
universe uι uE uT uI uE2 uE3 uV uE4 uV2 uW
open Matrix Finset
open scoped BigOperators MatrixOrder Matrix.Norms.Elementwise
namespace Thin
section Determinant
variable {ι:Type uι} [Kd ι] [JV ι]
lemma iI (M:Ke ι ι JU):
  Rg (λt:JU=>(1+t•M).det) M.trace 0:=by
 let p:OW JU:=
  (Lk (1+(Ql:OW JU)•M.map Kx)).divX.divX
 have hp:=p.hasDerivAt (0:JU)
 have hid:=Vc (0:JU)
 have h:=((Tx (0:JU) (1:JU)).add
  (hid.const_mul M.trace)).add (hp.mul (hid.pow 2))
 have heq:(λt:JU=>(1+t•M).det)=
   (λt:JU=>1+M.trace*t+p.eval t*t^2):=by
  funext t
  exact Matrix.det_one_add_smul t M
 rw[heq]
 simpa using! h
lemma ld (A B:Ke ι ι JU) (hA:Qg A):
  Rg (λt:JU=>(A+t•B).det)
   (A.det*(A⁻¹*B).trace) 0:=by
 have hmul:A*A⁻¹=1:=ME A
  ((KM A).mp hA)
 have heq (t:JU):A+t•B=A*(1+t•(A⁻¹*B)):=by
  simp[TU,<-Lq,hmul]
 have ET:(λt:JU=>(A+t•B).det)=
   (λt:JU=>A.det*(1+t•(A⁻¹*B)).det):=by
  funext t
  rw [heq,QD]
 rw[ET]
 exact (iI (A⁻¹*B)).const_mul A.det
lemma fj:QA JU (Lk:Ke ι ι JU ->JU):=by
 classical
 change QA JU (λM:Ke ι ι JU=>M.det)
 simp_rw [Matrix.det_apply]
 fun_prop
lemma rS (A B:Ke ι ι JU) (hA:Qg A):
  Th JU Lk A B=A.det*(A⁻¹*B).trace:=by
 have hc:Rg (λt:JU=>A+t•B) B 0:=by
  simpa using! (Tx (0:JU) A).add
   ((Vc (0:JU)).smul_const B)
 have hd:SN Lk (Th JU Lk A) (A+(0:JU)•B):=by
  simpa using! (fj A).hasFDerivAt
 have h:=hd.comp_hasDerivAt (0:JU) hc
 exact h.unique (ld A B hA)
lemma pC {A:Ke ι ι JU} (hA:A.PosSemidef):
  1<=(1+A).det:=by
 let U:=hA.isHermitian.eigenvectorUnitary
 let D:Ke ι ι JU:=MO hA.isHermitian.eigenvalues
 have Gd:A=(U:Ke ι ι JU)*D*XB (U:Ke ι ι JU):=by
  simpa[D,U,RK] using hA.isHermitian.spectral_theorem
 have CD:1+A=(U:Ke ι ι JU)*(1+D)*XB (U:Ke ι ι JU):=by
  rw[Gd]
  simp [TU,UG]
 rw[CD,Matrix.det_mul_comm,<-Lq,SJ,ML]
 have yX:1+D=MO (λi=>1+hA.isHermitian.eigenvalues i):=by
  simp only[D,<-Matrix.diagonal_one,Matrix.diagonal_add]
 rw[yX,UP]
 exact Finset.one_le_prod (λi _=>by linarith[hA.eigenvalues_nonneg i])
lemma eJ {A:Ke ι ι JU} (hA:A.PosDef):
  ∃S:Ke ι ι JU,S.IsHermitian∧Qg S∧S*S=A:=by
 refine ⟨Ky A,(Md A).posSemidef.isHermitian,?_,
  Mb A hA.posSemidef.nonneg⟩
 apply (WU (by decide:2≠0)).mp
 rw [CFC.sq_sqrt A hA.posSemidef.nonneg]
 exact hA.isUnit
lemma ir {A B:Ke ι ι JU}
  (hA:A.PosDef) (hB:B.PosSemidef):A.det<=(A+B).det:=by
 obtain ⟨S,hSH,hSU,hS⟩:=eJ hA
 have hSi:S*S⁻¹=1:=ME S
  ((KM S).mp hSU)
 have hiS:S⁻¹*S=1:=Py S
  ((KM S).mp hSU)
 let Q:=S⁻¹*B*S⁻¹
 have hQ:Q.PosSemidef:=by
  simpa only[hSH.inv.eq] using hB.mul_mul_conjTranspose_same S⁻¹
 have Dr:A+B=S*(1+Q)*S:=by
  dsimp[Q]
  simp only[TU,UG,Mq,<-Lq,hS]
  simp only[Lq,hSi,hiS,ML,Mq]
 have GX:S.det*S.det=A.det:=by rw[<-QD,hS]
 have Dq:(A+B).det=A.det*(1+Q).det:=by
  rw[Dr,QD,QD]
  rw [<-GX]
  ring
 rw[Dq]
 exact le_mul_of_one_le_right hA.det_pos.le (pC hQ)
end Determinant
section zS
variable {E:Type uE} [OV E] [Pw JU E]
 [Kn JU E]
open Filter
lemma fv (f:E ->JU) (hf:QA JU f)
  (L:JU) (hb:∀x,L<=f x) {ε:JU} (hε:0<ε):
  ∃x,‖Th JU f x‖<ε:=by
 let K:JU:=f 0 -L
 have hK:0<=K:=Mj.mpr (hb 0)
 let γ:JU:=ε^2/(16*(K+1))
 have hγ:0<γ:=Ou (Nw hε) (by positivity)
 let g:E ->JU:=λx=>f x+γ*‖x‖^2
 have hg:LD g:=hf.continuous.add
  (La.mul (continuous_norm.pow 2))
 have Fa:Lx (λx:E=>L+γ*‖x‖^2) (cocompact E) Mh:=by
  have hn:Lx (λx:E=>‖x‖^2) (cocompact E) Mh:=by
   simpa only[Sc] using
    RL.atTop_mul_atTop₀
     (RL (E:=E))
  exact Qm.add_atTop (hn.const_mul_atTop hγ)
 have Dt:Lx g (cocompact E) Mh:=
  tendsto_atTop_mono (λx=>by dsimp[g];linarith[hb x]) Fa
 obtain ⟨x,hx⟩:=hg.exists_forall_le Dt
 have hx0:=hx 0
 have Eg:γ*‖x‖^2<=K:=by
  dsimp[g]at hx0
  simp only[Xl,zero_pow (by decide:2≠0),Nk,LZ]at hx0
  dsimp [K]
  linarith [hb x]
 have yf:IsLocalMin g x:=by
  exact (show IsMinOn g XA x from λy _=>hx y).isLocalMin
   (by simp)
 have EY:=yf.hasFDerivAt_eq_zero
  ((hf x).hasFDerivAt.add
   ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul γ))
 have ys:‖Th JU f x‖=2*γ*‖x‖:=by
  have hd:Th JU f x=-(γ•((2:JU)•innerSL JU x)):=by
   apply eq_neg_of_add_eq_zero_left
   simpa only[two_smul] using EY
  rw[hd,norm_neg,Xk,Xk,innerSL_apply_norm]
  simp only[NQ,TR hγ,TR (by norm_num:(0:JU)<2)]
  ring
 refine ⟨x,?_⟩
 rw [ys]
 have Jg:γ*(16*(K+1))=ε^2:=by
  dsimp[γ]
  exact MC _ (QQ (by positivity))
 have Hg:=JX Eg (XC hγ)
 have Jy:4*γ*K<ε^2:=by
  nlinarith
 have FI:0<=2*γ*‖x‖:=by positivity
 nlinarith [LW (2*γ*‖x‖)]
end zS
section Covariance
variable {T:Type uT} {I:Type uI} [Kd T] [JV T] [NU T]
 [Kd I] [JV I]
def fW (b:Ke I I JU) (a:I ->JU):Ke I I JU:=
 b*MO (λj=>MH (a j))*bᵀ
def bh (b:T ->Ke I I JU) (a:KI JU (T×I)):
 Ke I I JU:=∑t,fW (b t) (λj=>a (t,j))
lemma ti (b:Ke I I JU) (a:I ->JU):
  fW b a=∑j,MH (a j)•JZ (λi=>b i j) (λi=>b i j):=by
 apply Mi
 intro k l
 change (∑j,(b*MO (λj=>MH (a j))) k j*b l j)=_
 simp only[Uh,KV,KX,KL,
  SE]
 apply Ks rfl
 intro j _
 ring
omit [JV T] [NU T]in
lemma fN (b:T ->Ke I I JU) (a:KI JU (T×I)):
  bh b a=∑e:T×I,MH (a e)•
   JZ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=by
 simp only[bh,ti,Pq]
omit [JV T] [NU T]in
lemma eH (b:T ->Ke I I JU):
  QA JU (bh b):=by
 have heq:bh b=λa=>∑e:T×I,MH (a e)•
   JZ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=
  funext (fN b)
 rw[heq]
 exact Differentiable.fun_sum λe _=>
  ((MA (𝕜:=JU) e).differentiable.exp).smul_const _
omit [NU T]in
lemma kp (b:T ->Ke I I JU)
  (a:KI JU (T×I)) (e:T×I):
  Th JU (bh b) a (Nj e 1)=
   MH (a e)•JZ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=by
 have heq:bh b=λa=>∑e:T×I,MH (a e)•
   JZ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=
  funext (fN b)
 have hd:SN (bh b)
   (∑e:T×I,(MH (a e)•MA (𝕜:=JU) e).smulRight
    (JZ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2))) a:=by
  rw[heq]
  exact UN λe _=>
   ((MA (𝕜:=JU) e).hasFDerivAt.exp).smul_const _
 rw[hd.fderiv]
 simp
lemma eZ (b:Ke I I JU) (hb:Qg b) (a:I ->JU):
  (fW b a).PosDef:=by
 have hd:(MO (λj=>MH (a j))).PosDef:=
  Matrix.PosDef.diagonal (λj=>TP _)
 simpa[fW] using hd.mul_mul_conjTranspose_same
  (Matrix.vecMul_injective_of_isUnit hb)
omit [JV T]in
lemma ea (b:T ->Ke I I JU) (hb:∀t,Qg (b t))
  (a:KI JU (T×I)):(bh b a).PosDef:=by
 exact Matrix.posDef_sum Sy
  (λt _=>eZ (b t) (hb t) _)
lemma vK (b:Ke I I JU) (a:I ->JU):
  (fW b a).det=b.det^2*MH (∑j,a j):=by
 simp only[fW,QD,Matrix.det_transpose,UP]
 rw [Real.exp_sum]
 ring
omit [NU T]in
lemma jn (b:T ->Ke I I JU)
  (hb:∀t,Qg (b t)) (a:KI JU (T×I)) (t:T):
  (fW (b t) (λj=>a (t,j))).det<=(bh b a).det:=by
 have hsum:bh b a=fW (b t) (λj=>a (t,j))+
   ∑u∈Ka.erase t,fW (b u) (λj=>a (u,j)):=by
  exact (Ru _ _ (Ki t)).symm
 rw[hsum]
 apply ir (eZ _ (hb t) _)
 exact Lg _ (λu _=>(eZ _ (hb u) _).posSemidef)
def cm (b:T ->Ke I I JU) (a:KI JU (T×I)):JU:=
 Ny (bh b a).det -(∑e,a e)/Kl T
lemma jB (b:T ->Ke I I JU) (hb:∀t,Qg (b t)):
  ∀a,(∑t,Ny ((b t).det^2))/Kl T<=cm b a:=by
 intro a
 have ht (t:T):Ny ((b t).det^2)+∑j,a (t,j)<=
   Ny (bh b a).det:=by
  have hd:=(eZ (b t) (hb t) (λj=>a (t,j))).det_pos
  have hbd:=jn b hb a t
  have he:=Real.log_le_log hd hbd
  rw[vK,Xt (by
   have:=(KM _).mp (hb t)
   exact SX 2 this.ne_zero) (QQ (TP _)),Real.log_exp]at he
  exact he
 have hs:=Kq (λt (_:t∈Ka)=>ht t)
 simp only[KP,LG,Mf,LL]at hs
 have hq:(0:JU)<Kl T:=LR.mpr OA
 dsimp [cm]
 rw [le_sub_iff_add_le,<-WI,KS hq]
 rw [LQ]at hs
 simpa only[Pq] using hs
omit [JV T]in
lemma fZ (b:T ->Ke I I JU) (hb:∀t,Qg (b t)):
  QA JU (cm b):=by
 intro a
 apply DifferentiableAt.sub
 ·exact ((fj _).comp a (eH b a)).log
   (QQ (ea b hb a).det_pos)
 ·have hs:DifferentiableAt JU (λa:KI JU (T×I)=>∑e,a e) a:=
   DifferentiableAt.fun_sum (λe _=>(MA (𝕜:=JU) e).differentiableAt)
  simpa only[MJ] using hs.mul_const ((Kl T:JU)⁻¹)
lemma gw (b:T ->Ke I I JU) (hb:∀t,Qg (b t))
  (a:KI JU (T×I)) (e:T×I):
  Th JU (cm b) a (Nj e 1)=
   MH (a e)*((λi=>b e.1 i e.2)⬝ᵥ
    ((bh b a)⁻¹*ᵥ (λi=>b e.1 i e.2))) -1/Kl T:=by
 have hn:=(eH b a).hasFDerivAt
 have hd:=(fj (bh b a)).hasFDerivAt.comp a hn
 have xB:=(ea b hb a).det_pos
 have hl:=hd.log (QQ xB)
 have hs:SN (λa:KI JU (T×I)=>∑e,a e)
   (∑e,MA (𝕜:=JU) e) a:=
  UN (λe _=>(MA (𝕜:=JU) e).hasFDerivAt)
 have hsq:SN (λa:KI JU (T×I)=>(∑e,a e)/Kl T)
   ((Kl T:JU)⁻¹•∑e,MA (𝕜:=JU) e) a:=by
  simpa only[MJ,LQ] using hs.const_mul ((Kl T:JU)⁻¹)
 have ho:=hl.sub hsq
 have ho':SN (cm b) _ a:=ho
 rw [ho'.fderiv]
 change (bh b a).det⁻¹*
   (Th JU Lk (bh b a))
    ((Th JU (bh b) a) (Nj e 1)) -
   (Kl T:JU)⁻¹*(∑j,MA (𝕜:=JU) j) (Nj e 1)=_
 rw[kp]
 rw [rS _ _ (ea b hb a).isUnit]
 simp only[Wz,Ob,KL,Ul,
  SD,Lb]
 simp
 field_simp
lemma lU (b:T ->Ke I I JU) (hb:∀t,Qg (b t))
  {ρ:JU} (hρ:0<ρ):
  ∃a:KI JU (T×I),∀e:T×I,
   MH (a e)*((λi=>b e.1 i e.2)⬝ᵥ
    ((bh b a)⁻¹*ᵥ (λi=>b e.1 i e.2)))<=
   (1+ρ)/Kl T:=by
 have hq:(0:JU)<Kl T:=LR.mpr OA
 obtain ⟨a,ha⟩:=fv (cm b)
  (fZ b hb)
  ((∑t,Ny ((b t).det^2))/Kl T)
  (jB b hb) (Ou hρ hq)
 refine ⟨a,λe=>?_⟩
 have hv:=(Th JU (cm b) a).le_opNorm (Nj e 1)
 simp only[PiLp.norm_single,norm_one,Mq,NQ]at hv
 have hu:=(Wt (Th JU (cm b) a (Nj e 1))).trans hv
 have hu':=MW hu ha
 rw [gw b hb a e]at hu'
 rw [WI]
 linarith
lemma km (b:T ->Ke I I JU) (hb:∀t,Qg (b t))
  {ρ:JU} (hρ:0<ρ):
  ∃(M:Ke I I JU) (s:T×I ->JU),Qg M∧(∀e,0<s e)∧
   let z:=λe:T×I=>s e•(M*ᵥ λi=>b e.1 i e.2)
   (∑e,JZ (z e) (z e))=1∧
   (∀e,z e⬝ᵥ z e<=(1+ρ)/Kl T):=by
 obtain ⟨a,ha⟩:=lU b hb hρ
 obtain ⟨S,hSH,hSU,hS⟩:=eJ (ea b hb a)
 let M:=S⁻¹
 let s:T×I ->JU:=λe=>MH (a e/2)
 have hMU:Qg M:=Matrix.isUnit_nonsing_inv_iff.mpr hSU
 have hMT:Mᵀ=M:=by simpa[M] using hSH.inv.eq
 have hMS:M*S=1:=Py S
  ((KM S).mp hSU)
 have hSM:S*M=1:=ME S
  ((KM S).mp hSU)
 have IW:M*bh b a*M=1:=by
  rw[<-hS,<-Lq,hMS,ML,hSM]
 have hMM:M*M=(bh b a)⁻¹:=by
  apply Eq.symm
  apply TM
  rw [<-hS,Lq,<-Lq M S S,hMS,ML,hMS]
 have hs (e:T×I):s e*s e=MH (a e):=by
  dsimp[s]
  rw [<-Real.exp_add]
  congr 1
  ring
 have yv (e:T×I):
   JZ (s e•(M*ᵥ λi=>b e.1 i e.2))
    (s e•(M*ᵥ λi=>b e.1 i e.2))=
   M*(MH (a e)•JZ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2))*M:=by
  simp only[Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,Pn,hs,
   Wz,Matrix.smul_mul,Ul,VU]
  rw[<-Sf M,hMT]
 have ys (e:T×I):
   (s e•(M*ᵥ λi=>b e.1 i e.2))⬝ᵥ (s e•(M*ᵥ λi=>b e.1 i e.2))=
   MH (a e)*((λi=>b e.1 i e.2)⬝ᵥ
    ((bh b a)⁻¹*ᵥ λi=>b e.1 i e.2)):=by
  simp only[smul_dotProduct,MK,KL,<-Lq,hs]
  congr 1
  rw[<-hMM,<-OD,OK,
   <-UC M,hMT]
  exact Lb _ _
 refine ⟨M,s,hMU,λe=>TP _,?_,?_⟩
 ·simp_rw[yv]
  rw [<-Ot,<-Lh,<-fN,IW]
 ·intro e
  rw [ys]
  exact ha e
end Covariance
end Thin
namespace Thin.xm
open Matrix Finset
open scoped BigOperators MatrixOrder Matrix.Norms.Elementwise
variable {E:Type uE2} [Kd E] [JV E] {q d:ℕ}
omit [Kd E]in
 lemma yT (v:E ->(Kf d ->JU)) (F:Kf q ->JT E)
   (hq:0<q) (hF:∀t,Mt JU v (F t:PE E))
   (xu:∀t,(F t).card=d) (hd:VG (λi j=>Kr (F i) (F j)))
   {ρ:JU} (hρ:0<ρ):
   ∃(M:Ke (Kf d) (Kf d) JU) (s:E ->JU),
    Qg M∧(∀e,0<s e)∧
    let z:=λe=>s e•(M*ᵥ v e)
    (∑e∈Ka.biUnion F,JZ (z e) (z e))=1∧
    (∀e∈Ka.biUnion F,z e⬝ᵥ z e<=(1+ρ)/q):=by
  classical
  let:NU (Kf q):=Fin.pos_iff_nonempty.mp hq
  let B:=Ka.biUnion F
  let en (t:Kf q):Kf d≃↥(F t):=
   Fintype.equivOfCardEq (by simp[xu])
  let b (t:Kf q):Ke (Kf d) (Kf d) JU:=λi j=>v (en t j) i
  have hb:∀t,Qg (b t):=by
   intro t
   apply OL.mp
   apply Matrix.mulVec_injective_iff.mpr
   exact (hF t).linearIndependent.comp (en t) (en t).injective
  let f:Kf q×Kf d ->↥B:=λtj=>⟨en tj.1 tj.2,
   KK.mpr ⟨tj.1,Ki _,(en tj.1 tj.2).2⟩⟩
  have hf:Function.Bijective f:=by
   constructor
   ·rintro ⟨t,j⟩ ⟨t',j'⟩ heq
    have hev:(en t j:E)=(en t' j':E):=KD RA heq
    have ht:t=t':=by
     by_contra h
     exact Kp.mp (hd h) (en t j).2 (hev▸(en t' j').2)
    subst t'
    have hj:j=j':=(en t).injective (MB hev)
    subst j';rfl
   ·intro e
    obtain ⟨t,ht,he⟩:=KK.mp e.2
    refine ⟨(t,(en t).symm ⟨e,he⟩),?_⟩
    apply MB
    simp [f]
  let eb:=Equiv.ofBijective f hf
  obtain ⟨M,s₀,hM,FW,hz,ys⟩:=km b hb hρ
  let s:E ->JU:=λe=>if he:e∈B then s₀ (eb.symm ⟨e,he⟩)else 1
  have hs:∀e,0<s e:=by
   intro e
   dsimp [s]
   split_ifs
   ·exact FW _
   ·exact Qu
  have Ge (tj:Kf q×Kf d):s (eb tj)=s₀ tj:=by
   simp[s,(eb tj).2]
  refine ⟨M,s,hM,hs,?_,?_⟩
  ·rw[<-LY]
   rw [<-eb.sum_comp]
   convert hz using 1
   apply Ks rfl
   intro tj htj
   change JZ (s (eb tj)•(M*ᵥ v (eb tj)))
    (s (eb tj)•(M*ᵥ v (eb tj)))=_
   rw[Ge]
   rfl
  ·intro e he
   have hh:=ys (eb.symm ⟨e,he⟩)
   have hv:v e=λi=>b (eb.symm ⟨e,he⟩).1 i (eb.symm ⟨e,he⟩).2:=by
    have hh:(en (eb.symm ⟨e,he⟩).1 (eb.symm ⟨e,he⟩).2:E)=e:=
     KD RA (eb.apply_symm_apply ⟨e,he⟩)
    simp[b,hh]
   have heB:e∈B:=he
   have hsE:s e=s₀ (eb.symm ⟨e,he⟩):=by simp only[s,UH heB]
   change (s e•(M*ᵥ v e))⬝ᵥ (s e•(M*ᵥ v e))<=_
   rw [hsE,hv]
   simpa only[Ld] using hh
end Thin.xm
namespace Thin.MG
open Matrix Finset
open scoped BigOperators
variable {n m:ℕ} (G:MG n m)
def bl (n:ℕ):OG JU (Kf n ->JU):=
 Ta (∑u:Kf n,Lj u)
lemma kW (x:Kf n ->JU):x∈bl n↔∑u,x u=0:=by
 simp[bl,LinearMap.mem_ker,UO]
lemma aE (e:Kf m):G.ag e∈bl n:=by
 rw[kW]
 simp[ag,point,VH,Lf,NJ,
  Vg]
lemma oD (T:JT (Kf m)):G.aq T<=bl n:=
 (xm.bG G.ag).mpr (λe _he=>G.aE e)
lemma mb {T:JT (Kf m)} (hn:0<n) (hT:G.Connected T):
  G.aq T=bl n:=by
 apply LA (G.oD T)
 intro x hx
 have hx0:=(kW x).mp hx
 let xU:Kf n:=⟨0,hn⟩
 have hs:∑u,x u•(point u -point xU)∈G.aq T:=by
  apply Submodule.sum_mem
  intro u hu
  exact Rz _ _ ((G.cK T).mp hT u xU)
 have heq:∑u,x u•(point u -point xU)=x:=by
  simp only[XD,Lf,<-RP,hx0,UI,RG]
  ext u
  simp [point,NJ,To,mul_ite]
 rwa[heq]at hs
lemma ss {T:JT (Kf m)} (hn:0<n) (hT:G.Connected T):
  JY JU (bl n)=n -1:=by
 rw[<-G.mb hn hT]
 exact G.jq hn hT
lemma gv {q:ℕ} (hq:0<q) (hn:2<=n)
  (F:Kf q ->JT (Kf m)) (hF:∀t,G.SpanningTree (F t))
  (hd:VG (λi j=>Kr (F i) (F j))) {ρ:JU} (hρ:0<ρ):
  ∃(L:bl n≃ₗ[JU] (Kf (n -1) ->JU)) (s:Kf m ->JU),
   (∀e,0<s e)∧
   let z:=λe=>s e•L ⟨G.ag e,G.aE e⟩
   (∑e∈Ka.biUnion F,JZ (z e) (z e))=1∧
   (∀e∈Ka.biUnion F,z e⬝ᵥ z e<=(1+ρ)/q):=by
 classical
 have hn':0<n:=by omega
 let L₀:bl n≃ₗ[JU] (Kf (n -1) ->JU):=
  LinearEquiv.ofFinrankEq _ _ (by
   rw[G.ss hn' (hF ⟨0,hq⟩).1]
   simp)
 let v:=λe=>L₀ ⟨G.ag e,G.aE e⟩
 have hvi (t:Kf q):Mt JU v (F t:PE (Kf m)):=by
  have hi:=((G.aG (F t)).mp (hF t)).2.linearIndependent
  have hi':VB JU
    (λe:↥(F t)=>(⟨G.ag e,G.aE e⟩:bl n)):=
   hi.of_comp (bl n).subtype
  exact hi'.map' L₀.toLinearMap L₀.ker
 obtain ⟨M,s,hM,hs,hi,hb⟩:=xm.yT v F hq hvi
  (λt=>G.jM hn' (hF t)) hd hρ
 let L:=L₀.trans (Matrix.toLinearEquiv' M hM.invertible)
 exact ⟨L,s,hs,hi,hb⟩
end Thin.MG
namespace Thin.xm
open scoped BigOperators
open Finset
variable {E:Type uE3} {V:Type uV} [Kd E] [JV E]
 [OV V] [Pw JU V] [Kn JU V]
omit [Kd E]in
lemma gf (v:E ->V) (A U:JT E) {c h:JU}
  (_hU:U⊆A) (hn:∀e∈A,‖v e‖^2<=h)
  (yU:∀x:V,c*‖x‖^2<=∑e∈A,(Wl JU x (v e))^2):
  c*(JY JU V -JY JU (span v U):ℕ)<=
   h*(A\U).card:=by
 classical
 let W:=span v U
 let b:=Nc JU Wᗮ
 let w:=λi:Kf (JY JU Wᗮ)=>(b i:V)
 have hw:Orthonormal JU w:=by
  rw[UX]
  intro i j
  exact (UX.mp b.orthonormal) i j
 have hzero (i:Kf (JY JU Wᗮ)) (e:E) (he:e∈U):
   Wl JU (w i) (v e)=0:=
  Submodule.inner_left_of_mem_orthogonal (bK v he) (b i).2
 have Bx (i:Kf (JY JU Wᗮ)):
   c<=∑e∈A\U,(Wl JU (w i) (v e))^2:=by
  have hi:=yU (w i)
  rw [hw.norm_eq_one,SW,Mq]at hi
  have heq:∑e∈A\U,(Wl JU (w i) (v e))^2=
    ∑e∈A,(Wl JU (w i) (v e))^2:=by
   apply Vs Lw
   intro e he hne
   have heU:e∈U:=by simpa[he] using hne
   simp [hzero i e heU]
  rwa[heq]
 have hs:=Kq (s:=Ka) (λi hi=>Bx i)
 have hsb:(∑i:Kf (JY JU Wᗮ),∑e∈A\U,
   (Wl JU (w i) (v e))^2)<=∑e∈A\U,h:=by
  rw[NA]
  apply Kq
  intro e he
  have hb:=hw.sum_inner_products_le (s:=Ka) (v e)
  simp only[NQ,WV]at hb
  exact hb.trans (hn e (KA.mp he).1)
 have ht:=hs.trans hsb
 have GW:=W.finrank_add_finrank_orthogonal
 have heq:JY JU Wᗮ=JY JU V -JY JU W:=by omega
 simpa [heq,LQ,W] using ht
omit [Kd E]in
lemma kZ (v:E ->V) (A:JT E) {c h:JU} (hc:0<c)
  (hn:∀e∈A,‖v e‖^2<=h)
  (yU:∀x:V,c*‖x‖^2<=∑e∈A,(Wl JU x (v e))^2):
  span v A=⊤:=by
 have hb:=gf v A A (LO _) hn yU
 simp only[Finset.sdiff_self,SB,Xa,Nk]at hb
 have hzero:(JY JU V -JY JU (span v A):ℕ)=0:=by
  have hh:((JY JU V -JY JU (span v A):ℕ):JU)<=0:=
   by nlinarith
  exact_mod_cast (LA hh (Km _))
 apply Submodule.eq_top_of_finrank_eq
 have hle:=(span v A).finrank_le
 omega
lemma gX (v:E ->V) (A:JT E)
  {r:ℕ} {c h:JU} (hc:0<c) (hh:0<h) (hr:(r:JU)*h<=c)
  (hn:∀e∈A,‖v e‖^2<=h)
  (yU:∀x:V,c*‖x‖^2<=∑e∈A,(Wl JU x (v e))^2):
  ∃F:Kf r ->JT E,Valid v F∧
   ∀i,F i⊆A∧span v (F i)=⊤:=by
 have Dc:=kZ v A hc hn yU
 have hp:∀U:JT E,U⊆A ->
   Kl (Kf r)*JY JU (span v A)<=
    (A\U).card+Kl (Kf r)*JY JU (span v U):=by
  intro U hU
  have ht:=gf v A U hU hn yU
  have GW:=(span v U).finrank_le
  have Ad:(r:JU)*(JY JU V -JY JU (span v U):ℕ)<=
    (A\U).card:=by
   have h₁:=Kb hr
    (Km (JY JU V -JY JU (span v U)))
   have h₂:h*((r:JU)*(JY JU V -JY JU (span v U):ℕ))<=
     h*(A\U).card:=by nlinarith[h₁.trans ht]
   exact (Lr hh).mp h₂
  have EX:r*(JY JU V -JY JU (span v U))<=
    (A\U).card:=by exact_mod_cast Ad
  rw[Dc,Ws,Ld]
  have heq:JY JU V=
    (JY JU V -JY JU (span v U))+JY JU (span v U):=by omega
  rw[heq,Wo]
  exact Og EX _
 obtain ⟨F,hF,hs⟩:=fA v A hp
 exact ⟨F,hF,λi=>⟨(hs i).1,(hs i).2.trans Dc⟩⟩
end Thin.xm
namespace Thin.xm
variable {E:Type uE4} {V:Type uV2} {W:Type uW} [Kd E] [JV E]
 [PJ V] [Wb JU V] [Kn JU V]
 [PJ W] [Wb JU W] [Kn JU W]
omit [Kd E] [JV E] [Kn JU V]in
lemma span_smul (v:E ->V) (s:E ->JU) (hs:∀e,s e≠0) (U:JT E):
  span (λe=>s e•v e) U=span v U:=by
 apply LA
 ·apply (bG _).mpr
  intro e he
  exact Rz _ _ (bK v he)
 ·apply (bG _).mpr
  intro e he
  have h:=Rz (span (λe=>s e•v e) U) (s e)⁻¹
   (bK (λe=>s e•v e) he)
  simpa only[Pn,VL (hs e),QR] using h
omit [Kd E] [JV E] [Kn JU V] [Kn JU W]in
lemma wT (v:E ->V) (L:V→ₗ[JU] W) (U:JT E):
  span (λe=>L (v e)) U=(span v U).map L:=by
 rw[span,Submodule.map_span,<-Set.image_image]
omit [Kd E] [JV E] [Kn JU V] [Kn JU W]in
lemma fb (v:E ->V) (L:V→ₗ[JU] W)
  (hL:MN L) (U:JT E):
  JY JU (span (λe=>L (v e)) U)=JY JU (span v U):=by
 rw[wT]
 exact (Submodule.equivMapOfInjective L hL (span v U)).finrank_eq.symm
end Thin.xm
namespace Thin.MG
open Matrix Thin.xm
variable {n m:ℕ} (G:Thin.MG n m)
lemma rG (L:bl n≃ₗ[JU] (Kf (n-1) ->JU))
  (s:Kf m ->JU) (hs:∀e,s e≠0) (U:JT (Kf m)):
  JY JU (xm.span
   (λe=>s e•L ⟨G.ag e,G.aE e⟩) U)=
   JY JU (G.aq U):=by
 rw[xm.span_smul _ s hs]
 change JY JU (xm.span
  (λe=>L.toLinearMap (⟨G.ag e,G.aE e⟩:bl n)) U)=_
 rw[xm.fb _ L.toLinearMap L.injective]
 symm
 exact xm.fb
  (λe=>(⟨G.ag e,G.aE e⟩:bl n))
  (bl n).subtype Nl U
lemma gn (hn:2<=n)
  (L:bl n≃ₗ[JU] (Kf (n-1) ->JU))
  (s:Kf m ->JU) (hs:∀e,0<s e) (A:JT (Kf m))
  {r:ℕ} {c h:JU} (hc:0<c) (hh:0<h) (hr:(r:JU)*h<=c)
  (ys:∀e∈A,let z:=s e•L ⟨G.ag e,G.aE e⟩
   z⬝ᵥ z<=h)
  (yU:∀x:Kf (n-1) ->JU,c*(x⬝ᵥ x)<=
   ∑e∈A,(x⬝ᵥ (s e•L ⟨G.ag e,G.aE e⟩))^2):
  G.ar A r:=by
 classical
 let z:=λe=>s e•L ⟨G.ag e,G.aE e⟩
 let J:=(WithLp.linearEquiv 2 JU (Kf (n-1) ->JU)).symm
 let v:=λe=>J (z e)
 have Cg:∀e∈A,‖v e‖^2<=h:=by
  intro e he
  rw [Rd]
  simpa [v,J,z,PI,Sc] using ys e he
 have Bx:∀x:KI JU (Kf (n-1)),
   c*‖x‖^2<=∑e∈A,(Wl JU x (v e))^2:=by
  intro x
  rw [Rd]
  simpa[EuclideanSpace.inner_eq_star_dotProduct,
   v,J,z,PI,Sc,LQ] using yU x.ofLp
 have yW (U:JT (Kf m)):
   JY JU (xm.span v U)=JY JU (G.aq U):=by
  change JY JU (xm.span (λe=>J.toLinearMap (z e)) U)=_
  rw [xm.fb z J.toLinearMap J.injective]
  exact G.rG L s (λe=>QQ (hs e)) U
 have Dc:=xm.kZ v A hc Cg Bx
 have Cp:JY JU (G.aq A)=n-1:=by
  rw[<-yW,Dc,Ws]
  simp
 obtain ⟨F,hF,hFA⟩:=xm.gX v A hc hh hr Cg Bx
 refine ⟨F,?_,hF.2⟩
 intro i
 refine ⟨(hFA i).1,(G.aG (F i)).mpr ⟨?_,?_⟩⟩
 ·have GW:JY JU (G.aq (F i))=n-1:=by
   rw[<-yW,(hFA i).2,Ws]
   simp
  apply G.cj
  have hcomp:=G.dh (F i)
  have xB:=G.di (by omega) (F i)
  omega
 ·apply linearIndependent_iff_card_eq_finrank_span.mpr
  have heq:Tv (λe:(F i:PE (Kf m))=>G.ag e)=
    G.ag '' (F i:PE (Kf m)):=by ext x;simp
  change Kl ↥(F i:PE (Kf m))=JY JU (MI JU _)
  rw [heq]
  simpa [<-yW] using (xm.eo v (hF.1 i)).symm
end Thin.MG
namespace Thin.MG
open Matrix
variable {n m:ℕ} (G:Thin.MG n m)
lemma gW (hn:2<=n) {q:ℕ} (hq:0<q)
  {ρ c:JU} (hρ:0<ρ) (hc:0<c)
  (L:bl n≃ₗ[JU] (Kf (n-1) ->JU)) (s:Kf m ->JU)
  (hs:∀e,0<s e) (A B:JT (Kf m)) (hAB:A⊆B)
  (ys:∀e∈B,let z:=s e•L ⟨G.ag e,G.aE e⟩
   z⬝ᵥ z<=(1+ρ)/q)
  (yU:(∑e∈A,
    JZ (s e•L ⟨G.ag e,G.aE e⟩)
      (s e•L ⟨G.ag e,G.aE e⟩) -
    c•(1:Ke (Kf (n-1)) (Kf (n-1)) JU)).PosSemidef):
  G.ar A ⌊c*q/(1+ρ)⌋₊:=by
 have hq':(0:JU)<q:=by exact_mod_cast hq
 have hp:0<1+ρ:=by linarith
 apply G.gn hn L s hs A hc (Ou hp hq')
 ·have hf:=RU (XC (Ou (Ow hc hq') hp))
  apply (Li (Ou hp hq')).symm.mpr
  convert hf using 1;field_simp
 ·intro e he
  exact ys e (hAB he)
 ·intro x
  have ht:=yU.dotProduct_mulVec_nonneg x
  simp only[LJ,Ro,OH,Pa,
   NL,MK,Sz,QN]at ht
  suffices heq:(∑e∈A,
     x⬝ᵥ (JZ (s e•L ⟨G.ag e,G.aE e⟩)
       (s e•L ⟨G.ag e,G.aE e⟩)*ᵥ x))=
     ∑e∈A,(x⬝ᵥ (s e•L ⟨G.ag e,G.aE e⟩))^2 by
   rw[heq]at ht
   simp only[KL]at ht
   linarith
  apply Ks rfl
  intro e he
  rw [Se]
  simp [PI,Lh,Sc,LQ,Rt]
end Thin.MG
end OAI
namespace OAI
universe uD
open Matrix Finset
open scoped MatrixOrder
namespace Thin
variable {D:Type uD} [Kd D] [JV D]
omit [JV D]in
lemma dw (M:Ke D D JU) (hM:Mᵀ=M) (x y:D ->JU):
  x⬝ᵥ (M*ᵥ y)=(M*ᵥ x)⬝ᵥ y:=by
 rw[OK,<-UC,hM]
omit [JV D]in
lemma lG (S:Ke D D JU) (hS:Sᵀ=S) (x:D ->JU):
  bn (S*S) x=(S*ᵥx)⬝ᵥ (S*ᵥx):=by
 rw[bn,<-OD,dw S hS]
namespace MG
variable {n m:ℕ} (G:MG n m)
lemma qA:G.laplacian Ka<=G.fk:=by
 apply OY
 exact (Pr.smul (by positivity:(0:JU)<=(n:JU)⁻¹)).nonneg
lemma pD (hn:0<n) {X:Ke (Kf n) (Kf n) JU}
  (hX:X∈G.aA) (B:JT (Kf m)):
  ∃a:Kf m ->Kf n ->JU,
   (∀x:Kf n ->JU,(∑e∈B,(x⬝ᵥ a e)^2)<=x⬝ᵥ x)∧
   (∀e,a e⬝ᵥ a e=G.an X e)∧
   (∀v:Kf n ->JU,∃x:Kf n ->JU,x⬝ᵥ x=bn X v∧
    ∀e,x⬝ᵥ a e=v⬝ᵥ G.ag e):=by
 classical
 obtain ⟨S,hSH,hSU,hSS⟩:=eJ (G.lf hn hX)
 let M:=S⁻¹
 have hST:Sᵀ=S:=by simpa only[Nq] using hSH.eq
 have hMT:Mᵀ=M:=by simpa only[M,Nq] using hSH.inv.eq
 have hMS:M*S=1:=Py S ((KM S).mp hSU)
 have hSM:S*M=1:=ME S ((KM S).mp hSU)
 have hMM:M*M=X⁻¹:=by
  apply Eq.symm
  apply TM
  rw [<-hSS,Lq,<-Lq M S S,hMS,ML,hMS]
 let a:Kf m ->Kf n ->JU:=λe=>M*ᵥG.ag e
 refine ⟨a,?_,?_,?_⟩
 ·intro x
  have he:∀e,x⬝ᵥ a e=(M*ᵥx)⬝ᵥ G.ag e:=λe=>dw M hMT x _
  simp_rw [he]
  have hb:(∑e∈B,((M*ᵥx)⬝ᵥ G.ag e)^2)<=
    ∑e:Kf m,((M*ᵥx)⬝ᵥ G.ag e)^2:=by
   exact KY (Mo B) (λ_ _ _=>LW _)
  have heL:(∑e:Kf m,((M*ᵥx)⬝ᵥ G.ag e)^2)=bn (G.laplacian Ka) (M*ᵥx):=by
   rw[G.mo]
   apply Ks rfl
   intro e _
   congr 1
   exact G.er (M*ᵥx) e
  rw[heL]at hb
  have hh:=hb.trans (pu (G.qA.trans hX.1) (M*ᵥx))
  rw [<-hSS,lG S hST,OD,hSM,NL]at hh
  exact hh
 ·intro e
  change (M*ᵥG.ag e)⬝ᵥ (M*ᵥG.ag e)=bn X⁻¹ (G.ag e)
  rw [<-hMM,lG M hMT]
 ·intro v
  refine ⟨S*ᵥv,?_,?_⟩
  ·rw[<-hSS,lG S hST]
  ·intro e
   change (S*ᵥv)⬝ᵥ (M*ᵥG.ag e)=_
   rw [dw M hMT,OD,hMS,NL]
end MG
end Thin
end OAI
namespace OAI
open Filter
open scoped Topology
namespace Thin
def cL (r:ℕ):JU:=6*aH r
def bZ (r:ℕ):JU:=2*Kw (cL r)+cL r
def cG (r:ℕ):ℕ:=⌊(1-4*aL r)*r/2⌋₊
lemma tq:Lx aL Mh (𝓝 0):=by
 change Lx (λr:ℕ=>aL r) Mh (𝓝 0)
 simpa[aL,Of,VR] using
  (Mc (by norm_num:(0:JU)<1/16)).comp Mn
lemma oq:Lx aH Mh (𝓝 0):=by
 change Lx (λr:ℕ=>aH r) Mh (𝓝 0)
 simpa[aH,Of,VR] using
  (Mc (by norm_num:(0:JU)<1/2)).comp Mn
lemma tD {r:ℕ} (hr:0<r):aH r^2=1/(r:JU):=by
 have hrR:(0:JU)<r:=LR.mpr hr
 unfold aH
 rw [Sc,<-LN hrR]
 norm_num [QJ]
lemma tv {r:ℕ} (hr:0<r):
  bZ r=(2*Kw 6*(r:JU)^(-3/16:JU)+6*(r:JU)^(-7/16:JU))*aL r:=by
 have hrR:(0:JU)<r:=LR.mpr hr
 have hs:Kw (cL r)=Kw 6*(r:JU)^(-1/4:JU):=by
  rw[cL,aH,Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow ((r:JU)^(-1/2:JU)),<-Oo hrR.le]
  norm_num
 rw[bZ,hs,cL,aH,aL,UG]
 have h1:(r:JU)^(-3/16:JU)*(r:JU)^(-1/16:JU)=(r:JU)^(-1/4:JU):=by
  rw[<-LN hrR];norm_num
 have h2:(r:JU)^(-7/16:JU)*(r:JU)^(-1/16:JU)=(r:JU)^(-1/2:JU):=by
  rw[<-LN hrR];norm_num
 calc
  _=2*Kw 6*((r:JU)^(-3/16:JU)*(r:JU)^(-1/16:JU))+
   6*((r:JU)^(-7/16:JU)*(r:JU)^(-1/16:JU)):=by rw[h1,h2];ring
  _=_:=by ring
lemma qC {r:ℕ} (hr:1<=r):1/(r:JU)<=aL r:=by
 have hh:=QI
  (show (1:JU)<=r by exact_mod_cast hr) (by norm_num:(-1:JU)<=-1/16)
 simpa only[QJ,WK,aL] using hh
lemma uv {r:ℕ} (hr:4<=r) (hu:aL r<=1/16)
  (hτ:bZ r<=aL r/2):
  cG r<=⌊(1/2-bZ r)*(bI r:JU)/(1+aL r)⌋₊∧
  (5/16:JU)*r<=cG r∧(cG r:JU)<=(r:JU)/2∧
  (1/2+3*bZ r)*(r:JU)<=(1+15*aL r)*cG r:=by
 have hrR:(4:JU)<=r:=by exact_mod_cast hr
 have hrp:(0:JU)<r:=by linarith
 have hu0:0<=aL r:=Ln hrp.le _
 have ht0:0<=bZ r:=by unfold bZ cL aH;positivity
 have hc:0<=1/2-bZ r:=by linarith
 have hinv:=qC (by omega:1<=r)
 have hru:1<=aL r*r:=(KS hrp).mp hinv
 obtain ⟨_,_,_,hq⟩:=ij hrR (by linarith)
 have hab:0<=(1-aL r)*r-1:=by nlinarith
 have hm:=JX hq hc
 have Jv:=Kb hτ hab
 have JE:0<=(r:JU)*(aL r)^2:=KO hrp.le (LW _)
 have yI:(1-4*aL r)*r/2<=(1/2-bZ r)*(bI r:JU)/(1+aL r):=by
  apply (Li (by linarith:0<1+aL r)).mpr
  nlinarith
 have Cq:=Un ((1-4*aL r)*r/2)
 have Cr:=RU (show 0<=(1-4*aL r)*r/2 by positivity[show 0<=1-4*aL r by linarith])
 change (1-4*aL r)*r/2-1<(cG r:JU)at Cq
 change (cG r:JU)<=(1-4*aL r)*r/2 at Cr
 have CB:(1/2-3*aL r)*r<=(cG r:JU):=by nlinarith
 have Fz:0<=(cG r:JU):=Km _
 have hul:=Kb hu hrp.le
 have hum:=KO hu0 (show 0<=3-45*aL r by linarith)
 have JF:=KO hrp.le hum
 have Gj:=JX CB (show 0<=1+15*aL r by positivity)
 refine ⟨Nat.floor_le_floor yI,by nlinarith,by nlinarith,?_⟩
 have Ju:=Kb hτ hrp.le
 nlinarith
structure oe (r:ℕ):Prop where
 xg:4<=r
 wS:aL r<=1/16
 xk:0<bI r
 size:(1+aL r)/(bI r:JU)<=2*aH r
 vP:bZ r<=aL r/2
 wZ:cG r<=⌊(1/2-bZ r)*(bI r:JU)/(1+aL r)⌋₊
 lower:(5/16:JU)*r<=cG r
 upper:(cG r:JU)<=(r:JU)/2
 ratio:(1/2+3*bZ r)*(r:JU)<=(1+15*aL r)*cG r
lemma mS:∃R:ℕ,∀r:ℕ,R<=r ->oe r:=by
 have HW:Lx (λr:ℕ=>2*Kw 6*(r:JU)^(-3/16:JU)+6*(r:JU)^(-7/16:JU)) Mh (𝓝 0):=by
  simpa[Of,VR] using
   (((Mc (by norm_num:(0:JU)<3/16)).const_mul (2*Kw 6)).add
    ((Mc (by norm_num:(0:JU)<7/16)).const_mul 6)).comp Mn
 have hev:∀ᶠr:ℕ in Mh,4<=r∧aL r<=1/16∧aH r<=1/2∧
   2*Kw 6*(r:JU)^(-3/16:JU)+6*(r:JU)^(-7/16:JU)<=1/2:=by
  filter_upwards [Mg 4,
   tq.eventually_lt_const (by norm_num:(0:JU)<1/16),
   oq.eventually_lt_const (by norm_num:(0:JU)<1/2),
   HW.eventually_lt_const (by norm_num:(0:JU)<1/2)]with r hr hu ht hτ
  exact ⟨hr,hu.le,ht.le,hτ.le⟩
 obtain ⟨R,hR⟩:=eventually_atTop.mp hev
 refine ⟨R,λr hr=>?_⟩
 obtain ⟨hr4,hu,ht,hτ⟩:=hR r hr
 have hrp:0<r:=by omega
 have hrR:(0:JU)<r:=LR.mpr hrp
 have hu0:0<=aL r:=Ln hrR.le _
 have At:bZ r<=aL r/2:=by
  rw[tv hrp]
  have hh:=Kb hτ hu0
  linarith
 obtain ⟨yI,hlo,hhi,xy⟩:=uv hr4 hu At
 obtain ⟨Gg,_,_,_⟩:=ij (by exact_mod_cast hr4) (by linarith)
 have hqp:(0:JU)<bI r:=by linarith
 have DK:0<aH r:=KC hrR _
 have hinv:4/(r:JU)<=2*aH r:=by
  have hh:=tD hrp
  have hmul:=JX ht DK.le
  rw [show 4/(r:JU)=4*(aH r)^2 by rw[hh];ring]
  nlinarith
 have yH:(1+aL r)/(bI r:JU)<=2*aH r:=by
  apply Sv _ hinv
  apply (SU hqp hrR).mpr
  nlinarith
 exact ⟨hr4,hu,by exact_mod_cast hqp,yH,At,yI,hlo,hhi,xy⟩
end Thin
end OAI
namespace OAI
open Matrix Finset
open scoped MatrixOrder
namespace Thin.MG
variable {n m:ℕ} (G:MG n m)
lemma oZ (B:JT (Kf m)) (v:Kf n ->JU):
  bn (G.laplacian B) v=∑e∈B,(v⬝ᵥ G.ag e)^2:=
 dc G.ag B v
lemma kd (hn:2<=n) {r:ℕ} (yw:oe r)
  {X:Ke (Kf n) (Kf n) JU} (hX:X∈G.aA)
  (hp:G.ar (G.aB (G.an X) (4*aH r)) (bI r)):
  ∃A:JT (Kf m),G.ar A (cG r)∧
   ∀S:JT (Kf n),S.Nonempty ->S≠Ka ->
    ((G.cut A S).card:JU)<=(1/2+3*bZ r)*(G.cut Ka S).card:=by
 classical
 have hrp:0<r:=by have:=yw.xg;omega
 have hrR:(0:JU)<r:=LR.mpr hrp
 have hu:0<aL r:=KC hrR _
 have ht:0<aH r:=KC hrR _
 have hε:0<cL r:=by unfold cL;positivity
 have HN:0<=bZ r:=by unfold bZ;positivity
 have hc:0<1/2-bZ r:=by have:=yw.wS;have:=yw.vP;linarith
 obtain ⟨F,hF,hd⟩:=hp
 let B:=Ka.biUnion F
 have hB:B⊆G.aB (G.an X) (4*aH r):=by
  intro e he
  obtain ⟨i,_,hei⟩:=KK.mp he
  exact (hF i).1 hei
 obtain ⟨L,s,hs,AN,ys⟩:=G.gv yw.xk hn F (λi=>(hF i).2) hd hu
 let z:Kf m ->Kf (n-1) ->JU:=λe=>s e•L ⟨G.ag e,G.aE e⟩
 change (∑e∈B,JZ (z e) (z e))=1 at AN
 change∀e∈B,z e⬝ᵥ z e<=(1+aL r)/(bI r:JU)at ys
 obtain ⟨a,ha,Fi,Fh⟩:=G.pD (by omega) hX B
 have hsum {V:Type} [WY V] (f:Kf m ->V):
   (∑e:B,f e)=∑e∈B,f e:=by
  simpa only[attach_eq_univ] using sum_attach B f
 have Ez (e:B):a e⬝ᵥ a e+z e⬝ᵥ z e<=cL r:=by
  have hh:=(JW.mp (hB e.property)).2
  have hz:=(ys e e.property).trans yw.size
  rw [Fi]
  unfold cL
  linarith
 have haB (x:Kf n ->JU):(∑e:B,(x⬝ᵥ a e)^2)<=x⬝ᵥ x:=by
  rw[hsum (λe=>(x⬝ᵥ a e)^2)];exact ha x
 have hzB (y:Kf (n-1) ->JU):(∑e:B,(y⬝ᵥ z e)^2)=y⬝ᵥ y:=by
  rw[hsum (λe=>(y⬝ᵥ z e)^2),<-dc,AN,bn,NL]
 obtain ⟨DI,Jd,Jc⟩:=qa (λe:B=>a e) (λe:B=>z e) hε haB hzB Ez
 let A:JT (Kf m):=DI.image RA
 have hAB:A⊆B:=by
  intro e he
  obtain ⟨i,_,rfl⟩:=Ko.mp he
  exact i.property
 have Bs {V:Type} [WY V] (f:Kf m ->V):
   (∑e∈A,f e)=∑e∈DI,f e:=by
  exact Re (λ_ _ _ _ h=>MB h)
 have yU:((∑e∈A,JZ (z e) (z e))-
   (1/2-bZ r)•(1:Ke (Kf (n-1)) (Kf (n-1)) JU)).PosSemidef:=by
  apply LX
   ((Lg A (λe _=>by
    simpa only[LJ] using Lv (z e))).isHermitian.sub
    (Pr.smul hc.le).isHermitian)
  intro y
  have hh:=Jc y
  change (1/2-bZ r)*(y⬝ᵥ y)<=∑e∈DI,(y⬝ᵥ z e)^2 at hh
  rw [<-Bs (λe=>(y⬝ᵥ z e)^2)]at hh
  change 0<=bn _ y
  rw [og,dc,fc,bn,NL]
  linarith
 have yI:=G.gW hn yw.xk hu hc L s hs A B hAB ys yU
 refine ⟨A,G.fl yw.wZ yI,?_⟩
 intro S hS hS'
 obtain ⟨x,hx,he⟩:=Fh (aN S)
 have hh:=Jd x
 change (∑e∈DI,(x⬝ᵥ a e)^2)<=
  (1/2:JU)*(∑e:B,(x⬝ᵥ a e)^2)+bZ r*(x⬝ᵥ x)at hh
 rw[<-Bs (λe=>(x⬝ᵥ a e)^2),hsum (λe=>(x⬝ᵥ a e)^2),hx]at hh
 simp_rw [he]at hh
 rw [<-G.oZ,<-G.oZ,G.kl,G.kl]at hh
 have Ds:G.cut B S⊆G.cut Ka S:=by
  intro e he
  exact JW.mpr ⟨Ki _,(JW.mp he).2⟩
 have xS:((G.cut B S).card:JU)<=(G.cut Ka S).card:=by exact_mod_cast KG Ds
 have Jq:=JX (hX.2 S hS hS') HN
 nlinarith
end Thin.MG
end OAI
namespace OAI
open Finset
namespace Thin.MG
lemma tw:∃R:ℕ,4<=R∧∀r:ℕ,R<=r ->oe r∧
  ∀(n m:ℕ) (G:MG n m),2<=n ->G.ar Ka r ->
   ∃A:JT (Kf m),G.ar A (cG r)∧
    ∀S:JT (Kf n),S.Nonempty ->S≠Ka ->
     ((G.cut A S).card:JU)<=(1/2+3*bZ r)*(G.cut Ka S).card:=by
 obtain ⟨RE,hRE,hE⟩:=extraction
 obtain ⟨RN,hN⟩:=mS
 refine ⟨Ub RE RN,hRE.trans (Ll _ _),λr hr=>?_⟩
 have hn:=hN r ((Mx _ _).trans hr)
 refine ⟨hn,λn m G hn' hp=>?_⟩
 obtain ⟨X,hX,yI⟩:=hE r ((Ll _ _).trans hr) n m G hn' hp
 exact G.kd hn' hn hX yI
end Thin.MG
end OAI
namespace OAI
open Finset
namespace Thin.MG
variable {n m:ℕ} (G:MG n m)
def cu (F:JT (Kf m)):Kf F.card↪Kf m:=
 F.equivFin.symm.toEmbedding.trans ⟨RA,Nl⟩
def restrict (F:JT (Kf m)):MG n F.card where
 left e:=G.left (cu F e)
 right e:=G.right (cu F e)
 loopless e:=G.loopless (cu F e)
def cR (F:JT (Kf m)) (T:JT (Kf F.card)):JT (Kf m):=
 T.map (cu F)
def pG (F T:JT (Kf m)):JT (Kf F.card):=
 T.preimage (cu F) (cu F).injective.injOn
lemma vf (F:JT (Kf m)) (e:Kf F.card):cu F e∈F:=
 (F.equivFin.symm e).property
lemma nS (F:JT (Kf m)) {e:Kf m} (he:e∈F):
  ∃i:Kf F.card,cu F i=e:=by
 refine ⟨F.equivFin ⟨e,he⟩,?_⟩
 change (F.equivFin.symm (F.equivFin ⟨e,he⟩)).val=e
 simp
lemma lift_univ (F:JT (Kf m)):cR F Ka=F:=by
 ext e
 simp only[cR,WH,Ki,Ms]
 exact ⟨fun ⟨i,hi⟩=>hi▸vf F i,nS F⟩
lemma wA (F T:JT (Kf m)) (hT:T⊆F):cR F (pG F T)=T:=by
 ext e
 simp only[cR,pG,WH,mem_preimage]
 refine ⟨fun ⟨i,hi,hie⟩=>hie▸hi,λhe=>?_⟩
 obtain ⟨i,rfl⟩:=nS F (hT he)
 exact ⟨i,he,rfl⟩
lemma lE (F:JT (Kf m)) (T:JT (Kf F.card)) (S:JT (Kf n)):
  cR F ((G.restrict F).cut T S)=G.cut (cR F T) S:=by
 ext e
 simp only[cR,cut,WH,JW]
 constructor
 ·rintro ⟨i,⟨hi,hc⟩,rfl⟩
  exact ⟨⟨i,hi,rfl⟩,hc⟩
 ·rintro ⟨⟨i,hi,rfl⟩,hc⟩
  exact ⟨i,⟨hi,hc⟩,rfl⟩
lemma jO (F:JT (Kf m)) (T:JT (Kf F.card)) (S:JT (Kf n)):
  ((G.restrict F).cut T S).card=(G.cut (cR F T) S).card:=by
 rw[<-G.lE]
 exact (card_map _).symm
lemma dg (F:JT (Kf m)) (T:JT (Kf F.card)):
  (G.restrict F).Connected T↔G.Connected (cR F T):=by
 unfold Connected
 constructor<;>intro h S hS hS'
 ·rw[<-G.lE]
  exact map_nonempty.mpr (h S hS hS')
 ·apply (map_nonempty (f:=cu F)).mp
  change (cR F ((G.restrict F).cut T S)).Nonempty
  rw [G.lE]
  exact h S hS hS'
lemma mD (F:JT (Kf m)) (T:JT (Kf F.card)):
  (G.restrict F).SpanningTree T↔G.SpanningTree (cR F T):=by
 constructor
 ·rintro ⟨hc,yf⟩
  refine ⟨(G.dg F T).mp hc,?_⟩
  intro e he hh
  obtain ⟨i,hi,rfl⟩:=WH.mp he
  apply yf i hi
  apply (G.dg F (T.erase i)).mpr
  simpa only[cR,map_erase] using hh
 ·rintro ⟨hc,yf⟩
  refine ⟨(G.dg F T).mpr hc,?_⟩
  intro e he hh
  apply yf (cu F e) (WH.mpr ⟨e,he,rfl⟩)
  have hh':=(G.dg F (T.erase e)).mp hh
  simpa only[cR,map_erase] using hh'
lemma qg (F:JT (Kf m)) {r:ℕ} (h:G.ar F r):
  (G.restrict F).ar Ka r:=by
 obtain ⟨T,hT,hd⟩:=h
 refine ⟨λi=>pG F (T i),λi=>⟨Mo _,?_⟩,?_⟩
 ·apply (G.mD F _).mpr
  rw [wA F (T i) (hT i).1]
  exact (hT i).2
 ·intro i j hij
  exact disjoint_preimage (hd hij)
end Thin.MG
end OAI
namespace OAI.Thin.MG
open Finset
lemma wL (j:ℕ):∃R:ℕ,0<R∧
  ∀{n m r:ℕ} (G:MG n m),R<=r ->2<=n ->G.ar univ r ->
   ∃A:Finset (Fin m),G.Connected A∧
    ∀S:Finset (Fin n),S.Nonempty ->S≠univ ->
     ((G.cut A S).card:JU)<=(3/4:JU)^j*(G.cut univ S).card:=by
 induction j with
 | zero=>
  refine ⟨1,by decide,λ{n m r} G hr _ hp=>?_⟩
  obtain ⟨F,hF,_⟩:=hp
  let i:Fin r:=⟨0,hr⟩
  refine ⟨F i,(hF i).2.1,λS _ _=>?_⟩
  rw [pow_zero,one_mul]
  exact_mod_cast (show (G.cut (F i) S).card<=(G.cut univ S).card from
   card_le_card (filter_subset_filter _ (subset_univ (F i))))
 | succ j ih=>
  obtain ⟨R,hR,ze⟩:=ih
  obtain ⟨B,hB,yk⟩:=tw
  refine ⟨max B (4*R),by omega,λ{n m r} G hr hn hp=>?_⟩
  obtain ⟨yw,DL⟩:=yk r ((le_max_left _ _).trans hr)
  obtain ⟨A,hA,xS⟩:=DL n m G hn hp
  have BZ:(R:JU)<=cG r:=by
   have hrr:(4*R:JU)<=r:=by exact_mod_cast (le_max_right B (4*R)).trans hr
   linarith [yw.lower,(Nat.cast_nonneg R:(0:JU)<=R)]
  obtain ⟨T,hT,ht⟩:=ze (G.restrict A) (Nat.cast_le.mp BZ) hn
   (G.qg A hA)
  refine ⟨cR A T,(G.dg A T).mp hT,λS hS hSu=>?_⟩
  have h₁:=ht S hS hSu
  rw [G.jO,G.jO,lift_univ]at h₁
  have h₂:((G.cut A S).card:JU)<=(3/4:JU)*(G.cut univ S).card:=by
   refine (xS S hS hSu).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
   linarith [yw.vP,yw.wS]
  rw[pow_succ,mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
lemma wY (ε:JU) (hε:0<ε):∃k₀:ℕ,0<k₀∧
  ∀{n m k:ℕ} (G:MG n m),k₀<=k ->2<=n ->G.aC k ->
   ∃A:Finset (Fin m),G.Connected A∧
    ∀S:Finset (Fin n),S.Nonempty ->S≠univ ->
     ((G.cut A S).card:JU)<=ε*(G.cut univ S).card:=by
 obtain ⟨j,hj⟩:=exists_pow_lt_of_lt_one hε (show (3/4:JU)<1 by norm_num)
 obtain ⟨R,hR,ze⟩:=wL j
 refine ⟨2*R,by omega,λ{n m k} G hk hn hc=>?_⟩
 have hp:G.ar univ (k/2):=by
  apply G.jm (by omega) (by omega)
  exact λS hS hSu=>(by omega:2*(k/2)<=k).trans (hc S hS hSu)
 obtain ⟨A,hA,xS⟩:=ze G (by omega) hn hp
 exact ⟨A,hA,λS hS hSu=>(xS S hS hSu).trans
  (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _))⟩
end OAI.Thin.MG
namespace OMA.zj
open SimpleGraph
def aj {V:Type*} (S:Set V):Set (Sym2 V):=
 {e| ∃u∈S,∃v∉S,s(u,v)=e}
@[simp] theorem cM {V:Type*} {S:Set V} {u v:V}:
  s(u,v)∈aj S↔(u∈S∧v∉S)∨(v∈S∧u∉S):=by
 constructor
 ·rintro ⟨a,ha,b,hb,hab⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩
  exacts [Or.inl ⟨ha,hb⟩,Or.inr ⟨ha,hb⟩]
 ·rintro (⟨hu,hv⟩| ⟨hv,hu⟩)
  ·exact ⟨u,hu,v,hv,rfl⟩
  ·exact ⟨v,hv,u,hu,Sym2.eq_swap⟩
def cut {V:Type*} (G:SimpleGraph V) (S:Set V):Set (Sym2 V):=
 G.edgeSet∩aj S
lemma we {V:Type*} {G H:SimpleGraph V} (hle:H<=G) (S:Set V):
 cut H S⊆cut G S:=λ_ he=>⟨edgeSet_mono hle he.1,he.2⟩
lemma kP {V:Type*} {G:SimpleGraph V} {S:Set V} {u v:V}
  (h:G.Reachable u v) (hu:u∈S)
  (hS:∀⦃a b⦄,G.Adj a b ->a∈S ->b∈S):v∈S:=by
 rw[reachable_eq_reflTransGen]at h
 induction h with
 | refl=>exact hu
 | tail _ Jf ih=>exact hS Jf ih
lemma cS {V:Type*} [Finite V] (G:SimpleGraph V) (k:ℕ):
  G.IsEdgeConnected k↔
   ∀S:Set V,S.Nonempty ->Sᶜ.Nonempty ->k<=(cut G S).ncard:=by
 classical
 constructor
 ·intro h S ⟨u,hu⟩ ⟨v,hv⟩
  by_contra! hlt
  have hc:(cut G S).encard<(k:ℕ∞):=by
   rw[<-(Set.toFinite (cut G S)).cast_ncard_eq]
   exact_mod_cast hlt
  refine hv (kP (h u v hc) hu ?_)
  intro a b hab ha
  by_contra hb
  obtain ⟨hg,he⟩:=deleteEdges_adj.mp hab
  exact he ⟨hg,cM.mpr (Or.inl ⟨ha,hb⟩)⟩
 ·intro h u v X hX
  by_contra hnr
  let S:Set V:={w| (G.deleteEdges X).Reachable u w}
  have hs:cut G S⊆X:=by
   intro e he
   obtain ⟨a,ha,b,hb,rfl⟩:=he.2
   by_contra hn
   exact hb (Reachable.trans ha (deleteEdges_adj.mpr ⟨he.1,hn⟩).reachable)
  have hle:=h S ⟨u,Reachable.rfl⟩ ⟨v,hnr⟩
  have hkn:(k:ℕ∞)<=(cut G S).encard:=by
   rw[<-(Set.toFinite (cut G S)).cast_ncard_eq]
   exact_mod_cast hle
  exact (not_lt_of_ge (hkn.trans (Set.encard_mono hs))) hX
lemma tb {V:Type*} (G T:SimpleGraph V) (S:Set V):
  cut (G.deleteEdges T.edgeSet) S=cut G S\cut T S:=by
 rw[cut,edgeSet_deleteEdges]
 ext e
 simp only[cut,Set.mem_inter_iff,Set.mem_sdiff]
 tauto
lemma pn {V:Type*} [Finite V] {G T:SimpleGraph V} {k:ℕ} {ε:JU}
  (hle:T<=G) (hG:G.IsEdgeConnected k)
  (ze:∀S:Set V,S.Nonempty ->Sᶜ.Nonempty ->
   ((cut T S).ncard:JU)<=ε*(cut G S).ncard):
  (G.deleteEdges T.edgeSet).IsEdgeConnected ⌈(1 -ε)*(k:JU)⌉₊:=by
 apply (cS _ _).mpr
 intro S hS hSc
 rw [tb,Nat.ceil_le]
 by_cases hε:ε<=1
 ·have xL:((cut G S\cut T S).ncard:JU)+(cut T S).ncard=(cut G S).ncard:=by
   exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset (we hle S)
  have hc:(k:JU)<=(cut G S).ncard:=by
   exact_mod_cast (cS G k).mp hG S hS hSc
  refine (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hε)).trans ?_
  rw [sub_mul,one_mul]
  linarith only[xL,ze S hS hSc]
 ·exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k)).trans
   (Nat.cast_nonneg _)
end OMA.zj
namespace OMA.zj
open SimpleGraph Finset OAI.Thin
private def eC {V I:Type*} (f:I ->Sym2 V) (A:Set I):SimpleGraph V:=
 fromEdgeSet (f '' A)
private lemma jl {V I:Type*} (f:I ->Sym2 V)
  (hf:∀i,¬(f i).IsDiag) (A:Set I):(eC f A).edgeSet=f '' A:=by
 rw[eC,edgeSet_fromEdgeSet]
 apply Disjoint.sdiff_eq_left
 apply Set.disjoint_left.mpr
 rintro _ ⟨i,_,rfl⟩ hd
 exact hf i hd
private lemma eD {n m:ℕ} (M:MG n m) (f:Fin m↪Sym2 (Fin n))
  (hf:∀i,s(M.left i,M.right i)=f i) (A:Finset (Fin m)) (S:Finset (Fin n)):
  (cut (eC f ↑A) (S:Set (Fin n))).ncard=(M.cut A S).card:=by
 have hf':∀i,¬(f i).IsDiag:=by
  intro i
  rw [<-hf i]
  simpa using M.loopless i
 have heq:cut (eC f ↑A) (S:Set (Fin n))=f '' (M.cut A S:Set (Fin m)):=by
  rw[cut,jl _ hf']
  ext e
  constructor
  ·rintro ⟨⟨i,hi,rfl⟩,hc⟩
   refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,rfl⟩
   rw [<-hf i,cM]at hc
   exact hc
  ·rintro ⟨i,hi,rfl⟩
   obtain ⟨hi,hc⟩:=mem_filter.mp hi
   refine ⟨⟨i,hi,rfl⟩,?_⟩
   rw [<-hf i,cM]
   exact hc
 rw[heq,Set.ncard_image_of_injective _ f.injective,Set.ncard_coe_finset]
private lemma nP {V:Type*} [Fintype V] (S:Set V)
  (hS:S.Nonempty) (hSc:Sᶜ.Nonempty):
  ∃F:Finset V,(F:Set V)=S∧F.Nonempty∧F≠Finset.univ:=by
 classical
 let F:=(Set.toFinite S).toFinset
 have hF:(F:Set V)=S:=(Set.toFinite S).coe_toFinset
 refine ⟨F,hF,?_,?_⟩
 ·obtain ⟨u,hu⟩:=hS
  exact ⟨u,show u∈(F:Set V) by rwa[hF]⟩
 ·intro hFu
  rw [<-hF,hFu,Finset.coe_univ,Set.compl_univ]at hSc
  exact Set.not_nonempty_empty hSc
private lemma tx {V:Type*} [Fintype V] {S:Finset V}
  (hS:S.Nonempty) (hSu:S≠Finset.univ):
  (S:Set V).Nonempty∧(S:Set V)ᶜ.Nonempty:=by
 refine ⟨hS,?_⟩
 by_contra h
 apply hSu
 ext x
 simp only[Finset.mem_univ,iff_true]
 by_contra hx
 exact h ⟨x,hx⟩
private lemma rv
  (ε:JU) (hε:0<ε):∃k₀:ℕ,0<k₀∧
   ∀(k n:ℕ),k₀<=k ->2<=n ->∀G:SimpleGraph (Fin n),G.IsEdgeConnected k ->
    ∃T:SimpleGraph (Fin n),T<=G∧T.IsTree∧
     ∀S:Set (Fin n),S.Nonempty ->Sᶜ.Nonempty ->
      ((cut T S).ncard:JU)<=ε*(cut G S).ncard:=by
 classical
 obtain ⟨k₀,Cl,ze⟩:=MG.wY ε hε
 refine ⟨k₀,Cl,?_⟩
 intro k n hk hn G hG
 have hne:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
 let m:=Fintype.card G.edgeSet
 let e:Fin m≃G.edgeSet:=(Fintype.equivFin _).symm
 let f:Fin m↪Sym2 (Fin n):=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
 have hfe:∀i,f i∈G.edgeSet:=λi=>(e i).property
 have hnd:∀i,¬(f i).IsDiag:=λi=>G.not_isDiag_of_mem_edgeSet (hfe i)
 have he:∀i,s((f i).out.1,(f i).out.2)=f i:=λi=>(f i).out_eq
 let M:MG n m:=⟨λi=>(f i).out.1,λi=>(f i).out.2,λi=>by
  have hi:=hnd i
  rwa [<-he i,Sym2.mk_isDiag_iff]at hi⟩
 have Cp:eC f (Finset.univ:Finset (Fin m))=G:=by
  apply edgeSet_inj.mp
  rw [jl _ hnd]
  ext a
  constructor
  ·rintro ⟨i,_,rfl⟩
   exact hfe i
  ·intro ha
   obtain ⟨i,hi⟩:=e.surjective ⟨a,ha⟩
   exact ⟨i,Finset.mem_univ i,congrArg Subtype.val hi⟩
 have hc:M.aC k:=by
  intro S hS hSu
  obtain ⟨hS',hSc⟩:=tx hS hSu
  rw [<-eD M f he,Cp]
  exact (cS G k).mp hG _ hS' hSc
 obtain ⟨A,hA,xS⟩:=ze M hk hn hc
 let H:=eC f (A:Set (Fin m))
 have hHG:H<=G:=by
  change fromEdgeSet _<=G
  rw [fromEdgeSet_le]
  rintro _ ⟨⟨i,_,rfl⟩,_⟩
  exact hfe i
 have hH:H.IsEdgeConnected 1:=(cS H 1).mpr (by
  intro S hS hSc
  obtain ⟨F,rfl,hF,hFu⟩:=nP S hS hSc
  rw [eD M f he]
  exact Finset.card_pos.mpr (hA F hF hFu))
 obtain ⟨T,hTH,hT⟩:=(hH.connected one_ne_zero).exists_isTree_le
 refine ⟨T,hTH.trans hHG,hT,?_⟩
 intro S hS hSc
 obtain ⟨F,rfl,hF,hFu⟩:=nP S hS hSc
 have ht:=xS F hF hFu
 rw [<-eD M f he,<-eD M f he,Cp]at ht
 exact (Nat.cast_le.mpr (Set.ncard_le_ncard (we hTH _))).trans ht
end OMA.zj
theorem OMA.solution : type_of% @OMA.S_mo_37782.main := by
 classical
 intro ε hε
 obtain ⟨k₀,Cl,ze⟩:=OMA.zj.rv ε hε
 refine ⟨k₀,Cl,λk n hk hn G hG=>?_⟩
 obtain ⟨T,hTG,hT,xS⟩:=ze k n hk hn G hG
 exact ⟨T,hTG,hT,_,Nat.le_ceil _,OMA.zj.pn hTG hG xS⟩
end
