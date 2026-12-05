import OMAReductions.R_Green84_green_84_variants_littlewood_R2
open _root_ renaming Real ->zP,mul_le_mul_of_nonneg_left ->EH,mul_le_mul_of_nonneg_right ->sW,HasDerivWithinAt ->vq,UnitAddCircle ->wP,ContinuousOn ->NV,div_le_div_of_nonneg_right ->S7,Complex ->S8,HasDerivAt ->UO,Nat ->UZ,DecidableEq ->U3,mul_nonneg ->U4,abs_of_nonneg ->VK,fourierCoeff ->VY,abs_of_pos ->KO,ZMod ->Me,Int ->Fd,norm_mul ->Gq,add_le_add ->JH,div_le_iff₀ ->k4,IntervalIntegrable ->Xh,lt_of_lt_of_le ->XB,abs_nonneg ->XC,le_div_iff₀ ->XF,Pairwise ->XO,sq_nonneg ->X7,norm_nonneg ->X8,pow_le_pow_left₀ ->Yc,nsmul_eq_mul ->Yd,mul_pos ->Yo,mul_one ->Yp,norm_add_le ->Yr,div_le_div_of_nonneg_left ->lA,if_false ->Wv,hasDerivAt_id ->Wz,fourier ->WH,lt_or_gt_of_ne ->W9,Disjoint ->VZ,mul_assoc ->Wr,lt_of_not_ge ->Ws,abs_mul ->Wt,smul_eq_mul ->Zb,one_mul ->Zd,div_nonpos_of_nonpos_of_nonneg ->Ze,le_add_of_nonneg_right ->Zj,mul_le_mul ->Zn,mul_le_mul_iff_right₀ ->Zq,if_true ->Zr,deriv ->Zw,div_nonneg ->Zy,div_mul_cancel₀ ->Zz,div_eq_mul_inv ->ZF,UnitAddTorus ->YA,le_max_left ->YC,tendsto_natCast_atTop_atTop ->YI,min_le_right ->YJ,le_max_right ->YM,zero_le_one ->YV,mul_comm ->Y1,Summable ->Y3,hasDerivAt_const ->Y5,continuous_const ->Y6,one_div_le_one_div_of_le ->Za,mul_div_assoc ->Yt,pow_ne_zero ->Yx,StrictMono ->aah,dotProduct ->aar,abs_neg ->aas,le_antisymm ->aat,le_abs_self ->aau,sq_pos_of_pos ->aax,pow_nonneg ->aay,min_le_left ->ZP,map_mul ->ZR,div_le_one ->ZS,zero_add ->ZV,pow_le_one₀ ->Z1,continuous_id ->ZI,mul_le_of_le_one_left ->ZL,le_add_of_nonneg_left ->ZM,neg_neg ->aaO,div_pos ->aaP,abs_div ->aaQ,norm_sub_le ->aaT,div_lt_iff₀ ->aa4,add_zero ->aaI,abs_of_nonpos ->aaJ,pow_pos ->aaB,mul_ne_zero ->abq,sub_zero ->abr,pow_two ->abt,not_le_of_gt ->abu,mul_le_of_le_one_right ->abw,if_neg ->abx,mul_nonpos_of_nonpos_of_nonneg ->abE,mul_sub ->abJ,lt_div_iff₀ ->abK,exists_nat_gt ->abL,pow_succ ->abN,hasDerivWithinAt_id ->pH,le_of_not_gt ->abg,abs_sub_comm ->abh,zero_sub ->abn,sub_self ->abo,norm_div ->abp,map_smul ->aa5,le_total ->aa6,if_pos ->aa7,continuousOn_const ->aa8,add_nonneg ->aa9,Measurable ->ab3,one_div ->ace,norm_sum_le ->acf,fourier_coe_apply ->acg,one_le_pow₀ ->acp,one_smul ->abX,add_comm ->qO,mul_add ->abT,continuousOn_id ->acK,sub_add_cancel ->acN,norm_neg ->acO,le_trans ->acP,le_of_lt ->acQ,gt_mem_nhds ->acT,norm_smul ->acZ,self_mem_nhdsWithin ->ac1,mul_left_comm ->ac4,neg_le_abs ->acu,mul_left_cancel₀ ->acv,norm_sub_le_norm_sub_add_norm_sub ->acG,true_and ->ac5,mul_neg ->ac6,map_sum ->ac7,map_sub ->ac8,map_add ->ac9,fourierCoeff_eq_intervalIntegral ->ada,abs_pow ->adb,abs_inv ->ade,Monotone ->adi
open Real renaming sqrt ->xG,pi ->RJ,smoothTransition ->SI,norm_eq_abs ->SK,log ->Xf,sqrt_nonneg ->XE,exp ->WE,sq_sqrt ->YO,sqrt_mul ->aam,pi_pos ->ZQ,sqrt_eq_rpow ->aaR,sqrt_sq ->aby,sqrt_le_sqrt ->abz,pi_gt_three ->abY,exp_pos ->abV,norm_exp_I_mul_ofReal_sub_one_le ->ac0,sqrt_div ->acr
open Fintype renaming card ->y9,sum_prod_type ->Zo,card_pos ->YH,card_prod ->aaw,card_fin ->aaZ,prod_sum ->abG,card_coe ->abH,card_subtype ->abQ,card_congr ->ab4,sum_bool ->abZ,sum_sum_type ->acW
open Complex renaming I ->Ro,norm_real ->VN,exp ->VT,ofReal_zero ->XM,conj_ofReal ->YU,norm_conj ->aag,exp_add ->ZW,norm_exp ->aa2,norm_ofNat ->aaG,exp_conj ->abI,norm_I ->ab7,ofReal_re ->aci,ofReal_im ->acj,mul_re ->acX,conj_I ->acY,ofReal_one ->acC,ofReal_add ->acD
open UnitAddTorus renaming mFourier ->Rq,mFourier_zero ->aaV,mFourier_neg ->ab9,mFourier_add ->acd
open Finset renaming sum_le_sum ->S6,sum_congr ->UG,mem_univ ->Kq,card_le_card ->K6,mul_sum ->Nk,Icc ->Xd,sum_const ->Xg,card_univ ->Xm,sum_add_distrib ->XL,sum_sub_distrib ->Ww,card_biUnion_le ->Zk,sum_coe_sort ->Zm,univ ->Zt,sum_mul ->Zu,mem_filter ->ZD,card_empty ->ZE,sdiff_subset ->YS,card_image_of_injective ->Y9,single_le_sum ->Yz,sum_nonneg ->aaf,sum_comm ->aai,mem_union_right ->aak,prod_mul_distrib ->ZO,sum_const_zero ->aaM,mem_union_left ->aaN,sum_insert ->aaS,filter_subset ->aaW,card_union_le ->aaX,sum_le_sum_of_subset_of_nonneg ->aa0,range ->aa1,inter_subset_inter ->aa3,card_le_card_sdiff_add_card ->aaF,sum_neg_distrib ->abC,prod_congr ->abD,univ_nonempty ->abd,sum_div ->ab5,mem_Icc ->ab6,sum_filter ->ach,mem_insert_of_mem ->abW,prod_div_distrib ->ab1,exists_min_image ->abR,prod_const_one ->acM,prod_le_prod ->ac2,induction_on ->ac3,card_sdiff_add_card_eq_card ->acA,prod_const ->adl,card_union_add_card_inter ->adn
open intervalIntegral renaming integral_add_adjacent_intervals ->S9,integral_congr ->Km,integral_const_mul ->Xc,norm_integral_le_of_norm_le_const ->Xb,integral_mono_on ->Zl,integral_eq_sub_of_hasDerivAt_of_le ->Zp,integral_add ->Yy,integral_const ->aaA,intervalIntegral_conj ->aaU,integral_sub ->abO,norm_integral_le_of_norm_le ->qH,integral_congr_Ioo_of_le ->acJ,norm_integral_min_max ->acR,integral_comp_mul_sub ->acS,integral_comp_neg ->acw
open AddCircle renaming haarAddCircle ->U6,equivIoc ->aaH,liftIoc ->acn,coe_sub ->aco,toCircle ->acF,liftIco_zero_coe_apply ->adq
open Nat renaming cast_nonneg ->VO,zero_lt_one ->XG,succ_le_of_lt ->aac,floor ->aad,cast_mul ->ZU,cast_zero ->ZJ,mod_add_div ->aaC,cast_add ->abA,mul_le_mul_right ->abP,sub_add_cancel ->ab2,succ_pos ->acH,mod_lt ->acy,mul_comm ->adf,lt_succ_of_le ->adg,cast_sum ->adh
open Function renaming Injective ->Xi,Involutive ->V6,Surjective ->YQ,comp_def ->aae,Bijective ->acz
open Bool renaming false_eq_true ->XD
open Fin renaming last ->Yq,snoc ->ZH,lastCases ->aap,snoc_last ->abM,ext ->abl,cases ->abm,sum_univ_three ->acB,snoc_castSucc ->ado
open AddMonoidAlgebra renaming single ->Zi,coeff_add ->ab8,support_coeff_mul_subset ->acL,single_mul_single ->acE
open Convex renaming norm_image_sub_le_of_norm_hasDerivWithin_le ->Zv
open Sum renaming elim ->ZG,elim_inr ->abj,elim_inl ->abk
open Classical renaming choose_spec ->Y4,choose ->abS
open Real.smoothTransition renaming contDiff ->Y7,zero_of_nonpos ->aaj,one_of_one_le ->aan,nonneg ->abe,le_one ->abf
open Int renaming cast_natCast ->Y8,floor ->ZK,ceil ->aaL,natCast_nonneg ->aaE,cast_neg ->abB,cast_add ->adk
open Subtype renaming ext ->aal
open Module renaming Dual ->aao
open ZMod renaming toAddCircle ->aaq,card ->abF,intCast_zmod_eq_zero_iff_dvd ->acq
open Pi renaming neg_apply ->aav
open False renaming elim ->aaz
open Set renaming Icc ->ZT
open ContinuousMap renaming coe_mk ->aaY
open Prod renaming ext ->aaK,snd ->acU
open Circle renaming norm_coe ->aaD
open Finsupp renaming support_single_subset ->abb,mem_support_iff ->ab0
open NeZero renaming pos ->p8
open Equiv renaming apply_symm_apply ->acI,ofBijective ->adp
open LinearMap renaming smul_apply ->acV,ext ->acs
noncomputable section
open scoped BigOperators
open Set
namespace aR.Partition
lemma oZ {a b c d:zP} (aj:a< b) (gZ:c< d)
  (h:VZ (Icc a b) (Icc c d)):b< c\/d< a:=by
 by_cases t:b< c
 ·
  exact Or.inl t
 ·
  right
  by_contra o
  have J:max a c∈Icc a b:=
   ⟨YC _ _,max_le aj.le (abg t)⟩
  have O:max a c∈Icc c d:=
   ⟨YM _ _,max_le (abg o) gZ.le⟩
  exact Set.disjoint_left.mp h J O
theorem M4 {ι:Type*} [Fintype ι] (a b:ι->zP)
  (ai:∀i,a i< b i)
  (bg:XO (λ i j=>b i<=a j\/b j<=a i)):
  ∃e:Fin (y9 ι)≃ ι,
   aah (λ i=>a (e i))/\∀i j,i< j->b (e i)<=a (e j):=by
 classical
 have O:Xi a:=by
  intro i j o
  by_contra t
  rcases bg t with h | h<;>linarith [ai i,ai j]
 letI:LinearOrder ι:=LinearOrder.lift' a O
 let e:=Fintype.orderIsoFinOfCardEq ι rfl
 have he:aah (λ i=>a (e i)):=by
  intro i j o;exact e.strictMono o
 refine ⟨e.toEquiv,he,?_⟩;intro i j o;rcases bg (e.injective.ne (ne_of_lt o)) with h | h
 ·
  exact h
 ·
  have h':=he o
  have J:=ai (e j)
  exfalso;linarith
theorem EZ {ι:Type*} [Fintype ι] (a b:ι->zP)
  (ai:∀i,a i< b i)
  (bG:XO (λ i j=>VZ (Icc (a i) (b i)) (Icc (a j) (b j)))):
  ∃e:Fin (y9 ι)≃ ι,
   aah (λ i=>a (e i))/\∀i j,i< j->b (e i)< a (e j):=by
 have t:XO (λ i j=>b i< a j\/b j< a i):=
  λ i j o=>oZ (ai i) (ai j) (bG o)
 obtain ⟨e,he,_⟩:=M4 a b ai (λ i j o=>(t o).imp acQ acQ)
 refine ⟨e,he,?_⟩;intro i j o;rcases t (e.injective.ne (ne_of_lt o)) with h | h
 ·
  exact h
 ·
  have O:=he o
  have J:=ai (e j)
  exfalso;linarith
def gapLeft {n:UZ} (L:zP) (b:Fin n->zP):Fin (n+1)->zP:=
 abm L b
def gapRight {n:UZ} (H:zP) (a:Fin n->zP):Fin (n+1)->zP:=
 aap H a
@[simp] lemma z8 {n:UZ} (L:zP) (b:Fin n->zP):
  gapLeft L b 0=L:=rfl
@[simp] lemma Je {n:UZ} (L:zP) (b:Fin n->zP) (i:Fin n):
  gapLeft L b i.succ=b i:=rfl
@[simp] lemma i9 {n:UZ} (H:zP) (a:Fin n->zP):
  gapRight H a (Yq n)=H:=by simp [gapRight]
@[simp] lemma eW {n:UZ} (H:zP) (a:Fin n->zP) (i:Fin n):
  gapRight H a i.castSucc=a i:=by simp [gapRight]
lemma OE {n:UZ} (H:zP) (a:Fin (n+1)->zP):
  gapRight H a 0=a 0:=by simpa using eW H a (0:Fin (n+1))
lemma WT {n:UZ} (L:zP) (b:Fin (n+1)->zP):
  gapLeft L b (Yq (n+1))=b (Yq n):=rfl
theorem gaps_positive {n:UZ} {L H:zP} (d2:L< H) (a b:Fin n->zP)
  (ha:∀i,L< a i) (hb:∀i,b i< H)
  (hs:∀i j,i< j->b i< a j):
  ∀j,gapLeft L b j< gapRight H a j:=by
 cases n with
 | zero=>
  intro j
  have hj:j=Yq 0:=abl (by omega)
  subst j;rw [i9];exact d2
 | succ n=>
  intro j
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [WT,i9] using hb (Yq n)
  ·
   rw [eW]
   refine abm ?_ (λ k=>?_) i
   ·
    simpa using ha 0
   ·
    change b k.castSucc< a k.succ;exact hs _ _ Fin.castSucc_lt_succ
theorem Rr {n:UZ} (L H:zP) (a b:Fin n->zP):
  (∑ j,(gapRight H a j - gapLeft L b j))=H - L - ∑ i,(b i - a i):=by
 have t:(∑ j,gapLeft L b j)=L+∑ i,b i:=by
  rw [Fin.sum_univ_succ];simp
 have o:(∑ j,gapRight H a j)=(∑ i,a i)+H:=by
  rw [Fin.sum_univ_castSucc];simp
 rw [Ww,t,o,Ww];ring
lemma WS {n:UZ} (L:zP) (b:Fin (n+1)->zP) (j:Fin (n+1)):
  gapLeft L b j.succ=gapLeft (b 0) (λ i=>b i.succ) j:=by
 refine abm ?_ (λ i=>?_) j<;>rfl
lemma Wi {n:UZ} (H:zP) (a:Fin (n+1)->zP) (j:Fin (n+1)):
  gapRight H a j.succ=gapRight H (λ i=>a i.succ) j:=by
 refine aap ?_ (λ i=>?_) j
 ·
  simp
 ·
  rw [eW];simpa only [Fin.castSucc_succ] using eW H a i.succ
theorem SY {n:UZ} {L H:zP} (d2:L< H) (a b:Fin n->zP)
  (ha:∀i,L< a i) (ai:∀i,a i< b i) (hb:∀i,b i< H)
  (hs:∀i j,i< j->b i< a j) {x:zP} (hx:x∈Icc L H):
  (∃i,x∈Icc (a i) (b i))\/
   ∃j,x∈Icc (gapLeft L b j) (gapRight H a j):=by
 induction n generalizing L H with
 | zero=>
  right;refine ⟨Yq 0,?_⟩;rw [i9];exact hx
 | succ n ih=>
  by_cases J:x<=a 0
  ·
   right
   exact ⟨0,by simpa only [z8,OE,Set.mem_Icc] using And.intro hx.1 J⟩
  by_cases t:x<=b 0
  ·
   exact Or.inl ⟨0,acQ (Ws J),t⟩
  have O:x∈Icc (b 0) H:=⟨acQ (Ws t),hx.2⟩
  have o:∀i:Fin n,b 0< a i.succ:=λ i=>hs 0 i.succ (by
   change (0:UZ)< i.val+1
   exact acH _)
  have fL:∀i j:Fin n,i< j->b i.succ< a j.succ:=
   λ i j aM=>hs _ _ (Fin.succ_lt_succ_iff.mpr aM)
  rcases ih (hb 0) (λ i=>a i.succ) (λ i=>b i.succ) o
   (λ i=>ai i.succ) (λ i=>hb i.succ) fL O with h | h
  ·
   obtain ⟨i,hi⟩:=h;exact Or.inl ⟨i.succ,hi⟩
  ·
   obtain ⟨j,hj⟩:=h;right
   exact ⟨j.succ,by simpa only [WS,Wi] using hj⟩
end aR.Partition
noncomputable section
open Set
namespace aR.Partition
theorem NA {n:UZ} {L H:zP} (d2:L<=H)
  (a b:Fin (n+1)->zP) (ha:aah a) (ai:∀i,a i< b i)
  (br:∀i,L<=a i/\b i<=H)
  (bg:∀i j,i< j->b i<=a j)
  (aC:∀x∈Icc L H,∃i,x∈Icc (a i) (b i)):
  ∃s:Fin (n+2)->zP,aah s/\s 0=L/\s (Yq (n+1))=H/\
   ∀i,s i.castSucc=a i/\s i.succ=b i:=by
 have O:adi b:=by
  intro i j t;rcases lt_or_eq_of_le t with h | h
  ·
   exact (bg i j h).trans (ai j).le
  ·
   subst j;exact le_rfl
 have bj:a 0=L:=by
  obtain ⟨i,hi⟩:=aC L ⟨le_rfl,d2⟩;exact aat ((ha.monotone (Fin.zero_le i)).trans hi.1) (br 0).1
 have hlast:b (Yq n)=H:=by
  obtain ⟨i,hi⟩:=aC H ⟨d2,le_rfl⟩;exact aat (br (Yq n)).2 (hi.2.trans (O (Fin.le_last i)))
 have o:∀i:Fin n,b i.castSucc=a i.succ:=by
  intro i;apply aat (bg _ _ Fin.castSucc_lt_succ)
  by_contra h
  have hg:b i.castSucc< a i.succ:=Ws h
  let x:=(b i.castSucc+a i.succ)/2
  have hx:x∈Icc L H:=by
   constructor<;>dsimp [x]<;>
    linarith [(br i.castSucc).1,ai i.castSucc,ai i.succ,(br i.succ).2]
  obtain ⟨j,hj⟩:=aC x hx
  by_cases J:j<=i.castSucc
  ·
   have ab:=O J
   dsimp [x] at hj;linarith [hj.2]
  ·
   have t:i.succ<=j:=by
    have h':i.castSucc< j:=Ws J
    exact_mod_cast h'
   have ac:=ha.monotone t
   dsimp [x] at hj;linarith [hj.1]
 have hs (i:Fin (n+1)):gapRight H a i.succ=b i:=by
  refine aap ?_ (λ j=>?_) i
  ·
   simpa only [Fin.succ_last,i9] using hlast.symm
  ·
   rw [<-Fin.castSucc_succ,eW];exact (o j).symm
 refine ⟨gapRight H a,?_,?_,i9 H a,λ i=>⟨eW H a i,hs i⟩⟩
 ·
  apply Fin.strictMono_iff_lt_succ.mpr;intro i;rw [eW,hs];exact ai i
 ·
  rw [OE,bj]
theorem E0 {ι:Type*} [Fintype ι] {L H:zP} (d2:L<=H)
  (a b:ι->zP) (ai:∀i,a i< b i)
  (br:∀i,L<=a i/\b i<=H)
  (bg:XO (λ i j=>b i<=a j\/b j<=a i))
  (aC:∀x∈Icc L H,∃i,x∈Icc (a i) (b i)):
  ∃m:UZ,0< m/\∃(s:Fin (m+1)->zP) (e:Fin m ≃ ι),
   aah s/\s 0=L/\s (Yq m)=H/\
   ∀i,s i.castSucc=a (e i)/\s i.succ=b (e i):=by
 classical
 obtain ⟨o,_⟩:=aC L ⟨le_rfl,d2⟩
 have aQ:0< y9 ι:=Fintype.card_pos_iff.mpr ⟨o⟩
 obtain ⟨n,hn⟩:∃n,y9 ι=n+1:=Nat.exists_eq_succ_of_ne_zero aQ.ne'
 obtain ⟨e,he,J⟩:∃e:Fin (n+1)≃ ι,
   aah (λ i=>a (e i))/\∀i j,i< j->b (e i)<=a (e j):=by
  rw [<-hn];exact M4 a b ai bg
 have hc:∀x∈Icc L H,∃i,x∈Icc (a (e i)) (b (e i)):=by
  intro x hx;obtain ⟨i,hi⟩:=aC x hx
  exact ⟨e.symm i,by simpa using hi⟩
 obtain ⟨s,hs,fJ,O,t⟩:=NA d2
  (λ i=>a (e i)) (λ i=>b (e i)) he (λ i=>ai (e i))
  (λ i=>br (e i)) J hc
 exact ⟨n+1,acH _,s,e,hs,fJ,O,t⟩
def extend {m:UZ} (s:Fin (m+1)->zP) (i:UZ):zP:=
 s ⟨min i m,adg (YJ _ _)⟩
lemma extend_eq {m:UZ} (s:Fin (m+1)->zP) (i:Fin (m+1)):
  extend s i=s i:=by
 unfold extend
 congr 1;apply abl;exact min_eq_left (Nat.le_of_lt_succ i.isLt)
lemma TU {m:UZ} {s:Fin (m+1)->zP} (hs:adi s):
  adi (extend s):=by
 intro i j o;apply hs;exact min_le_min_right m o
lemma oK {m:UZ} (s:Fin (m+1)->zP):
  extend s 0=s 0/\extend s m=s (Yq m):=by
 constructor
 ·
  simpa using extend_eq s (0:Fin (m+1))
 ·
  exact extend_eq s (Yq m)
end aR.Partition
noncomputable section
open Set
namespace aR.Partition
theorem lV {ι Y:Type*} [Finite ι] [TopologicalSpace Y]
  {L H:zP} (d2:L<=H) (a b:ι->zP) (f:ι->zP->Y)
  (hc:∀i,NV (f i) (Icc (a i) (b i)))
  (aC:∀x∈Icc L H,∃i,x∈Icc (a i) (b i))
  (dJ:∀i j x,x∈Icc (a i) (b i)->x∈Icc (a j) (b j)->f i x=f j x):
  ∃F:zP->Y,NV F (Icc L H)/\
   ∀i,EqOn F (f i) (Icc (a i) (b i)):=by
 classical
 obtain ⟨o,_⟩:=aC L ⟨le_rfl,d2⟩
 let F (x:zP):=if h:∃i,x∈Icc (a i) (b i)
  then f (abS h) x else f o x
 have he (i:ι):EqOn F (f i) (Icc (a i) (b i)):=by
  intro x t
  have J:∃i,x∈Icc (a i) (b i):=⟨i,t⟩
  dsimp only [F];rw [dif_pos J];exact dJ _ _ x (Y4 J) t
 have O:NV F (⋃ i,Icc (a i) (b i)):=
  (locallyFinite_of_finite _).continuousOn_iUnion (λ _=>isClosed_Icc)
   (λ i=>(hc i).congr (he i))
 refine ⟨F,O.mono ?_,he⟩;intro x t;obtain ⟨i,hi⟩:=aC x t;exact Set.mem_iUnion.mpr ⟨i,hi⟩
def reflection {Y:Type*} (σ:Y->Y) (F:zP->Y) (t:zP):Y:=
 if t<=1/2 then F t else σ (F (1-t))
lemma jS {Y:Type*} (σ:Y->Y) (F:zP->Y) {t:zP}
  (ht:t<=1/2):reflection σ F t=F t:=aa7 ht
lemma lC {Y:Type*} (σ:Y->Y) (F:zP->Y)
  (b7:σ (F (1/2))=F (1/2)) {t:zP} (ht:1/2<=t):
  reflection σ F t=σ (F (1-t)):=by
 rcases lt_or_eq_of_le ht with h | h
 ·
  exact abx (abu h)
 ·
  rw [<-h,jS σ F le_rfl]
  simpa only [show (1-(1/2):zP)=1/2 by ring] using b7.symm
lemma Bn {Y:Type*} (σ:Y->Y) (F:zP->Y)
  (aI:V6 σ) (b7:σ (F (1/2))=F (1/2)) (t:zP):
  reflection σ F (1-t)=σ (reflection σ F t):=by
 rcases lt_trichotomy t (1/2) with h | h | h
 ·
  rw [jS σ F h.le,lC σ F b7 (by linarith)]
  congr 2;ring
 ·
  subst t
  rw [show (1-(1/2):zP)=1/2 by ring,jS σ F le_rfl]
  exact b7.symm
 ·
  rw [lC σ F b7 h.le,jS σ F (by linarith),aI]
lemma Fp {Y:Type*} (σ:Y->Y) (F:zP->Y) (Q:Y->Prop)
  (aI:∀y,Q y->Q (σ y)) (hF:∀t∈Icc 0 (1/2),Q (F t))
  {t:zP} (ht:t∈Icc 0 1):Q (reflection σ F t):=by
 unfold reflection
 split_ifs with h
 ·
  exact hF t ⟨ht.1,h⟩
 ·
  exact aI _ (hF (1-t) ⟨by linarith [ht.2],by linarith⟩)
def vP {Y:Type*} [TopologicalSpace Y] (F:zP->Y)
  (hc:NV F (Icc 0 1)) (he:F 0=F 1):C(wP,Y) where
 toFun:=AddCircle.liftIco 1 0 F
 continuous_toFun:=AddCircle.liftIco_zero_continuous he hc
lemma w7 {Y:Type*} [TopologicalSpace Y] (F:zP->Y)
  (hc:NV F (Icc 0 1)) (he:F 0=F 1) {t:zP} (ht:t∈Icc 0 1):
  vP F hc he (t:wP)=F t:=by
 by_cases o:t=1
 ·
  subst t;change AddCircle.liftIco (1:zP) 0 F (1:zP)=F 1
  rw [show ((1:zP):wP)=((0:zP):wP) by simp]
  rw [adq (by norm_num:(0:zP)∈Ico 0 1)]
  exact he
 ·
  exact adq ⟨ht.1,lt_of_le_of_ne ht.2 o⟩
end aR.Partition
namespace aR.Quadratic
open Filter MeasureTheory Set
open scoped Topology Interval
noncomputable def kernel (z:S8) (x:zP):S8:=
 VT (-z*(x:S8)^2)
lemma WB (z:S8) (x:zP):kernel z x=VT (-z*(x:S8)^2):=by
 unfold kernel
 rfl
lemma jQ (z:S8):Continuous (kernel z):=by
 unfold kernel
 fun_prop
lemma VA (z:S8) (x:zP):kernel z (-x)=kernel z x:=by
 simp [kernel]
lemma Xk (z:S8) (x:zP):
  ‖kernel z x‖=WE (-z.re*x^2):=by
 exact norm_cexp_neg_mul_sq z x
lemma qV {z:S8} (hz:0<=z.re) (x:zP):
  ‖kernel z x‖<=1:=by
 rw [Xk,Real.exp_le_one_iff];exact abE (neg_nonpos.mpr hz) (X7 x)
lemma Qz (z:S8) (x:zP):
  UO (kernel z) (-(2*z)*(x:S8)*kernel z x) x:=by
 refine ((((hasDerivAt_pow 2 (x:S8)).const_mul (-z)).cexp).comp_ofReal).congr_deriv ?_;dsimp [kernel];ring
lemma T9 {a b:zP} (ha:0< a) (aj:a<=b):
  (∫ x in a..b,(1:zP)/x^2)=1/a - 1/b:=by
 have o (x:zP) (h:x∈Icc a b):x ≠ 0:=(ha.trans_le h.1).ne'
 have J:NV (λ x:zP=>1/x^2) (Icc a b):=
  continuousOn_const.div (continuousOn_id.pow 2) (λ x h=>Yx _ (o x h))
 have t (x:zP) (h:x∈Icc a b):
   UO (λ x:zP=> -(1/x)) (1/x^2) x:=by
  simpa only [ace,aaO] using! (hasDerivAt_inv (o x h)).neg
 have h:=Zp aj
  (continuousOn_const.div acK o |>.neg)
  (λ x h=>t x (Ioo_subset_Icc_self h)) (J.intervalIntegrable_of_Icc aj)
 convert h using 1;dsimp;ring
lemma LG {z:S8} (hz:z ≠ 0) {a b:zP}
  (ha:0< a) (aj:a<=b):
  (∫ x in a..b,kernel z x)=
   -(kernel z b/(b:S8) - kernel z a/(a:S8)+
    ∫ x in a..b,kernel z x/(x:S8)^2)/(2*z):=by
 have t (x:zP) (h:x∈Icc a b):(x:S8)≠ 0:=
  Complex.ofReal_ne_zero.mpr (ha.trans_le h.1).ne'
 have J:NV (λ x:zP=>kernel z x/(x:S8)) (Icc a b):=
  (jQ z).continuousOn.div Complex.continuous_ofReal.continuousOn t
 have o:NV (λ x:zP=>kernel z x/(x:S8)^2) (Icc a b):=
  (jQ z).continuousOn.div
   (Complex.continuous_ofReal.continuousOn.pow 2) (λ x h=>Yx _ (t x h))
 have O (x:zP) (h:x∈Icc a b):
   UO (λ x:zP=>kernel z x/(x:S8))
    (-(2*z)*kernel z x - kernel z x/(x:S8)^2) x:=by
  refine ((Qz z x).div (Wz x).ofReal_comp (t x h)).congr_deriv ?_;dsimp;field_simp [t x h]
 have hi:Xh (kernel z) volume a b:=
  (jQ z).intervalIntegrable a b
 have hj:Xh (λ x:zP=>kernel z x/(x:S8)^2) volume a b:=
  o.intervalIntegrable_of_Icc aj
 have h:=Zp aj J
  (λ x h=>O x (Ioo_subset_Icc_self h)) ((hi.const_mul (-(2*z))).sub hj)
 rw [abO (hi.const_mul _) hj,
  Xc] at h
 field_simp [hz]
 linear_combination -h
lemma NG {z:S8} (hz:0<=z.re) (ep:z ≠ 0)
  {a b:zP} (ha:0< a) (aj:a<=b):
  ‖∫ x in a..b,kernel z x‖<=1/(‖z‖*a):=by
 have O:0< b:=ha.trans_le aj
 have o (x:zP) (h:x∈Icc a b):0< x:=ha.trans_le h.1
 have J:NV (λ x:zP=>kernel z x/(x:S8)^2) (Icc a b):=
  (jQ z).continuousOn.div
   (Complex.continuous_ofReal.continuousOn.pow 2)
   (λ x h=>Yx _ (Complex.ofReal_ne_zero.mpr (o x h).ne'))
 have t:NV (λ x:zP=>1/x^2) (Icc a b):=
  continuousOn_const.div (continuousOn_id.pow 2)
   (λ x h=>Yx _ (o x h).ne')
 have hint:‖∫ x in a..b,kernel z x/(x:S8)^2‖<=1/a - 1/b:=by
  refine (intervalIntegral.norm_integral_le_integral_norm aj).trans ?_;rw [<-T9 ha aj]
  apply Zl aj
   (J.norm.intervalIntegrable_of_Icc aj) (t.intervalIntegrable_of_Icc aj)
  intro x h;simp only [abp,norm_pow,VN,SK,KO (o x h)];exact S7 (qV hz x) (X7 x)
 have ag (x:zP) (o:0< x):‖kernel z x/(x:S8)‖<=1/x:=by
  rw [abp,VN,SK,KO o];exact S7 (qV hz x) o.le
 rw [LG ep ha aj,abp,acO,Gq,aaG]
 calc
  _<=((1/b+1/a)+(1/a - 1/b))/(2*‖z‖):=by
   apply S7 _ (by positivity)
   exact (Yr _ _).trans
    (JH ((aaT _ _).trans (JH (ag b O) (ag a ha))) hint)
  _=1/(‖z‖*a):=by
   field_simp;ring
noncomputable def dH:S8:=
 (RJ/(-Ro))^(1/2:S8)
lemma A8 {r a:zP} (hr:0< r) (ha:0< a):
  ‖(RJ/((r:S8) - Ro))^(1/2:S8)/2 -
    ∫ x in 0..a,kernel ((r:S8) - Ro) x‖<=1/a:=by
 let z:S8:=(r:S8) - Ro
 have o:0< z.re:=by simpa [z] using hr
 have J:z ≠ 0:=λ h=>by simp [h] at o
 have bA:1<=‖z‖:=by simpa [z] using Complex.abs_im_le_norm z
 have hi:Integrable (kernel z):=integrable_cexp_neg_mul_sq o
 have ht:‖∫ x in Ioi a,kernel z x‖<=1/a:=by
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hi.integrableOn
   (tendsto_id:Tendsto (λ b:zP=>b) atTop atTop)).norm
  filter_upwards [eventually_ge_atTop a] with b aj
  exact (NG o.le J ha aj).trans
   (lA YV ha (by nlinarith))
 have t:=intervalIntegral.integral_interval_add_Ioi
  (a:=(0:zP)) (b:=a) hi.integrableOn hi.integrableOn
 have O:(∫ x in Ioi (0:zP),kernel z x)=(RJ/z)^(1/2:S8)/2:=
  integral_gaussian_complex_Ioi o
 rw [O] at t
 have bq:(RJ/z)^(1/2:S8)/2 - ∫ x in 0..a,kernel z x=
   ∫ x in Ioi a,kernel z x:=by linear_combination -t
 change ‖(RJ/z)^(1/2:S8)/2 - ∫ x in 0..a,kernel z x‖<=1/a;rw [bq];exact ht
lemma BK {a:zP} (ha:0< a):
    ‖dH/2 - ∫ x in 0..a,kernel (-Ro) x‖<=1/a:=by
  have o:(RJ:S8)/(-Ro)∈Complex.slitPlane:=by
    apply Or.inr
    simp [div_neg,Complex.div_I,Real.pi_ne_zero]
  have hp:ContinuousAt
      (λ r:zP=>(RJ:S8)/((r:S8) - Ro)) 0:=
    continuousAt_const.div
      (Complex.continuous_ofReal.continuousAt.sub continuousAt_const) (by simp)
  have t:ContinuousAt
      (λ r:zP=>((RJ:S8)/((r:S8) - Ro))^(1/2:S8)/2) 0:=by
    exact (Filter.Tendsto.cpow hp tendsto_const_nhds (by simpa using o)).div_const 2
  have hi:Continuous (λ r:zP=>∫ x in 0..a,kernel ((r:S8)-Ro) x):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=λ (r:zP) (x:zP)=>kernel ((r:S8)-Ro) x)
      (by change Continuous (λ p:zP × zP=>kernel ((p.1:S8)-Ro) p.2)
          unfold kernel; fun_prop) 0 a
  have J:=(t.sub hi.continuousAt).norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:zP)))
  have ag:∀ᶠ r:zP in 𝓝[>] (0:zP),
      ‖(RJ/((r:S8)-Ro))^(1/2:S8)/2 -
          ∫ x in 0..a,kernel ((r:S8)-Ro) x‖<=1/a:=by
    filter_upwards [ac1] with r hr
    exact A8 hr ha
  simpa [dH] using le_of_tendsto J ag
lemma CH (z:S8) (a:zP):
  (∫ x in -a..a,kernel z x)=2*∫ x in 0..a,kernel z x:=by
 have hi:∀u v:zP,Xh (kernel z) volume u v:=
  λ u v=>(jQ z).intervalIntegrable u v
 have o:=S9 (hi (-a) 0) (hi 0 a)
 have he:(∫ x in -a..0,kernel z x)=∫ x in 0..a,kernel z x:=by
  simpa only [VA,neg_zero,aaO] using
   (acw (f:=kernel z) (a:= -a) (b:=0))
 rw [he] at o
 linear_combination -o
lemma EU {a:zP} (ha:0< a):
  ‖dH - ∫ x in -a..a,kernel (-Ro) x‖<=2/a:=by
 rw [CH]
 have he:dH - 2*∫ x in 0..a,kernel (-Ro) x=
   2*(dH/2 - ∫ x in 0..a,kernel (-Ro) x):=by ring
 rw [he,Gq,aaG]
 have h:=EH (BK ha) (show (0:zP)<=2 by norm_num)
 simpa only [mul_one_div] using h
lemma BL:
  dH=(xG RJ:S8)*
   VT (((RJ/4:zP):S8)*Ro):=by
 simp only [dH,div_neg,Complex.div_I,aaO]
 rw [Complex.cpow_def_of_ne_zero
  (abq (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero),
  Complex.log_ofReal_mul ZQ Complex.I_ne_zero,Complex.log_I]
 have he:((Xf RJ:S8)+(RJ:S8)/2*Ro)*(1/2:S8)=
   ((Xf RJ*(1/2):zP):S8)+((RJ/4:zP):S8)*Ro:=by
  push_cast;ring
 rw [he,ZW,<-Complex.ofReal_exp,
  aaR,Real.rpow_def_of_pos ZQ]
lemma wX:‖dH‖=xG RJ:=by
 rw [BL,Gq,VN,SK,
  VK (XE _),aa2]
 simp
lemma nP {a:zP} (ha:0<=a):
  ‖∫ x in 0..a,kernel (-Ro) x‖<=2:=by
 by_cases t:a<=1
 ·
  have h:‖∫ x in 0..a,kernel (-Ro) x‖<=1* |a-0| :=
   Xb
    (λ x _=>qV (by simp) x)
  have O:‖∫ x in 0..a,kernel (-Ro) x‖<=a:=by
   simpa only [abr,VK ha,Zd] using h
  linarith
 ·
  have J:0< a:=lt_trans zero_lt_one (Ws t)
  have o:xG RJ<=2:=by
   nlinarith [YO Real.pi_pos.le,XE RJ,Real.pi_le_four]
  have gS:1/a<=1:=by
   rw [ZS J];exact (Ws t).le
  have he:(∫ x in 0..a,kernel (-Ro) x)=dH/2 -
    (dH/2 - ∫ x in 0..a,kernel (-Ro) x):=by ring
  calc
   _=‖dH/2 -
     (dH/2 - ∫ x in 0..a,kernel (-Ro) x)‖:=congrArg norm he
   _<=‖dH/2‖+
     ‖dH/2 - ∫ x in 0..a,kernel (-Ro) x‖:=aaT _ _
   _<=xG RJ/2+1/a:=by
    rw [abp,wX,aaG];exact JH le_rfl (BK J)
   _<=2:=by linarith
lemma k6 (a:zP):
  ‖∫ x in 0..a,kernel (-Ro) x‖<=2:=by
 rcases aa6 0 a with ha | ha
 ·
  exact nP ha
 ·
  have he:(∫ x in 0..a,kernel (-Ro) x)=
    -(∫ x in 0..-a,kernel (-Ro) x):=by
   calc
    _=∫ x in -a..0,kernel (-Ro) x:=by
     simpa only [VA,neg_zero] using
      (acw (f:=kernel (-Ro)) (a:=0) (b:=a))
    _=_:=intervalIntegral.integral_symm _ _
  rw [he,acO];exact nP (neg_nonneg.mpr ha)
lemma wC (a b:zP):
  ‖∫ x in a..b,kernel (-Ro) x‖<=4:=by
 have hi (u v:zP):Xh (kernel (-Ro)) volume u v:=
  (jQ _).intervalIntegrable u v
 have o:=S9 (hi 0 a) (hi a b)
 have he:(∫ x in a..b,kernel (-Ro) x)=
   (∫ x in 0..b,kernel (-Ro) x) - ∫ x in 0..a,kernel (-Ro) x:=by
  linear_combination o
 rw [he]
 exact (aaT _ _).trans
  (by linarith [k6 a,k6 b])
lemma H7 {c:zP} (hc:c ≠ 0) (d a b:zP):
  ‖∫ x in a..b,kernel (-Ro) (c*x+d)‖<=4/ |c| :=by
 rw [intervalIntegral.integral_comp_mul_add (f:=kernel (-Ro)) hc d,
  acZ,SK,ade]
 have h:=EH
  (wC (c*a+d) (c*b+d)) (inv_nonneg.mpr (XC c))
 simpa only [ZF,Y1] using h
end aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology
namespace aR.aP
theorem y7 {a b:zP} (aj:a<=b)
  {F F':zP->S8}
  (hF:∀t∈Icc a b,vq F (F' t) (Icc a b) t)
  (ix:NV F' (Icc a b)):
  (∫ t in a..b,F' t)=F b - F a:=by
 apply Zp aj
 ·
  exact λ t o=>(hF t o).continuousWithinAt
 ·
  intro t o;exact (hF t (Ioo_subset_Icc_self o)).hasDerivAt (Icc_mem_nhds o.1 o.2)
 ·
  exact ix.intervalIntegrable_of_Icc aj
theorem jB {a b:zP} (aj:a<=b)
  {F F':zP->zP}
  (hF:∀t∈Icc a b,vq F (F' t) (Icc a b) t)
  (ix:NV F' (Icc a b)):
  (∫ t in a..b,F' t)=F b - F a:=by
 apply Zp aj
 ·
  exact λ t o=>(hF t o).continuousWithinAt
 ·
  intro t o;exact (hF t (Ioo_subset_Icc_self o)).hasDerivAt (Icc_mem_nhds o.1 o.2)
 ·
  exact ix.intervalIntegrable_of_Icc aj
theorem n9 {a b Q:zP} (aj:a<=b)
  {q q':zP->zP}
  (hq:∀t∈Icc a b,vq q (q' t) (Icc a b) t)
  (c5:NV q' (Icc a b))
  (ag:∀t∈Icc a b, |q t| <=Q)
  (bc:(∀t∈Icc a b,0<=q' t)\/(∀t∈Icc a b,q' t<=0)):
  (∫ t in a..b, |q' t|)<=2*Q:=by
 have h:=jB aj hq c5
 have O:=abs_le.mp (ag a ⟨le_rfl,aj⟩)
 have hb:=abs_le.mp (ag b ⟨aj,le_rfl⟩)
 rcases bc with aQ | aS
 ·
  have J:(∫ t in a..b, |q' t|)=∫ t in a..b,q' t:=by
   apply Km;intro t o;rw [uIcc_of_le aj] at o;exact VK (aQ t o)
  rw [J,h];linarith
 ·
  have J:(∫ t in a..b, |q' t|)=∫ t in a..b, -q' t:=by
   apply Km;intro t o;rw [uIcc_of_le aj] at o;exact aaJ (aS t o)
  rw [J,intervalIntegral.integral_neg,h];linarith
theorem jq {a b:zP} (aj:a<=b)
  {f f' E:zP->S8} {v q q':zP->zP}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:NV f' (Icc a b))
  (hE:∀t∈Icc a b,
   vq E (Ro*(v t:S8)*E t) (Icc a b) t)
  (hq:∀t∈Icc a b,vq q (q' t) (Icc a b) t)
  (c5:NV q' (Icc a b))
  (bI:∀t∈Icc a b,v t*q t=1):
  Ro*(∫ t in a..b,f t*E t)=
   f b*E b*(q b:S8) - f a*E a*(q a:S8) -
    ∫ t in a..b,E t*(f' t*(q t:S8)+f t*(q' t:S8)):=by
 have J:NV f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have O:NV E (Icc a b):=λ t o=>(hE t o).continuousWithinAt
 have ex:NV q (Icc a b):=λ t o=>(hq t o).continuousWithinAt
 have gz:NV (λ t=>(q t:S8)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn ex
 have gE:NV (λ t=>(q' t:S8)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn c5
 have cc:∀t∈Icc a b,
   vq (λ t=>f t*E t*(q t:S8))
    (Ro*(f t*E t)+
     E t*(f' t*(q t:S8)+f t*(q' t:S8))) (Icc a b) t:=by
  intro t o
  have bq:(v t:S8)*(q t:S8)=1:=by exact_mod_cast bI t o
  refine (((hf t o).mul (hE t o)).mul (hq t o).ofReal_comp).congr_deriv ?_
  calc
   _=Ro*(f t*E t)*((v t:S8)*(q t:S8))+
     E t*(f' t*(q t:S8)+f t*(q' t:S8)):=by
      simp only [Pi.mul_apply];ring
   _=_:=by rw [bq,Yp]
 have c2:Xh (λ t=>f t*E t) volume a b:=
  (J.mul O).intervalIntegrable_of_Icc aj
 have ce:Xh
   (λ t=>E t*(f' t*(q t:S8)+f t*(q' t:S8))) volume a b:=
  (O.mul ((cm.mul gz).add (J.mul gE))).intervalIntegrable_of_Icc aj
 have ew:=y7 aj cc
  ((continuousOn_const.mul (J.mul O)).add
   (O.mul ((cm.mul gz).add (J.mul gE))))
 rw [Yy (c2.const_mul _) ce,
  Xc] at ew
 linear_combination ew
theorem rO {a b M Q:zP} (aj:a<=b)
  (hM:0<=M) (_hQ:0<=Q)
  {f f' E:zP->S8} {v q q':zP->zP}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:NV f' (Icc a b))
  (hE:∀t∈Icc a b,
   vq E (Ro*(v t:S8)*E t) (Icc a b) t)
  (hq:∀t∈Icc a b,vq q (q' t) (Icc a b) t)
  (c5:NV q' (Icc a b))
  (bI:∀t∈Icc a b,v t*q t=1)
  (bH:∀t∈Icc a b,‖f t‖<=M)
  (cF:∀t∈Icc a b,‖E t‖=1)
  (dc:∀t∈Icc a b, |q t| <=Q)
  (bc:(∀t∈Icc a b,0<=q' t)\/(∀t∈Icc a b,q' t<=0)):
  ‖∫ t in a..b,f t*E t‖<=
   Q*(4*M+∫ t in a..b,‖f' t‖):=by
 have o:=jq aj hf cm hE hq c5 bI
 have bf:=n9 aj hq c5 dc bc
 have ds:‖∫ t in a..b,E t*(f' t*(q t:S8)+f t*(q' t:S8))‖<=
   Q*(∫ t in a..b,‖f' t‖)+M*∫ t in a..b, |q' t| :=by
  calc
   _<=∫ t in a..b,Q*‖f' t‖+M* |q' t| :=by
    apply qH aj
    ·
     filter_upwards [] with t ht
     have O:t∈Icc a b:=Ioc_subset_Icc_self ht
     rw [Gq,cF t O,Zd]
     calc
      _<=‖f' t*(q t:S8)‖+‖f t*(q' t:S8)‖:=Yr _ _
      _=‖f' t‖* |q t| +‖f t‖* |q' t| :=by
       simp only [Gq,VN,SK]
      _<=Q*‖f' t‖+M* |q' t| :=by
       rw [Y1 Q]
       exact JH (EH (dc t O) (X8 _))
        (sW (bH t O) (XC _))
    ·
     exact (((continuousOn_const.mul cm.norm).add
      (continuousOn_const.mul c5.abs)).intervalIntegrable_of_Icc aj)
   _=_:=by
    have aa:Xh (λ t=>Q*‖f' t‖) volume a b:=
     (continuousOn_const.mul cm.norm).intervalIntegrable_of_Icc aj
    have J:Xh (λ t=>M* |q' t|) volume a b:=
     (continuousOn_const.mul c5.abs).intervalIntegrable_of_Icc aj
    rw [Yy aa J,
     Xc,Xc]
 have cr (t:zP) (ht:t∈Icc a b):‖f t*E t*(q t:S8)‖<=M*Q:=by
  rw [Gq,Gq,cF t ht,Yp,VN,SK];exact Zn (bH t ht) (dc t ht) (XC _) hM
 calc
  _=‖Ro*(∫ t in a..b,f t*E t)‖:=by rw [Gq,ab7,Zd]
  _=_:=congrArg norm o
  _<=‖f b*E b*(q b:S8) - f a*E a*(q a:S8)‖+
    ‖∫ t in a..b,E t*(f' t*(q t:S8)+f t*(q' t:S8))‖:=aaT _ _
  _<=(M*Q+M*Q)+
    (Q*(∫ t in a..b,‖f' t‖)+M*∫ t in a..b, |q' t|):=by
   exact JH ((aaT _ _).trans
    (JH (cr b ⟨aj,le_rfl⟩) (cr a ⟨le_rfl,aj⟩))) ds
  _<=Q*(4*M+∫ t in a..b,‖f' t‖):=by
   nlinarith [EH bf hM]
theorem lU {a b M d:zP} (aj:a<=b)
  (hM:0<=M) (hd:0< d)
  {f f' E:zP->S8} {v v':zP->zP}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:NV f' (Icc a b))
  (hE:∀t∈Icc a b,
   vq E (Ro*(v t:S8)*E t) (Icc a b) t)
  (hv:∀t∈Icc a b,vq v (v' t) (Icc a b) t)
  (iq:NV v' (Icc a b))
  (bH:∀t∈Icc a b,‖f t‖<=M)
  (cF:∀t∈Icc a b,‖E t‖=1)
  (cG:∀t∈Icc a b,d<= |v t|)
  (bc:(∀t∈Icc a b,0<=v' t)\/(∀t∈Icc a b,v' t<=0)):
  ‖∫ t in a..b,f t*E t‖<=
   (4*M+∫ t in a..b,‖f' t‖)/d:=by
 have J (t:zP) (o:t∈Icc a b):v t ≠ 0:=
  abs_pos.mp (hd.trans_le (cG t o))
 have io:NV v (Icc a b):=λ t o=>(hv t o).continuousWithinAt
 have hq:∀t∈Icc a b,
   vq (λ t=>(v t)⁻¹) (-v' t/(v t)^2) (Icc a b) t:=
  λ t o=>(hv t o).inv (J t o)
 have c5:NV (λ t=> -v' t/(v t)^2) (Icc a b):=
  iq.neg.div (io.pow 2) (λ t o=>Yx _ (J t o))
 have O (t:zP) (o:t∈Icc a b): |(v t)⁻¹| <=1/d:=by
  rw [ade,<-ace];exact Za hd (cG t o)
 have aa:(∀t∈Icc a b,0<= -v' t/(v t)^2)\/
   (∀t∈Icc a b, -v' t/(v t)^2<=0):=by
  rcases bc with hp | hn
  ·
   right
   exact λ t o=>Ze (neg_nonpos.mpr (hp t o)) (X7 _)
  ·
   left
   exact λ t o=>Zy (neg_nonneg.mpr (hn t o)) (X7 _)
 have h:=rO aj hM (acQ (one_div_pos.mpr hd))
  hf cm hE hq c5 (λ t o=>mul_inv_cancel₀ (J t o)) bH cF O aa
 simpa only [ace,ZF,Y1,Yp] using h
theorem UN {a b K:zP} (aj:a<=b) (_hK:0<=K)
  {f f' E F:zP->S8}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:NV f' (Icc a b))
  (hF:∀t∈Icc a b,vq F (E t) (Icc a b) t)
  (hE:NV E (Icc a b))
  (hFa:F a=0) (i0:∀t∈Icc a b,‖F t‖<=K):
  ‖∫ t in a..b,f t*E t‖<=K*(‖f b‖+∫ t in a..b,‖f' t‖):=by
 have c3:NV f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have J:NV F (Icc a b):=λ t o=>(hF t o).continuousWithinAt
 have be:∀t∈Icc a b,
   vq (λ t=>f t*F t)
    (f' t*F t+f t*E t) (Icc a b) t:=λ t o=>(hf t o).mul (hF t o)
 have h1:Xh (λ t=>f' t*F t) volume a b:=
  (cm.mul J).intervalIntegrable_of_Icc aj
 have h2:Xh (λ t=>f t*E t) volume a b:=
  (c3.mul hE).intervalIntegrable_of_Icc aj
 have O:=y7 aj be ((cm.mul J).add (c3.mul hE))
 rw [Yy h1 h2,hFa,mul_zero,abr] at O
 have ds:‖∫ t in a..b,f' t*F t‖<=K*∫ t in a..b,‖f' t‖:=by
  calc
   _<=∫ t in a..b,K*‖f' t‖:=by
    apply qH aj
    ·
     filter_upwards [] with t o
     rw [Gq,Y1 K];exact EH (i0 t (Ioc_subset_Icc_self o)) (X8 _)
    ·
     exact (continuousOn_const.mul cm.norm).intervalIntegrable_of_Icc aj
   _=_:=Xc _ _
 have bq:(∫ t in a..b,f t*E t)=f b*F b - ∫ t in a..b,f' t*F t:=by
  linear_combination O
 rw [bq]
 calc
  _<=‖f b*F b‖+‖∫ t in a..b,f' t*F t‖:=aaT _ _
  _<=‖f b‖*K+K*∫ t in a..b,‖f' t‖:=by
   rw [Gq];exact JH (EH (i0 b ⟨aj,le_rfl⟩) (X8 _)) ds
  _=_:=by ring
noncomputable def phase (x:zP):S8:=VT (Ro*(x:S8))
theorem phase_eq (x:zP):phase x=VT (Ro*(x:S8)):=by
 unfold phase
 rfl
theorem q6 (x:zP):‖phase x‖=1:=by
 rw [phase,aa2];simp
theorem GZ {a b t:zP} {φ v:zP->zP}
  (b3:vq φ (v t) (Icc a b) t):
  vq (λ t=>phase (φ t))
   (Ro*(v t:S8)*phase (φ t)) (Icc a b) t:=by
 have h:=(b3.ofReal_comp.const_mul Ro).cexp
 exact h.congr_deriv (by dsimp [phase]; ring)
theorem G7 (x y:zP):‖phase x - phase y‖<= |x-y| :=by
 have o:phase x - phase y=phase y*(phase (x-y) - 1):=by
  have t:phase y*phase (x-y)=phase x:=by
   rw [phase,phase,<-ZW];congr 1;push_cast;ring
  rw [abJ,t,Yp]
 rw [o,Gq,q6,Zd]
 simpa only [phase,SK] using
  (ac0 (x:=x-y))
theorem x7 {a b M d:zP} (aj:a<=b)
  (hM:0<=M) (hd:0< d)
  {f f':zP->S8} {φ v v':zP->zP}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:NV f' (Icc a b))
  (b3:∀t∈Icc a b,vq φ (v t) (Icc a b) t)
  (hv:∀t∈Icc a b,vq v (v' t) (Icc a b) t)
  (iq:NV v' (Icc a b))
  (bH:∀t∈Icc a b,‖f t‖<=M)
  (cG:∀t∈Icc a b,d<= |v t|)
  (bc:(∀t∈Icc a b,0<=v' t)\/(∀t∈Icc a b,v' t<=0)):
  ‖∫ t in a..b,f t*phase (φ t)‖<=
   (4*M+∫ t in a..b,‖f' t‖)/d:=
 lU aj hM hd hf cm
  (λ t ht=>GZ (b3 t ht)) hv iq bH
  (λ t _=>q6 (φ t)) cG bc
theorem continuous_phase:Continuous phase:=
 Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
theorem JX (z w:S8) (x y:zP):
  ‖z*phase x - w*phase y‖<=‖z-w‖+‖w‖* |x-y| :=by
 have o:z*phase x - w*phase y=
   (z-w)*phase x+w*(phase x - phase y):=by ring
 rw [o]
 calc
  _<=‖(z-w)*phase x‖+‖w*(phase x - phase y)‖:=Yr _ _
  _=‖z-w‖+‖w‖*‖phase x - phase y‖:=by rw [Gq,Gq,q6,Yp]
  _<=_:=JH le_rfl (EH (G7 x y)
   (X8 w))
theorem Cz {c r L K N:zP}
  (hr:0<=r) (hL:0<=L) (hK:0<=K) (hN:0<=N)
  {f:zP->S8} {φ ψ:zP->zP} {z:S8}
  (hf:NV f (Icc (c-r) (c+r)))
  (b3:NV φ (Icc (c-r) (c+r)))
  (ik:NV ψ (Icc (c-r) (c+r)))
  (cA:∀t∈Icc (c-r) (c+r),‖f t-z‖<=L* |t-c|)
  (fc:∀t∈Icc (c-r) (c+r), |φ t-ψ t| <=K* |t-c|^3):
  ‖(∫ t in (c-r)..(c+r),f t*phase (N*φ t)) -
   z*∫ t in (c-r)..(c+r),phase (N*ψ t)‖<=
    2*L*r^2+2*‖z‖*N*K*r^4:=by
 have aj:c-r<=c+r:=by linarith
 have ab:NV (λ t=>phase (N*φ t)) (Icc (c-r) (c+r)):=
  continuous_phase.comp_continuousOn (continuousOn_const.mul b3)
 have J:NV (λ t=>phase (N*ψ t)) (Icc (c-r) (c+r)):=
  continuous_phase.comp_continuousOn (continuousOn_const.mul ik)
 have aa:Xh (λ t=>f t*phase (N*φ t)) volume (c-r) (c+r):=
  (hf.mul ab).intervalIntegrable_of_Icc aj
 have O:Xh (λ t=>z*phase (N*ψ t)) volume (c-r) (c+r):=
  (continuousOn_const.mul J).intervalIntegrable_of_Icc aj
 rw [<-Xc,
  <-abO aa O]
 have aU (t:zP) (o:t∈Icc (c-r) (c+r)):
   ‖f t*phase (N*φ t) - z*phase (N*ψ t)‖<=
    L*r+‖z‖*(N*(K*r^3)):=by
  have fn: |t-c| <=r:=abs_le.mpr ⟨by linarith [o.1],by linarith [o.2]⟩
  have dB: |t-c|^3<=r^3:=Yc (XC _) fn 3
  have aL: |N*φ t - N*ψ t| <=N*(K*r^3):=by
   rw [<-abJ,Wt,VK hN]
   exact EH
    ((fc t o).trans (EH dB hK)) hN
  exact (JX (f t) z (N*φ t) (N*ψ t)).trans
   (JH ((cA t o).trans (EH fn hL))
    (EH aL (X8 z)))
 calc
  _<=(L*r+‖z‖*(N*(K*r^3)))* |(c+r)-(c-r)| :=by
   apply Xb;intro t o;apply aU t;exact (uIcc_of_le aj)▸ uIoc_subset_uIcc o
  _=2*L*r^2+2*‖z‖*N*K*r^4:=by
   rw [VK (by linarith:0<=(c+r)-(c-r))]
   ring
end aR.aP
namespace aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology ComplexConjugate
noncomputable def wave (A B C t:zP):S8:=
 VT (Ro*((A*t^2+B*t+C:zP):S8))
lemma wave_eq (A B C t:zP):wave A B C t=
  VT (Ro*((A*t^2+B*t+C:zP):S8)):=by
 unfold wave
 rfl
lemma continuous_wave (A B C:zP):Continuous (wave A B C):=by
 unfold wave
 fun_prop
lemma norm_wave (A B C t:zP):‖wave A B C t‖=1:=by
 rw [wave,aa2]
 simp only [acX,Complex.I_re,Complex.I_im,aci,
  acj,zero_mul,Zd,abo,Real.exp_zero]
lemma Yv (A B C t:zP):
  wave (-A) (-B) (-C) t=conj (wave A B C t):=by
 rw [wave,wave,<-abI];congr 1;simp only [ZR,acY,YU];push_cast;ring
lemma l7 {A:zP} (hA:0< A) (B C a b:zP):
  ‖∫ t in a..b,wave A B C t‖<=4/xG A:=by
 let s:=xG A
 let d:=B/(2*s)
 let q:=C-d^2
 have o:0< s:=Real.sqrt_pos.mpr hA
 have O:s^2=A:=YO hA.le
 have hd:2*s*d=B:=by dsimp [d]; field_simp
 have ck (t:zP):A*t^2+B*t+C=q+(s*t+d)^2:=by
  symm
  calc
   _=s^2*t^2+(2*s*d)*t+C:=by dsimp [q]; ring
   _=_:=by rw [O,hd]
 have he (t:zP):wave A B C t=
   VT (Ro*(q:S8))*kernel (-Ro) (s*t+d):=by
  rw [wave,ck];rw [WB];simp only [acD,Complex.ofReal_pow,abT,ZW,aaO]
 have bq:(∫ t in a..b,wave A B C t)=
   VT (Ro*(q:S8))*
    ∫ t in a..b,kernel (-Ro) (s*t+d):=by
  simp_rw [he];exact Xc _ _
 have J:‖VT (Ro*(q:S8))‖=1:=by
  rw [aa2];simp
 rw [bq,Gq,J,Zd];simpa only [KO o] using H7 o.ne' d a b
lemma J4 {A:zP} (hA:A ≠ 0) (B C a b:zP):
  ‖∫ t in a..b,wave A B C t‖<=4/xG |A| :=by
 rcases W9 hA with aS | aQ
 ·
  have h:=l7 (neg_pos.mpr aS) (-B) (-C) a b
  have he:(∫ t in a..b,wave (-A) (-B) (-C) t)=
    conj (∫ t in a..b,wave A B C t):=by
   simp_rw [Yv];exact aaU
  rw [he,aag] at h;simpa only [abs_of_neg aS] using h
 ·
  simpa only [KO aQ] using l7 aQ B C a b
theorem oW {A a b:zP} (hA:A ≠ 0) (aj:a<=b)
  (B C:zP) {f f':zP->S8}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:NV f' (Icc a b)):
  ‖∫ t in a..b,f t*wave A B C t‖<=
   (4/xG |A|)*(‖f b‖+∫ t in a..b,‖f' t‖):=by
 apply aR.aP.UN aj (by positivity)
  hf cm (F:=λ t=>∫ x in a..t,wave A B C x)
 ·
  intro t _;exact ((continuous_wave A B C).integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt
 ·
  exact (continuous_wave A B C).continuousOn
 ·
  simp
 ·
  intro t _;exact J4 hA B C a t
end aR.Quadratic
namespace aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology ComplexConjugate
noncomputable def centered (A c q t:zP):S8:=
 wave (A/2) (-A*c) (q+A*c^2/2) t
lemma q9 (A c q t:zP):centered A c q t=
  VT (Ro*((q+A*(t-c)^2/2:zP):S8)):=by
 unfold centered
 rw [wave_eq];congr 1;push_cast;ring
lemma pJ (A c q:zP):Continuous (centered A c q):=by
 unfold centered
 exact continuous_wave _ _ _
lemma Ov (A c q t:zP):‖centered A c q t‖=1:=by
 unfold centered
 exact norm_wave _ _ _ _
lemma W7 (A c q t:zP):
  centered (-A) c (-q) t=conj (centered A c q t):=by
 rw [q9,q9,<-abI];congr 1;simp only [ZR,acY,YU];push_cast;ring
noncomputable def cE (A:zP):S8:=
 (xG (|A|/2))⁻¹ • (if 0< A then dH else conj dH)
lemma F5 {A:zP} (hA:0< A):
  cE A=(xG (A/2))⁻¹ • dH:=by
 simp [cE,hA,KO hA]
lemma F6 {A:zP} (hA:A< 0):
  cE A=conj (cE (-A)):=by
 simp [cE,hA.not_gt,neg_pos.mpr hA,aas]
lemma Qt (A:zP):
  ‖cE A‖=xG RJ/xG (|A|/2):=by
 unfold cE
 rw [acZ,SK,ade,VK (XE _)]
 split_ifs<;>simp only [aag,wX,ZF,Y1]
lemma l9 {A r:zP} (hA:0< A) (hr:0< r)
  (c q:zP):
  ‖(∫ t in (c-r)..(c+r),centered A c q t) -
    VT (Ro*(q:S8))*cE A‖<=4/(A*r):=by
 let s:=xG (A/2)
 have o:0< s:=Real.sqrt_pos.mpr (by positivity)
 have bS:s^2=A/2:=YO (by positivity)
 have he (t:zP):centered A c q t=
   VT (Ro*(q:S8))*kernel (-Ro) (s*(t-c)):=by
  have ck:A*(t-c)^2/2=(s*(t-c))^2:=by
   rw [mul_pow,bS];ring
  rw [q9,ck,WB];simp only [acD,Complex.ofReal_pow,abT,ZW,aaO]
 have hi:(∫ t in (c-r)..(c+r),kernel (-Ro) (s*(t-c)))=
   s⁻¹ • ∫ t in -(s*r)..(s*r),kernel (-Ro) t:=by
  have h:=acS (f:=kernel (-Ro))
   (a:=c-r) (b:=c+r) o.ne' (s*c)
  have a1:s*(c-r)-s*c= -(s*r):=by ring
  have aG:s*(c+r)-s*c=s*r:=by ring
  rw [a1,aG] at h;simpa only [abJ] using h
 have bq:(∫ t in (c-r)..(c+r),centered A c q t) -
   VT (Ro*(q:S8))*cE A=
   VT (Ro*(q:S8))*
    (s⁻¹ • ((∫ t in -(s*r)..(s*r),kernel (-Ro) t) - dH)):=by
  simp_rw [he];rw [Xc,hi,F5 hA,smul_sub];dsimp [s];ring
 have O:‖VT (Ro*(q:S8))‖=1:=by
  rw [aa2];simp
 rw [bq,Gq,O,Zd,acZ,SK,
  ade,KO o,norm_sub_rev]
 calc
  _<=s⁻¹*(2/(s*r)):=EH
   (EU (Yo o hr)) (inv_nonneg.mpr o.le)
  _=4/(A*r):=by
   have J:A=2*s^2:=by linarith
   rw [J];field_simp;ring
lemma qw {A r:zP} (hA:A ≠ 0) (hr:0< r) (c q:zP):
  ‖(∫ t in (c-r)..(c+r),centered A c q t) -
    VT (Ro*(q:S8))*cE A‖<=4/(|A| *r):=by
 rcases W9 hA with aS | aQ
 ·
  have h:=l9 (neg_pos.mpr aS) hr c (-q)
  have hi:(∫ t in (c-r)..(c+r),centered (-A) c (-q) t)=
    conj (∫ t in (c-r)..(c+r),centered A c q t):=by
   simp_rw [W7];exact aaU
  have he:VT (Ro*((-q:zP):S8))=
    conj (VT (Ro*(q:S8))):=by
   rw [<-abI];congr 1;simp
  rw [hi,he] at h
  have o:cE (-A)=conj (cE A):=by
   simpa using (congrArg conj (F6 aS)).symm
  rw [o,<-ZR,<-ac8,aag] at h;simpa only [abs_of_neg aS] using h
 ·
  simpa only [KO aQ] using l9 aQ hr c q
lemma Oc (A c q t:zP):
  UO (centered A c q)
   (Ro*((A*(t-c):zP):S8)*centered A c q t) t:=by
 have o:UO (λ x:zP=>q+A*(x-c)^2/2) (A*(t-c)) t:=by
  refine (((((Wz t).sub_const c).pow 2).const_mul A).div_const 2
   |>.const_add q).congr_deriv ?_
  dsimp;ring
 have he:centered A c q=λ x:zP=>VT (Ro*((q+A*(x-c)^2/2:zP):S8)):=
  funext (q9 A c q)
 rw [he]
 exact ((o.ofReal_comp.const_mul Ro).cexp).congr_deriv (by ring)
lemma CY {A c q r L:zP} (hr:0<=r) (hL:0<=L)
  {g:zP->S8} (hg:Continuous g)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|):
  ‖(∫ t in (c-r)..(c+r),g t*centered A c q t) -
    g c*∫ t in (c-r)..(c+r),centered A c q t‖<=2*L*r^2:=by
 have J:c-r<=c+r:=by linarith
 have hi:Xh (λ t=>g t*centered A c q t) volume (c-r) (c+r):=
  (hg.mul (pJ A c q)).intervalIntegrable _ _
 have hj:Xh (λ t=>g c*centered A c q t) volume (c-r) (c+r):=
  (continuous_const.mul (pJ A c q)).intervalIntegrable _ _
 rw [<-Xc,<-abO hi hj]
 calc
  _<=(L*r)* |(c+r)-(c-r)| :=by
   apply Xb;intro t O
   have o:t∈Icc (c-r) (c+r):=(uIcc_of_le J)▸ uIoc_subset_uIcc O
   have fn: |t-c| <=r:=abs_le.mpr ⟨by linarith [o.1],by linarith [o.2]⟩
   rw [<-sub_mul,Gq,Ov,Yp];exact (bL t o).trans (EH fn hL)
  _=2*L*r^2:=by rw [VK (by linarith)]; ring
lemma D5 {A c q r L M:zP} (hA:A ≠ 0) (hr:0< r)
  (hL:0<=L) {g:zP->S8} (hg:Continuous g) (hM:‖g c‖<=M)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|):
  ‖(∫ t in (c-r)..(c+r),g t*centered A c q t) -
    g c*(VT (Ro*(q:S8))*cE A)‖<=
   2*L*r^2+4*M/(|A| *r):=by
 have J:=CY (A:=A) (q:=q) hr.le hL hg bL
 have o:=qw hA hr c q
 have he:(∫ t in (c-r)..(c+r),g t*centered A c q t) -
   g c*(VT (Ro*(q:S8))*cE A)=
   ((∫ t in (c-r)..(c+r),g t*centered A c q t) -
    g c*∫ t in (c-r)..(c+r),centered A c q t)+
   g c*((∫ t in (c-r)..(c+r),centered A c q t) -
    VT (Ro*(q:S8))*cE A):=by ring
 rw [he];refine (Yr _ _).trans (JH J ?_);rw [Gq]
 calc
  _<=M*(4/(|A| *r)):=Zn hM o (X8 _) ((X8 _).trans hM)
  _=_:=by ring
lemma xg {A r p s c q M V:zP} (hA:A ≠ 0) (hr:0< r)
  (hps:p<=s) (hM:0<=M) {g g':zP->S8}
  (hg:∀t,UO g (g' t) t) (dZ:Continuous g')
  (ag:∀t,‖g t‖<=M) (bf:(∫ t in p..s,‖g' t‖)<=V)
  (b8:∀t∈Icc p s,r<= |t-c|):
  ‖∫ t in p..s,g t*centered A c q t‖<=(4*M+V)/(|A| *r):=by
 have o:0< |A| *r:=Yo (abs_pos.mpr hA) hr
 have hv (t:zP):UO (λ t:zP=>A*(t-c)) A t:=by
  simpa only [Yp,id_eq] using! ((Wz t).sub_const c).const_mul A
 have J:(∀t∈Icc p s,0<=A)\/(∀t∈Icc p s,A<=0):=by
  rcases aa6 0 A with h | h
  ·
   exact Or.inl (λ _ _=>h)
  ·
   exact Or.inr (λ _ _=>h)
 have h:=aR.aP.lU hps hM o
  (λ t _=>(hg t).hasDerivWithinAt) dZ.continuousOn
  (λ t _=>(Oc A c q t).hasDerivWithinAt)
  (λ t _=>(hv t).hasDerivWithinAt) aa8
  (λ t _=>ag t) (λ t _=>Ov A c q t)
  (λ t O=>by rw [Wt]; exact EH (b8 t O) (XC A)) J
 exact h.trans (S7 (JH le_rfl bf) o.le)
lemma DG {a b p s:zP} (gx:p<=a) (_hab:a<=b) (hbs:b<=s)
  {f:zP->S8} (hf:Continuous f) (aN:∀t,t<=a\/b<=t->f t=0):
  (∫ t in p..s,f t)=∫ t in a..b,f t:=by
 have hl:(∫ t in p..a,f t)=0:=by
  calc
   _=∫ t in p..a,(0:S8):=Km (by
    intro t o;rw [uIcc_of_le gx] at o
    exact aN t (Or.inl o.2))
   _=0:=by simp
 have hr:(∫ t in b..s,f t)=0:=by
  calc
   _=∫ t in b..s,(0:S8):=Km (by
    intro t o;rw [uIcc_of_le hbs] at o
    exact aN t (Or.inr o.1))
   _=0:=by simp
 have hi (u v:zP):Xh f volume u v:=hf.intervalIntegrable u v
 have J:=S9 (hi p a) (hi a b)
 have O:=S9 (hi p b) (hi b s)
 rw [hl,ZV] at J;rw [hr,aaI] at O;exact (J.trans O).symm
theorem uO {A a b r L M V c q:zP}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  {g g':zP->S8} (hg:∀t,UO g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|)
  (bf:∀p s:zP,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖(∫ t in a..b,g t*centered A c q t) -
    g c*(VT (Ro*(q:S8))*cE A)‖<=
   2*L*r^2+(12*M+2*V)/(|A| *r):=by
 let p:=min a (c-r)
 let s:=max b (c+r)
 let F:zP->S8:=λ t=>g t*centered A c q t
 have i4:Continuous g:=continuous_iff_continuousAt.mpr (λ t=>(hg t).continuousAt)
 have eZ:Continuous F:=i4.mul (pJ A c q)
 have hi (u v:zP):Xh F volume u v:=eZ.intervalIntegrable u v
 have O:p<=c-r:=YJ _ _
 have iY:c+r<=s:=YM _ _
 have o:(∫ t in p..s,F t)=∫ t in a..b,F t:=by
  apply DG (ZP _ _) aj (YC _ _) eZ;intro t J;change g t*centered A c q t=0;rw [bk t J,zero_mul]
 have hl:‖∫ t in p..(c-r),F t‖<=(4*M+V)/(|A| *r):=by
  apply xg hA hr O hM hg dZ ag (bf _ _ O);intro t J
  rw [aaJ (by linarith [J.2]:t-c<=0)]
  linarith [J.2]
 have hu:‖∫ t in (c+r)..s,F t‖<=(4*M+V)/(|A| *r):=by
  apply xg hA hr iY hM hg dZ ag (bf _ _ iY);intro t J
  rw [VK (by linarith [J.1]:0<=t-c)]
  linarith [J.1]
 have hc:=D5 (A:=A) (q:=q) hA hr hL i4 (ag c) bL
 have az:=S9 (hi p (c-r)) (hi (c-r) (c+r))
 have au:=S9 (hi p (c+r)) (hi (c+r) s)
 have he:(∫ t in a..b,F t) -
   g c*(VT (Ro*(q:S8))*cE A)=
   (∫ t in p..(c-r),F t)+
    ((∫ t in (c-r)..(c+r),F t) -
     g c*(VT (Ro*(q:S8))*cE A))+
   ∫ t in (c+r)..s,F t:=by
  rw [<-o]
  linear_combination -az-au
 change ‖(∫ t in a..b,F t) -
  g c*(VT (Ro*(q:S8))*cE A)‖<=_
 rw [he]
 calc
  _<=(‖∫ t in p..(c-r),F t‖+
    ‖(∫ t in (c-r)..(c+r),F t) -
     g c*(VT (Ro*(q:S8))*cE A)‖)+
    ‖∫ t in (c+r)..s,F t‖:=
   (Yr _ _).trans (JH (Yr _ _) le_rfl)
  _<=((4*M+V)/(|A| *r)+(2*L*r^2+4*M/(|A| *r)))+
    (4*M+V)/(|A| *r):=JH (JH hl hc) hu
  _=_:=by ring
lemma jE {a b:zP} {g E:zP->S8}
  (bk:∀t,t<=a\/b<=t->g t=0):
  (∫ t in a..b,g t*E t)=∫ t:zP,g t*E t:=by
 apply intervalIntegral.integral_eq_integral_of_support_subset;intro t o;change g t*E t ≠ 0 at o;constructor
 ·
  by_contra h
  exact o (by rw [bk t (Or.inl (abg h)),zero_mul])
 ·
  by_contra h
  exact o (by rw [bk t (Or.inr (acQ (Ws h))),zero_mul])
theorem m9 {A a b r L M V c q:zP}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  {g g':zP->S8} (hg:∀t,UO g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|)
  (bf:∀p s:zP,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖(∫ t:zP,g t*centered A c q t) -
    g c*(VT (Ro*(q:S8))*cE A)‖<=
   2*L*r^2+(12*M+2*V)/(|A| *r):=by
 rw [<-jE (E:=centered A c q) bk];exact uO hA aj hr hL hM hg dZ bk ag bL bf
lemma KY {A:zP} (hA:A ≠ 0) (u t:zP):
  centered A (u/A) (-u^2/(2*A)) t=
   VT (Ro*((A*t^2/2-u*t:zP):S8)):=by
 have he: -u^2/(2*A)+A*(t-u/A)^2/2=A*t^2/2-u*t:=by
  field_simp [hA];ring
 rw [q9,he]
theorem s9 {A a b r L M V:zP}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  (u:zP) {g g':zP->S8} (hg:∀t,UO g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀x y:zP,‖g x-g y‖<=L*|x-y|)
  (bf:∀p s:zP,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖(∫ t:zP,g t*VT (Ro*((A*t^2/2-u*t:zP):S8))) -
    g (u/A)*(VT (Ro*((-u^2/(2*A):zP):S8))*cE A)‖<=
   2*L*r^2+(12*M+2*V)/(|A| *r):=by
 have h:=m9
  (c:=u/A) (q:= -u^2/(2*A)) hA aj hr hL hM hg dZ bk ag
  (λ t _=>bL t (u/A)) bf
 simpa only [KY hA] using h
theorem JI {A a b r L M V:zP}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  (u:zP) {g g':zP->S8} (hg:∀t,UO g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀x y:zP,‖g x-g y‖<=L*|x-y|)
  (bf:∀p s:zP,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖∫ t:zP,g t*VT (Ro*((A*t^2/2-u*t:zP):S8))‖<=
   M*(xG RJ/xG (|A|/2))+
    (2*L*r^2+(12*M+2*V)/(|A| *r)):=by
 let Z:=g (u/A)*(VT (Ro*((-u^2/(2*A):zP):S8))*cE A)
 let J:=∫ t:zP,g t*VT (Ro*((A*t^2/2-u*t:zP):S8))
 have O:‖J-Z‖<=2*L*r^2+(12*M+2*V)/(|A| *r):=
  s9 hA aj hr hL hM u hg dZ bk ag bL bf
 have o:‖VT (Ro*((-u^2/(2*A):zP):S8))‖=1:=by
  rw [aa2]
  simp only [acX,Complex.I_re,Complex.I_im,aci,
   acj,zero_mul,Zd,abo,Real.exp_zero]
 have hZ:‖Z‖<=M*(xG RJ/xG (|A|/2)):=by
  dsimp [Z];rw [Gq,Gq,o,Zd,Qt]
  exact sW (ag (u/A)) (by positivity)
 change ‖J‖<=_
 calc
  _=‖(J-Z)+Z‖:=by rw [acN]
  _<=‖J-Z‖+‖Z‖:=Yr _ _
  _<=_:=by linarith
theorem Dw {A a b r L M V:zP}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  (u:zP) {g g':zP->S8} (hg:∀t,UO g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀x y:zP,‖g x-g y‖<=L*|x-y|)
  (bf:∀p s:zP,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  (xG (|A|/2)/xG RJ)*
    ‖∫ t:zP,g t*VT (Ro*((A*t^2/2-u*t:zP):S8))‖<=
   M+(xG (|A|/2)/xG RJ)*
    (2*L*r^2+(12*M+2*V)/(|A| *r)):=by
 have o:0< xG (|A|/2):=Real.sqrt_pos.mpr (by positivity)
 have hp:0< xG RJ:=Real.sqrt_pos.mpr ZQ
 have h:=EH
  (JI hA aj hr hL hM u hg dZ bk ag bL bf)
  (Zy o.le hp.le)
 have he:(xG (|A|/2)/xG RJ)*
   (M*(xG RJ/xG (|A|/2))+
    (2*L*r^2+(12*M+2*V)/(|A| *r)))=
   M+(xG (|A|/2)/xG RJ)*
    (2*L*r^2+(12*M+2*V)/(|A| *r)):=by
  field_simp
 exact h.trans_eq he
end aR.Quadratic
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.Stationary
lemma iQ {a b u v μ:zP} {p q:zP->zP}
  (hp:∀t∈Icc a b,vq p (q t) (Icc a b) t)
  (hq:NV q (Icc a b)) (aJ:∀t∈Icc a b,μ<=q t)
  (hu:u∈Icc a b) (hv:v∈Icc a b) (huv:u<=v):
  μ*(v-u)<=p v-p u:=by
 have o:Icc u v ⊆ Icc a b:=Icc_subset_Icc hu.1 hv.2
 have he:=aP.jB huv
  (λ t J=>(hp t (o J)).mono o) (hq.mono o)
 have hi:=Zl huv
  (intervalIntegrable_const:Xh (λ _:zP=>μ) volume u v)
  ((hq.mono o).intervalIntegrable_of_Icc huv) (λ t J=>aJ t (o J))
 rw [he,aaA] at hi;simpa only [Zb,Y1] using hi
lemma tW {a b c t μ:zP} {p q:zP->zP}
  (hp:∀z∈Icc a b,vq p (q z) (Icc a b) z)
  (hq:NV q (Icc a b)) (aJ:∀z∈Icc a b,μ<=q z)
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  μ*|t-c| <= |p t-p c| :=by
 rcases aa6 c t with hct | htc
 ·
  rw [VK (sub_nonneg.mpr hct)];exact (iQ hp hq aJ hc ht hct).trans (aau _)
 ·
  rw [aaJ (sub_nonpos.mpr htc),abh (p t)]
  have h:=(iQ hp hq aJ ht hc htc).trans (aau _)
  simpa only [neg_sub] using h
lemma Cc {a b c t μ:zP} {p q:zP->zP}
  (hp:∀z∈Icc a b,vq p (q z) (Icc a b) z)
  (hq:NV q (Icc a b))
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ))
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  μ*|t-c| <= |p t-p c| :=by
 rcases aH with aQ | aS
 ·
  exact tW hp hq aQ hc ht
 ·
  have h:=tW (p:=λ z=> -p z) (q:=λ z=> -q z)
   (λ z o=>(hp z o).neg) hq.neg (λ z o=>by linarith [aS z o]) hc ht
  simpa only [neg_sub_neg,abh] using h
lemma Wk {a b t μ:zP} {q:zP->zP}
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ))
  (ht:t∈Icc a b):μ<= |q t| :=by
 rcases aH with aQ | aS
 ·
  exact (aQ t ht).trans (aau _)
 ·
  exact (show μ<= -q t by linarith [aS t ht]).trans (acu _)
lemma M5 {a b μ:zP} {q:zP->zP} (ch:0<=μ)
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ)):
  (∀z∈Icc a b,0<=q z)\/(∀z∈Icc a b,q z<=0):=by
 rcases aH with aQ | aS
 ·
  exact Or.inl (λ z o=>ch.trans (aQ z o))
 ·
  exact Or.inr (λ z o=>(aS z o).trans (neg_nonpos.mpr ch))
theorem k9 {a b aA d M V x:zP} (aj:a<=b)
  (bh:0< aA) (hd:0< d) (hM:0<=M)
  {f f1:zP->S8} {φ p q:zP->zP}
  (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,vq p (q t) (Icc a b) t)
  (hq:NV q (Icc a b))
  (hf:∀t∈Icc a b,vq f (f1 t) (Icc a b) t)
  (cX:NV f1 (Icc a b))
  (ag:∀t∈Icc a b,‖f t‖<=M)
  (bf:(∫ t in a..b,‖f1 t‖)<=V)
  (bJ:∀t∈Icc a b,d<= |p t-x|)
  (bc:(∀t∈Icc a b,0<=q t)\/(∀t∈Icc a b,q t<=0)):
  ‖∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))‖<=(4*M+V)/(aA*d):=by
 have J (t:zP) (o:t∈Icc a b):
   vq (λ z=>aA*(φ z-x*z)) (aA*(p t-x)) (Icc a b) t:=by
  simpa only [Yp] using!
   ((b3 t o).sub ((pH t _).const_mul x)).const_mul aA
 have O (t:zP) (o:t∈Icc a b):
   vq (λ z=>aA*(p z-x)) (aA*q t) (Icc a b) t:=
  ((hp t o).sub_const x).const_mul aA
 have hs:(∀t∈Icc a b,0<=aA*q t)\/(∀t∈Icc a b,aA*q t<=0):=by
  rcases bc with aQ | aS
  ·
   exact Or.inl (λ t o=>U4 bh.le (aQ t o))
  ·
   exact Or.inr (λ t o=>mul_nonpos_of_nonneg_of_nonpos bh.le (aS t o))
 have h:=aP.x7 aj hM (Yo bh hd)
  hf cX J O (continuousOn_const.mul hq) ag
  (λ t o=>by rw [Wt,KO bh]; exact EH (bJ t o) bh.le) hs
 exact h.trans (S7 (JH le_rfl bf) (by positivity))
theorem Fo {a b c x r aA μ M L K V:zP}
  {f f1:zP->S8} {φ p q:zP->zP}
  (bh:0< aA) (hr:0< r) (ch:0< μ)
  (hM:0<=M) (hL:0<=L) (hK:0<=K)
  (a1:a<=c-r) (aG:c+r<=b)
  (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,vq p (q t) (Icc a b) t)
  (hq:NV q (Icc a b))
  (hf:∀t∈Icc a b,vq f (f1 t) (Icc a b) t)
  (cX:NV f1 (Icc a b))
  (ag:∀t∈Icc a b,‖f t‖<=M)
  (bN:p c=x)
  (aH:(∀t∈Icc a b,μ<=q t)\/(∀t∈Icc a b,q t<= -μ))
  (bL:∀t∈Icc (c-r) (c+r),‖f t-f c‖<=L*|t-c|)
  (dk:∀t∈Icc (c-r) (c+r),
   |φ t-φ c-p c*(t-c)-q c*(t-c)^2/2| <=K*|t-c|^3)
  (bf:∀u v:zP,a<=u->u<=v->v<=b->(∫ t in u..v,‖f1 t‖)<=V):
  ‖(∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))) -
   f c*(aP.phase (aA*(φ c-x*c))*Quadratic.cE (aA*q c))‖<=
   2*L*r^2+2*M*aA*K*r^4+(12*M+2*V)/(aA*μ*r):=by
 have hc:c∈Icc a b:=⟨by linarith,by linarith⟩
 have b7:c-r<=c+r:=by linarith
 have dp:Icc (c-r) (c+r)⊆ Icc a b:=Icc_subset_Icc a1 aG
 have O:Icc a (c-r)⊆ Icc a b:=Icc_subset_Icc le_rfl (by linarith)
 have J:Icc (c+r) b ⊆ Icc a b:=Icc_subset_Icc (by linarith) le_rfl
 have e0:=M5 ch.le aH
 have ec:NV φ (Icc a b):=λ t o=>(b3 t o).continuousWithinAt
 have c3:NV f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 let F:zP->S8:=λ t=>f t*aP.phase (aA*(φ t-x*t))
 have eZ:NV F (Icc a b):=c3.mul
  (aP.continuous_phase.comp_continuousOn
   (continuousOn_const.mul (ec.sub (continuousOn_const.mul acK))))
 have hi {u v:zP} (huv:u<=v) (aq:Icc u v ⊆ Icc a b):
   Xh F volume u v:=(eZ.mono aq).intervalIntegrable_of_Icc huv
 have hl:‖∫ t in a..(c-r),F t‖<=(4*M+V)/(aA*μ*r):=by
  have h:=k9 a1 bh (Yo ch hr) hM
   (λ t o=>(b3 t (O o)).mono O)
   (λ t o=>(hp t (O o)).mono O) (hq.mono O)
   (λ t o=>(hf t (O o)).mono O) (cX.mono O)
   (λ t o=>ag t (O o)) (bf a (c-r) le_rfl a1 (by linarith))
   (x:=x) (d:=μ*r) (λ t o=>?_) ?_
  ·
   simpa only [F,Wr] using h
  ·
   have hg:=Cc hp hq aH hc (O o)
   rw [bN] at hg
   have hd:r<= |t-c| :=by rw [aaJ (by linarith [o.2])]; linarith [o.2]
   exact (EH hd ch.le).trans hg
  ·
   rcases e0 with aQ | aS
   ·
    exact Or.inl (λ t o=>aQ t (O o))
   ·
    exact Or.inr (λ t o=>aS t (O o))
 have hu:‖∫ t in (c+r)..b,F t‖<=(4*M+V)/(aA*μ*r):=by
  have h:=k9 aG bh (Yo ch hr) hM
   (λ t o=>(b3 t (J o)).mono J)
   (λ t o=>(hp t (J o)).mono J) (hq.mono J)
   (λ t o=>(hf t (J o)).mono J) (cX.mono J)
   (λ t o=>ag t (J o)) (bf (c+r) b (by linarith) aG le_rfl)
   (x:=x) (d:=μ*r) (λ t o=>?_) ?_
  ·
   simpa only [F,Wr] using h
  ·
   have hg:=Cc hp hq aH hc (J o)
   rw [bN] at hg
   have hd:r<= |t-c| :=by rw [VK (by linarith [o.1])]; linarith [o.1]
   exact (EH hd ch.le).trans hg
  ·
   rcases e0 with aQ | aS
   ·
    exact Or.inl (λ t o=>aQ t (J o))
   ·
    exact Or.inr (λ t o=>aS t (J o))
 let Q:zP->zP:=λ t=>φ c-x*c+q c*(t-c)^2/2
 have dl:=aP.Cz
  (φ:=λ t=>φ t-x*t) (ψ:=Q) (f:=f) (z:=f c) hr.le hL hK bh.le
  (c3.mono dp) ((ec.sub (continuousOn_const.mul acK)).mono dp)
  (show NV Q (Icc (c-r) (c+r)) by dsimp [Q]; fun_prop) bL
  (λ t o=>by
   have he:(φ t-x*t)-Q t=φ t-φ c-p c*(t-c)-q c*(t-c)^2/2:=by
    dsimp [Q]; rw [bN]; ring
   rw [he]; exact dk t o)
 have hQ (t:zP):aP.phase (aA*Q t)=
   Quadratic.centered (aA*q c) c (aA*(φ c-x*c)) t:=by
  rw [aP.phase_eq,Quadratic.q9];congr 1;dsimp [Q];push_cast;ring
 simp_rw [hQ] at dl
 have ex:μ<= |q c| :=Wk aH hc
 have dX:q c ≠ 0:=abs_pos.mp (ch.trans_le ex)
 have hA:aA*q c ≠ 0:=abq bh.ne' dX
 have fk:=Quadratic.qw hA hr c (aA*(φ c-x*c))
 rw [<-aP.phase_eq] at fk
 let Z:S8:=f c*(aP.phase (aA*(φ c-x*c))*Quadratic.cE (aA*q c))
 have dP:‖f c*(∫ t in (c-r)..(c+r),Quadratic.centered (aA*q c) c (aA*(φ c-x*c)) t)-Z‖
   <=4*M/(aA*μ*r):=by
  dsimp only [Z];rw [<-abJ,Gq]
  calc
   _<=M*(4/(|aA*q c| *r)):=Zn (ag c hc) fk (X8 _) hM
   _=4*M/((aA*|q c|)*r):=by rw [Wt,KO bh]; ring
   _<=_:=lA (by positivity) (by positivity)
    (sW (EH ex bh.le) hr.le)
 have aa:
   ‖(∫ t in (c-r)..(c+r),F t)-Z‖<=2*L*r^2+2*M*aA*K*r^4+4*M/(aA*μ*r):=by
  have he:=(acG _ _ _).trans (JH dl dP)
  refine he.trans ?_
  gcongr
  exact ag c hc
 have az:=S9 (hi a1 O) (hi b7 dp)
 have au:=S9
  (hi (show a<=c+r by linarith) (Icc_subset_Icc le_rfl aG)) (hi aG J)
 have he:(∫ t in a..b,F t)-Z=
   (∫ t in a..(c-r),F t)+((∫ t in (c-r)..(c+r),F t)-Z)+∫ t in (c+r)..b,F t:=by
  linear_combination -az-au
 change ‖(∫ t in a..b,F t)-Z‖<=_;rw [he]
 calc
  _<=(‖∫ t in a..(c-r),F t‖+‖(∫ t in (c-r)..(c+r),F t)-Z‖)+
    ‖∫ t in (c+r)..b,F t‖:=
   (Yr _ _).trans (JH (Yr _ _) le_rfl)
  _<=((4*M+V)/(aA*μ*r)+(2*L*r^2+2*M*aA*K*r^4+4*M/(aA*μ*r)))+
    (4*M+V)/(aA*μ*r):=JH (JH hl aa) hu
  _=_:=by ring
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.aW
noncomputable def primitive (χ:zP->zP) (ay t:zP):zP:=∫ x in ay..t,(χ x)^2
lemma og {χ:zP->zP} (bo:Continuous χ) (ay t:zP):
  UO (primitive χ ay) ((χ t)^2) t:=
 ((bo.pow 2).integral_hasStrictDerivAt ay t).hasDerivAt
lemma continuous_primitive {χ:zP->zP} (bo:Continuous χ) (ay:zP):
  Continuous (primitive χ ay):=
 continuous_iff_continuousAt.mpr (λ t=>(og bo ay t).continuousAt)
@[simp] lemma Fv (χ:zP->zP) (ay:zP):primitive χ ay ay=0:=by
 simp [primitive]
lemma pI {χ:zP->zP} {σ:zP} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay:zP) {u v:zP} (huv:u<=v):
  σ^2*(v-u)<=primitive χ ay v-primitive χ ay u:=
 Stationary.iQ
  (λ t _=>(og bo ay t).hasDerivWithinAt)
  (bo.pow 2).continuousOn (λ t _=>Yc aI.le (aJ t) 2)
  ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv
lemma Ln {χ:zP->zP} {σ:zP} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay:zP):
  aah (primitive χ ay):=by
 intro u v huv
 have h:=pI aI bo aJ ay huv.le
 have hp:0< σ^2*(v-u):=Yo (by positivity) (sub_pos.mpr huv)
 linarith
lemma Lm {χ:zP->zP} {σ:zP} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay:zP):
  YQ (primitive χ ay):=by
 intro y
 let d:zP:=(|y|+1)/σ^2
 have hd:0< d:=by dsimp [d]; positivity
 have hm:σ^2*d= |y|+1:=by dsimp [d]; field_simp
 have o:y<=primitive χ ay (ay+d):=by
  have h:=pI aI bo aJ ay (show ay<=ay+d by linarith)
  rw [Fv,abr,add_sub_cancel_left,hm] at h
  exact (aau y).trans (by linarith)
 have O:primitive χ ay (ay-d)<=y:=by
  have h:=pI aI bo aJ ay (show ay-d<=ay by linarith)
  rw [Fv,sub_sub_cancel,hm] at h;linarith [acu y]
 obtain ⟨t,_,J⟩:=intermediate_value_Icc (show ay-d<=ay+d by linarith)
  (continuous_primitive bo ay).continuousOn ⟨O,o⟩
 exact ⟨t,J⟩
noncomputable def z5 (χ:zP->zP) (ay σ:zP) (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t):zP ≃o zP:=
 StrictMono.orderIsoOfSurjective (primitive χ ay)
  (Ln aI bo aJ ay) (Lm aI bo aJ ay)
@[simp] lemma lW (χ:zP->zP) (ay σ:zP) (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (t:zP):
  z5 χ ay σ aI bo aJ t=primitive χ ay t:=by
 simp [z5]
lemma EO {χ:zP->zP} {σ:zP} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay t:zP):
  UO (λ x=>z5 χ ay σ aI bo aJ x) ((χ t)^2) t:=by
 simpa only [lW] using og bo ay t
lemma Wb {χ:zP->zP} (bo:Continuous χ) (ay u v:zP):
  primitive χ ay v-primitive χ ay u=∫ x in u..v,(χ x)^2:=by
 have h:=S9 (μ:=volume)
  ((bo.pow 2).intervalIntegrable ay u) ((bo.pow 2).intervalIntegrable u v)
 dsimp [primitive]
 linear_combination -h
lemma RD {χ:zP->zP} (ag:∀t, |χ t| <=1) (ay t:zP):
  |primitive χ ay t| <= |t-ay| :=by
 have h:‖∫ x in ay..t,(χ x)^2‖<=1*|t-ay| :=by
  apply Xb;intro x _
  simpa only [SK,adb,one_pow] using
   Yc (XC (χ x)) (ag x) 2
 simpa only [primitive,SK,Zd] using h
noncomputable def Jp (χ:zP->zP) (ay t:zP):zP:=
 ∫ x in ay..t,primitive χ ay x
lemma Bc {χ:zP->zP} (bo:Continuous χ) (ay t:zP):
  UO (Jp χ ay) (primitive χ ay t) t:=
 ((continuous_primitive bo ay).integral_hasStrictDerivAt ay t).hasDerivAt
noncomputable def transfer (S:zP ≃o zP) (ae ac x:zP):zP:=ac-ae*S x
noncomputable def inverse (S:zP ≃o zP) (ae ac t:zP):zP:=
 S.symm ((ac-t)/ae)
noncomputable def phase (S:zP ≃o zP) (Q:zP->zP) (ae ac t:zP):zP:=
 (t-ac)*inverse S ae ac t+ae*Q (inverse S ae ac t)
noncomputable def second (S:zP ≃o zP) (χ:zP->zP) (ae ac t:zP):zP:=
 -(ae*(χ (inverse S ae ac t))^2)⁻¹
noncomputable def third (S:zP ≃o zP) (χ d0:zP->zP) (ae ac t:zP):zP:=
 -2*d0 (inverse S ae ac t)/(ae^2*(χ (inverse S ae ac t))^5)
lemma j4 (S:zP ≃o zP) {ae:zP} (ak:ae ≠ 0) (ac x:zP):
  inverse S ae ac (transfer S ae ac x)=x:=by
 unfold inverse transfer
 have he:(ac-(ac-ae*S x))/ae=S x:=by field_simp; ring
 rw [he,S.symm_apply_apply]
lemma vH (S:zP ≃o zP) {ae:zP} (ak:ae ≠ 0) (ac t:zP):
  transfer S ae ac (inverse S ae ac t)=t:=by
 unfold inverse transfer
 rw [S.apply_symm_apply];field_simp;ring
lemma iJ (S:zP ≃o zP) (ae ac:zP):Continuous (inverse S ae ac):=
 S.symm.continuous.comp ((continuous_const.sub ZI).div_const ae)
lemma jz {S:zP ≃o zP} {χ:zP->zP} {ae:zP}
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (bn:∀x,χ x ≠ 0) (_hlam:ae ≠ 0) (ac t:zP):
  UO (inverse S ae ac) (second S χ ae ac t) t:=by
 have O:=HasDerivAt.of_local_left_inverse (S.symm.continuous.continuousAt)
  (hS (inverse S ae ac t)) (Yx 2 (bn _))
  (Filter.Eventually.of_forall (λ y=>S.apply_symm_apply y))
 have J:UO (λ z:zP=>(ac-z)/ae) (-1/ae) t:=by
  simpa only [abn] using! ((Y5 t ac).sub (Wz t)).div_const ae
 have h:=O.comp t J
 exact h.congr_deriv (by dsimp [second]; simp only [ZF,mul_inv_rev]; ring)
lemma lD {S:zP ≃o zP} {χ Q:zP->zP} {ae:zP}
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,UO Q (S x) x) (bn:∀x,χ x ≠ 0)
  (ak:ae ≠ 0) (ac t:zP):
  UO (phase S Q ae ac) (inverse S ae ac t) t:=by
 have J:=jz hS bn ak ac t
 have h:=(((Wz t).sub_const ac).mul J).add
  (((hQ _).comp t J).const_mul ae)
 have he:ae*S (inverse S ae ac t)=ac-t:=by
  unfold inverse
  rw [S.apply_symm_apply];field_simp
 apply h.congr_deriv;simp only [id_eq]
 linear_combination (second S χ ae ac t)*he
lemma C9 {S:zP ≃o zP} {χ d0:zP->zP} {ae:zP}
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (bo:∀x,UO χ (d0 x) x) (bn:∀x,χ x ≠ 0)
  (ak:ae ≠ 0) (ac t:zP):
  UO (second S χ ae ac) (third S χ d0 ae ac t) t:=by
 have J:=jz hS bn ak ac t
 have h:=(((((bo _).comp t J).pow 2).const_mul ae).inv
  (abq ak (Yx 2 (bn _)))).neg
 apply h.congr_deriv;dsimp [second,third];field_simp [bn _,ak]
lemma Sb {S:zP ≃o zP} {χ d0:zP->zP} {ae:zP}
  (bo:Continuous χ) (hχ1:Continuous d0) (bn:∀x,χ x ≠ 0)
  (ak:ae ≠ 0) (ac:zP):Continuous (third S χ d0 ae ac):=by
 exact (continuous_const.mul (hχ1.comp (iJ S ae ac))).div
  (continuous_const.mul ((bo.comp (iJ S ae ac)).pow 5))
  (λ t=>abq (Yx 2 ak) (Yx 5 (bn _)))
lemma RO (S:zP ≃o zP) (Q:zP->zP) {ae:zP} (ak:ae ≠ 0)
  (ac x:zP):phase S Q ae ac (transfer S ae ac x)-x*transfer S ae ac x=
   -x*ac+ae*Q x:=by
 unfold phase
 rw [j4 S ak];ring
lemma Tk (S:zP ≃o zP) (ae ac:zP) {u v:zP} (huv:u<=v):
  |transfer S ae ac v-transfer S ae ac u| = |ae| *(S v-S u):=by
 have he:transfer S ae ac v-transfer S ae ac u= -ae*(S v-S u):=by
  dsimp [transfer];ring
 rw [he,Wt,aas,VK (sub_nonneg.mpr (S.monotone huv))]
lemma X6 (S:zP ≃o zP) (χ:zP->zP) (ae ac t:zP):
  |second S χ ae ac t| =1/(|ae| *(χ (inverse S ae ac t))^2):=by
 simp only [second,aas,ade,Wt,adb,sq_abs,ace]
lemma lG {S:zP ≃o zP} {χ:zP->zP} {σ ae:zP}
  (aI:0< σ) (ak:ae ≠ 0)
  (bo:∀x,σ<=χ x/\χ x<=1) (ac t:zP):
  1/|ae| <= |second S χ ae ac t| /\
   |second S χ ae ac t| <=1/(|ae| *σ^2):=by
 rw [X6];obtain ⟨J,hu⟩:=bo (inverse S ae ac t)
 have hp:0< χ (inverse S ae ac t):=aI.trans_le J
 have O:0< |ae| :=abs_pos.mpr ak
 constructor
 ·
  apply Za (by positivity)
  have fS:(χ (inverse S ae ac t))^2<=1:=by nlinarith
  simpa only [Yp] using EH fS O.le
 ·
  apply Za (by positivity)
  exact EH (Yc aI.le J 2) O.le
lemma SN {S:zP ≃o zP} {χ d0:zP->zP} {σ ae C:zP}
  (aI:0< σ) (ak:ae ≠ 0) (hC:0<=C)
  (aJ:∀x,σ<=χ x) (bj:∀x, |d0 x| <=C) (ac t:zP):
  |third S χ d0 ae ac t| <=2*C/(ae^2*σ^5):=by
 have hp:0< χ (inverse S ae ac t):=aI.trans_le (aJ _)
 simp only [third,aaQ,Wt,adb,sq_abs,KO hp];norm_num
 apply div_le_div₀ (by positivity) (EH (bj _) (by norm_num))
  (by positivity)
 exact EH (Yc aI.le (aJ _) 5) (X7 ae)
lemma R9 {S:zP ≃o zP} {χ:zP->zP} {σ ae:zP}
  (aI:0< σ) (ak:ae ≠ 0)
  (bo:∀x,σ<=χ x/\χ x<=1) (ac:zP):
  (∀t,1/|ae| <=second S χ ae ac t)\/
   (∀t,second S χ ae ac t<= -(1/|ae|)):=by
 rcases W9 ak with hn | hp
 ·
  left;intro t
  have J:0<=second S χ ae ac t:=
   neg_nonneg.mpr (inv_nonpos.mpr (abE hn.le (X7 _)))
  simpa only [VK J] using (lG (S:=S) aI ak bo ac t).1
 ·
  right;intro t
  have J:second S χ ae ac t<=0:=
   neg_nonpos.mpr (inv_nonneg.mpr (U4 hp.le (X7 _)))
  have h:=(lG (S:=S) aI ak bo ac t).1
  rw [aaJ J] at h;linarith
end aR.aW
open MeasureTheory Set
open scoped Interval Topology
namespace aR.Stationary
lemma zD {a b c t L:zP} {f f1:zP->S8}
  (hf:∀z∈Icc a b,vq f (f1 z) (Icc a b) z)
  (ag:∀z∈Icc a b,‖f1 z‖<=L)
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  ‖f t-f c‖<=L*|t-c| :=by
 simpa only [SK] using
  Zv hf ag (convex_Icc a b) hc ht
lemma yP {a b c t K:zP} {φ p q q1:zP->zP}
  (hK:0<=K)
  (b3:∀z∈Icc a b,vq φ (p z) (Icc a b) z)
  (hp:∀z∈Icc a b,vq p (q z) (Icc a b) z)
  (hq:∀z∈Icc a b,vq q (q1 z) (Icc a b) z)
  (ag:∀z∈Icc a b, |q1 z| <=K)
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  |φ t-φ c-p c*(t-c)-q c*(t-c)^2/2| <=K*|t-c|^3:=by
 let d:zP:= |t-c|
 let G:zP->zP:=λ z=>p z-p c-q c*(z-c)
 let F:zP->zP:=λ z=>φ z-φ c-p c*(z-c)-q c*(z-c)^2/2
 have aq:uIcc c t ⊆ Icc a b:=uIcc_subset_Icc hc ht
 have hd (z:zP) (hz:z∈uIcc c t): |z-c| <=d:=abs_sub_left_of_mem_uIcc hz
 have O (z:zP) (hz:z∈uIcc c t):‖q z-q c‖<=K*d:=by
  have h:=Zv hq
   (λ y hy=>by simpa only [SK] using ag y hy)
   (convex_Icc a b) hc (aq hz)
  exact h.trans (EH (by simpa only [SK] using hd z hz) hK)
 have hG (z:zP) (hz:z∈uIcc c t):
   vq G (q z-q c) (uIcc c t) z:=by
  have h:=(((hp z (aq hz)).mono aq).sub_const (p c)).sub
   (((pH z (uIcc c t)).sub_const c).const_mul (q c))
  exact h.congr_deriv (by ring)
 have J:G c=0:=by simp [G]
 have fE (z:zP) (hz:z∈uIcc c t):‖G z‖<=K*d^2:=by
  have h:=Zv hG O
   (convex_uIcc c t) left_mem_uIcc hz
  rw [J,abr,SK (z-c)] at h
  calc
   _<=K*d*|z-c| :=h
   _<=K*d*d:=EH (hd z hz) (by dsimp [d]; positivity)
   _=_:=by ring
 have hF (z:zP) (hz:z∈uIcc c t):vq F (G z) (uIcc c t) z:=by
  have h:=((((b3 z (aq hz)).mono aq).sub_const (φ c)).sub
   (((pH z (uIcc c t)).sub_const c).const_mul (p c))).sub
   (((((pH z (uIcc c t)).sub_const c).pow 2).const_mul (q c)).div_const 2)
  exact h.congr_deriv (by dsimp [G]; ring)
 have o:F c=0:=by simp [F]
 have h:=Zv hF fE
  (convex_uIcc c t) left_mem_uIcc right_mem_uIcc
 rw [o,abr,SK (F t),SK (t-c)] at h
 calc
  _<=K*d^2*|t-c| :=h
  _=_:=by dsimp [d]; ring
lemma variation_bound {a b u v L:zP} {f1:zP->S8} (hL:0<=L)
  (cX:NV f1 (Icc a b)) (ag:∀z∈Icc a b,‖f1 z‖<=L)
  (hau:a<=u) (huv:u<=v) (hvb:v<=b):
  (∫ t in u..v,‖f1 t‖)<=L*(b-a):=by
 have o:Icc u v ⊆ Icc a b:=Icc_subset_Icc hau hvb
 have h:=Zl (μ:=volume) huv
  ((cX.mono o).norm.intervalIntegrable_of_Icc huv) intervalIntegrable_const
  (λ z J=>ag z (o J))
 rw [aaA,Zb] at h
 calc
  _<=(v-u)*L:=h
  _<=(b-a)*L:=sW (by linarith) hL
  _=_:=Y1 _ _
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.Stationary
lemma integral_trim {a b u v:zP} {F:zP->S8}
  (hau:a<=u) (huv:u<=v) (hvb:v<=b)
  (hF:NV F (Icc a b))
  (aN:∀t∈Icc a b,t<=u\/v<=t->F t=0):
  (∫ t in a..b,F t)=∫ t in u..v,F t:=by
 have hi {p q:zP} (hpq:p<=q) (aq:Icc p q ⊆ Icc a b):
   Xh F volume p q:=(hF.mono aq).intervalIntegrable_of_Icc hpq
 have hl:(∫ t in a..u,F t)=0:=by
  calc
   _=∫ t in a..u,(0:S8):=Km (λ t o=>by
    rw [uIcc_of_le hau] at o
    exact aN t ⟨o.1,o.2.trans (huv.trans hvb)⟩ (Or.inl o.2))
   _=0:=by simp
 have hr:(∫ t in v..b,F t)=0:=by
  calc
   _=∫ t in v..b,(0:S8):=Km (λ t o=>by
    rw [uIcc_of_le hvb] at o
    exact aN t ⟨(hau.trans huv).trans o.1,o.2⟩ (Or.inr o.1))
   _=0:=by simp
 have J:=S9
  (hi hau (Icc_subset_Icc le_rfl (huv.trans hvb))) (hi huv (Icc_subset_Icc hau hvb))
 have O:=S9
  (hi (hau.trans huv) (Icc_subset_Icc le_rfl hvb))
  (hi hvb (Icc_subset_Icc (hau.trans huv) le_rfl))
 rw [hl,ZV] at J;rw [hr,aaI] at O;exact (J.trans O).symm
lemma Br {a b η μ x t:zP} {p q:zP->zP}
  (aj:a<=b) (ch:0<=μ)
  (hp:∀z∈Icc a b,vq p (q z) (Icc a b) z)
  (hq:NV q (Icc a b)) (aJ:∀z∈Icc a b,μ<=q z)
  (eV:¬∃c∈Icc a b,p c=x)
  (ht:t∈Icc a b) (gj:η<=t-a) (h5:η<=b-t):
  μ*η<= |p t-x| :=by
 have O:NV p (Icc a b):=λ z J=>(hp z J).continuousWithinAt
 have o:¬x∈Icc (p a) (p b):=λ hx=>eV (intermediate_value_Icc aj O hx)
 rcases le_or_gt x (p a) with h8 | h8
 ·
  have h:=iQ hp hq aJ ⟨le_rfl,aj⟩ ht ht.1
  have hm:=EH gj ch
  have ha:=aau (p t-x)
  linarith
 ·
  have iz:p b< x:=by
   by_contra h
   exact o ⟨h8.le,abg h⟩
  have h:=iQ hp hq aJ ht ⟨aj,le_rfl⟩ ht.2
  have hm:=EH h5 ch
  have ha:=acu (p t-x)
  linarith
lemma Xl {a b η μ x t:zP} {p q:zP->zP}
  (aj:a<=b) (ch:0<=μ)
  (hp:∀z∈Icc a b,vq p (q z) (Icc a b) z)
  (hq:NV q (Icc a b))
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ))
  (eV:¬∃c∈Icc a b,p c=x)
  (ht:t∈Icc a b) (gj:η<=t-a) (h5:η<=b-t):
  μ*η<= |p t-x| :=by
 rcases aH with aQ | aS
 ·
  exact Br aj ch hp hq aQ eV ht gj h5
 ·
  have O:¬∃c∈Icc a b, -p c= -x:=by
   rintro ⟨c,J,he⟩;exact eV ⟨c,J,neg_injective he⟩
  have h:=Br (p:=λ z=> -p z) (q:=λ z=> -q z) aj ch
   (λ z o=>(hp z o).neg) hq.neg (λ z o=>by linarith [aS z o]) O ht gj h5
  simpa only [neg_sub_neg,abh] using h
section Uniform
variable {a b η μ M V:zP} {f f1:zP->S8} {φ p q:zP->zP}
variable (bE:0< η) (ba:2*η<=b-a) (ch:0< μ) (hM:0<=M)
variable (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
variable (hp:∀t∈Icc a b,vq p (q t) (Icc a b) t)
variable (hq:NV q (Icc a b))
variable (hf:∀t∈Icc a b,vq f (f1 t) (Icc a b) t)
variable (cX:NV f1 (Icc a b))
variable (ag:∀t∈Icc a b,‖f t‖<=M)
variable (aH:(∀t∈Icc a b,μ<=q t)\/(∀t∈Icc a b,q t<= -μ))
variable (bf:∀u v:zP,a<=u->u<=v->v<=b->(∫ t in u..v,‖f1 t‖)<=V)
variable (aN:∀t∈Icc a b,t<=a+η\/b-η<=t->f t=0)
include bE ba ch hM b3 hp hq hf cX ag aH bf aN
theorem lN {aA d x:zP} (bh:0< aA) (hd:0< d)
  (bJ:∀t∈Icc (a+η) (b-η),d<= |p t-x|):
  ‖∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))‖<=(4*M+V)/(aA*d):=by
 have O:a+η<=b-η:=by linarith
 have hau:a<=a+η:=by linarith
 have hvb:b-η<=b:=by linarith
 have J:Icc (a+η) (b-η)⊆ Icc a b:=Icc_subset_Icc hau hvb
 have c3:NV f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have ec:NV φ (Icc a b):=λ t o=>(b3 t o).continuousWithinAt
 have he:=integral_trim hau O hvb
  (F:=λ t=>f t*aP.phase (aA*(φ t-x*t)))
  (c3.mul (aP.continuous_phase.comp_continuousOn
   (continuousOn_const.mul (ec.sub (continuousOn_const.mul acK)))))
  (λ t o hz=>by rw [aN t o hz,zero_mul])
 rw [he]
 apply k9 O bh hd hM
  (λ t o=>(b3 t (J o)).mono J)
  (λ t o=>(hp t (J o)).mono J) (hq.mono J)
  (λ t o=>(hf t (J o)).mono J) (cX.mono J)
  (λ t o=>ag t (J o)) (bf _ _ hau O hvb) bJ
 rcases M5 ch.le aH with aQ | aS
 ·
  exact Or.inl (λ t o=>aQ t (J o))
 ·
  exact Or.inr (λ t o=>aS t (J o))
theorem NU {aA x:zP} (bh:0< aA)
  (eV:¬∃c∈Icc a b,p c=x):
  ‖∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))‖<=(4*M+V)/(aA*μ*η):=by
 have h:=lN bE ba ch hM b3 hp hq hf cX
  ag aH bf aN bh (Yo ch bE) (x:=x) (λ t o=>?_)
 ·
  simpa only [Wr] using h
 ·
  exact Xl (by linarith) ch.le hp hq aH eV
   ⟨by linarith [o.1],by linarith [o.2]⟩ (by linarith [o.1]) (by linarith [o.2])
theorem Dm {aA r c x L K:zP}
  (bh:0< aA) (hr:0< r) (gL:r<=η/2)
  (hL:0<=L) (hK:0<=K) (hV:0<=V)
  (hc:c∈Icc a b) (bN:p c=x)
  (bL:∀u∈Icc a b,∀t∈Icc a b,‖f t-f u‖<=L*|t-u|)
  (dk:∀u∈Icc a b,∀t∈Icc a b,
   |φ t-φ u-p u*(t-u)-q u*(t-u)^2/2| <=K*|t-u|^3):
  ‖(∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))) -
   f c*(aP.phase (aA*(φ c-x*c))*Quadratic.cE (aA*q c))‖<=
   2*L*r^2+2*M*aA*K*r^4+(12*M+2*V)/(aA*μ*r)+2*(4*M+V)/(aA*μ*η):=by
 by_cases hi:a+η/2<=c/\c<=b-η/2
 ·
  have a1:a<=c-r:=by linarith [hi.1]
  have O:c+r<=b:=by linarith [hi.2]
  have J:Icc (c-r) (c+r)⊆ Icc a b:=Icc_subset_Icc a1 O
  have h:=Fo bh hr ch hM hL hK a1 O b3 hp hq
   hf cX ag bN aH (λ t o=>bL c hc t (J o))
   (λ t o=>dk c hc t (J o)) bf
  exact h.trans (Zj (by positivity))
 ·
  have et:c<=a+η/2\/b-η/2<=c:=by
   push Not at hi
   rcases le_or_gt c (a+η/2) with hl | hl
   ·
    exact Or.inl hl
   ·
    exact Or.inr (hi hl.le).le
  have c3:f c=0:=aN c hc (by
   rcases et with hl | hr
   ·
    exact Or.inl (by linarith)
   ·
    exact Or.inr (by linarith))
  have bJ (t:zP) (o:t∈Icc (a+η) (b-η)):μ*(η/2)<= |p t-x| :=by
   have cH:t∈Icc a b:=⟨by linarith [o.1],by linarith [o.2]⟩
   have hg:=Cc hp hq aH hc cH
   rw [bN] at hg
   have hd:η/2<= |t-c| :=by
    rcases et with hl | hr
    ·
     exact (show η/2<=t-c by linarith [o.1]).trans (aau _)
    ·
     exact (show η/2<= -(t-c) by linarith [o.2]).trans (acu _)
   exact (EH hd ch.le).trans hg
  have h:=lN bE ba ch hM b3 hp hq hf cX
   ag aH bf aN bh (by positivity:0< μ*(η/2)) bJ
  have he:(4*M+V)/(aA*(μ*(η/2)))=2*(4*M+V)/(aA*μ*η):=by ring
  rw [he] at h;rw [c3,zero_mul,abr]
  exact h.trans (ZM (by positivity))
end Uniform
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.Stationary
lemma Tx {n:zP} (hn:0< n) (M L K V μ η:zP):
  xG n*
   (2*L*(n^(-(2/5):zP))^2+2*M*n*K*(n^(-(2/5):zP))^4+
    (12*M+2*V)/(n*μ*n^(-(2/5):zP))+2*(4*M+V)/(n*μ*η))=
   2*L*n^(-(3/10):zP)+(2*M*K+(12*M+2*V)/μ)*n^(-(1/10):zP)+
    (2*(4*M+V)/(μ*η))*n^(-(1/2):zP):=by
 let r:zP:=n^(-(2/5):zP)
 have O:xG n*r^2=n^(-(3/10):zP):=by
  dsimp [r];rw [aaR,<-Real.rpow_mul_natCast hn.le,<-Real.rpow_add hn];norm_num
 have au:xG n*n*r^4=n^(-(1/10):zP):=by
  dsimp [r]
  rw [aaR,<-Real.rpow_add_one hn.ne',
   <-Real.rpow_mul_natCast hn.le,<-Real.rpow_add hn]
  norm_num
 have o:n*r=n^((3/5):zP):=by
  calc
   _=r*n:=Y1 _ _
   _=n^((-(2/5):zP)+1):=(Real.rpow_add_one hn.ne' _).symm
   _=_:=by norm_num
 have t:xG n/(n*r)=n^(-(1/10):zP):=by
  rw [o,aaR,<-Real.rpow_sub hn];norm_num
 have J:xG n/n=n^(-(1/2):zP):=by
  calc
   _=n^(1/2:zP)/n^(1:zP):=by rw [Real.rpow_one,aaR]
   _=n^((1/2:zP)-1):=(Real.rpow_sub hn _ _).symm
   _=_:=by norm_num
 change xG n*(2*L*r^2+2*M*n*K*r^4+(12*M+2*V)/(n*μ*r)+2*(4*M+V)/(n*μ*η))=_
 calc
  _=2*L*(xG n*r^2)+2*M*K*(xG n*n*r^4)+
    ((12*M+2*V)/μ)*(xG n/(n*r))+
    (2*(4*M+V)/(μ*η))*(xG n/n):=by
   simp only [ZF,mul_inv_rev];ring
  _=_:=by rw [O,au,t,J]; ring
lemma yA (M L K V μ:zP) {η ε:zP} (bE:0< η) (de:0< ε):
  ∀ᶠ N:UZ in atTop,0< N/\∃r:zP,0< r/\r<=η/2/\
   xG (N:zP)*(2*L*r^2+2*M*(N:zP)*K*r^4+
    (12*M+2*V)/((N:zP)*μ*r)+2*(4*M+V)/((N:zP)*μ*η))<=ε:=by
 have t (e:zP) (he:0< e):
   Tendsto (λ N:UZ=>(N:zP)^(-e)) atTop (𝓝 0):=
  (tendsto_rpow_neg_atTop he).comp YI
 have cY:Tendsto (λ N:UZ=>
   2*L*(N:zP)^(-(3/10):zP)+(2*M*K+(12*M+2*V)/μ)*(N:zP)^(-(1/10):zP)+
   (2*(4*M+V)/(μ*η))*(N:zP)^(-(1/2):zP)) atTop (𝓝 0):=by
  simpa only [mul_zero,ZV] using
   (((t (3/10) (by norm_num)).const_mul (2*L)).add
    ((t (1/10) (by norm_num)).const_mul (2*M*K+(12*M+2*V)/μ))).add
     ((t (1/2) (by norm_num)).const_mul (2*(4*M+V)/(μ*η)))
 have an:=cY.eventually (acT de)
 have o:=(t (2/5) (by norm_num)).eventually
  (acT (show 0< η/2 by positivity))
 filter_upwards [an,o,eventually_ge_atTop (1:UZ)] with N hN hr hN₁
 have O:0< N:=XB XG hN₁
 have J:0< (N:zP):=by exact_mod_cast O
 refine ⟨O,(N:zP)^(-(2/5):zP),Real.rpow_pos_of_pos J _,hr.le,?_⟩;rw [Tx J];exact hN.le
theorem wL {a b η μ M L K:zP}
  {f f1:zP->S8} {φ p q q1:zP->zP}
  (bE:0< η) (ba:2*η<=b-a) (ch:0< μ)
  (hM:0<=M) (hL:0<=L) (hK:0<=K)
  (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,vq p (q t) (Icc a b) t)
  (hq:∀t∈Icc a b,vq q (q1 t) (Icc a b) t)
  (hf:∀t∈Icc a b,vq f (f1 t) (Icc a b) t)
  (cX:NV f1 (Icc a b))
  (ag:∀t∈Icc a b,‖f t‖<=M)
  (bj:∀t∈Icc a b,‖f1 t‖<=L)
  (cS:∀t∈Icc a b, |q1 t| <=K)
  (aH:(∀t∈Icc a b,μ<=q t)\/(∀t∈Icc a b,q t<= -μ))
  (aN:∀t∈Icc a b,t<=a+η\/b-η<=t->f t=0)
  {ε:zP} (de:0< ε):
  ∀ᶠ N:UZ in atTop,
   (∀x c:zP,c∈Icc a b->p c=x->
    xG (N:zP)*
     ‖(∫ t in a..b,f t*aP.phase ((N:zP)*(φ t-x*t))) -
      f c*(aP.phase ((N:zP)*(φ c-x*c))*Quadratic.cE ((N:zP)*q c))‖<=ε)/\
   (∀x:zP,(¬∃c∈Icc a b,p c=x)->
    xG (N:zP)*‖∫ t in a..b,f t*aP.phase ((N:zP)*(φ t-x*t))‖<=ε):=by
 let V:zP:=L*(b-a)
 have aj:a<=b:=by linarith
 have hV:0<=V:=U4 hL (sub_nonneg.mpr aj)
 have ex:NV q (Icc a b):=λ t o=>(hq t o).continuousWithinAt
 have bf (u v:zP) (hau:a<=u) (huv:u<=v) (hvb:v<=b):
   (∫ t in u..v,‖f1 t‖)<=V:=variation_bound hL cX bj hau huv hvb
 filter_upwards [yA M L K V μ bE de] with N hN
 obtain ⟨ca,r,hr,gL,an⟩:=hN
 have gu:0< (N:zP):=by exact_mod_cast ca
 constructor
 ·
  intro x c hc bN
  have h:=Dm bE ba ch hM b3 hp ex hf cX
   ag aH bf aN gu hr gL hL hK hV hc bN
   (λ u J t o=>zD hf bj J o)
   (λ u J t o=>yP hK b3 hp hq cS J o)
  exact (EH h (XE _)).trans an
 ·
  intro x eV
  have h:=NU bE ba ch hM b3 hp ex hf cX
   ag aH bf aN gu eV
  have O:0<=2*L*r^2+2*M*(N:zP)*K*r^4+(12*M+2*V)/((N:zP)*μ*r):=by positivity
  have hd:0<=(4*M+V)/((N:zP)*μ*η):=by positivity
  have he:(4*M+V)/((N:zP)*μ*η)<=
    2*L*r^2+2*M*(N:zP)*K*r^4+(12*M+2*V)/((N:zP)*μ*r)+
     2*(4*M+V)/((N:zP)*μ*η):=by
   have cj:2*(4*M+V)/((N:zP)*μ*η)=2*((4*M+V)/((N:zP)*μ*η)):=by ring
   rw [cj];linarith
  exact (EH (h.trans he) (XE _)).trans an
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators ComplexConjugate
namespace aR.aF
noncomputable def character (x:zP):S8:=aP.phase (2*RJ*x)
lemma norm_character (x:zP):‖character x‖=1:=aP.q6 _
@[simp] lemma M6:character 0=1:=by
 simp only [character,aP.phase_eq,mul_zero,XM,Complex.exp_zero]
lemma character_add (x y:zP):character (x+y)=character x*character y:=by
 simp only [character,aP.phase_eq,<-ZW];congr 1;push_cast;ring
lemma m5 (x:zP):character (-x)=conj (character x):=by
 simp only [character,aP.phase_eq,<-abI,ZR,
  acY,YU]
 congr 1;push_cast;ring
lemma Wm (z:Fd):character z=1:=by
 rw [character,aP.phase_eq];convert Complex.exp_int_mul_two_pi_mul_I z using 1;congr 1;push_cast;ring
lemma Dh (x:zP) (z:Fd):character (x+z)=character x:=by
 rw [character_add,Wm,Yp]
lemma Se:character (1/8)=VT (((RJ/4:zP):S8)*Ro):=by
 rw [character,aP.phase_eq];congr 1;push_cast;ring
lemma F3 {A:zP} (hA:0< A):
  Quadratic.cE A=
   ((xG RJ/xG (A/2):zP):S8)*character (1/8):=by
 rw [Quadratic.F5 hA,Quadratic.BL,<-Se,
  Complex.real_smul]
 push_cast;ring
lemma Uh {A:zP} (hA:A ≠ 0):
  Quadratic.cE A=((xG RJ/xG (|A|/2):zP):S8)*
   (if 0< A then character (1/8) else character (-(1/8))):=by
 rcases W9 hA with hn | hp
 ·
  rw [Quadratic.F6 hn,F3 (neg_pos.mpr hn),ZR,
   YU,<-m5,abx hn.not_gt,abs_of_neg hn]
 ·
  rw [aa7 hp,KO hp];exact F3 hp
noncomputable def correction (ae:zP):S8:=
 if 0< ae then character (1/8) else character (-(1/8))
lemma TK (ae:zP):‖correction ae‖=1:=by
 unfold correction
 split_ifs<;>exact norm_character _
noncomputable def dG (coeff:S8) (ae:zP):S8:=
 coeff/(xG |ae| :S8)*correction ae
lemma B6 (coeff:S8) (ae:zP):
  ‖dG coeff ae‖=‖coeff‖/xG |ae| :=by
 rw [dG,Gq,abp,TK,VN,
  SK,VK (XE _),Yp]
lemma LO {n ae h:zP} (hn:0< n) (ak:ae ≠ 0) (hh:0< h):
  ((xG n/xG |ae| :zP):S8)*correction ae*
   Quadratic.cE (-(2*RJ*n)/(ae*h^2))=(h:S8):=by
 let A:zP:= -(2*RJ*n)/(ae*h^2)
 have J:A ≠ 0:=div_ne_zero (neg_ne_zero.mpr (by positivity))
  (abq ak (Yx 2 hh.ne'))
 have t:0< |ae| :=abs_pos.mpr ak
 have O: |A|/2=RJ*n/(|ae| *h^2):=by
  dsimp [A]
  rw [aaQ,aas,KO (by positivity:0< 2*RJ*n),Wt,
   adb,KO hh]
  ring
 have hs:(xG n/xG |ae|)*(xG RJ/xG (|A|/2))=h:=by
  rw [O,acr (by positivity),aam Real.pi_pos.le,
   aam t.le,aby hh.le]
  have hp:xG RJ ≠ 0:=(Real.sqrt_pos.mpr ZQ).ne'
  have ji:xG n ≠ 0:=(Real.sqrt_pos.mpr hn).ne'
  have o:xG |ae| ≠ 0:=(Real.sqrt_pos.mpr t).ne'
  field_simp
 have aL:correction ae*(if 0< A then character (1/8) else character (-(1/8)))=1:=by
  rcases W9 ak with o | o
  ·
   have hp:0< A:=div_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity))
    (mul_neg_of_neg_of_pos o (by positivity))
   rw [correction,abx o.not_gt,aa7 hp,<-character_add];norm_num
  ·
   have hp:A< 0:=div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
   rw [correction,aa7 o,abx hp.not_gt,<-character_add];norm_num
 change ((xG n/xG |ae| :zP):S8)*correction ae*Quadratic.cE A=_;rw [Uh J]
 calc
  _=(((xG n/xG |ae|)*(xG RJ/xG (|A|/2)):zP):S8)*
    (correction ae*(if 0< A then character (1/8) else character (-(1/8)))):=by
   push_cast;ring
  _=_:=by rw [hs,aL,Yp]
lemma Ld (S:zP ≃o zP) (Q χ:zP->zP) {n ae:zP}
  (hn:0< n) (ak:ae ≠ 0) (coeff:S8) (g ac x:zP) (bo:0< χ x):
  (xG n:S8)*(dG coeff ae*(g:S8))*
   (character (n*(aW.phase S Q ae ac (aW.transfer S ae ac x)-
    x*aW.transfer S ae ac x))*
    Quadratic.cE (2*RJ*n*
     aW.second S χ ae ac (aW.transfer S ae ac x)))=
  coeff*((g*χ x:zP):S8)*character (n*(-x*ac+ae*Q x)):=by
 rw [aW.RO S Q ak];simp only [aW.second,aW.j4 S ak]
 have J:2*RJ*n*(-(ae*(χ x)^2)⁻¹)= -(2*RJ*n)/(ae*(χ x)^2):=by ring
 rw [J]
 have t:=LO hn ak bo
 calc
  _=coeff*(g:S8)*character (n*(-x*ac+ae*Q x))*
    (((xG n/xG |ae| :zP):S8)*correction ae*
     Quadratic.cE (-(2*RJ*n)/(ae*(χ x)^2))):=by
   unfold dG
   push_cast;ring
  _=_:=by rw [t]; push_cast; ring
section Coherence
variable {ι E:Type*} [Fintype ι] [AddCommGroup E] [Module zP E]
lemma W2 (bu:ι->E→ₗ[zP] zP) (coeff:ι->S8) (aK v:E)
  (aa:ι->zP) (z:ι->Fd) (bi:∀i,aa i= -bu i aK+z i)
  (k:Fd) (N Q r:zP):
  (∑ i,coeff i*(r:S8)*character (-(k:zP)*aa i+N*(bu i v)*Q))=
   (r:S8)*(∑ i,coeff i*character (bu i ((k:zP)• aK+(N*Q)• v))):=by
 rw [Nk];apply UG rfl;intro i _
 have he: -(k:zP)*aa i+N*(bu i v)*Q=
   bu i ((k:zP)• aK+(N*Q)• v)+((-k*z i:Fd):zP):=by
  rw [bi i,ac9,aa5,aa5];simp only [Zb];push_cast;ring
 rw [he,Dh];ring
lemma Vw (bu:ι->E→ₗ[zP] zP) (coeff:ι->S8) (aK v:E)
  (aa:ι->zP) (z:ι->Fd) (bi:∀i,aa i= -bu i aK+z i)
  {B r:zP} (_hB:0<=B) (hr:0<=r) (bx:r<=1)
  (hF:∀y,‖∑ i,coeff i*character (bu i y)‖<=B) (k:Fd) (N Q:zP):
  ‖∑ i,coeff i*(r:S8)*character (-(k:zP)*aa i+N*(bu i v)*Q)‖<=B:=by
 rw [W2 bu coeff aK v aa z bi,Gq,VN,
  SK,VK hr]
 exact (Zn bx (hF _) (X8 _) (by norm_num)).trans_eq (Zd B)
end Coherence
end aR.aF
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.jY
structure oD (a b d M:zP) (φ p cd cb:zP->zP):Prop where
 continuousSecond:NV cb (Icc a b)
 phaseDeriv:∀t∈Icc a b,vq φ (p t) (Icc a b) t
 firstDeriv:∀t∈Icc a b,vq p (cd t) (Icc a b) t
 secondDeriv:∀t∈Icc a b,vq cd (cb t) (Icc a b) t
 range:∀t∈Icc a b,d<=p t/\p t<=1-d
 bounds:∀t∈Icc a b, |cd t| <=M/\ |cb t| <=M
structure jU (a b M:zP) (f ci co:zP->S8):Prop where
 continuousSecond:NV co (Icc a b)
 firstDeriv:∀t∈Icc a b,vq f (ci t) (Icc a b) t
 secondDeriv:∀t∈Icc a b,vq ci (co t) (Icc a b) t
 bounds:∀t∈Icc a b,‖f t‖<=M/\‖ci t‖<=M/\‖co t‖<=M
def wave (N:UZ) (φ:zP->zP) (f:zP->S8) (t:zP):S8:=
 f t*aF.character ((N:zP)*φ t)
lemma uj (x:zP):
  aF.character x=VT ((2*(RJ:S8)*Ro)*(x:S8)):=by
 rw [aF.character,aP.phase_eq];congr 1;push_cast;ring
lemma Mc:Continuous aF.character:=by
 unfold aF.character
 exact aP.continuous_phase.comp (continuous_const.mul ZI)
lemma Q5 {a b d M:zP} {φ p cd cb:zP->zP} {f ci co:zP->S8}
  (hp:oD a b d M φ p cd cb) (hf:jU a b M f ci co) (N:UZ):
  NV (wave N φ f) (Icc a b):=by
 have b3:NV φ (Icc a b):=λ t o=>(hp.phaseDeriv t o).continuousWithinAt
 have J:NV f (Icc a b):=λ t o=>(hf.firstDeriv t o).continuousWithinAt
 exact J.mul (Mc.comp_continuousOn (continuousOn_const.mul b3))
lemma norm_wave (N:UZ) (φ:zP->zP) (f:zP->S8) (t:zP):
  ‖wave N φ f t‖=‖f t‖:=by
 rw [wave,Gq,aF.norm_character,Yp]
lemma RY (N k:UZ) (φ:zP->zP) (f:zP->S8) (t:zP):
  WH (-(k:Fd)) (t:wP)*wave N φ f t=
   f t*aF.character ((N:zP)*φ t-(k:zP)*t):=by
 have he:WH (-(k:Fd)) (t:wP)=
   aF.character (-(k:zP)*t):=by
  rw [acg,uj];congr 1;push_cast;ring
 rw [he,wave]
 calc
  _=f t*(aF.character ((N:zP)*φ t)*aF.character (-(k:zP)*t)):=by ring
  _=_:=by
   rw [<-aF.character_add];congr 2;ring
lemma Kt {ι:Type*} [Fintype ι] {m:UZ} {L H:zP}
  (a b:ι->zP) (s:Fin (m+1)->zP) (e:Fin m ≃ ι)
  (fJ:s 0=L) (fU:s (Yq m)=H)
  (fu:∀i,s i.castSucc=a (e i)/\s i.succ=b (e i))
  (g:zP->S8) (hg:Continuous g):
  (∫ t in L..H,g t)=∑ i,∫ t in a i..b i,g t:=by
 have o:Partition.extend s 0=L:=(Partition.oK s).1.trans fJ
 have J:Partition.extend s m=H:=(Partition.oK s).2.trans fU
 have O (i:Fin m):Partition.extend s i=a (e i):=
  (Partition.extend_eq s i.castSucc).trans (fu i).1
 have hb (i:Fin m):Partition.extend s (i.val+1)=b (e i):=
  (Partition.extend_eq s i.succ).trans (fu i).2
 have h:=intervalIntegral.sum_integral_adjacent_intervals
  (a:=Partition.extend s) (n:=m) (μ:=volume) (λ _ _=>hg.intervalIntegrable _ _)
 rw [o,J,<-Fin.sum_univ_eq_sum_range] at h
 calc
  (∫ t in L..H,g t)=∑ i:Fin m,∫ t in Partition.extend s i..Partition.extend s (i.val+1),g t:=h.symm
  _=∑ i:Fin m,∫ t in a (e i)..b (e i),g t:=by
   apply UG rfl;intro i _;rw [O,hb]
  _=_:=e.sum_comp (λ i=>∫ t in a i..b i,g t)
end aR.jY
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.jY
theorem LV {ι:Type*} [Fintype ι]
  (a b:ι->zP) (ai:∀i,a i< b i)
  (br:∀i,0<=a i/\b i<=1)
  (bg:XO (λ i j=>b i<=a j\/b j<=a i))
  (aC:∀t∈Icc (0:zP) 1,∃i,t∈Icc (a i) (b i))
  (N:UZ) (d M U K:zP) (φ p cd cb:ι->zP->zP) (f ci co:ι->zP->S8)
  (aL:∀i,oD (a i) (b i) d M (φ i) (p i) (cd i) (cb i))
  (cA:∀i,jU (a i) (b i) M (f i) (ci i) (co i))
  (hpmatch:∀i j t,t∈Icc (a i) (b i)->t∈Icc (a j) (b j)->p i t=p j t)
  (hpend:∀i j,0∈Icc (a i) (b i)->1∈Icc (a j) (b j)->p i 0=p j 1)
  (hwmatch:∀i j t,t∈Icc (a i) (b i)->t∈Icc (a j) (b j)->
   wave N (φ i) (f i) t=wave N (φ j) (f j) t)
  (hwend:∀i j,0∈Icc (a i) (b i)->1∈Icc (a j) (b j)->
   wave N (φ i) (f i) 0=wave N (φ j) (f j) 1)
  (hwreflect:∀i j t,t∈Icc (a i) (b i)->1-t∈Icc (a j) (b j)->
   wave N (φ j) (f j) (1-t)=conj (wave N (φ i) (f i) t))
  (bA:∀i t,t∈Icc (a i) (b i)->1<=‖f i t‖/\‖f i t‖<=U)
  (b2:∀k:UZ,k< N->
   xG N*‖∑ i,∫ t in a i..b i,
    f i t*aF.character ((N:zP)*φ i t-(k:zP)*t)‖<=K):
  ∃(B:C(wP,S8)) (s:UZ->zP) (P:zP->zP)
   (Φ c0 c1:UZ->zP->zP) (F gU gF:UZ->zP->S8),
   adi s/\s 0=0/\s (y9 ι)=1/\P 0=P 1/\
   (∀t,B (-t)=conj (B t)/\1<=‖B t‖/\‖B t‖<=U)/\
   (∀k:UZ,k< N->xG N*‖VY B (k:Fd)‖<=K)/\
   ∀i< y9 ι,let J:=Icc (s i) (s (i+1))
    NV (c1 i) J/\NV (gF i) J/\
    ∀t∈J,vq (Φ i) (P t) J t/\
     vq P (c0 i t) J t/\
     vq (c0 i) (c1 i t) J t/\
     vq (F i) (gU i t) J t/\
     vq (gU i) (gF i t) J t/\
     d<=P t/\P t<=1-d/\ |c0 i t| <=M/\ |c1 i t| <=M/\
     ‖F i t‖<=M/\‖gU i t‖<=M/\‖gF i t‖<=M/\
     B (t:wP)=
      F i t*VT ((2*(RJ:S8)*Ro)*((N:zP)*Φ i t:zP)):=by
 classical
 obtain ⟨m,hm,s,e,hs,fJ,fU,fu⟩:=
  Partition.E0 (by norm_num:(0:zP)<=1) a b ai br bg aC
 have a5:m=y9 ι:=by simpa using ab4 e
 subst m;obtain ⟨i₀,hi₀⟩:=aC 0 ⟨le_rfl,YV⟩;obtain ⟨i₁,hi₁⟩:=aC 1 ⟨YV,le_rfl⟩
 have gm:∀i,NV (p i) (Icc (a i) (b i)):=
  λ i t ht=>((aL i).firstDeriv t ht).continuousWithinAt
 obtain ⟨P,_,fZ⟩:=Partition.lV (by norm_num:(0:zP)<=1)
  a b p gm aC hpmatch
 have hPend:P 0=P 1:=by
  rw [fZ i₀ hi₀,fZ i₁ hi₁];exact hpend i₀ i₁ hi₀ hi₁
 have hwc:∀i,NV (wave N (φ i) (f i)) (Icc (a i) (b i)):=
  λ i=>Q5 (aL i) (cA i) N
 obtain ⟨W,hW,hWe⟩:=Partition.lV (by norm_num:(0:zP)<=1)
  a b (λ i=>wave N (φ i) (f i)) hwc aC hwmatch
 have fz:W 0=W 1:=by
  rw [hWe i₀ hi₀,hWe i₁ hi₁];exact hwend i₀ i₁ hi₀ hi₁
 let B:=Partition.vP W hW fz
 have dq (i:ι) (t:zP) (ht:t∈Icc (a i) (b i)):
   B (t:wP)=wave N (φ i) (f i) t:=by
  rw [Partition.w7 W hW fz
   ⟨(br i).1.trans ht.1,ht.2.trans (br i).2⟩]
  exact hWe i ht
 have hBbounds (x:wP):B (-x)=conj (B x)/\1<=‖B x‖/\‖B x‖<=U:=by
  let t:zP:=AddCircle.equivIco (1:zP) 0 x
  have ht:t∈Icc (0:zP) 1:=by
   have h:=(AddCircle.equivIco (1:zP) 0 x).property
   exact ⟨h.1,by simpa using h.2.le⟩
  have is:(t:wP)=x:=by simp [t]
  have hu:1-t∈Icc (0:zP) 1:=⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hux:((1-t:zP):wP)= -x:=by
   rw [aco,is];simp
  obtain ⟨i,hi⟩:=aC t ht;obtain ⟨j,hj⟩:=aC (1-t) hu;constructor
  ·
   rw [<-hux,<-is,dq j _ hj,dq i _ hi];exact hwreflect i j t hi hj
  ·
   rw [<-is,dq i _ hi,norm_wave];exact bA i t hi
 have hBfourier (k:UZ):VY B (k:Fd)=
   ∑ i,∫ t in a i..b i,f i t*aF.character ((N:zP)*φ i t-(k:zP)*t):=by
  let g (t:zP):=WH (-(k:Fd)) (t:wP)*B (t:wP)
  have hg:Continuous g:=by
   unfold g
   fun_prop
  rw [ada B (k:Fd) 0];simp only [ZV,one_div_one,abX,Zb];change (∫ t in (0:zP)..1,g t)=_;rw [Kt a b s e fJ fU fu g hg];apply UG rfl;intro i _;apply acJ (ai i).le;intro t ht;dsimp only [g];rw [dq i t (Ioo_subset_Icc_self ht)];exact RY N k (φ i) (f i) t
 let idx (i:UZ):ι:=if h:i< y9 ι then e ⟨i,h⟩ else i₀
 have a1 (i:Fin (y9 ι)):Partition.extend s i=a (e i):=
  (Partition.extend_eq s i.castSucc).trans (fu i).1
 have aG (i:Fin (y9 ι)):Partition.extend s (i.val+1)=b (e i):=
  (Partition.extend_eq s i.succ).trans (fu i).2
 refine ⟨B,Partition.extend s,P,(λ i=>φ (idx i)),(λ i=>cd (idx i)),
  (λ i=>cb (idx i)),(λ i=>f (idx i)),(λ i=>ci (idx i)),
  (λ i=>co (idx i)),Partition.TU hs.monotone,
  (Partition.oK s).1.trans fJ,(Partition.oK s).2.trans fU,
  hPend,hBbounds,?_,?_⟩
 ·
  intro k hk;rw [hBfourier];exact b2 k hk
 ·
  intro i hi
  let j:ι:=e ⟨i,hi⟩
  have gp:idx i=j:=dif_pos hi
  have hl:Partition.extend s i=a j:=a1 ⟨i,hi⟩
  have hr:Partition.extend s (i+1)=b j:=aG ⟨i,hi⟩
  dsimp only;rw [gp,hl,hr];refine ⟨(aL j).continuousSecond,(cA j).continuousSecond,?_⟩;intro t ht
  have hp:P t=p j t:=fZ j ht
  have i8:=(aL j).range t ht
  have ho:=(aL j).bounds t ht
  have eU:=(cA j).bounds t ht
  refine ⟨((aL j).phaseDeriv t ht).congr_deriv hp.symm,
   ((aL j).firstDeriv t ht).congr_of_mem (fZ j) ht,
   (aL j).secondDeriv t ht,(cA j).firstDeriv t ht,
   (cA j).secondDeriv t ht,?_,?_,ho.1,ho.2,eU.1,eU.2.1,eU.2.2,?_⟩
  ·
   simpa only [hp] using i8.1
  ·
   simpa only [hp] using i8.2
  ·
   simpa only [wave,uj] using dq j t ht
end aR.jY
noncomputable section
open Set
open scoped ComplexConjugate
namespace aR.jY
lemma qG (a b:zP):MapsTo (λ t:zP=>1-t) (Icc (1-b) (1-a)) (Icc a b):=by
 intro t o
 exact ⟨by linarith [o.2],by linarith [o.1]⟩
lemma Gw {a b d M:zP} {φ p cd cb:zP->zP}
  (h:oD a b d M φ p cd cb):
  oD (1-b) (1-a) d M (λ t=> -φ (1-t)) (λ t=>p (1-t))
   (λ t=> -cd (1-t)) (λ t=>cb (1-t)):=by
 have hm:=qG a b
 have J (t:zP):vq (λ t:zP=>1-t) (-1) (Icc (1-b) (1-a)) t:=by
  simpa only [Pi.sub_apply,id_eq,abr,abn] using!
   ((Y5 t (1:zP)).sub (Wz t)).hasDerivWithinAt
 refine ⟨h.continuousSecond.comp (continuous_const.sub ZI).continuousOn hm,?_,?_,?_,?_,?_⟩
 ·
  intro t o
  simpa only [aav,aae,ac6,Yp,aaO] using!
   ((h.phaseDeriv (1-t) (hm o)).comp t (J t) hm).neg
 ·
  intro t o
  simpa only [aav,aae,ac6,Yp] using!
   (h.firstDeriv (1-t) (hm o)).comp t (J t) hm
 ·
  intro t o
  simpa only [aav,aae,ac6,Yp,aaO] using!
   ((h.secondDeriv (1-t) (hm o)).comp t (J t) hm).neg
 ·
  intro t o;exact h.range (1-t) (hm o)
 ·
  intro t o;simpa only [aas] using h.bounds (1-t) (hm o)
lemma AH {a b M:zP} {f ci co:zP->S8}
  (h:jU a b M f ci co):
  jU (1-b) (1-a) M (λ t=>conj (f (1-t)))
   (λ t=> -conj (ci (1-t))) (λ t=>conj (co (1-t))):=by
 have hm:=qG a b
 have J (t:zP):vq (λ t:zP=>1-t) (-1) (Icc (1-b) (1-a)) t:=by
  simpa only [Pi.sub_apply,id_eq,abn] using!
   ((Y5 t (1:zP)).sub (Wz t)).hasDerivWithinAt
 refine ⟨Complex.continuous_conj.comp_continuousOn
  (h.continuousSecond.comp (continuous_const.sub ZI).continuousOn hm),?_,?_,?_⟩
 ·
  intro t o
  simpa only [aav,aae,neg_smul,abX,star_neg] using!
   ((h.firstDeriv (1-t) (hm o)).scomp t (J t) hm).star
 ·
  intro t o
  simpa only [aav,aae,neg_smul,abX,star_neg,aaO] using!
   (((h.secondDeriv (1-t) (hm o)).scomp t (J t) hm).star).neg
 ·
  intro t o;simpa only [acO,aag] using h.bounds (1-t) (hm o)
lemma ME (N:UZ) (φ:zP->zP) (f:zP->S8) (t:zP):
  wave N (λ t=> -φ (1-t)) (λ t=>conj (f (1-t))) t=conj (wave N φ f (1-t)):=by
 rw [wave,wave,ZR,<-aF.m5];congr 2;ring
end aR.jY
open MeasureTheory Set
open scoped Interval Topology
namespace aR.Gaps
noncomputable def slope (a b u v:zP):zP:=(v-u)/(b-a)
noncomputable def segment (a b u v t:zP):zP:=u+slope a b u v*(t-a)
lemma jw (a b u v t:zP):
  UO (segment a b u v) (slope a b u v) t:=by
 simpa only [Yp] using! (((Wz t).sub_const a).const_mul (slope a b u v)).const_add u
lemma z4 (a b u v:zP):segment a b u v a=u:=by simp [segment]
lemma qz {a b:zP} (aj:a< b) (u v:zP):segment a b u v b=v:=by
 rw [segment,slope,Zz _ (sub_pos.mpr aj).ne'];ring
lemma oA {a b u v l r t:zP} (aj:a< b)
  (hu:u∈Icc l r) (hv:v∈Icc l r) (ht:t∈Icc a b):
  segment a b u v t∈Icc l r:=by
 have o:0<=(t-a)/(b-a):=Zy (sub_nonneg.mpr ht.1) (sub_pos.mpr aj).le
 have J:(t-a)/(b-a)<=1:=(ZS (sub_pos.mpr aj)).mpr (by linarith [ht.2])
 have he:segment a b u v t=(1-(t-a)/(b-a))*u+((t-a)/(b-a))*v:=by
  unfold segment slope
  ring
 rw [he];constructor
 ·
  nlinarith [U4 (sub_nonneg.mpr J) (sub_nonneg.mpr hu.1),
   U4 o (sub_nonneg.mpr hv.1)]
 ·
  nlinarith [U4 (sub_nonneg.mpr J) (sub_nonneg.mpr hu.2),
   U4 o (sub_nonneg.mpr hv.2)]
noncomputable def amplitude (a b:zP) (z0 z1:S8) (t:zP):S8:=
 (segment a b ‖z0‖ ‖z1‖ t:S8)*aP.phase (segment a b z0.arg z1.arg t)
noncomputable def jG (a b:zP) (z0 z1:S8) (t:zP):S8:=
 ((slope a b ‖z0‖ ‖z1‖:S8)+Ro*(slope a b z0.arg z1.arg:S8)*
  (segment a b ‖z0‖ ‖z1‖ t:S8))*aP.phase (segment a b z0.arg z1.arg t)
noncomputable def jT (a b:zP) (z0 z1:S8) (t:zP):S8:=
 ((2:S8)*Ro*(slope a b z0.arg z1.arg:S8)*(slope a b ‖z0‖ ‖z1‖:S8)-
  (slope a b z0.arg z1.arg:S8)^2*(segment a b ‖z0‖ ‖z1‖ t:S8))*
   aP.phase (segment a b z0.arg z1.arg t)
lemma qg (a b u v t:zP):
  UO (λ x=>aP.phase (segment a b u v x))
   (Ro*(slope a b u v:S8)*aP.phase (segment a b u v t)) t:=by
 simp_rw [aP.phase_eq]
 exact (((jw a b u v t).ofReal_comp.const_mul Ro).cexp).congr_deriv (by ring)
lemma kO (a b:zP) (z0 z1:S8) (t:zP):
  UO (amplitude a b z0 z1) (jG a b z0 z1 t) t:=by
 exact ((jw a b ‖z0‖ ‖z1‖ t).ofReal_comp.mul
  (qg a b z0.arg z1.arg t)).congr_deriv (by dsimp [jG]; ring)
lemma oX (a b:zP) (z0 z1:S8) (t:zP):
  UO (jG a b z0 z1) (jT a b z0 z1 t) t:=by
 have h:=((Y5 t (slope a b ‖z0‖ ‖z1‖:S8)).add
  ((jw a b ‖z0‖ ‖z1‖ t).ofReal_comp.const_mul
   (Ro*(slope a b z0.arg z1.arg:S8)))).mul
    (qg a b z0.arg z1.arg t)
 apply h.congr_deriv;dsimp [jT];ring_nf;simp only [Complex.I_sq,neg_mul,Zd];ring
lemma Bl (a b:zP) (z0 z1:S8):Continuous (jT a b z0 z1):=by
 unfold jT segment
 simp_rw [aP.phase_eq];fun_prop
lemma Vz (a b:zP) (z0 z1:S8):amplitude a b z0 z1 a=z0:=by
 rw [amplitude,z4,z4,aP.phase_eq,Y1 Ro];exact Complex.norm_mul_exp_arg_mul_I z0
lemma UK {a b:zP} (aj:a< b) (z0 z1:S8):amplitude a b z0 z1 b=z1:=by
 rw [amplitude,qz aj,qz aj,aP.phase_eq,Y1 Ro];exact Complex.norm_mul_exp_arg_mul_I z1
lemma Ve {a b t:zP} (aj:a< b) (z0 z1:S8) (ht:t∈Icc a b):
  ‖amplitude a b z0 z1 t‖=segment a b ‖z0‖ ‖z1‖ t:=by
 have o:=oA aj (show ‖z0‖∈Icc 0 (max ‖z0‖ ‖z1‖) from
  ⟨X8 _,YC _ _⟩) (show ‖z1‖∈Icc 0 (max ‖z0‖ ‖z1‖) from
  ⟨X8 _,YM _ _⟩) ht
 rw [amplitude,Gq,aP.q6,Yp,VN,SK,
  VK o.1]
lemma amplitude_bounds {a b t m M:zP} (aj:a< b) {z0 z1:S8}
  (h0:‖z0‖∈Icc m M) (h1:‖z1‖∈Icc m M) (ht:t∈Icc a b):
  ‖amplitude a b z0 z1 t‖∈Icc m M:=by
 rw [Ve aj z0 z1 ht];exact oA aj h0 h1 ht
lemma Sl {a b:zP} (aj:a< b) {z0 z1:S8}
  (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2):
  |slope a b ‖z0‖ ‖z1‖| <=1/(b-a)/\ |slope a b z0.arg z1.arg| <=2*RJ/(b-a):=by
 simp only [slope,aaQ,KO (sub_pos.mpr aj)];constructor
 ·
  exact S7 (abs_le.mpr ⟨by linarith [h0.2,h1.1],
   by linarith [h0.1,h1.2]⟩) (sub_pos.mpr aj).le
 ·
  apply S7 _ (sub_pos.mpr aj).le
  exact (abs_sub _ _).trans (by linarith [Complex.abs_arg_le_pi z0,Complex.abs_arg_le_pi z1])
theorem nT {a b t:zP} (aj:a< b) {z0 z1:S8}
  (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2) (ht:t∈Icc a b):
  ‖jG a b z0 z1 t‖<=(1+4*RJ)/(b-a)/\
   ‖jT a b z0 z1 t‖<=(4*RJ+8*RJ^2)/(b-a)^2:=by
 obtain ⟨hm,O⟩:=Sl aj h0 h1
 have hM:=oA aj h0 h1 ht
 have J:0< b-a:=sub_pos.mpr aj
 have fj:=XC (slope a b ‖z0‖ ‖z1‖)
 have o:=XC (slope a b z0.arg z1.arg)
 constructor
 ·
  rw [jG,Gq,aP.q6,Yp]
  calc
   _<=‖(slope a b ‖z0‖ ‖z1‖:S8)‖+
     ‖Ro*(slope a b z0.arg z1.arg:S8)*(segment a b ‖z0‖ ‖z1‖ t:S8)‖:=Yr _ _
   _= |slope a b ‖z0‖ ‖z1‖|+|slope a b z0.arg z1.arg| *segment a b ‖z0‖ ‖z1‖ t:=by
    simp only [Gq,ab7,Zd,VN,SK,
     VK (by linarith [hM.1]:0<=segment a b ‖z0‖ ‖z1‖ t)]
   _<=1/(b-a)+(2*RJ/(b-a))*2:=by gcongr<;>linarith [hM.1,hM.2]
   _=_:=by ring
 ·
  rw [jT,Gq,aP.q6,Yp]
  calc
   _<=‖(2:S8)*Ro*(slope a b z0.arg z1.arg:S8)*(slope a b ‖z0‖ ‖z1‖:S8)‖+
     ‖(slope a b z0.arg z1.arg:S8)^2*(segment a b ‖z0‖ ‖z1‖ t:S8)‖:=aaT _ _
   _=2*|slope a b z0.arg z1.arg| * |slope a b ‖z0‖ ‖z1‖|+
     |slope a b z0.arg z1.arg|^2*segment a b ‖z0‖ ‖z1‖ t:=by
    simp only [Gq,norm_pow,aaG,ab7,Yp,
     VN,SK,
     VK (by linarith [hM.1]:0<=segment a b ‖z0‖ ‖z1‖ t)]
   _<=2*(2*RJ/(b-a))*(1/(b-a))+(2*RJ/(b-a))^2*2:=by gcongr<;>linarith [hM.1,hM.2]
   _=_:=by field_simp [J.ne']; ring
lemma Md (a b:zP) (z0 z1:S8):Continuous (amplitude a b z0 z1):=
 continuous_iff_continuousAt.mpr (λ t=>(kO a b z0 z1 t).continuousAt)
lemma kJ (a b:zP) (z0 z1:S8):Continuous (jG a b z0 z1):=
 continuous_iff_continuousAt.mpr (λ t=>(oX a b z0 z1 t).continuousAt)
theorem zC {a b u v:zP} (aj:a< b) {z0 z1:S8}
  (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2)
  (hau:a<=u) (huv:u<=v) (hvb:v<=b):
  (∫ t in u..v,‖jG a b z0 z1 t‖)<=1+4*RJ:=by
 have hp:0< b-a:=sub_pos.mpr aj
 calc
  _<=∫ _ in u..v,((1+4*RJ)/(b-a)):=by
   apply Zl huv
    ((kJ a b z0 z1).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
   intro t o;exact (nT aj h0 h1 ⟨hau.trans o.1,o.2.trans hvb⟩).1
  _=(v-u)*((1+4*RJ)/(b-a)):=by rw [aaA]; rfl
  _<=(b-a)*((1+4*RJ)/(b-a)):=sW (by linarith) (by positivity)
  _=_:=by field_simp
lemma Mt (a b N p0 p1:zP) (z0 z1:S8):
  amplitude a b (z0*aF.character (-N*p0)) (z1*aF.character (-N*p1)) a*
   aF.character (N*p0)=z0:=by
 rw [Vz,Wr,<-aF.character_add]
 have he: -N*p0+N*p0=0:=by ring
 rw [he,aF.M6,Yp]
lemma K8 {a b:zP} (aj:a< b) (N p0 p1:zP) (z0 z1:S8):
  amplitude a b (z0*aF.character (-N*p0)) (z1*aF.character (-N*p1)) b*
   aF.character (N*p1)=z1:=by
 rw [UK aj,Wr,<-aF.character_add]
 have he: -N*p1+N*p1=0:=by ring
 rw [he,aF.M6,Yp]
end aR.Gaps
open Set
namespace aR.Gaps
noncomputable def quadratic (a b u v C t:zP):zP:=
 C+u*(t-a)+(slope a b u v)/2*(t-a)^2
lemma MJ (a b u v C:zP):quadratic a b u v C a=C:=by
 simp [quadratic]
lemma oc (a b u v C t:zP):
  UO (quadratic a b u v C) (segment a b u v t) t:=by
 have h:=((Y5 t C).add (((Wz t).sub_const a).const_mul u)).add
  ((((Wz t).sub_const a).pow 2).const_mul ((slope a b u v)/2))
 exact h.congr_deriv (by dsimp [segment]; ring)
lemma V8 {a b u v:zP} (aj:a< b) (huv:u ≠ v):slope a b u v ≠ 0:=
 div_ne_zero (sub_ne_zero.mpr huv.symm) (sub_pos.mpr aj).ne'
lemma BT {bu jump av:zP} (gh:0< bu) (hjump:jump ≠ 0)
  (a8:0< av):
  ∃r:zP,0< r/\r< bu/4/\1/xG (|jump|/r)<=av:=by
 let r:=min (bu/8) (|jump| *av^2)
 have t:0< r:=lt_min (by positivity) (by positivity)
 have o:r< bu/4:=(ZP _ _).trans_lt (by linarith)
 have hj:0< |jump| :=abs_pos.mpr hjump
 have O:r/|jump| <=av^2:=(k4 hj).mpr (by
  have h:=YJ (bu/8) (|jump| *av^2)
  dsimp [r]
  nlinarith)
 have J:=abz O
 rw [aby a8.le] at J;refine ⟨r,t,o,?_⟩
 have he:1/xG (|jump|/r)=xG (r/|jump|):=by
  rw [acr hj.le,acr t.le];field_simp
 rw [he];exact J
theorem QS {a b x0 x1 P R L av:zP} (aj:a< b) (hL:0< L)
  (bt:R-P=(b-a)/(4*L)) (hP:P ≠ x0) (hR:R ≠ x1) (a8:0< av):
  ∃u v:zP,a< u/\u< v/\v< b/\u-a< (b-a)/4/\b-v< (b-a)/4/\
   1/xG |slope a u x0 P| <=av/\
   1/xG |slope v b R x1| <=av/\1/(4*L)<=slope u v P R:=by
 obtain ⟨o,O,ac,aa⟩:=BT (sub_pos.mpr aj) (sub_ne_zero.mpr hP) a8;obtain ⟨J,iv,ab,t⟩:=BT (sub_pos.mpr aj) (sub_ne_zero.mpr hR.symm) a8
 refine ⟨a+o,b-J,by linarith,by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
 ·
  simpa only [slope,add_sub_cancel_left,aaQ,KO O] using aa
 ·
  simpa only [slope,sub_sub_cancel,aaQ,KO iv] using t
 ·
  have hp:0< R-P:=by rw [bt]; positivity
  have b7:0< (b-J)-(a+o):=by linarith
  have h:=lA hp.le b7 (show (b-J)-(a+o)<=b-a by linarith)
  have he:(R-P)/(b-a)=1/(4*L):=by
   rw [bt];field_simp [(sub_pos.mpr aj).ne']
  rw [he] at h;exact h
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
lemma TJ {a b Λ:zP} {φ p:zP->zP} (aj:a<=b)
  (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,vq p Λ (Icc a b) t)
  {t:zP} (ht:t∈Icc a b):
  φ t=φ a+p a*(t-a)+Λ*(t-a)^2/2:=by
 have h:=Stationary.yP (q:=λ _=>Λ) (q1:=λ _=>0)
  (show (0:zP)<=0 by rfl) b3 hp (λ z _=>hasDerivWithinAt_const z (Icc a b) Λ)
  (λ _ _=>by simp) ⟨le_rfl,aj⟩ ht
 have he:φ t-φ a-p a*(t-a)-Λ*(t-a)^2/2=0:=
  abs_eq_zero.mp (aat (by simpa only [zero_mul] using h) (XC _))
 linarith
theorem tP {a b N Λ k:zP} {φ p:zP->zP} {f f1:zP->S8}
  (aj:a<=b) (hN:0< N) (bd:Λ ≠ 0)
  (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,vq p Λ (Icc a b) t)
  (hf:∀t∈Icc a b,vq f (f1 t) (Icc a b) t)
  (cX:NV f1 (Icc a b)):
  xG N*‖∫ t in a..b,f t*character (N*φ t-k*t)‖<=
   (4/xG (RJ*|Λ|))*(‖f b‖+∫ t in a..b,‖f1 t‖):=by
 let A:=RJ*N*Λ
 let B:=2*RJ*(N*(p a-Λ*a)-k)
 let C:=2*RJ*N*(φ a-p a*a+Λ*a^2/2)
 have J:A ≠ 0:=abq (abq Real.pi_ne_zero hN.ne') bd
 have he (t:zP) (o:t∈Icc a b):character (N*φ t-k*t)=Quadratic.wave A B C t:=by
  rw [character,aP.phase_eq,Quadratic.wave_eq,TJ aj b3 hp o];dsimp [A,B,C];congr 1;push_cast;ring
 have hi:(∫ t in a..b,f t*character (N*φ t-k*t))=∫ t in a..b,f t*Quadratic.wave A B C t:=by
  apply Km;intro t o;rw [uIcc_of_le aj] at o;dsimp only;rw [he t o]
 have h:=Quadratic.oW J aj B C hf cX
 rw [<-hi] at h
 have O: |A| =N*(RJ*|Λ|):=by
  dsimp [A];rw [Wt,Wt,KO ZQ,KO hN];ring
 have hs:xG N*(4/xG |A|)=4/xG (RJ*|Λ|):=by
  rw [O,aam hN.le]
  have hn:xG N ≠ 0:=(Real.sqrt_pos.mpr hN).ne'
  field_simp
 calc
  _<=xG N*((4/xG |A|)*(‖f b‖+∫ t in a..b,‖f1 t‖)):=
   EH h (XE _)
  _=_:=by rw [<-Wr,hs]
theorem Et {a b N Λ k:zP} {φ p g g1:zP->zP}
  (aj:a<=b) (hN:0< N) (bd:Λ ≠ 0)
  (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,vq p Λ (Icc a b) t)
  (hg:∀t∈Icc a b,vq g (g1 t) (Icc a b) t)
  (h6:NV g1 (Icc a b))
  (ag:∀t∈Icc a b, |g t| <=1)
  (bc:(∀t∈Icc a b,0<=g1 t)\/(∀t∈Icc a b,g1 t<=0)) (z:S8):
  xG N*‖∫ t in a..b,z*(g t:S8)*character (N*φ t-k*t)‖<=12*‖z‖/xG |Λ| :=by
 have h:=tP aj hN bd b3 hp
  (λ t J=>(hg t J).ofReal_comp) (Complex.continuous_ofReal.comp_continuousOn h6)
  (k:=k)
 have hv:=aP.n9 aj hg h6 ag bc
 have hb:=ag b ⟨aj,le_rfl⟩
 have O:xG N*‖∫ t in a..b,(g t:S8)*character (N*φ t-k*t)‖<=12/xG |Λ| :=by
  simp only [VN,SK] at h
  have o:xG |Λ| <=xG (RJ*|Λ|):=
   abz (by nlinarith [abY,XC Λ])
  calc
   _<=(4/xG (RJ*|Λ|))*3:=h.trans
    (EH (by linarith) (by positivity))
   _=12/xG (RJ*|Λ|):=by ring
   _<=_:=lA (by norm_num)
    (Real.sqrt_pos.mpr (abs_pos.mpr bd)) o
 have he:(∫ t in a..b,z*(g t:S8)*character (N*φ t-k*t))=
   z*(∫ t in a..b,(g t:S8)*character (N*φ t-k*t)):=by
  simp only [Wr,Xc]
 rw [he,Gq]
 calc
  _=‖z‖*(xG N*‖∫ t in a..b,(g t:S8)*character (N*φ t-k*t)‖):=by ring
  _<=‖z‖*(12/xG |Λ|):=EH O (X8 _)
  _=_:=by ring
theorem N4 {a b N ae σ k:zP} {φ p g g1:zP->zP}
  (aj:a<=b) (hN:0< N) (ak:ae ≠ 0) (aI:0< σ)
  (b3:∀t∈Icc a b,vq φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,vq p (-(ae*σ^2)⁻¹) (Icc a b) t)
  (hg:∀t∈Icc a b,vq g (g1 t) (Icc a b) t)
  (h6:NV g1 (Icc a b))
  (ag:∀t∈Icc a b, |g t| <=1)
  (bc:(∀t∈Icc a b,0<=g1 t)\/(∀t∈Icc a b,g1 t<=0)) (coeff:S8):
  xG N*‖∫ t in a..b,dG coeff ae*(g t:S8)*character (N*φ t-k*t)‖<=
   12*‖coeff‖*σ:=by
 have o: -(ae*σ^2)⁻¹ ≠ 0:=neg_ne_zero.mpr
  (inv_ne_zero (abq ak (Yx 2 aI.ne')))
 have h:=Et aj hN o b3 hp hg h6 ag bc (dG coeff ae)
  (k:=k)
 have he:xG |-(ae*σ^2)⁻¹| =1/(xG |ae| *σ):=by
  rw [aas,ade,Wt,adb,KO aI,
   Real.sqrt_inv,aam (XC ae),aby aI.le]
  simp only [ace]
 rw [B6,he] at h;refine h.trans_eq ?_
 have J:xG |ae| ≠ 0:=(Real.sqrt_pos.mpr (abs_pos.mpr ak)).ne'
 field_simp
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
theorem tO {a b u v N P R C k:zP} (aj:a< b)
  (hau:a<=u) (huv:u< v) (hvb:v<=b) (hN:0< N) (dj:P ≠ R)
  {z0 z1:S8} (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2):
  xG N*‖∫ t in u..v,amplitude a b z0 z1 t*
   aF.character (N*quadratic u v P R C t-k*t)‖<=100/xG |slope u v P R| :=by
 have o:=V8 huv dj
 have h:=aF.tP huv.le hN o
  (λ t _=>(oc u v P R C t).hasDerivWithinAt)
  (λ t _=>(jw u v P R t).hasDerivWithinAt)
  (λ t _=>(kO a b z0 z1 t).hasDerivWithinAt)
  (kJ a b z0 z1).continuousOn (k:=k)
 have O:=(amplitude_bounds aj h0 h1 (show v∈Icc a b from ⟨hau.trans huv.le,hvb⟩)).2
 have hv:=zC aj h0 h1 hau huv.le hvb
 have J:xG |slope u v P R| <=xG (RJ*|slope u v P R|):=
  abz (by nlinarith [abY,XC (slope u v P R)])
 calc
  _<=(4/xG (RJ*|slope u v P R|))*25:=h.trans
   (EH (by linarith [Real.pi_lt_four]) (by positivity))
  _=100/xG (RJ*|slope u v P R|):=by ring
  _<=_:=lA (by norm_num)
   (Real.sqrt_pos.mpr (abs_pos.mpr o)) J
theorem Cv {a b u v N P R C k ρ:zP} (aj:a< b)
  (hau:a<=u) (huv:u< v) (hvb:v<=b) (hN:0< N) (cq:0< ρ)
  {z0 z1:S8} (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2)
  (bJ:∀t∈Icc u v,ρ<= |segment u v P R t-k/N|):
  xG N*‖∫ t in u..v,amplitude a b z0 z1 t*
   aF.character (N*quadratic u v P R C t-k*t)‖<=100/(ρ*xG N):=by
 have bc:(∀t∈Icc u v,0<=slope u v P R)\/(∀t∈Icc u v,slope u v P R<=0):=by
  rcases aa6 0 (slope u v P R) with h | h
  ·
   exact Or.inl (λ _ _=>h)
  ·
   exact Or.inr (λ _ _=>h)
 have h:=Stationary.k9 huv.le (show 0< 2*RJ*N by positivity) cq
  (show (0:zP)<=2 by norm_num)
  (λ t _=>(oc u v P R C t).hasDerivWithinAt)
  (λ t _=>(jw u v P R t).hasDerivWithinAt) aa8
  (λ t _=>(kO a b z0 z1 t).hasDerivWithinAt)
  (kJ a b z0 z1).continuousOn
  (λ t J=>(amplitude_bounds aj h0 h1 ⟨hau.trans J.1,J.2.trans hvb⟩).2)
  (zC aj h0 h1 hau huv.le hvb) bJ bc
 have he (t:zP):aP.phase ((2*RJ*N)*(quadratic u v P R C t-(k/N)*t))=
   aF.character (N*quadratic u v P R C t-k*t):=by
  rw [aF.character];congr 1;field_simp [hN.ne']
 simp_rw [he] at h
 have O:(4*2+(1+4*RJ))/((2*RJ*N)*ρ)<=100/(N*ρ):=by
  calc
   _<=100/((2*RJ*N)*ρ):=S7 (by linarith [Real.pi_lt_four]) (by positivity)
   _<=_:=lA (by norm_num) (Yo hN cq)
    (by nlinarith [Yo hN cq,abY])
 have o:0< xG N:=Real.sqrt_pos.mpr hN
 refine (EH (h.trans O) o.le).trans_eq ?_;field_simp [cq.ne',hN.ne',o.ne'];nlinarith [YO hN.le]
lemma Nz {u v P R x ρ:zP} (huv:u< v) (dj:P<=R)
  (hx:x∉Icc (P-ρ) (R+ρ)):
  ∀t∈Icc u v,ρ<= |segment u v P R t-x| :=by
 intro t J
 have hp:=oA huv (show P∈Icc P R from ⟨le_rfl,dj⟩)
  (show R∈Icc P R from ⟨dj,le_rfl⟩) J
 by_cases o:x< P-ρ
 ·
  linarith [aau (segment u v P R t-x),hp.1]
 ·
  have O:R+ρ< x:=Ws (λ h=>hx ⟨abg o,h⟩)
  linarith [acu (segment u v P R t-x),hp.2]
lemma JO {L Λ:zP} (hL:0< L) (bd:1/(4*L)<=Λ):
  1/xG |Λ| <=2*xG L:=by
 have o:0< Λ:=XB (by positivity) bd
 rw [KO o]
 have J:xG (1/(4*L))=(2*xG L)⁻¹:=by
  rw [ace,Real.sqrt_inv,aam (by norm_num:(0:zP)<=4)]
  have t:xG (4:zP)=2:=by
   rw [show (4:zP)=(2:zP)^2 by norm_num,aby (by norm_num:(0:zP)<=2)]
  rw [t]
 calc
  _<=1/xG (1/(4*L)):=Za (by positivity) (abz bd)
  _=_:=by rw [J,ace,inv_inv]
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
variable {ι:Type*} [Fintype ι]
lemma PN {S:ι->Set zP} (hS:XO λ i j=>VZ (S i) (S j))
  {x C D:zP} (hC:0<=C) (hD:0<=D) {f:ι->S8}
  (ag:∀i,‖f i‖<=C) (et:∀i,x∉S i->‖f i‖<=D):
  ‖∑ i,f i‖<=C+(y9 ι:zP)*D:=by
 classical
 refine (acf _ _).trans ?_
 by_cases t:∃i,x∈S i
 ·
  obtain ⟨i,hi⟩:=t
  have o (j:ι):‖f j‖<=(if j=i then C else 0)+D:=by
   by_cases hj:j=i
   ·
    simp only [hj];exact (ag i).trans (Zj hD)
   ·
    simp only [abx hj,ZV]
    exact et j (λ O=>Set.disjoint_left.mp (hS hj) O hi)
  simpa only [XL,Finset.sum_ite_eq',Kq,
   Zr,Xg,Xm,Yd] using S6 (λ j (_:j∈Zt)=>o j)
 ·
  have o (j:ι):‖f j‖<=D:=et j (λ hj=>t ⟨j,hj⟩)
  have J:=S6 (λ j (_:j∈Zt)=>o j)
  simp only [Xg,Xm,Yd] at J;exact J.trans (ZM hC)
theorem NW (a b u v P R C:ι->zP) (z0 z1:ι->S8)
  {L ρ N k:zP} (hL:0< L) (cq:0< ρ) (hN:0< N)
  (aj:∀i,a i< b i) (hau:∀i,a i<=u i) (huv:∀i,u i< v i)
  (hvb:∀i,v i<=b i) (h0:∀i,‖z0 i‖∈Icc 1 2) (h1:∀i,‖z1 i‖∈Icc 1 2)
  (aH:∀i,1/(4*L)<=slope (u i) (v i) (P i) (R i))
  (bg:XO λ i j=>VZ (Icc (P i-ρ) (R i+ρ)) (Icc (P j-ρ) (R j+ρ))):
  ‖(xG N:S8)*∑ i,∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
   aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t)‖<=
   200*xG L+100*(y9 ι:zP)/(ρ*xG N):=by
 have o:0<=xG N:=XE N
 have J (i:ι):P i< R i:=by
  have hp:0< slope (u i) (v i) (P i) (R i):=XB (by positivity) (aH i)
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (huv i))).mp hp)
 rw [Nk]
 have h:=PN bg (x:=k/N) (by positivity:0<=200*xG L)
  (by positivity:0<=100/(ρ*xG N)) (f:=λ i=>(xG N:S8)*
   ∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
    aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t))
  (λ i=>?_) (λ i hi=>?_)
 ·
  exact h.trans_eq (by ring)
 ·
  rw [Gq,VN,SK,VK o]
  exact (tO (aj i) (hau i) (huv i) (hvb i) hN (J i).ne
   (h0 i) (h1 i)).trans (by
    have h:=EH (JO hL (aH i)) (by norm_num:(0:zP)<=100)
    have O:100/xG |slope (u i) (v i) (P i) (R i)| <=100*(2*xG L):=by
     simpa only [mul_one_div] using h
    exact O.trans_eq (by ring))
 ·
  rw [Gq,VN,SK,VK o]
  exact Cv (aj i) (hau i) (huv i) (hvb i) hN cq (h0 i) (h1 i)
   (Nz (huv i) (J i).le hi)
theorem Bp (a b u v P R C:ι->zP) (z0 z1:ι->S8)
  {av N k:zP} (hN:0< N)
  (aj:∀i,a i< b i) (hau:∀i,a i<=u i) (huv:∀i,u i< v i)
  (hvb:∀i,v i<=b i) (dj:∀i,P i ≠ R i)
  (h0:∀i,‖z0 i‖∈Icc 1 2) (h1:∀i,‖z1 i‖∈Icc 1 2)
  (an:∀i,1/xG |slope (u i) (v i) (P i) (R i)| <=av):
  ‖(xG N:S8)*∑ i,∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
   aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t)‖<=
   100*(y9 ι:zP)*av:=by
 rw [Nk];refine (acf _ _).trans ?_
 have o (i:ι):‖(xG N:S8)*∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
   aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t)‖<=100*av:=by
  rw [Gq,VN,SK,VK (XE N)]
  exact (tO (aj i) (hau i) (huv i) (hvb i) hN (dj i) (h0 i) (h1 i)).trans
   (by simpa only [mul_one_div] using EH (an i) (by norm_num:(0:zP)<=100))
 have h:=S6 (λ i (_:i∈Zt)=>o i)
 simpa only [Xg,Xm,Yd,ac4,Wr] using h
end aR.Gaps
open MeasureTheory Set
open scoped Interval Topology BigOperators
namespace aR.Gaps
noncomputable def S5 {Y:Type*} (u v:zP) (f:Fin 3->zP->Y) (t:zP):Y:=
 if t<=u then f 0 t else if t<=v then f 1 t else f 2 t
lemma Xx {Y:Type*} {a u v b:zP} (huv:u< v) (f:Fin 3->zP->Y)
  (iH:f 0 u=f 1 u) (il:f 1 v=f 2 v) (i:Fin 3) {t:zP}
  (ht:t∈Icc (![a,u,v] i) (![u,v,b] i)):S5 u v f t=f i t:=by
 fin_cases i
 ·
  exact aa7 ht.2
 ·
  change S5 u v f t=f 1 t
  have o:u<=t/\t<=v:=ht
  unfold S5
  by_cases h:t<=u
  ·
   rw [aa7 h]
   have he:t=u:=aat h o.1
   subst t;exact iH
  ·
   rw [abx h,aa7 o.2]
 ·
  change S5 u v f t=f 2 t
  have o:v<=t/\t<=b:=ht
  unfold S5
  rw [abx (by linarith)]
  by_cases h:t<=v
  ·
   rw [aa7 h]
   have he:t=v:=aat h o.1
   subst t;exact il
  ·
   rw [abx h]
lemma Gb {Y:Type*} [TopologicalSpace Y] {u v:zP} (huv:u< v)
  {f:Fin 3->zP->Y} (hf:∀i,Continuous (f i))
  (iH:f 0 u=f 1 u) (il:f 1 v=f 2 v):Continuous (S5 u v f):=by
 apply (hf 0).if_le ((hf 1).if_le (hf 2) ZI Y6 ?_) ZI Y6 ?_
 ·
  intro t o;change t=v at o;subst t;exact il
 ·
  intro t o;change t=u at o;subst t;change f 0 u=if u<=v then f 1 u else f 2 u;rw [aa7 huv.le];exact iH
structure Gap (a b x0 x1 P R:zP) where
 u:zP
 v:zP
 hau:a< u
 huv:u< v
 hvb:v< b
namespace Gap
variable {a b x0 x1 P R:zP} (D:Gap a b x0 x1 P R)
noncomputable def left:Fin 3->zP:=![a,D.u,D.v]
noncomputable def right:Fin 3->zP:=![D.u,D.v,b]
noncomputable def SD (_D:Gap a b x0 x1 P R):Fin 3->zP:=![x0,P,R]
noncomputable def Qe (_D:Gap a b x0 x1 P R):Fin 3->zP:=![P,R,x1]
noncomputable def phase:Fin 3->zP->zP:=
 let f0:=quadratic a D.u x0 P 0
 let f1:=quadratic D.u D.v P R (f0 D.u)
 ![f0,f1,quadratic D.v b R x1 (f1 D.v)]
noncomputable def derivative (i:Fin 3):zP->zP:=
 segment (D.left i) (D.right i) (D.SD i) (D.Qe i)
noncomputable def curvature (i:Fin 3):zP:=
 slope (D.left i) (D.right i) (D.SD i) (D.Qe i)
noncomputable def Ed:zP->zP:=S5 D.u D.v D.phase
noncomputable def dV:zP->zP:=S5 D.u D.v D.derivative
lemma positive (i:Fin 3):D.left i< D.right i:=by
 fin_cases i<;>first | exact D.hau | exact D.huv | exact D.hvb
lemma subset (i:Fin 3):Icc (D.left i) (D.right i)⊆ Icc a b:=by
 intro t o
 fin_cases i
 ·
  exact ⟨o.1,o.2.trans (D.huv.trans D.hvb).le⟩
 ·
  exact ⟨D.hau.le.trans o.1,o.2.trans D.hvb.le⟩
 ·
  exact ⟨(D.hau.trans D.huv).le.trans o.1,o.2⟩
lemma cover {t:zP} (ht:t∈Icc a b):∃i,t∈Icc (D.left i) (D.right i):=by
 by_cases o:t<=D.u
 ·
  exact ⟨0,ht.1,o⟩
 ·
  by_cases J:t<=D.v
  ·
   exact ⟨1,(Ws o).le,J⟩
  ·
   exact ⟨2,(Ws J).le,ht.2⟩
lemma Jj:D.phase 0 D.u=D.phase 1 D.u/\D.phase 1 D.v=D.phase 2 D.v:=by
 simp [phase,MJ]
lemma qJ:D.derivative 0 D.u=D.derivative 1 D.u/\
  D.derivative 1 D.v=D.derivative 2 D.v:=by
 simp [derivative,left,right,SD,Qe,qz D.hau,
  qz D.huv,z4]
lemma SO (i:Fin 3) (t:zP):UO (D.phase i) (D.derivative i t) t:=by
 fin_cases i<;>exact oc _ _ _ _ _ _
lemma F9 (i:Fin 3) (t:zP):UO (D.derivative i) (D.curvature i) t:=
 jw _ _ _ _ _
lemma phase_eq (i:Fin 3):EqOn D.Ed (D.phase i) (Icc (D.left i) (D.right i)):=
 λ _ ht=>Xx D.huv D.phase D.Jj.1 D.Jj.2 i ht
lemma qB (i:Fin 3):EqOn D.dV (D.derivative i) (Icc (D.left i) (D.right i)):=
 λ _ ht=>Xx D.huv D.derivative D.qJ.1 D.qJ.2 i ht
lemma continuous_phase:Continuous D.Ed:=
 Gb D.huv (λ i=>continuous_iff_continuousAt.mpr (λ t=>(D.SO i t).continuousAt))
  D.Jj.1 D.Jj.2
lemma continuous_derivative:Continuous D.dV:=
 Gb D.huv (λ i=>continuous_iff_continuousAt.mpr (λ t=>(D.F9 i t).continuousAt))
  D.qJ.1 D.qJ.2
lemma kP:D.dV a=x0/\D.dV b=x1:=by
 constructor
 ·
  rw [D.qB 0 (show a∈Icc (D.left 0) (D.right 0) from ⟨le_rfl,D.hau.le⟩)];exact z4 _ _ _ _
 ·
  rw [D.qB 2 (show b∈Icc (D.left 2) (D.right 2) from ⟨D.hvb.le,le_rfl⟩)];exact qz D.hvb _ _
noncomputable def jD (N:zP) (z0:S8):=z0*aF.character (-N*D.phase 0 a)
noncomputable def jc (N:zP) (z1:S8):=z1*aF.character (-N*D.phase 2 b)
noncomputable def amp (N:zP) (z0 z1:S8):=amplitude a b (D.jD N z0) (D.jc N z1)
noncomputable def ampFirst (N:zP) (z0 z1:S8):=jG a b (D.jD N z0) (D.jc N z1)
noncomputable def ampSecond (N:zP) (z0 z1:S8):=jT a b (D.jD N z0) (D.jc N z1)
noncomputable def wave (N:zP) (z0 z1:S8) (t:zP):=D.amp N z0 z1 t*aF.character (N*D.Ed t)
lemma m7 (N:zP) (z0 z1:S8):‖D.jD N z0‖=‖z0‖/\‖D.jc N z1‖=‖z1‖:=by
 simp only [jD,jc,Gq,aF.norm_character,Yp,and_self]
lemma continuous_wave (N:zP) (z0 z1:S8):Continuous (D.wave N z0 z1):=by
 unfold wave aF.character
 simp_rw [aP.phase_eq]
 exact (Md _ _ _ _).mul
  (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
   (continuous_const.mul (continuous_const.mul D.continuous_phase)))))
lemma wave_eq (N:zP) (z0 z1:S8) (i:Fin 3):EqOn (D.wave N z0 z1)
  (λ t=>D.amp N z0 z1 t*aF.character (N*D.phase i t)) (Icc (D.left i) (D.right i)):=by
 intro t o;rw [wave,D.phase_eq i o]
lemma sP (N:zP) (z0 z1:S8):D.wave N z0 z1 a=z0/\D.wave N z0 z1 b=z1:=by
 constructor
 ·
  rw [D.wave_eq N z0 z1 0 (show a∈Icc (D.left 0) (D.right 0) from ⟨le_rfl,D.hau.le⟩)];exact Mt a b N _ _ z0 z1
 ·
  rw [D.wave_eq N z0 z1 2 (show b∈Icc (D.left 2) (D.right 2) from ⟨D.hvb.le,le_rfl⟩)];exact K8 (D.hau.trans (D.huv.trans D.hvb)) N _ _ z0 z1
lemma wave_bounds {N m M t:zP} {z0 z1:S8} (h0:‖z0‖∈Icc m M) (h1:‖z1‖∈Icc m M)
  (ht:t∈Icc a b):‖D.wave N z0 z1 t‖∈Icc m M:=by
 rw [wave,Gq,aF.norm_character,Yp]
 exact amplitude_bounds (D.hau.trans (D.huv.trans D.hvb))
  (by rwa [(D.m7 N z0 z1).1]) (by rwa [(D.m7 N z0 z1).2]) ht
lemma R8 {d t:zP} (h0:x0∈Icc d (1-d)) (h1:x1∈Icc d (1-d))
  (hP:P∈Icc d (1-d)) (hR:R∈Icc d (1-d)) (ht:t∈Icc a b):
  D.dV t∈Icc d (1-d):=by
 obtain ⟨i,hi⟩:=D.cover ht;rw [D.qB i hi];apply oA (D.positive i) _ _ hi
 ·
  fin_cases i<;>first | exact h0 | exact hP | exact hR
 ·
  fin_cases i<;>first | exact hP | exact hR | exact h1
theorem regularity:∃M:zP,0<=M/\∀(N:zP) (z0 z1:S8),
  ‖z0‖∈Icc 1 2->‖z1‖∈Icc 1 2->
  Continuous (D.ampSecond N z0 z1)/\∀i t,t∈Icc (D.left i) (D.right i)->
   vq (D.phase i) (D.dV t) (Icc (D.left i) (D.right i)) t/\
   vq D.dV (D.curvature i) (Icc (D.left i) (D.right i)) t/\
   UO (λ _:zP=>D.curvature i) 0 t/\
   UO (D.amp N z0 z1) (D.ampFirst N z0 z1 t) t/\
   UO (D.ampFirst N z0 z1) (D.ampSecond N z0 z1 t) t/\
   |D.curvature i| <=M/\‖D.amp N z0 z1 t‖<=M/\
   ‖D.ampFirst N z0 z1 t‖<=M/\‖D.ampSecond N z0 z1 t‖<=M:=by
 have J:a< b:=D.hau.trans (D.huv.trans D.hvb)
 let C:=∑ i, |D.curvature i|
 let A:=(1+4*RJ)/(b-a)
 let B:=(4*RJ+8*RJ^2)/(b-a)^2
 have hC:0<=C:=aaf (λ _ _=>XC _)
 have hA:0<=A:=by dsimp [A]; positivity
 have hB:0<=B:=by dsimp [B]; positivity
 refine ⟨2+C+A+B,by positivity,?_⟩
 intro N z0 z1 h0 h1
 have O:‖D.jD N z0‖∈Icc 1 2:=by rwa [(D.m7 N z0 z1).1]
 have jb:‖D.jc N z1‖∈Icc 1 2:=by rwa [(D.m7 N z0 z1).2]
 refine ⟨Bl _ _ _ _,?_⟩;intro i t o
 have hc: |D.curvature i| <=C:=Yz (λ j _=>XC (D.curvature j)) (Kq i)
 have hm:=(amplitude_bounds J O jb (D.subset i o)).2
 have hd:=nT J O jb (D.subset i o)
 refine ⟨?_,(D.F9 i t).hasDerivWithinAt.congr_of_mem (D.qB i) o,
  Y5 t _,kO _ _ _ _ _,oX _ _ _ _ _,
  by linarith,by dsimp [amp]; linarith,by dsimp [ampFirst]; linarith [hd.1],
  by dsimp [ampSecond]; linarith [hd.2]⟩
 rw [D.qB i o];exact (D.SO i t).hasDerivWithinAt
lemma MQ (N k:zP) (z0 z1:S8):
  (∫ t in a..b,D.wave N z0 z1 t*aF.character (-k*t))=
   ∑ i,∫ t in (D.left i)..(D.right i),D.amp N z0 z1 t*
    aF.character (N*D.phase i t-k*t):=by
 let F:=λ t=>D.wave N z0 z1 t*aF.character (-k*t)
 have o:Continuous F:=by
  apply (D.continuous_wave N z0 z1).mul;simp_rw [aF.character,aP.phase_eq];fun_prop
 have he (i:Fin 3):(∫ t in (D.left i)..(D.right i),F t)=
   ∫ t in (D.left i)..(D.right i),D.amp N z0 z1 t*aF.character (N*D.phase i t-k*t):=by
  apply Km;rw [uIcc_of_le (D.positive i).le];intro t J;dsimp [F];rw [D.wave_eq N z0 z1 i J,Wr,<-aF.character_add];congr 2;ring
 simp_rw [<-he];rw [acB];change (∫ t in a..b,F t)=(∫ t in a..D.u,F t)+(∫ t in D.u..D.v,F t)+(∫ t in D.v..b,F t)
 rw [S9 (o.intervalIntegrable a D.u)
  (o.intervalIntegrable D.u D.v),S9
   (o.intervalIntegrable a D.v) (o.intervalIntegrable D.v b)]
end Gap
theorem X4 {a b x0 x1 P R L av:zP} (aj:a< b) (hL:0< L)
  (bt:R-P=(b-a)/(4*L)) (hP:P ≠ x0) (hR:R ≠ x1) (a8:0< av):
  ∃D:Gap a b x0 x1 P R,1/xG |D.curvature 0| <=av/\
   1/xG |D.curvature 2| <=av/\1/(4*L)<=D.curvature 1:=by
 obtain ⟨u,v,hau,huv,hvb,_,_,o,J,t⟩:=QS aj hL bt hP hR a8;exact ⟨⟨u,v,hau,huv,hvb⟩,o,J,t⟩
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
variable {ι:Type*} [Fintype ι]
theorem RW (a b x0 x1 P R:ι->zP) (D:∀i,Gap (a i) (b i) (x0 i) (x1 i) (P i) (R i))
  (z0 z1:ι->S8) {L ρ av N k:zP} (hL:0< L) (cq:0< ρ) (hN:0< N)
  (hP:∀i,P i ≠ x0 i) (hR:∀i,R i ≠ x1 i)
  (h0:∀i,‖z0 i‖∈Icc 1 2) (h1:∀i,‖z1 i‖∈Icc 1 2)
  (di:∀i,1/xG |(D i).curvature 0| <=av)
  (dg:∀i,1/xG |(D i).curvature 2| <=av)
  (aH:∀i,1/(4*L)<=(D i).curvature 1)
  (bg:XO λ i j=>VZ (Icc (P i-ρ) (R i+ρ)) (Icc (P j-ρ) (R j+ρ))):
  ‖(xG N:S8)*∑ i,∫ t in (a i)..(b i),(D i).wave N (z0 i) (z1 i) t*
   aF.character (-k*t)‖<=
   200*xG L+200*(y9 ι:zP)*av+100*(y9 ι:zP)/(ρ*xG N):=by
 let I (i:ι) (j:Fin 3):S8:=∫ t in ((D i).left j)..((D i).right j),
  (D i).amp N (z0 i) (z1 i) t*aF.character (N*(D i).phase j t-k*t)
 have J (i:ι):a i< b i:=(D i).hau.trans ((D i).huv.trans (D i).hvb)
 have O (i:ι):‖(D i).jD N (z0 i)‖∈Icc 1 2:=by
  rw [((D i).m7 N (z0 i) (z1 i)).1];exact h0 i
 have o (i:ι):‖(D i).jc N (z1 i)‖∈Icc 1 2:=by
  rw [((D i).m7 N (z0 i) (z1 i)).2];exact h1 i
 have a1:‖(xG N:S8)*∑ i,I i 0‖<=100*(y9 ι:zP)*av:=
  Bp a b a (λ i=>(D i).u) x0 P (λ _=>0)
   (λ i=>(D i).jD N (z0 i)) (λ i=>(D i).jc N (z1 i))
   hN J (λ _=>le_rfl) (λ i=>(D i).hau) (λ i=>((D i).huv.trans (D i).hvb).le)
   (λ i=>(hP i).symm) O o di
 have b7:‖(xG N:S8)*∑ i,I i 1‖<=
   200*xG L+100*(y9 ι:zP)/(ρ*xG N):=
  NW a b (λ i=>(D i).u) (λ i=>(D i).v) P R
   (λ i=>(D i).phase 0 (D i).u) (λ i=>(D i).jD N (z0 i))
   (λ i=>(D i).jc N (z1 i)) hL cq hN J (λ i=>(D i).hau.le)
   (λ i=>(D i).huv) (λ i=>(D i).hvb.le) O o aH bg
 have aG:‖(xG N:S8)*∑ i,I i 2‖<=100*(y9 ι:zP)*av:=
  Bp a b (λ i=>(D i).v) b R x1 (λ i=>(D i).phase 1 (D i).v)
   (λ i=>(D i).jD N (z0 i)) (λ i=>(D i).jc N (z1 i))
   hN J (λ i=>((D i).hau.trans (D i).huv).le) (λ i=>(D i).hvb) (λ _=>le_rfl)
   hR O o dg
 have he:(∑ i,∫ t in (a i)..(b i),(D i).wave N (z0 i) (z1 i) t*aF.character (-k*t))=
   (∑ i,I i 0)+(∑ i,I i 1)+(∑ i,I i 2):=by
  simp_rw [(λ i=>(D i).MQ N k (z0 i) (z1 i)),acB]
  exact (Finset.sum_add_distrib.trans (congrArg (λ z=>z+∑ i,I i 2) XL))
 rw [he,abT,abT]
 calc
  _<=(‖(xG N:S8)*∑ i,I i 0‖+‖(xG N:S8)*∑ i,I i 1‖)+
    ‖(xG N:S8)*∑ i,I i 2‖:=
   (Yr _ _).trans (JH (Yr _ _) le_rfl)
  _<=(100*(y9 ι:zP)*av+(200*xG L+
    100*(y9 ι:zP)/(ρ*xG N)))+100*(y9 ι:zP)*av:=
   JH (JH a1 b7) aG
  _=_:=by ring
end aR.Gaps
open MeasureTheory Set
open scoped Interval Topology BigOperators ComplexConjugate
namespace aR.Gaps
lemma qU (F:zP->S8) (a b:zP) (k:Fd):
  (∫ t in (1-b)..(1-a),conj (F (1-t))*aF.character (-(k:zP)*t))=
   conj (∫ t in a..b,F t*aF.character (-(k:zP)*t)):=by
 have he (t:zP):aF.character (-(k:zP)*t)=
   conj (aF.character (-(k:zP)*(1-t))):=by
  rw [<-aF.m5,
   show -(-(k:zP)*(1-t))= -(k:zP)*t+(k:zP) by ring,aF.Dh]
 have hp (t:zP):conj (F (1-t))*aF.character (-(k:zP)*t)=
   conj (F (1-t)*aF.character (-(k:zP)*(1-t))):=by
  rw [ZR,<-he]
 simp_rw [hp]
 rw [intervalIntegral.integral_comp_sub_left (λ t=>conj (F t*aF.character (-(k:zP)*t))) 1,
  show (1-(1-a))=a by ring,show (1-(1-b))=b by ring,
  aaU]
end aR.Gaps
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.jY
lemma Mw (N k:UZ) (φ:zP->zP) (f:zP->S8) (t:zP):
  wave N φ f t*aF.character (-(k:zP)*t)=
   f t*aF.character ((N:zP)*φ t-(k:zP)*t):=by
 rw [wave,Wr,<-aF.character_add];congr 2;ring
lemma Dr (N k:UZ) (φ:zP->zP) (f:zP->S8) (a b:zP):
  (∫ t in (1-b)..(1-a),conj (f (1-t))*
   aF.character ((N:zP)*(-φ (1-t))-(k:zP)*t))=
   conj (∫ t in a..b,f t*aF.character ((N:zP)*φ t-(k:zP)*t)):=by
 calc
  _=∫ t in (1-b)..(1-a),conj (wave N φ f (1-t))*aF.character (-(k:zP)*t):=by
   apply Km;intro t _;dsimp only
   rw [<-Mw N k (λ t=> -φ (1-t)) (λ t=>conj (f (1-t))),ME]
  _=conj (∫ t in a..b,wave N φ f t*aF.character (-(k:zP)*t)):=by
   simpa only [Y8] using Gaps.qU (wave N φ f) a b (k:Fd)
  _=_:=by
   congr 1;apply Km;intro t _;exact Mw N k φ f t
theorem Pe {ι:Type*} [Fintype ι]
  (a b:ι->zP) (ai:∀i,a i< b i)
  (br:∀i,0<=a i/\b i<=1/2)
  (bg:XO (λ i j=>b i<=a j\/b j<=a i))
  (aC:∀t∈Icc (0:zP) (1/2),∃i,t∈Icc (a i) (b i))
  (N:UZ) (d M U K:zP) (φ p cd cb:ι->zP->zP) (f ci co:ι->zP->S8)
  (aL:∀i,oD (a i) (b i) d M (φ i) (p i) (cd i) (cb i))
  (cA:∀i,jU (a i) (b i) M (f i) (ci i) (co i))
  (P:zP->zP) (F:zP->S8)
  (fZ:∀i,EqOn P (p i) (Icc (a i) (b i)))
  (gb:∀i,EqOn F (wave N (φ i) (f i)) (Icc (a i) (b i)))
  (hF0:F 0=1) (hFmid:F (1/2)=1)
  (hFbound:∀t∈Icc (0:zP) (1/2),1<=‖F t‖/\‖F t‖<=U)
  (b2:∀k:UZ,k< N->
   let S:=∑ i,∫ t in a i..b i,f i t*aF.character ((N:zP)*φ i t-(k:zP)*t)
   xG N*‖S+conj S‖<=K):
  ∃(B:C(wP,S8)) (s:UZ->zP) (Q:zP->zP)
   (Φ c0 c1:UZ->zP->zP) (G gM go:UZ->zP->S8),
   adi s/\s 0=0/\s (y9 (ι × Bool))=1/\Q 0=Q 1/\
   (∀t,B (-t)=conj (B t)/\1<=‖B t‖/\‖B t‖<=U)/\
   (∀k:UZ,k< N->xG N*‖VY B (k:Fd)‖<=K)/\
   ∀i< y9 (ι × Bool),let J:=Icc (s i) (s (i+1))
    NV (c1 i) J/\NV (go i) J/\
    ∀t∈J,vq (Φ i) (Q t) J t/\
     vq Q (c0 i t) J t/\
     vq (c0 i) (c1 i t) J t/\
     vq (G i) (gM i t) J t/\
     vq (gM i) (go i t) J t/\
     d<=Q t/\Q t<=1-d/\ |c0 i t| <=M/\ |c1 i t| <=M/\
     ‖G i t‖<=M/\‖gM i t‖<=M/\‖go i t‖<=M/\
     B (t:wP)=
      G i t*VT ((2*(RJ:S8)*Ro)*((N:zP)*Φ i t:zP)):=by
 classical
 let A (u:ι × Bool):zP:=if u.2 then a u.1 else 1-b u.1
 let C (u:ι × Bool):zP:=if u.2 then b u.1 else 1-a u.1
 let ψ (u:ι × Bool):zP->zP:=if u.2 then φ u.1 else λ t=> -φ u.1 (1-t)
 let q (u:ι × Bool):zP->zP:=if u.2 then p u.1 else λ t=>p u.1 (1-t)
 let c0 (u:ι × Bool):zP->zP:=if u.2 then cd u.1 else λ t=> -cd u.1 (1-t)
 let c1 (u:ι × Bool):zP->zP:=if u.2 then cb u.1 else λ t=>cb u.1 (1-t)
 let g (u:ι × Bool):zP->S8:=if u.2 then f u.1 else λ t=>conj (f u.1 (1-t))
 let g2 (u:ι × Bool):zP->S8:=if u.2 then ci u.1 else λ t=> -conj (ci u.1 (1-t))
 let gr (u:ι × Bool):zP->S8:=if u.2 then co u.1 else λ t=>conj (co u.1 (1-t))
 let PR:=Partition.reflection id P
 let WR:=Partition.reflection (conj:S8->S8) F
 have b7:conj (F (1/2))=F (1/2):=by rw [hFmid]; simp
 have hlen' (u:ι × Bool):A u< C u:=by
  rcases u with ⟨i,s⟩
  cases s<;>dsimp [A,C]<;>linarith [ai i]
 have em (u:ι × Bool):0<=A u/\C u<=1:=by
  rcases u with ⟨i,s⟩
  cases s<;>dsimp [A,C]<;>constructor<;>linarith [(br i).1,(br i).2]
 have hsep':XO (λ u v:ι × Bool=>C u<=A v\/C v<=A u):=by
  rintro ⟨i,s⟩ ⟨j,t⟩ a6
  cases s<;>cases t<;>dsimp [A,C]
  ·
   have aM:i ≠ j:=λ h=>a6 (aaK h rfl)
   rcases bg aM with h | h
   ·
    exact Or.inr (by linarith)
   ·
    exact Or.inl (by linarith)
  ·
   exact Or.inr (by linarith [(br i).2,(br j).2])
  ·
   exact Or.inl (by linarith [(br i).2,(br j).2])
  ·
   exact bg (λ h=>a6 (aaK h rfl))
 have dm:∀t∈Icc (0:zP) 1,∃u,t∈Icc (A u) (C u):=by
  intro t ht
  by_cases h:t<=1/2
  ·
   obtain ⟨i,hi⟩:=aC t ⟨ht.1,h⟩;exact ⟨(i,true),hi⟩
  ·
   obtain ⟨i,hi⟩:=aC (1-t) ⟨by linarith [ht.2],by linarith⟩
   refine ⟨(i,false),?_⟩
   constructor<;>dsimp [A,C]<;>linarith [hi.1,hi.2]
 have bw (u:ι × Bool):oD (A u) (C u) d M (ψ u) (q u) (c0 u) (c1 u):=by
  rcases u with ⟨i,s⟩;cases s
  ·
   exact Gw (aL i)
  ·
   exact aL i
 have cm (u:ι × Bool):jU (A u) (C u) M (g u) (g2 u) (gr u):=by
  rcases u with ⟨i,s⟩;cases s
  ·
   exact AH (cA i)
  ·
   exact cA i
 have eY (u:ι × Bool) (t:zP) (ht:t∈Icc (A u) (C u)):q u t=PR t:=by
  rcases u with ⟨i,s⟩;cases s
  ·
   change p i (1-t)=Partition.reflection id P t
   rw [Partition.lC id P rfl (by
    have h:1-b i<=t:=ht.1
    linarith [(br i).2])]
   exact (fZ i (qG (a i) (b i) ht)).symm
  ·
   change p i t=Partition.reflection id P t;rw [Partition.jS id P (ht.2.trans (br i).2)];exact (fZ i ht).symm
 have dR (u:ι × Bool) (t:zP) (ht:t∈Icc (A u) (C u)):
   wave N (ψ u) (g u) t=WR t:=by
  rcases u with ⟨i,s⟩;cases s
  ·
   change wave N (λ t=> -φ i (1-t)) (λ t=>conj (f i (1-t))) t=
    Partition.reflection (conj:S8->S8) F t
   rw [ME,Partition.lC _ F b7 (by
    have h:1-b i<=t:=ht.1
    linarith [(br i).2])]
   exact congrArg conj (gb i (qG (a i) (b i) ht)).symm
  ·
   change wave N (φ i) (f i) t=Partition.reflection (conj:S8->S8) F t;rw [Partition.jS _ F (ht.2.trans (br i).2)];exact (gb i ht).symm
 have hpMatch:∀u v t,t∈Icc (A u) (C u)->t∈Icc (A v) (C v)->q u t=q v t:=
  λ u v t hu hv=>(eY u t hu).trans (eY v t hv).symm
 have hpEnd:∀u v,0∈Icc (A u) (C u)->1∈Icc (A v) (C v)->q u 0=q v 1:=by
  intro u v hu hv;rw [eY u _ hu,eY v _ hv];norm_num [PR,Partition.reflection]
 have hwMatch:∀u v t,t∈Icc (A u) (C u)->t∈Icc (A v) (C v)->
   wave N (ψ u) (g u) t=wave N (ψ v) (g v) t:=
  λ u v t hu hv=>(dR u t hu).trans (dR v t hv).symm
 have hwEnd:∀u v,0∈Icc (A u) (C u)->1∈Icc (A v) (C v)->
   wave N (ψ u) (g u) 0=wave N (ψ v) (g v) 1:=by
  intro u v hu hv;rw [dR u _ hu,dR v _ hv];norm_num [WR,Partition.reflection,hF0]
 have hwReflect:∀u v t,t∈Icc (A u) (C u)->1-t∈Icc (A v) (C v)->
   wave N (ψ v) (g v) (1-t)=conj (wave N (ψ u) (g u) t):=by
  intro u v t hu hv;rw [dR v _ hv,dR u _ hu]
  exact Partition.Bn (conj:S8->S8) F (λ z=>star_star z) b7 t
 have hNorm:∀u t,t∈Icc (A u) (C u)->1<=‖g u t‖/\‖g u t‖<=U:=by
  intro u t ht;rw [<-norm_wave N (ψ u) (g u) t,dR u t ht]
  apply Partition.Fp (conj:S8->S8) F (λ z=>1<=‖z‖/\‖z‖<=U)
   (λ z hz=>by simpa only [aag] using hz) hFbound
  exact ⟨(em u).1.trans ht.1,ht.2.trans (em u).2⟩
 have hInt (k:UZ):
   (∑ u:ι × Bool,∫ t in A u..C u,g u t*aF.character ((N:zP)*ψ u t-(k:zP)*t))=
    (∑ i,∫ t in a i..b i,f i t*aF.character ((N:zP)*φ i t-(k:zP)*t))+
    conj (∑ i,∫ t in a i..b i,f i t*aF.character ((N:zP)*φ i t-(k:zP)*t)):=by
  simp only [Zo,abZ,A,C,g,ψ,
   XD,Wv,Zr]
  simp_rw [Dr];rw [XL,<-ac7,qO]
 apply LV A C hlen' em hsep' dm N d M U K ψ q c0 c1 g g2 gr
  bw cm hpMatch hpEnd hwMatch hwEnd hwReflect hNorm
 intro k hk;rw [hInt];exact b2 k hk
end aR.jY
open scoped BigOperators
namespace aR.Rounding
def bit (b:Bool):zP:=if b then 1 else 0
def weight (p:zP) (b:Bool):zP:=if b then p else 1 - p
def mass {ι:Type*} [Fintype ι] (p:ι->zP) (b:ι->Bool):zP:=
 ∏ i,weight (p i) (b i)
def deviation {ι:Type*} [Fintype ι] (a p:ι->zP) (b:ι->Bool):zP:=
 ∑ i,a i*(bit (b i) - p i)
theorem weight_apply (p:zP) (b:Bool):weight p b=if b then p else 1 - p:=by
 simp only [weight]
theorem XS {ι:Type*} [Fintype ι] (p:ι->zP) (b:ι->Bool):
  mass p b=∏ i,weight (p i) (b i):=by
 simp only [mass]
theorem weight_nonneg {p:zP} (hp:0<=p) (bw:p<=1) (b:Bool):
  0<=weight p b:=by
 cases b<;>simp [weight]<;>linarith
theorem XP (p:zP):∑ b:Bool,weight p b=1:=by
 simp [weight]
theorem SX {ι:Type*} [Fintype ι] {p:ι->zP}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (b:ι->Bool):
  0<=mass p b:=
 Finset.prod_nonneg λ i _=>weight_nonneg (hp i) (bw i) (b i)
theorem Xr {ι:Type*} [Fintype ι] [U3 ι] (p:ι->zP):
  ∑ b:ι->Bool,mass p b=1:=by
 classical
 simpa only [mass,XP,acM] using
  (abG (λ i b=>weight (p i) b)).symm
theorem tQ {x:zP} (hx: |x| <=1):
  WE x<=1+x+x^2:=by
 have h:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
 linarith
theorem Sj {p x:zP} (hp:0<=p) (bw:p<=1) (hx: |x| <=1):
  (1 - p)*WE (-p*x)+p*WE ((1 - p)*x)<=
   WE (p*x^2):=by
 have hq:0<=1 - p:=sub_nonneg.mpr bw
 have t: |-p*x| <=1:=by
  rw [Wt,aas,VK hp]
  exact (Zn bw hx (XC x) YV).trans_eq (by ring)
 have o: |(1 - p)*x| <=1:=by
  rw [Wt,VK hq]
  exact (Zn (by linarith:1 - p<=1) hx (XC x) YV).trans_eq
   (by ring)
 calc
  (1 - p)*WE (-p*x)+p*WE ((1 - p)*x)<=
    (1 - p)*(1+(-p*x)+(-p*x)^2)+
     p*(1+(1 - p)*x+((1 - p)*x)^2):=
   JH (EH (tQ t) hq)
    (EH (tQ o) hp)
  _=1+p*(1 - p)*x^2:=by ring
  _<=1+p*x^2:=by nlinarith [X7 (p*x)]
  _<=WE (p*x^2):=by simpa only [qO] using Real.add_one_le_exp (p*x^2)
theorem Fj {p a t:zP}
  (hp:0<=p) (bw:p<=1) (ha: |a| <=1) (ht: |t| <=1):
  (∑ b:Bool,weight p b*WE (t*(a*(bit b - p))))<=
   WE (p*t^2):=by
 have J: |t*a| <=1:=by
  rw [Wt]
  exact (Zn ht ha (XC a) YV).trans_eq (by ring)
 have h:=Sj hp bw J
 have O:(∑ b:Bool,weight p b*WE (t*(a*(bit b - p))))=
   (1 - p)*WE (-p*(t*a))+p*WE ((1 - p)*(t*a)):=by
  rw [abZ]
  change p*WE (t*(a*(1 - p)))+
   (1 - p)*WE (t*(a*(0 - p)))=_
  rw [qO]
  congr 3<;>ring
 rw [O];refine h.trans (Real.exp_le_exp.mpr ?_)
 have o:a^2<=1:=(sq_le_one_iff_abs_le_one a).mpr ha
 have:=EH o (U4 hp (X7 t))
 nlinarith
theorem Qv {ι:Type*} [Fintype ι] [U3 ι] (a p:ι->zP) (t:zP):
  (∑ b:ι->Bool,mass p b*WE (t*deviation a p b))=
   ∏ i,∑ c:Bool,weight (p i) c*WE (t*(a i*(bit c - p i))):=by
 classical
 rw [abG];apply UG rfl;intro b _;simp only [mass,deviation,Nk,Real.exp_sum,ZO]
theorem mgf_le {ι:Type*} [Fintype ι] [U3 ι] {a p:ι->zP}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (ha:∀i, |a i| <=1)
  {t:zP} (ht: |t| <=1):
  (∑ b:ι->Bool,mass p b*WE (t*deviation a p b))<=
   WE ((∑ i,p i)*t^2):=by
 rw [Qv]
 calc
  (∏ i,∑ c:Bool,weight (p i) c*WE (t*(a i*(bit c - p i))))<=
    ∏ i,WE (p i*t^2):=by
   apply ac2
   ·
    intro i _
    exact aaf λ c _=>
     U4 (weight_nonneg (hp i) (bw i) c) (abV _).le
   ·
    intro i _;exact Fj (hp i) (bw i) (ha i) ht
  _=WE ((∑ i,p i)*t^2):=by rw [<-Real.exp_sum,Zu]
theorem IG {Ω:Type*} [Fintype Ω] [Nonempty Ω]
  {w:Ω->zP} (hw:∀ω,0<=w ω) (hw':∑ ω,w ω=1) (F:Ω->zP):
  ∃ω,F ω<=∑ ω',w ω'*F ω':=by
 classical
 obtain ⟨ω,_,o⟩:=abR Zt F abd;refine ⟨ω,?_⟩
 calc
  F ω=∑ ω',w ω'*F ω:=by rw [<-Zu,hw',Zd]
  _<=∑ ω',w ω'*F ω':=S6 λ ω' _=>
   EH (o ω' (Kq _)) (hw ω')
theorem vE {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->zP} {a:κ->ι->zP}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (ha:∀r i, |a r i| <=1)
  {t u:zP} (ht:0< t) (cH:t<=1)
  (hu:(∑ i,p i)*t^2+Xf (2*y9 κ)<=t*u):
  ∃b:ι->Bool,∀r, |deviation (a r) p b| <=u:=by
 classical
 let F:(ι->Bool)->zP:=λ b=>
  ∑ r,(WE (t*deviation (a r) p b)+WE ((-t)*deviation (a r) p b))
 have o: |t| <=1:=(KO ht).trans_le cH
 have J: |-t| <=1:=by rwa [aas]
 have hF:(∑ b:ι->Bool,mass p b*F b)<=
   (2*y9 κ)*WE ((∑ i,p i)*t^2):=by
  calc
   (∑ b:ι->Bool,mass p b*F b)=
     ∑ r:κ,((∑ b:ι->Bool,mass p b*WE (t*deviation (a r) p b))+
      ∑ b:ι->Bool,mass p b*WE ((-t)*deviation (a r) p b)):=by
    simp only [F,Nk,abT,XL]
    congr 1<;>rw [aai]
   _<=∑ _r:κ,(WE ((∑ i,p i)*t^2)+
     WE ((∑ i,p i)*t^2)):=by
    apply S6;intro r _;apply JH (mgf_le hp bw (ha r) o);simpa only [neg_sq] using mgf_le hp bw (ha r) J
   _=(2*y9 κ)*WE ((∑ i,p i)*t^2):=by
    simp only [Xg,Xm,Yd];ring
 obtain ⟨b,hb⟩:=IG (SX hp bw) (Xr p) F
 refine ⟨b,λ r=>?_⟩
 have hr:WE (t*deviation (a r) p b)+
   WE ((-t)*deviation (a r) p b)<=F b:=by
  dsimp only [F]
  exact Yz
   (λ r' _=>aa9 (abV (t*deviation (a r') p b)).le
    (abV ((-t)*deviation (a r') p b)).le)
   (Kq r)
 have hc:(0:zP)< 2*y9 κ:=by
  exact Yo (by norm_num) (Nat.cast_pos.mpr YH)
 have bq:(2*y9 κ)*WE ((∑ i,p i)*t^2)=
   WE ((∑ i,p i)*t^2+Xf (2*y9 κ)):=by
  rw [Real.exp_add,Real.exp_log hc];ring
 have O:=hb.trans hF
 rw [bq] at O
 have aQ:t*deviation (a r) p b<=t*u:=by
  have h:=(Zj (abV ((-t)*deviation (a r) p b)).le).trans
   (hr.trans O)
  exact (Real.exp_le_exp.mp h).trans hu
 have aS: -(t*deviation (a r) p b)<=t*u:=by
  have h:=(ZM (abV (t*deviation (a r) p b)).le).trans
   (hr.trans O)
  have hh:=(Real.exp_le_exp.mp h).trans hu
  nlinarith
 exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
theorem pQ {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->zP} {a:κ->ι->zP}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (ha:∀r i, |a r i| <=1):
  ∃b:ι->Bool,∀r, |deviation (a r) p b| <=
   2*xG ((∑ i,p i)*Xf (2*y9 κ))+
    Xf (2*y9 κ):=by
 let μ:zP:=∑ i,p i
 let L:zP:=Xf (2*y9 κ)
 have ch:0<=μ:=aaf λ i _=>hp i
 have hc:(1:zP)<=y9 κ:=by
  exact_mod_cast YH (α:=κ)
 have hL:0< L:=Real.log_pos (by linarith)
 let A:=xG μ
 let B:=xG L
 have hA:0<=A:=XE _
 have hB:0< B:=Real.sqrt_pos.mpr hL
 have ae:A^2=μ:=YO ch
 have ag:B^2=L:=YO hL.le
 have J:0< A+B:=add_pos_of_nonneg_of_pos hA hB
 let t:=B/(A+B)
 have ht:0< t:=aaP hB J
 have cH:t<=1:=by
  dsimp [t]
  exact (ZS J).mpr (by linarith)
 have o:μ*t<=A*B:=by
  dsimp [t];rw [<-Yt,k4 J];nlinarith [U4 hA (X7 B)]
 have af:L=t*(A*B+L):=by
  dsimp [t];field_simp;nlinarith
 have hu:μ*t^2+L<=t*(2*A*B+L):=by
  have h:=sW o ht.le
  nlinarith
 have eb:xG (μ*L)=A*B:=aam ch L
 have O:(∑ i,p i)*t^2+Xf (2*y9 κ)<=
   t*(2*xG ((∑ i,p i)*Xf (2*y9 κ))+
    Xf (2*y9 κ)):=by
  change μ*t^2+L<=t*(2*xG (μ*L)+L);rw [eb];convert hu using 1;ring
 exact vE hp bw ha ht cH O
theorem vG {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->zP} {c:κ->ι->S8}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (hc:∀r i,‖c r i‖<=1):
  ∃b:ι->Bool,∀r,
   ‖∑ i,c r i*((bit (b i) - p i:zP):S8)‖<=
    4*xG ((∑ i,p i)*Xf (4*y9 κ))+
     2*Xf (4*y9 κ):=by
 let a:(κ × Bool)->ι->zP:=λ r i=>if r.2 then (c r.1 i).im else (c r.1 i).re
 have ha:∀r i, |a r i| <=1:=by
  rintro ⟨r,q⟩ i;cases q
  ·
   exact (Complex.abs_re_le_norm _).trans (hc r i)
  ·
   exact (Complex.abs_im_le_norm _).trans (hc r i)
 obtain ⟨b,J⟩:=pQ hp bw ha
 have a5:(2*y9 (κ × Bool):zP)=4*y9 κ:=by
  simp only [aaw,Fintype.card_bool,ZU,Nat.cast_ofNat];ring
 simp only [a5] at J
 refine ⟨b,λ r=>?_⟩
 have t:=J (r,false)
 have O:=J (r,true)
 change |∑ i,(c r i).re*(bit (b i) - p i)| <=_ at t;change |∑ i,(c r i).im*(bit (b i) - p i)| <=_ at O
 have ck:(∑ i,c r i*((bit (b i) - p i:zP):S8)).re=
   ∑ i,(c r i).re*(bit (b i) - p i):=by
  simp only [Complex.re_sum,acX,aci,acj,
   mul_zero,abr]
 have o:(∑ i,c r i*((bit (b i) - p i:zP):S8)).im=
   ∑ i,(c r i).im*(bit (b i) - p i):=by
  simp only [Complex.im_sum,Complex.mul_im,aci,acj,
   mul_zero,ZV]
 have h:=Complex.norm_le_abs_re_add_abs_im
  (∑ i,c r i*((bit (b i) - p i:zP):S8))
 rw [ck,o] at h;linarith
theorem kM {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->zP} {d:ι->S8} {c:κ->ι->S8}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1)
  (hd:∀i,‖d i‖<=1) (hc:∀r i,‖c r i‖<=1):
  ∃b:ι->Bool,∀r,
   ‖∑ i,c r i*((if b i then -d i else d i) - d i*((1 - 2*p i:zP):S8))‖<=
    8*xG ((∑ i,p i)*Xf (4*y9 κ))+
     4*Xf (4*y9 κ):=by
 have o:∀r i,‖c r i*d i‖<=1:=by
  intro r i;rw [Gq]
  exact (Zn (hc r i) (hd i) (X8 _) YV).trans_eq (by ring)
 obtain ⟨b,O⟩:=vG hp bw o
 refine ⟨b,λ r=>?_⟩
 have t:(∑ i,c r i*
   ((if b i then -d i else d i) - d i*((1 - 2*p i:zP):S8)))=
   (-2:S8)*∑ i,(c r i*d i)*((bit (b i) - p i:zP):S8):=by
  rw [Nk];apply UG rfl;intro i _
  cases b i<;>simp only [bit,XD,↓reduceIte,
   Complex.ofReal_sub,Complex.ofReal_mul,acC,Complex.ofReal_ofNat,
   XM]<;>ring
 rw [t,Gq]
 have J:‖(-2:S8)‖=(2:zP):=by norm_num
 rw [J]
 have h:=O r
 linarith
end aR.Rounding
noncomputable section
open scoped BigOperators
namespace aR.eo
def character (k:Fd) (x:zP):S8:=
 VT (Ro*((2*RJ*(k:zP)*x:zP):S8))
lemma Uv (k:Fd) (x:zP):character k x=
  VT (Ro*((2*RJ*(k:zP)*x:zP):S8)):=by
 unfold character
 rfl
def c9 {ι:Type*} [Fintype ι] (k:ι->Fd) (a:ι->S8) (x:zP):S8:=
 ∑ i,character (k i) x*a i
def gC {ι:Type*} (p:ι->zP) (d:ι->S8) (b:ι->Bool) (i:ι):S8:=
 (if b i then -d i else d i) - d i*((1 - 2*p i:zP):S8)
lemma Gm {ι:Type*} [Fintype ι]
  (k:ι->Fd) (a:ι->S8) (x:zP):
  c9 k a x=∑ i,character (k i) x*a i:=by
 unfold c9
 rfl
lemma OT {ι:Type*} (p:ι->zP) (d:ι->S8) (b:ι->Bool) (i:ι):
  gC p d b i=
   (if b i then -d i else d i)-d i*((1-2*p i:zP):S8):=by
 unfold gC
 rfl
theorem norm_character (k:Fd) (x:zP):‖character k x‖=1:=
 Complex.norm_exp_I_mul_ofReal _
theorem character_add (k:Fd) (x y:zP):
  character k (x+y)=character k x*character k y:=by
 unfold character
 rw [<-ZW];congr 1;push_cast;ring
theorem J6 (k:Fd) (x y:zP):
  ‖character k x - character k y‖<=2*RJ* |(k:zP)| * |x - y| :=by
 have o:character k x - character k y=
   character k y*(character k (x - y) - 1):=by
  rw [abJ,Yp,<-character_add];congr 2;ring
 rw [o,Gq,norm_character,Zd]
 have h:=ac0 (x:=2*RJ*(k:zP)*(x - y))
 change ‖character k (x - y) - 1‖<=_ at h
 simpa only [SK,Wt,VK (show (0:zP)<=2 by norm_num),
  KO ZQ,Wr] using h
theorem Dx {ι:Type*} {p:ι->zP} {d:ι->S8}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (hd:∀i,‖d i‖<=1)
  (b:ι->Bool) (i:ι):‖gC p d b i‖<=2:=by
 have o:‖((1 - 2*p i:zP):S8)‖<=1:=by
  rw [VN,SK]
  exact abs_le.mpr ⟨by linarith [bw i],by linarith [hp i]⟩
 have t:‖d i*((1 - 2*p i:zP):S8)‖<=1:=by
  rw [Gq]
  exact (Zn (hd i) o (X8 _) YV).trans_eq (by ring)
 have J:‖(if b i then -d i else d i)‖<=1:=by
  cases b i<;>simpa using hd i
 exact (aaT _ _).trans (by linarith)
theorem Ao {n:UZ} {k:Fin n->Fd} {a:Fin n->S8}
  (hk:∀i, |(k i:zP)| <=n) (ha:∀i,‖a i‖<=2) (x y:zP):
  ‖c9 k a x - c9 k a y‖<=
   4*RJ*(n:zP)^2* |x - y| :=by
 have o:0<=2*RJ* |x - y| :=
  U4 (U4 (by norm_num) Real.pi_pos.le) (XC _)
 calc
  ‖c9 k a x - c9 k a y‖=
    ‖∑ i,(character (k i) x - character (k i) y)*a i‖:=by
   congr 1;simp only [c9,Ww,sub_mul]
  _<=∑ i:Fin n,‖(character (k i) x - character (k i) y)*a i‖:=
   acf _ _
  _<=∑ _i:Fin n,(2*RJ*n* |x - y|)*2:=by
   apply S6;intro i _;rw [Gq]
   have t:‖character (k i) x - character (k i) y‖<=
     2*RJ*n* |x - y| :=by
    refine (J6 (k i) x y).trans ?_
    have h:=EH (hk i) o
    convert h using 1<;>ring
   exact Zn t (ha i) (X8 _) (by positivity)
  _=4*RJ*(n:zP)^2* |x - y| :=by
   simp only [Xg,Xm,aaZ,Yd];ring
theorem QO {q:UZ} (hq:0< q) {x:zP} (hx:x∈ZT 0 1):
  ∃j:Fin (q+1), |x - (j:zP)/q| <=1/q:=by
 have o:(0:zP)< q:=Nat.cast_pos.mpr hq
 have J:0<=x*q:=U4 hx.1 o.le
 have t:aad (x*q)<=q:=
  Nat.floor_le_of_le (by nlinarith [hx.2])
 refine ⟨⟨aad (x*q),adg t⟩,?_⟩
 have h:=Nat.abs_sub_floor_le J
 change |x - (aad (x*q):zP)/q| <=1/q
 have O:x - (aad (x*q):zP)/q=
   (x*q - aad (x*q))/q:=by field_simp
 rw [O,aaQ,KO o];exact S7 h o.le
theorem EY {n:UZ} (hn:1<=n)
  {p:Fin n->zP} {d:Fin n->S8} {k:Fin n->Fd}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1)
  (hd:∀i,‖d i‖<=1) (hk:∀i, |(k i:zP)| <=n):
  ∃b:Fin n->Bool,∀x∈ZT (0:zP) 1,
   ‖c9 k (gC p d b) x‖<=
    8*xG ((∑ i,p i)*Xf (4*((n:zP)^3+1)))+
     4*Xf (4*((n:zP)^3+1))+4*RJ/n:=by
 let c:Fin (n^3+1)->Fin n->S8:=
  λ j i=>character (k i) ((j:zP)/(n:zP)^3)
 have hc:∀j i,‖c j i‖<=1:=λ j i=>(norm_character _ _).le
 obtain ⟨b,O⟩:=Rounding.kM hp bw hd hc
 have a5:(y9 (Fin (n^3+1)):zP)=(n:zP)^3+1:=by
  simp
 simp only [a5] at O
 refine ⟨b,λ x hx=>?_⟩
 have J:0< n:=XB XG hn
 have eT:(0:zP)< n:=Nat.cast_pos.mpr J
 obtain ⟨j,hj⟩:=QO (aaB J 3) hx;simp only [Nat.cast_pow] at hj
 let y:zP:=(j:zP)/(n:zP)^3
 have o: |x - y| <=1/(n:zP)^3:=hj
 have d3:‖c9 k (gC p d b) y‖<=
   8*xG ((∑ i,p i)*Xf (4*((n:zP)^3+1)))+
    4*Xf (4*((n:zP)^3+1)):=O j
 have t:‖c9 k (gC p d b) x -
   c9 k (gC p d b) y‖<=4*RJ/n:=by
  calc
   _<=4*RJ*(n:zP)^2* |x - y| :=
    Ao hk (Dx hp bw hd b) x y
   _<=4*RJ*(n:zP)^2*(1/(n:zP)^3):=
    EH o (by positivity)
   _=4*RJ/n:=by field_simp
 calc
  ‖c9 k (gC p d b) x‖=
    ‖(c9 k (gC p d b) x -
     c9 k (gC p d b) y)+
     c9 k (gC p d b) y‖:=by rw [acN]
  _<=‖c9 k (gC p d b) x -
     c9 k (gC p d b) y‖+
     ‖c9 k (gC p d b) y‖:=Yr _ _
  _<=_:=by linarith
end aR.eo
open scoped BigOperators
namespace aR.Jg
noncomputable def vW (z:S8):S8:=if z=0 then 1 else z/(‖z‖:S8)
lemma ML (z:S8):‖vW z‖=1:=by
 by_cases o:z=0
 ·
  simp [vW,o]
 ·
  rw [vW,abx o,abp,VN,SK,
   VK (X8 z),div_self (norm_ne_zero_iff.mpr o)]
lemma OL (z:S8):vW z*(‖z‖:S8)=z:=by
 by_cases o:z=0
 ·
  simp [vW,o]
 ·
  have t:(‖z‖:S8)≠ 0:=by exact_mod_cast norm_ne_zero_iff.mpr o
  rw [vW,abx o,Zz _ t]
noncomputable def defect {n:UZ} (z:Fin n->S8):zP:=
 ∑ i,(1-‖z i‖)/2
lemma DX {n:UZ} {z:Fin n->S8} (hz:∀i,‖z i‖<=1):
  defect z<=((n:zP)-∑ i,‖z i‖^2)/2:=by
 calc
  defect z<=∑ i,(1-‖z i‖^2)/2:=by
   apply S6;intro i _
   have o:=X8 (z i)
   have hi:=hz i
   nlinarith
  _=_:=by
   rw [<-ab5,Ww];simp
lemma Ob {n:UZ} {z:Fin n->S8} {q:zP}
  (hz:∀i,‖z i‖<=1)
  (he:(n:zP)-4*q*n<=∑ i,‖z i‖^2):defect z<=2*q*n:=by
 have h:=DX hz
 linarith
lemma Bk {n:UZ} {z:Fin n->S8} {q:zP}
  (hq:0<=q) (hz:∀i,‖z i‖<=1)
  (he:(n:zP)*(1-2*q)/(1+q)^2<=∑ i,‖z i‖^2):
  defect z<=2*q*n:=by
 apply Ob hz;apply acP _ he
 have J:0< (1+q)^2:=aax (by linarith)
 apply (XF J).mpr
 have o:0<=(n:zP):=VO n
 have t:(1-4*q)*(1+q)^2<=1-2*q:=by
  nlinarith [U4 hq (X7 q)]
 have O:=EH t o
 nlinarith
theorem LX {n:UZ} (hn:1<=n) {z:Fin n->S8}
  {k:Fin n->Fd} (hz:∀i,‖z i‖<=1) (hk:∀i, |(k i:zP)| <=n):
  ∃e:Fin n->S8,(∀i,‖e i‖=1)/\∀x∈ZT (0:zP) 1,
   ‖∑ i,eo.character (k i) x*(e i-z i)‖<=
    8*xG (defect z*Xf (4*((n:zP)^3+1)))+
     4*Xf (4*((n:zP)^3+1))+4*RJ/n:=by
 let p:Fin n->zP:=λ i=>(1-‖z i‖)/2
 let d:Fin n->S8:=λ i=>vW (z i)
 have hp:∀i,0<=p i:=λ i=>Zy (sub_nonneg.mpr (hz i)) (by norm_num)
 have t:∀i,p i<=1:=by
  intro i;dsimp [p];nlinarith [X8 (z i)]
 have O:∀i,‖d i‖<=1:=λ i=>(ML _).le
 have he (i:Fin n):d i*((1-2*p i:zP):S8)=z i:=by
  have o:1-2*p i=‖z i‖:=by dsimp [p]; ring
  rw [o];exact OL (z i)
 obtain ⟨b,J⟩:=eo.EY hn hp t O hk
 refine ⟨λ i=>if b i then -d i else d i,?_,?_⟩
 ·
  intro i;change ‖if b i then -d i else d i‖=1
  split_ifs<;>simpa only [acO] using ML (z i)
 ·
  intro x hx
  have h:=J x hx
  rw [eo.Gm] at h;simp_rw [eo.OT,he] at h;exact h
theorem KG {n:UZ} (hn:1<=n) {q:zP}
  (hq:0<=q) {z:Fin n->S8} {k:Fin n->Fd}
  (hz:∀i,‖z i‖<=1) (hk:∀i, |(k i:zP)| <=n)
  (hdef:defect z<=2*q*n):
  ∃a:Fin n->S8,(∀i,‖a i‖=1/xG n)/\
   ∀x∈ZT (0:zP) 1,
    ‖∑ i,eo.character (k i) x*
     (a i-z i/(xG n:S8))‖<=
     8*xG (2*q*Xf (4*((n:zP)^3+1)))+
      4*Xf (4*((n:zP)^3+1))/xG n+
       4*RJ/((n:zP)*xG n):=by
 have t:0< (n:zP):=by exact_mod_cast (XB XG hn)
 have o:0< xG (n:zP):=Real.sqrt_pos.mpr t
 have O:(xG (n:zP))^2=n:=YO t.le
 have J:0<=Xf (4*((n:zP)^3+1)):=Real.log_nonneg (by nlinarith [aay t.le 3])
 obtain ⟨e,he,ag⟩:=LX hn hz hk
 refine ⟨λ i=>e i/(xG n:S8),?_,?_⟩
 ·
  intro i;rw [abp,he,VN,SK,KO o]
 ·
  intro x hx
  have a2:(∑ i,eo.character (k i) x*
    (e i/(xG n:S8)-z i/(xG n:S8)))=
    (∑ i,eo.character (k i) x*(e i-z i))/(xG n:S8):=by
   rw [ab5];apply UG rfl;intro i _;ring
  rw [a2,abp,VN,SK,KO o]
  have eb:xG (defect z*Xf (4*((n:zP)^3+1)))<=
    xG n*xG (2*q*Xf (4*((n:zP)^3+1))):=by
   apply Real.sqrt_le_iff.mpr;refine ⟨U4 o.le (XE _),?_⟩
   have bq:=YO (U4 (U4 (by norm_num:(0:zP)<=2) hq) J)
   have hm:=sW hdef J
   rw [mul_pow,O,bq];nlinarith
  calc
   _<=(8*xG (defect z*Xf (4*((n:zP)^3+1)))+
      4*Xf (4*((n:zP)^3+1))+4*RJ/n)/xG n:=
    S7 (ag x hx) o.le
   _<=(8*(xG n*xG (2*q*Xf (4*((n:zP)^3+1))))+
      4*Xf (4*((n:zP)^3+1))+4*RJ/n)/xG n:=by
    apply S7 _ o.le;linarith
   _=_:=by field_simp
theorem jL {n:UZ} (hn:1<=n) {q:zP}
  (hq:0<=q) {c:Fin n->S8} {k:Fin n->Fd}
  (hc:∀i,xG n*‖c i‖<=1+q)
  (hk:∀i, |(k i:zP)| <=n)
  (a0:1-2*q<=∑ i,‖c i‖^2):
  ∃a:Fin n->S8,(∀i,‖a i‖=1/xG n)/\
   ∀x∈ZT (0:zP) 1,
    ‖∑ i,eo.character (k i) x*(a i-c i/(1+q:S8))‖<=
     8*xG (2*q*Xf (4*((n:zP)^3+1)))+
      4*Xf (4*((n:zP)^3+1))/xG n+
       4*RJ/((n:zP)*xG n):=by
 have o:0< (n:zP):=by exact_mod_cast (XB XG hn)
 have hs:0< xG (n:zP):=Real.sqrt_pos.mpr o
 have bS:(xG (n:zP))^2=n:=YO o.le
 have t:0< 1+q:=by linarith
 let z:Fin n->S8:=λ i=>((xG n/(1+q):zP):S8)*c i
 have O (i:Fin n):‖z i‖=(xG n/(1+q))*‖c i‖:=by
  dsimp [z];rw [Gq,VN,SK,KO (aaP hs t)]
 have J:∀i,‖z i‖<=1:=by
  intro i;rw [O,div_mul_eq_mul_div,ZS t];exact hc i
 have he:(∑ i,‖z i‖^2)=((n:zP)/(1+q)^2)*(∑ i,‖c i‖^2):=by
  simp_rw [O,mul_pow,div_pow,bS];rw [Nk]
 have fg:(n:zP)*(1-2*q)/(1+q)^2<=∑ i,‖z i‖^2:=by
  rw [he]
  have h:=EH a0
   (Zy o.le (X7 (1+q)))
  convert h using 1<;>first | rfl | ring
 have hd:defect z<=2*q*n:=Bk hq J fg
 obtain ⟨a,ha,hb⟩:=KG hn hq J hk hd
 have bq (i:Fin n):z i/(xG n:S8)=c i/(1+q:S8):=by
  have af:(xG n:S8)≠ 0:=by exact_mod_cast hs.ne'
  have ab:(1+(q:S8))≠ 0:=by exact_mod_cast t.ne'
  dsimp [z];push_cast;field_simp
 refine ⟨a,ha,?_⟩;intro x hx;simpa only [bq] using hb x hx
end aR.Jg
open Filter
open scoped Topology
namespace aR.jh
lemma eD (C:zP) {k:UZ} (hk:k ≠ 0):
  Tendsto (λ j:UZ=>C/(j:zP)^k) atTop (𝓝 0):=
 ((tendsto_pow_atTop hk).comp YI).const_div_atTop C
lemma j9 (C D:zP) {k:UZ} (hk:0< k):
  Tendsto (λ j:UZ=>(C+D*Xf (j:zP))/(j:zP)^k) atTop (𝓝 0):=by
 have o:Tendsto (λ j:UZ=>Xf (j:zP)/(j:zP)^k) atTop (𝓝 0):=by
  have h:=(isLittleO_log_rpow_atTop (r:=(k:zP))
   (by exact_mod_cast hk)).tendsto_div_nhds_zero.comp YI
  simpa only [aae,Real.rpow_natCast] using h
 have h:=(eD C hk.ne').add (o.const_mul D)
 simpa only [add_div,Yt,mul_zero,ZV] using h
lemma zj (C:zP):∀ᶠ j:UZ in atTop,
  C/(j:zP)^996<=1/(j:zP):=by
 have o:=eD C (k:=995) (by norm_num)
 have J:=o.eventually (acT (by norm_num:(0:zP)< 1))
 filter_upwards [J,eventually_ge_atTop (1:UZ)] with j hj hj₁
 have t:0< (j:zP):=by exact_mod_cast (XB XG hj₁)
 calc
  _=(C/(j:zP)^995)/(j:zP):=by rw [div_div,<-abN]
  _<=_:=S7 hj.le t.le
end aR.jh
noncomputable section
open Filter
open scoped Topology
namespace aR.aE
def scale (β:zP) (j:UZ):zP:= |β| *(j:zP)^1000
def count (β:zP) (j:UZ):UZ:=2*aad (scale β j/2)+1
def logarithm (β:zP) (j:UZ):zP:=
 Xf (4*((count β j:zP)^3+1))
def error (β:zP) (j:UZ):zP:=
 8*xG (2*(1/(j:zP))*logarithm β j)+
  4*logarithm β j/xG (count β j)+
   4*RJ/((count β j:zP)*xG (count β j))
lemma WL (β:zP) (j:UZ):0<=scale β j:=
 U4 (XC _) (aay (VO _) _)
lemma Sz {β:zP} (aX:β ≠ 0) {j:UZ} (hj:1<=j):0< scale β j:=by
 exact Yo (abs_pos.mpr aX) (aaB (by exact_mod_cast (XB XG hj)) _)
lemma count_pos (β:zP) (j:UZ):1<=count β j:=by
 unfold count
 omega
lemma Nd (β:zP) (j:UZ):(count β j:zP)<=scale β j+1:=by
 have h:=Nat.floor_le (Zy (WL β j) (by norm_num:(0:zP)<=2))
 simp only [count,abA,ZU,Nat.cast_ofNat,Nat.cast_one];linarith
lemma Nh (β:zP) (j:UZ):scale β j - 1< (count β j:zP):=by
 have h:=Nat.lt_floor_add_one (scale β j/2)
 simp only [count,abA,ZU,Nat.cast_ofNat,Nat.cast_one];linarith
lemma yT {β:zP} (aX:β ≠ 0):
  Tendsto (scale β) atTop atTop:=by
 exact ((tendsto_pow_atTop (by norm_num:(1000:UZ)≠ 0)).comp
  YI).const_mul_atTop (abs_pos.mpr aX)
lemma k3 {β:zP} (aX:β ≠ 0):
  Tendsto (λ j=>(count β j:zP)) atTop atTop:=by
 apply tendsto_atTop.2;intro b
 filter_upwards [(yT aX).eventually_ge_atTop (b+1)] with j hj
 have h:=Nh β j
 linarith
lemma Bd {β:zP} (aX:β ≠ 0) (K:zP):
  ∀ᶠ j:UZ in atTop,K*(j:zP)<=scale β j:=by
 have o:Tendsto (λ j:UZ=> |β| *(j:zP)^999) atTop atTop:=
  ((tendsto_pow_atTop (by norm_num:(999:UZ)≠ 0)).comp
   YI).const_mul_atTop (abs_pos.mpr aX)
 filter_upwards [o.eventually_ge_atTop K] with j hj
 have h:=sW hj (VO j:(0:zP)<=j)
 have he:(j:zP)^1000=(j:zP)^999*j:=by rw [abN]
 simpa only [scale,he,Wr] using h
lemma Nq {β:zP} (aX:β ≠ 0) {j:UZ} (hj:1<=j):
  xG ((count β j:zP)/scale β j)<=1+1/scale β j:=by
 have o:=Sz aX hj
 apply Real.sqrt_le_iff.mpr
 refine ⟨by positivity,?_⟩
 have J:=Nd β j
 have t:(count β j:zP)/scale β j<=1+1/scale β j:=by
  apply (k4 o).mpr;field_simp;linarith
 nlinarith [one_div_nonneg.mpr o.le,X7 (1/scale β j)]
lemma Nr {β:zP} (aX:β ≠ 0) {j:UZ} (hj:1<=j):
  xG (count β j)<=(1+1/scale β j)*xG (scale β j):=by
 have o:=Sz aX hj
 have h:=Nq aX hj
 rw [acr (VO _),k4 (Real.sqrt_pos.mpr o)] at h;exact h
lemma XQ (β:zP) (j:UZ):
  xG (scale β j)=xG |β| *(j:zP)^500:=by
 have he:(j:zP)^1000=((j:zP)^500)^2:=by ring
 rw [scale,aam (XC β),he,
  aby (aay (VO j) 500)]
theorem N6 {β:zP} (aX:β ≠ 0) {j:UZ} (hj:1<=j)
    (hs:4*(j:zP)<=scale β j) {c:S8}
    (hc:(xG |β| *(j:zP)^500)*‖c‖<=1+1/(4*(j:zP))):
    xG (count β j)*‖c‖<=1+1/(j:zP):=by
  have ek:(1:zP)<=j:=by exact_mod_cast hj
  have O:(0:zP)< j:=by linarith
  have fJ:=Sz aX hj
  have o:1/scale β j<=1/(4*(j:zP)):=
    Za (by positivity) hs
  have t:0<=1/(4*(j:zP)):=by positivity
  have J:1/(4*(j:zP))<=1:=by
    apply (ZS (by positivity:(0:zP)< 4*j)).mpr
    linarith
  have he:1/(j:zP)=4*(1/(4*(j:zP))):=by field_simp
  calc
    _<=((1+1/scale β j)*xG (scale β j))*‖c‖:=
      sW (Nr aX hj) (X8 _)
    _=(1+1/scale β j)*((xG |β| *(j:zP)^500)*‖c‖):=by
      rw [XQ]
      ring
    _<=(1+1/scale β j)*(1+1/(4*(j:zP))):=
      EH hc (by positivity)
    _<=(1+1/(4*(j:zP)))^2:=by
      have h:=sW (JH (show (1:zP)<=1 from le_rfl) o) (by positivity:
        0<=1+1/(4*(j:zP)))
      simpa only [abt] using h
    _<=1+1/(j:zP):=by
      rw [he]
      nlinarith
lemma Fy (β:zP) (j:UZ):0<=logarithm β j:=by
 apply Real.log_nonneg
 have o:0<=(count β j:zP):=VO _
 nlinarith [aay o 3]
lemma TW {β:zP} {j:UZ} (hj:1<=j):
  logarithm β j<=Xf (8*(|β| +1)^3)+3000*Xf (j:zP):=by
 have ek:(1:zP)<=j:=by exact_mod_cast hj
 have fT:(0:zP)< j:=by linarith
 have dB:(1:zP)<=(j:zP)^1000:=acp ek
 have hc:(count β j:zP)<=(|β| +1)*(j:zP)^1000:=by
  have h:=Nd β j
  dsimp [scale] at h;nlinarith
 have J:(1:zP)<=count β j:=by exact_mod_cast count_pos β j
 have t:=Yc (by linarith:(0:zP)<=count β j) hc 3
 have o:(1:zP)<=(count β j:zP)^3:=acp J
 have O:4*((count β j:zP)^3+1)<=
   (8*(|β| +1)^3)*(j:zP)^3000:=by
  have he:((|β| +1)*(j:zP)^1000)^3=
    (|β| +1)^3*(j:zP)^3000:=by ring
  rw [he] at t;nlinarith
 have h:=Real.log_le_log (by positivity:(0:zP)< 4*((count β j:zP)^3+1)) O
 dsimp [logarithm]
 have he:Xf ((8*(|β| +1)^3)*(j:zP)^3000)=
   Xf (8*(|β| +1)^3)+3000*Xf (j:zP):=by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num
 exact h.trans_eq he
lemma rT (β:zP):
  Tendsto (λ j:UZ=>logarithm β j/(j:zP)) atTop (𝓝 0):=by
 have o:=jh.j9
  (Xf (8*(|β| +1)^3)) 3000 (k:=1) (by norm_num)
 simp only [pow_one] at o
 refine squeeze_zero' (.of_forall λ j=>
  Zy (Fy β j) (VO j)) ?_ o
 filter_upwards [eventually_ge_atTop (1:UZ)] with j hj
 exact S7 (TW hj) (VO j)
lemma Vg {x:zP} (hx:1<=x):
  Xf (4*(x^3+1))<=Xf 8+3*Xf x:=by
 have o:0< x:=by linarith
 have t:1<=x^3:=acp hx
 have h:=Real.log_le_log (by positivity:(0:zP)< 4*(x^3+1))
  (by linarith:4*(x^3+1)<=8*x^3)
 have he:Xf (8*x^3)=Xf 8+3*Xf x:=by
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num
 exact h.trans_eq he
lemma oF {β:zP} (aX:β ≠ 0):
  Tendsto (λ j:UZ=>logarithm β j/xG (count β j)) atTop (𝓝 0):=by
 have t:=k3 aX
 have O:=Real.tendsto_sqrt_atTop.comp t
 have o:Tendsto (λ j:UZ=>Xf 8/xG (count β j)) atTop (𝓝 0):=
  O.const_div_atTop (Xf 8)
 have J:Tendsto (λ j:UZ=>Xf (count β j:zP)/xG (count β j))
   atTop (𝓝 0):=by
  have h:=(isLittleO_log_rpow_atTop (r:=(1/2:zP)) (by norm_num)).tendsto_div_nhds_zero.comp t
  simpa only [aae,aaR] using h
 have cK:Tendsto (λ j:UZ=>
   (Xf 8+3*Xf (count β j:zP))/xG (count β j)) atTop (𝓝 0):=by
  simpa only [add_div,Yt,mul_zero,ZV] using o.add (J.const_mul 3)
 refine squeeze_zero (λ j=>Zy (Fy β j) (XE _))
  (λ j=>?_) cK
 exact S7 (Vg (by exact_mod_cast count_pos β j))
  (XE _)
theorem BU {β:zP} (aX:β ≠ 0):
  Tendsto (error β) atTop (𝓝 0):=by
 have J:Tendsto
   (λ j:UZ=>8*xG (2*(1/(j:zP))*logarithm β j)) atTop (𝓝 0):=by
  have h:=(((rT β).const_mul 2).sqrt).const_mul 8
  simpa [ZF,Wr,Y1,ac4] using h
 have t:Tendsto (λ j:UZ=>4*logarithm β j/xG (count β j))
   atTop (𝓝 0):=by
  simpa only [Yt,mul_zero] using
   (oF aX).const_mul 4
 have o:=k3 aX
 have O:=Real.tendsto_sqrt_atTop.comp o
 have cS:Tendsto (λ j:UZ=>
   4*RJ/((count β j:zP)*xG (count β j))) atTop (𝓝 0):=
  (o.atTop_mul_atTop₀ O).const_div_atTop (4*RJ)
 unfold error
 simpa only [ZV] using (J.add t).add cS
end aR.aE
noncomputable section
open scoped BigOperators
namespace aR.Slots
lemma Pk {ι:Type*} [Fintype ι] [Nonempty ι]
  (w:ι->zP) (hw:∀i,0< w i) (hs:2*(∑ i,w i)< 1):
  ∃L:ι->UZ,(∀i,0< L i/\Odd (L i))/\
   ∀i,w i< (L i:zP)/(2*(∑ j,(L j:zP))):=by
 classical
 let r:zP:=y9 ι
 have hr:0< r:=by dsimp [r]; exact_mod_cast YH (α:=ι)
 let η:zP:=(1-2*(∑ i,w i))/r
 have bE:0< η:=aaP (by linarith) hr
 let α:ι->zP:=λ i=>2*w i+η
 have eM:∀i,0< α i:=λ i=>add_pos (Yo (by norm_num) (hw i)) bE
 have a2:∑ i,α i=1:=by
  simp only [α,XL,<-Nk,
   Xg,Xm,Yd]
  change 2*(∑ i,w i)+r*η=1;dsimp [η];field_simp;ring
 obtain ⟨t,ht⟩:=abL ((r+1)/(2*η))
 have cH:r+1< 2*(t:zP)*η:=by
  have h:=(aa4 (by positivity:0< 2*η)).mp ht
  nlinarith only [h]
 have jl:(0:zP)< t:=by
  have hh:0< (r+1)/(2*η):=by positivity
  exact hh.trans ht
 let L:ι->UZ:=λ i=>2*aad ((t:zP)*α i)+1
 have hL (i:ι):0< L i:=by dsimp [L]; omega
 have o (i:ι):2*(t:zP)*α i-1< (L i:zP):=by
  have h:=Nat.lt_floor_add_one ((t:zP)*α i)
  dsimp [L];push_cast;linarith
 have O (i:ι):(L i:zP)<=2*(t:zP)*α i+1:=by
  have h:=Nat.floor_le (U4 jl.le (eM i).le)
  dsimp [L];push_cast;linarith
 have J:∑ i,(L i:zP)<=2*(t:zP)+r:=by
  have h:=S6 (λ i (_:i∈(Zt:Finset ι))=>O i)
  simpa only [XL,<-Nk,a2,Yp,
   Xg,Xm,Yd,r] using h
 have aa:0< ∑ i,(L i:zP):=by
  apply Finset.sum_pos
  ·
   intro i _;exact_mod_cast hL i
  ·
   exact abd
 refine ⟨L,λ i=>⟨hL i,⟨aad ((t:zP)*α i),rfl⟩⟩,?_⟩
 intro i
 apply (abK (by positivity:0< 2*(∑ j,(L j:zP)))).mpr
 have ac:2*w i< 1:=by
  have h:=Yz (f:=w) (λ j _=>(hw j).le) (Kq i)
  linarith
 have be:=EH J (U4 (by norm_num:(0:zP)<=2) (hw i).le)
 have ab:=mul_lt_mul_of_pos_right ac hr
 have cC:=o i
 dsimp [α] at cC;nlinarith only [be,ab,cH,cC]
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
def offset (L:ι->UZ) (i:ι):UZ:=∑ j∈Finset.univ.filter (λ j=>j< i),L j
def period (L:ι->UZ):UZ:=∑ i,L i
lemma k8 (L:ι->UZ) (i:ι):offset L i+L i<=period L:=by
 classical
 let A:=Finset.univ.filter (λ j:ι=>j< i)
 have hi:i∉A:=by simp [A]
 have h:=Finset.sum_le_sum_of_subset (f:=L) (Finset.subset_univ (insert i A))
 rw [aaS hi] at h;simpa only [A,offset,period,qO] using h
lemma Ls (L:ι->UZ) {i j:ι} (aM:i< j):
  offset L i+L i<=offset L j:=by
 classical
 let A:=Finset.univ.filter (λ k:ι=>k< i)
 let B:=Finset.univ.filter (λ k:ι=>k< j)
 have hi:i∉A:=by simp [A]
 have t:insert i A ⊆ B:=by
  intro k o;rcases Finset.mem_insert.mp o with rfl | o
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,aM⟩
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,(Finset.mem_filter.mp o).2.trans aM⟩
 have h:=Finset.sum_le_sum_of_subset (f:=L) t
 rw [aaS hi] at h;simpa only [A,B,offset,qO] using h
lemma period_pos (L:ι->UZ) (i:ι) (hi:0< L i):0< period L:=
 hi.trans_le ((Nat.le_add_left _ _).trans (k8 L i))
def start (L:ι->UZ) (s z:Fd) (i:ι):Fd:=
 s+z*(period L:Fd)+(offset L i:Fd)
lemma Dd (L:ι->UZ) {s z z':Fd} {i j:ι}
  (hz:z< z'):start L s z i+L i<=start L s z' j:=by
 have t:(offset L i:Fd)+L i<=period L:=by exact_mod_cast k8 L i
 have J:z+1<=z':=by omega
 have hp:=sW J (aaE (period L))
 have o:(0:Fd)<=offset L j:=aaE _
 dsimp [start];nlinarith only [t,hp,o]
lemma qv (L:ι->UZ) (s z:Fd) {i j:ι} (aM:i< j):
  start L s z i+L i<=start L s z j:=by
 have o:(offset L i:Fd)+L i<=offset L j:=by exact_mod_cast Ls L aM
 dsimp [start];linarith
lemma Rz (L:ι->UZ) (s:Fd) {z z':Fd} {i j:ι}
  (a6:(z,i)≠ (z',j)):
  start L s z i+L i<=start L s z' j\/
   start L s z' j+L j<=start L s z i:=by
 rcases lt_trichotomy z z' with hz | hz | hz
 ·
  exact Or.inl (Dd L hz)
 ·
  subst z'
  have o:i ≠ j:=λ h=>a6 (by simp only [h])
  rcases W9 o with o | o
  ·
   exact Or.inl (qv L s z o)
  ·
   exact Or.inr (qv L s z o)
 ·
  exact Or.inr (Dd L hz)
def aa (L:ι->UZ) (s z:Fd) (i:ι):Fd:=start L s z i+(L i-1)/2
lemma lY (L:ι->UZ) (s z:Fd) (i:ι) (hL:Odd (L i)):
  2*aa L s z i=2*start L s z i+L i-1:=by
 obtain ⟨k,o⟩:=hL;dsimp [aa];rw [o];push_cast;omega
lemma pL (L:ι->UZ) (s:Fd) (hL:∀i,Odd (L i))
  {z z':Fd} {i j:ι} (a6:(z,i)≠ (z',j)):
  (L i:Fd)+L j<=2*|aa L s z i-aa L s z' j| :=by
 have hi:=lY L s z i (hL i)
 have hj:=lY L s z' j (hL j)
 rcases Rz L s a6 with h | h
 ·
  have o:=aau (aa L s z' j-aa L s z i)
  rw [abh] at o;linarith
 ·
  have o:=aau (aa L s z i-aa L s z' j)
  linarith
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
lemma xW (u v:zP):
  v-u-1<=((Xd (aaL u) (ZK v)).card:zP)/\
   ((Xd (aaL u) (ZK v)).card:zP)<=max (v-u+1) 0:=by
 have t:ZK v+1-aaL u<=((Xd (aaL u) (ZK v)).card:Fd):=by
  rw [Int.card_Icc];omega
 have o:(ZK v:zP)+1-(aaL u:zP)<=
   ((Xd (aaL u) (ZK v)).card:zP):=by exact_mod_cast t
 constructor
 ·
  linarith [Int.lt_floor_add_one v,Int.ceil_lt_add_one u]
 ·
  by_cases h:aaL u<=ZK v+1
  ·
   have he:((Xd (aaL u) (ZK v)).card:zP)=
     (ZK v:zP)+1-(aaL u:zP):=by exact_mod_cast Int.card_Icc_of_le (aaL u) (ZK v) h
   rw [he];apply acP _ (YC _ _);linarith [Int.floor_le v,Int.le_ceil u]
  ·
   have he:Xd (aaL u) (ZK v)=∅:=
    Finset.Icc_eq_empty_of_lt (by omega)
   rw [he,ZE,ZJ];exact YM _ _
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
def c7 (L:ι->UZ) (s:Fd) (i:ι) (A B:Fd):Finset Fd:=
 Xd (aaL (((A:zP)-s-offset L i)/period L))
  (ZK (((B:zP)+1-L i-s-offset L i)/period L))
lemma jW (L:ι->UZ) (s:Fd) (i:ι) (hL:0< L i) (A B z:Fd):
  z∈c7 L s i A B↔A<=start L s z i/\start L s z i+L i<=B+1:=by
 have hP:(0:zP)< period L:=by exact_mod_cast period_pos L i hL
 have he:(start L s z i:zP)=(s:zP)+(z:zP)*(period L:zP)+offset L i:=by
  simp only [start,adk,Int.cast_mul,Y8]
 simp only [c7,ab6,Int.ceil_le,Int.le_floor];constructor
 ·
  rintro ⟨o,t⟩
  have O:=(k4 hP).mp o
  have J:=(XF hP).mp t
  constructor
  ·
   exact_mod_cast (show (A:zP)<=(start L s z i:zP) by rw [he]; linarith)
  ·
   exact_mod_cast (show (start L s z i:zP)+(L i:zP)<=(B:zP)+1 by rw [he]; linarith)
 ·
  rintro ⟨o,t⟩
  have O:(A:zP)<=(start L s z i:zP):=by exact_mod_cast o
  have J:(start L s z i:zP)+(L i:zP)<=(B:zP)+1:=by exact_mod_cast t
  rw [he] at O J;constructor
  ·
   apply (k4 hP).mpr;linarith
  ·
   apply (XF hP).mpr;linarith
lemma JN (L:ι->UZ) (s:Fd) (i:ι) (hL:0< L i)
  (A B:Fd) (ba:A<=B+1):
  ((B:zP)-A+1)/period L-2<=((c7 L s i A B).card:zP)/\
   ((c7 L s i A B).card:zP)<=((B:zP)-A+1)/period L+1:=by
 have hP:(0:zP)< period L:=by exact_mod_cast period_pos L i hL
 have t:0<=(B:zP)-A+1:=by exact_mod_cast (show (0:Fd)<=B-A+1 by omega)
 have J:(0:zP)<=L i:=VO _
 have O:(L i:zP)<=period L:=by
  exact_mod_cast (Nat.le_add_left _ _).trans (k8 L i)
 have fm:(L i:zP)/period L<=1:=(ZS hP).mpr O
 have o:0<=(L i:zP)/period L:=Zy J hP.le
 have he:(((B:zP)+1-L i-s-offset L i)/period L)-
   (((A:zP)-s-offset L i)/period L)=
   ((B:zP)-A+1)/period L-(L i:zP)/period L:=by ring
 have h:=xW
  (((A:zP)-s-offset L i)/period L) (((B:zP)+1-L i-s-offset L i)/period L)
 change _<=((c7 L s i A B).card:zP)/\
  ((c7 L s i A B).card:zP)<=_ at h
 rw [he] at h;constructor
 ·
  linarith [h.1]
 ·
  apply h.2.trans;apply max_le
  ·
   linarith
  ·
   exact aa9 (Zy t hP.le) YV
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
lemma Db (L:ι->UZ) (i:ι) (hi:0< L i):
  (0:Fd)<=((L i:Fd)-1)/2:=by
 apply Int.ediv_nonneg
 ·
  have:(1:Fd)<=L i:=by exact_mod_cast hi
  linarith
 ·
  norm_num
lemma LJ (L:ι->UZ) (i:ι) (hi:0< L i):
  ((L i:Fd)-1)/2<=period L:=by
 have t:(L i:Fd)<=period L:=by
  exact_mod_cast (Nat.le_add_left _ _).trans (k8 L i)
 have o:=Db L i hi
 omega
lemma BZ (L:ι->UZ) [NeZero (period L)]
  (i:ι) (s:Me (period L)) (c:Fd):
  ((c-(offset L i:Fd)-((L i:Fd)-1)/2:Fd):Me (period L))=s↔
   ∃z:Fd,c=aa L (s.val:Fd) z i:=by
 constructor
 ·
  intro h
  have o:(((c-(offset L i:Fd)-((L i:Fd)-1)/2)-(s.val:Fd):Fd):
    Me (period L))=0:=by
   rw [Int.cast_sub,h,Y8,ZMod.natCast_zmod_val,abo]
  obtain ⟨z,o⟩:=(acq _ _).mp o;refine ⟨z,?_⟩;dsimp [aa,start];nlinarith only [o]
 ·
  rintro ⟨z,rfl⟩;dsimp [aa,start]
  have he:(s.val:Fd)+z*(period L:Fd)+(offset L i:Fd)+((L i:Fd)-1)/2-
    (offset L i:Fd)-((L i:Fd)-1)/2=(s.val:Fd)+z*(period L:Fd):=by ring
  rw [he,adk,Int.cast_mul,Y8,Y8,
   ZMod.natCast_zmod_val,ZMod.natCast_self,mul_zero,aaI]
lemma B3 (L:ι->UZ) (s:Fd) (i:ι) (hL:0< L i/\Odd (L i))
  {A B z:Fd} (hz:z∈c7 L s i A B):
  A<=aa L s z i/\aa L s z i<=B:=by
 have h:=(jW L s i hL.1 A B z).mp hz
 have t:=lY L s z i hL.2
 have o:(1:Fd)<=L i:=by exact_mod_cast hL.1
 constructor<;>linarith
lemma n7 (L:ι->UZ) (s:Fd) (i:ι) (hL:0< L i/\Odd (L i))
  (A B z:Fd):z∈c7 L s i A B↔
   A<=aa L s z i-((L i:Fd)-1)/2/\
   aa L s z i+((L i:Fd)-1)/2<=B:=by
 rw [jW L s i hL.1]
 have o:=lY L s z i hL.2
 have he:aa L s z i=start L s z i+((L i:Fd)-1)/2:=rfl
 constructor<;>intro h<;>constructor<;>linarith [h.1,h.2]
lemma Iq (L:ι->UZ) (i:ι) (hi:0< L i)
  {A B c:Fd} (a1:A+(period L:Fd)<=c) (aG:c+(period L:Fd)<=B):
  A<=c-((L i:Fd)-1)/2/\c+((L i:Fd)-1)/2<=B:=by
 have h:=LJ L i hi
 constructor<;>linarith
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E F:Type*} [Field K] [AddCommGroup E] [Module K E]
 [AddCommGroup F] [Module K F]
lemma linearForm_surjective {f:E→ₗ[K] K} (hf:f ≠ 0):YQ f:=by
 have o:∃x,f x ≠ 0:=by
  by_contra! h
  exact hf (acs h)
 obtain ⟨x,t⟩:=o;intro a;refine ⟨(a/f x)• x,?_⟩;simp only [aa5,Zb,Zz _ t]
lemma Qy {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f):∃x,f x=0/\g x ≠ 0:=by
 by_contra! h
 obtain ⟨v,J⟩:=linearForm_surjective hf 1;apply bQ (g v);apply acs;intro x
 have t:f (x-f x • v)=0:=by simp [J]
 have o:=h _ t
 simp only [ac8,aa5,Zb] at o;change g x=g v*f x
 calc
  g x=f x*g v:=sub_eq_zero.mp o
  _=_:=Y1 _ _
lemma Jq {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f):YQ (f.prod g):=by
 obtain ⟨v,t⟩:=linearForm_surjective hf 1;obtain ⟨w,hw,o⟩:=Qy hf bQ;rintro ⟨a,b⟩;refine ⟨a • v+((b-a*g v)/g w)• w,?_⟩;apply aaK
 ·
  change f (a • v+((b-a*g v)/g w)• w)=a;simp [t,hw]
 ·
  change g (a • v+((b-a*g v)/g w)• w)=b
  simp only [ac9,aa5,Zb,
   Zz _ o]
  ring
noncomputable def fiberEquiv (f:E→ₗ[K] F) (hf:YQ f) (a b:F):
    {x:E//f x=a}≃ {x:E//f x=b}:=by
  let d:=abS (hf (b-a))
  have o:f d=b-a:=Y4 (hf (b-a))
  exact
    { toFun:=λ x=>⟨x.1+d,by rw [ac9,x.2,o]; abel⟩
      invFun:=λ x=>⟨x.1-d,by rw [ac8,x.2,o]; abel⟩
      left_inv:=λ x=>aal (by simp)
      right_inv:=λ x=>aal (by simp)}
section Cardinality
variable [Fintype E] [Fintype F] [U3 F]
lemma Wn (f:E→ₗ[K] F) (hf:YQ f) (a b:F):
  y9 {x:E//f x=a}=y9 {x:E//f x=b}:=
 ab4 (fiberEquiv f hf a b)
lemma Dj (f:E→ₗ[K] F) (hf:YQ f) (a:F):
  y9 E=y9 F*y9 {x:E//f x=a}:=by
 calc
  _=y9 (Σ b:F,{x:E//f x=b}):=
   (ab4 (Equiv.sigmaFiberEquiv f)).symm
  _=∑ b:F,y9 {x:E//f x=b}:=Fintype.card_sigma
  _=∑ _b:F,y9 {x:E//f x=a}:=
   UG rfl (λ b _=>Wn f hf b a)
  _=_:=by simp
end Cardinality
section ScalarCardinality
variable [Fintype K] [Fintype E] [U3 K]
lemma p7 {f:E→ₗ[K] K} (hf:f ≠ 0) (a:K):
  y9 E=y9 K*y9 {x:E//f x=a}:=
 Dj f (linearForm_surjective hf) a
lemma lQ {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a b:K):
  y9 E=(y9 K)^2*
   y9 {x:E//f x=a/\g x=b}:=by
 have h:=Dj (f.prod g) (Jq hf bQ) (a,b)
 simpa only [aaw,LinearMap.prod_apply,Function.prod_apply,Prod.mk.injEq,abt] using h
lemma Ny {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a b:K):
  y9 {x:E//f x=a}=y9 K*
   y9 {x:E//f x=a/\g x=b}:=by
 have t:=p7 hf a
 have o:=lQ hf bQ a b
 have hq:0< y9 K:=YH
 apply Nat.eq_of_mul_eq_mul_left hq;nlinarith only [t,o]
lemma MZ {f:E→ₗ[K] K} (hf:f ≠ 0) (a:K):
  0< y9 {x:E//f x=a}:=by
 obtain ⟨x,o⟩:=linearForm_surjective hf a
 letI:Nonempty {x:E//f x=a}:=⟨⟨x,o⟩⟩
 exact YH
end ScalarCardinality
section Coordinates
variable {ι:Type*} [Fintype ι]
def dotForm (a:ι->K):(ι->K)→ₗ[K] K where
 toFun x:=aar a x
 map_add' x y:=dotProduct_add a x y
 map_smul' c x:=dotProduct_smul c a x
@[simp] lemma dotForm_apply (a x:ι->K):dotForm a x=aar a x:=rfl
lemma dotForm_injective:Xi (dotForm (K:=K) (ι:=ι)):=by
 classical
 intro a b o;funext i
 have h:=DFunLike.congr_fun o (Pi.single i 1)
 simpa using h
lemma dotForm_ne_zero {a:ι->K} (ha:a ≠ 0):dotForm a ≠ 0:=by
 intro h;apply ha;apply dotForm_injective
 calc
  dotForm a=0:=h
  _=dotForm 0:=by ext x; simp
lemma zK {a b:ι->K} (ha:a ≠ 0)
  (h:∀i j,a i*b j-a j*b i=0):∃c:K,b=c • a:=by
 have t:∃i,a i ≠ 0:=by
  by_contra! hz
  exact ha (funext hz)
 obtain ⟨i,hi⟩:=t;refine ⟨b i/a i,?_⟩;funext j;change b j=(b i/a i)*a j
 have o:=sub_eq_zero.mp (h i j)
 apply (acv hi)
 calc
  a i*b j=a j*b i:=o
  _=a i*((b i/a i)*a j):=by field_simp
lemma L6 {a b:ι->K} (ha:a ≠ 0)
  (fN:∀c:K,b ≠ c • a):∃i j,a i*b j-a j*b i ≠ 0:=by
 by_contra! h
 obtain ⟨c,o⟩:=zK ha h;exact fN c o
lemma E5 {a b:ι->K} (fN:∀c:K,b ≠ c • a):
  ∀c:K,dotForm b ≠ c • dotForm a:=by
 intro c o;apply fN c;apply dotForm_injective
 calc
  dotForm b=c • dotForm a:=o
  _=dotForm (c • a):=by ext x; simp [smul_dotProduct]
end Coordinates
end aR.FiniteField
noncomputable section
open Filter
open scoped BigOperators
namespace aR.FiniteField
lemma xZ {z:Fd} (hz:z ≠ 0) {q:UZ}
  (hq:z.natAbs< q):(z:Me q)≠ 0:=by
 intro h
 have o:=(acq z q).mp h
 have t:=Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp o)
 exact (not_lt_of_ge t) hq
lemma nQ {ι:Type*} [Fintype ι] (z:ι->Fd):
  ∀ᶠ q:UZ in atTop,∀i,z i ≠ 0->(z i:Me q)≠ 0:=by
 classical
 let bound:=(Zt:Finset ι).sup (λ i=>(z i).natAbs)+1
 filter_upwards [eventually_ge_atTop bound] with q hq
 intro i hi;apply xZ hi
 have h:=Finset.le_sup (f:=λ i=>(z i).natAbs) (Kq i)
 dsimp [bound] at hq;omega
variable {ι κ:Type*} [Fintype ι] [Fintype κ]
lemma Kw {a b:ι->Fd}
  (ha:(λ i=>(a i:zP))≠ 0)
  (fN:∀c:zP,(λ i=>(b i:zP))≠ c • (λ i=>(a i:zP))):
  ∃i j,a i*b j-a j*b i ≠ 0:=by
 obtain ⟨i,j,t⟩:=L6 ha fN;refine ⟨i,j,?_⟩;intro o;apply t;exact_mod_cast o
lemma DM (a:κ->ι->Fd)
  (ha:∀s,(λ i=>(a s i:zP))≠ 0):
  ∀ᶠ q:UZ in atTop,∀s,(λ i=>(a s i:Me q))≠ 0:=by
 have h:=nQ (λ z:κ × ι=>a z.1 z.2)
 filter_upwards [h] with q hq
 intro s t;apply ha s;funext i
 have aN:(a s i:Me q)=0:=congrFun t i
 have o:a s i=0:=by
  by_contra J
  exact hq (s,i) J aN
 simp [o]
lemma rV (a:κ->ι->Fd)
  (ha:∀s,(λ i=>(a s i:zP))≠ 0)
  (bP:XO (λ s t=>∀c:zP,
   (λ i=>(a t i:zP))≠ c • (λ i=>(a s i:zP)))):
  ∀ᶠ q:UZ in atTop,XO (λ s t=>∀c:Me q,
   (λ i=>(a t i:Me q))≠ c • (λ i=>(a s i:Me q))):=by
 let z:(κ × κ)× (ι × ι)->Fd:=λ x=>
  a x.1.1 x.2.1*a x.1.2 x.2.2-a x.1.1 x.2.2*a x.1.2 x.2.1
 filter_upwards [nQ z] with q hq
 intro s t O c o;obtain ⟨i,j,aM⟩:=Kw (ha s) (bP O)
 have J:=hq ((s,t),(i,j)) aM
 apply J
 have hi:=congrFun o i
 have hj:=congrFun o j
 change (a t i:Me q)=c*(a s i:Me q) at hi;change (a t j:Me q)=c*(a s j:Me q) at hj;dsimp [z];push_cast;rw [hi,hj];ring
lemma pU (a:κ->ι->Fd)
  (ha:∀s,(λ i=>(a s i:zP))≠ 0)
  (bP:XO (λ s t=>∀c:zP,
   (λ i=>(a t i:zP))≠ c • (λ i=>(a s i:zP)))) (Q:UZ):
  ∃q:UZ,Q<=q/\q.Prime/\
   (∀s,(λ i=>(a s i:Me q))≠ 0)/\
   XO (λ s t=>∀c:Me q,
    (λ i=>(a t i:Me q))≠ c • (λ i=>(a s i:Me q))):=by
 have he:=(DM a ha).and (rV a ha bP)
 obtain ⟨J,O⟩:=eventually_atTop.1 he;obtain ⟨q,hq,o⟩:=Nat.exists_infinite_primes (max J Q)
 exact ⟨q,(YM J Q).trans hq,o,
  O q ((YC J Q).trans hq)⟩
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [U3 K] [U3 E]
def fiber (f:E→ₗ[K] K) (a:K):Finset E:=Finset.univ.filter λ x=>f x=a
@[simp] lemma mem_fiber (f:E→ₗ[K] K) (a:K) (x:E):
  x∈fiber f a↔f x=a:=by simp [fiber]
lemma Ci (f:E→ₗ[K] K) (a:K):
  (fiber f a).card=y9 {x:E//f x=a}:=by
 simp only [fiber,abQ]
lemma Uz {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a b:K):
  ((fiber f a).filter λ x=>g x=b).card*y9 K=(fiber f a).card:=by
 have h:=Ny hf bQ a b
 rw [abQ,abQ] at h;simpa only [fiber,Finset.filter_filter,adf] using h.symm
lemma Oj {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (B:Finset K):
  ((fiber f a).filter λ x=>g x∈B).card*y9 K=
   B.card*(fiber f a).card:=by
 rw [<-Finset.sum_card_fiberwise_eq_card_filter,Zu]
 calc
  (∑ b∈B,((fiber f a).filter λ x=>g x=b).card*y9 K)=
    ∑ _b∈B,(fiber f a).card:=
   UG rfl (λ b _=>Uz hf bQ a b)
  _=_:=by simp
lemma kH {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (B:Finset K):
  (((fiber f a).filter λ x=>g x∈B).card:zP)/(fiber f a).card=
   (B.card:zP)/y9 K:=by
 have o:(0:zP)< (fiber f a).card:=by
  exact_mod_cast (Ci f a).symm ▸ MZ hf a
 have hq:(0:zP)< y9 K:=by exact_mod_cast YH (α:=K)
 apply (div_eq_div_iff o.ne' hq.ne').mpr;exact_mod_cast Oj hf bQ a B
lemma AS {f g:E→ₗ[K] K} {c:K} (hg:g=c • f)
  (a:K) (B:Finset K) (hB:c*a∉B):
  (fiber f a).filter (λ x=>g x∈B)=∅:=by
 apply Finset.eq_empty_iff_forall_notMem.mpr;intro x t;obtain ⟨t,o⟩:=Finset.mem_filter.mp t;apply hB;simpa only [hg,acV,Zb,(mem_fiber f a x).mp t] using o
lemma j6 {f g:E→ₗ[K] K}
  (hf:f ≠ 0) (a:K) (B:Finset K)
  (hc:∀c:K,g=c • f->c*a∉B):
  (((fiber f a).filter λ x=>g x∈B).card:zP)/(fiber f a).card<=
   (B.card:zP)/y9 K:=by
 by_cases h:∃c:K,g=c • f
 ·
  obtain ⟨c,o⟩:=h;rw [AS o a B (hc c o)];simp only [ZE,ZJ,zero_div];positivity
 ·
  have t:∀c:K,g ≠ c • f:=by simpa only [not_exists] using h
  exact (kH hf t a B).le
lemma TQ {f g:E→ₗ[K] K} (hf:f ≠ 0) {c d:K}
  (hc:g=c • f) (hd:g=d • f):c=d:=by
 obtain ⟨v,o⟩:=linearForm_surjective hf 1
 have h:=DFunLike.congr_fun (hc.symm.trans hd) v
 simpa only [acV,Zb,o,Yp] using h
lemma RI {f g:E→ₗ[K] K} (hg:g ≠ 0) {c:K}
  (hc:g=c • f):c ≠ 0:=by
 intro o;apply hg;simpa only [o,zero_smul] using hc
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:UZ} [NeZero q]
def folded (a:Me q):UZ:=a.valMinAbs.natAbs
@[simp] lemma YN:folded (0:Me q)=0:=by simp [folded]
@[simp] lemma VF (a:Me q):folded (-a)=folded a:=by
 exact ZMod.natAbs_valMinAbs_neg a
lemma Vk (a:Me q):folded a<=q/2:=ZMod.natAbs_valMinAbs_le a
lemma MY (a:Me q):folded a=0↔a=0:=by
 simp only [folded,Int.natAbs_eq_zero,ZMod.valMinAbs_eq_zero]
lemma Dl (a:Me q):(folded a:Me q)=a\/(folded a:Me q)= -a:=by
 unfold folded
 rw [ZMod.natCast_natAbs_valMinAbs]
 split_ifs<;>simp
lemma QJ (z:Fd):folded (z:Me q)<=z.natAbs:=by
 exact ZMod.natAbs_min_of_le_div_two q (z:Me q).valMinAbs z
  (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
def b9 (q R:UZ) [NeZero q]:Finset (Me q):=
 Finset.univ.filter λ a=>folded a<=R
@[simp] lemma sI (R:UZ) (a:Me q):
  a∈b9 q R↔folded a<=R:=by simp [b9]
lemma qX (R:UZ):(b9 q R).card<=2*R+1:=by
 have aq:(b9 q R).image ZMod.valMinAbs ⊆
   Xd (-(R:Fd)) R:=by
  intro z t;obtain ⟨a,O,rfl⟩:=Finset.mem_image.mp t
  have h:=(sI R a).mp O
  change a.valMinAbs.natAbs<=R at h
  have J: |a.valMinAbs| <=(R:Fd):=by
   simpa only [Int.abs_eq_natAbs] using (show (a.valMinAbs.natAbs:Fd)<=R by exact_mod_cast h)
  exact Finset.mem_Icc.mpr (abs_le.mp J)
 have o:=K6 aq
 rw [Y9 _ ZMod.injective_valMinAbs] at o
 have a5:(Xd (-(R:Fd)) (R:Fd)).card=2*R+1:=by
  rw [Int.card_Icc];omega
 exact o.trans_eq a5
lemma DH (a b:Me q):
  folded (a-b)<=((folded a:Fd)-folded b).natAbs\/
   folded (a+b)<=((folded a:Fd)-folded b).natAbs:=by
 have h:=QJ (q:=q) ((folded a:Fd)-folded b)
 push_cast at h
 rcases Dl a with ha | ha<;>rcases Dl b with hb | hb
 ·
  exact Or.inl (by simpa only [ha,hb] using h)
 ·
  exact Or.inr (by simpa only [ha,hb,sub_neg_eq_add] using h)
 ·
  apply Or.inr
  have he:(-a)-b= -(a+b):=by ring
  simpa only [ha,hb,he,VF] using h
 ·
  apply Or.inl
  have he:(-a)-(-b)= -(a-b):=by ring
  simpa only [ha,hb,he,VF] using h
def chunk (R:UZ) (a:Me q):UZ:=(folded a-1)/R
lemma Er {a b R:UZ} (hR:0< R) (ha:1<=a) (hb:1<=b)
  (aj:(a-1)/R=(b-1)/R):((a:Fd)-b).natAbs<=R:=by
 have aa:=acy (a-1) hR
 have O:=acy (b-1) hR
 have o:=aaC (a-1) R
 have J:=aaC (b-1) R
 rw [aj] at o
 have gv:a<=b+R/\b<=a+R:=by omega
 have t: |(a:Fd)-b| <=(R:Fd):=by
  apply abs_le.mpr
  constructor<;>omega
 exact_mod_cast (show (((a:Fd)-b).natAbs:Fd)<=R by simpa only [Int.abs_eq_natAbs] using t)
lemma j7 {R:UZ} (hR:0< R)
  {a b:Me q} (ha:a ≠ 0) (hb:b ≠ 0) (aj:chunk R a=chunk R b):
  a-b∈b9 q R\/a+b∈b9 q R:=by
 have t:1<=folded a:=Nat.one_le_iff_ne_zero.mpr (λ h=>ha ((MY a).mp h))
 have J:1<=folded b:=Nat.one_le_iff_ne_zero.mpr (λ h=>hb ((MY b).mp h))
 have o:=Er hR t J aj
 rcases DH a b with h | h
 ·
  exact Or.inl ((sI R (a-b)).mpr (h.trans o))
 ·
  exact Or.inr ((sI R (a+b)).mpr (h.trans o))
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.aD
variable {Ω:Type*} [Fintype Ω]
def mean (F:Ω->zP):zP:=(∑ ω,F ω)/(y9 Ω:zP)
lemma VJ (F G:Ω->zP):mean (λ ω=>F ω+G ω)=mean F+mean G:=by
 simp only [mean,XL,add_div]
lemma Xv (F G:Ω->zP):mean (λ ω=>F ω-G ω)=mean F-mean G:=by
 simp only [mean,Ww,sub_div]
lemma g6 (c:zP) (F:Ω->zP):mean (λ ω=>c*F ω)=c*mean F:=by
 simp only [mean,<-Nk,Yt]
lemma Xt {ι:Type*} [Fintype ι] (F:ι->Ω->zP):
  mean (λ ω=>∑ i,F i ω)=∑ i,mean (F i):=by
 simp only [mean,ZF,Zu];rw [aai]
lemma kB [Nonempty Ω] (c:zP):mean (λ _:Ω=>c)=c:=by
 have o:(y9 Ω:zP)≠ 0:=by exact_mod_cast Fintype.card_ne_zero (α:=Ω)
 simp only [mean,Xg,Xm,Yd];exact mul_div_cancel_left₀ c o
lemma j5 {F G:Ω->zP} (h:∀ω,F ω<=G ω):mean F<=mean G:=
 S7 (S6 λ ω _=>h ω) (VO _)
lemma Nb {F:Ω->zP} (h:∀ω,0<=F ω):0<=mean F:=
 Zy (aaf λ ω _=>h ω) (VO _)
lemma Vr [Nonempty Ω] (F:Ω->zP):∃ω,F ω<=mean F:=by
 classical
 obtain ⟨ω,_,t⟩:=abR Zt F abd;refine ⟨ω,?_⟩
 have h:=j5 (λ o=>t o (Kq _))
 rwa [kB] at h
lemma Mv (F:Ω->zP): |mean F| <=mean (λ ω=> |F ω|):=by
 rw [mean,aaQ,VK (VO (y9 Ω):(0:zP)<=y9 Ω)];exact S7 (Finset.abs_sum_le_sum_abs _ _) (VO _)
lemma Yh {ι S:Type*} [Fintype ι] [U3 ι] [Fintype S] (F:ι->S->zP):
  mean (λ ω:ι->S=>∏ i,F i (ω i))=∏ i,mean (F i):=by
 simp only [mean,ab1,adl,Xm,
  Fintype.card_fun,Nat.cast_pow]
 rw [abG]
lemma y5 {ι κ S:Type*} [Fintype ι] [Fintype κ]
  [Fintype S] [Nonempty S] [U3 κ] (j:ι->κ) (hj:Xi j) (F:ι->S->zP):
  mean (λ ω:κ->S=>∏ i,F i (ω (j i)))=∏ i,mean (F i):=by
 classical
 let G:κ->S->zP:=λ k x=>∏ i,if j i=k then F i x else 1
 have J (ω:κ->S):(∏ k,G k (ω k))=∏ i,F i (ω (j i)):=by
  dsimp [G];rw [Finset.prod_comm];apply abD rfl;intro i _;simp
 have t (k:κ):mean (G k)=∏ i,if j i=k then mean (F i) else 1:=by
  by_cases h:∃i,j i=k
  ·
   obtain ⟨i,rfl⟩:=h
   have he (x:S):G (j i) x=F i x:=by
    dsimp [G];simp [hj.eq_iff]
   rw [show G (j i)=F i from funext he];simp [hj.eq_iff]
  ·
   have o:∀i,j i ≠ k:=by simpa only [not_exists] using h
   have he:G k=λ _=>1:=by funext x; simp [G,o]
   simp [he,o,kB]
 calc
  _=mean (λ ω:κ->S=>∏ k,G k (ω k)):=by
   congr 1;funext ω;exact (J ω).symm
  _=∏ k,mean (G k):=Yh G
  _=∏ k,∏ i,if j i=k then mean (F i) else 1:=
   abD rfl (λ k _=>t k)
  _=_:=by rw [Finset.prod_comm]; simp
end aR.aD
noncomputable section
open scoped BigOperators
namespace aR.aD
variable {X Y Ω:Type*} [Fintype X] [Fintype Y] [Fintype Ω]
lemma Nj (F:X × Y->zP):mean F=mean (λ x=>mean (λ y=>F (x,y))):=by
 simp only [mean,Zo,aaw,ZU,
  ZF,mul_inv_rev,Zu]
 apply UG rfl;intro x _;apply UG rfl;intro y _;ring
lemma WA (F:X->Y->zP):
  mean (λ x=>mean (F x))=mean (λ y=>mean (λ x=>F x y)):=by
 simp only [mean,ZF,Zu];rw [aai];apply UG rfl;intro y _;apply UG rfl;intro x _;ring
lemma RK (F:X->zP) (G:Y->zP):
  mean (λ z:X × Y=>F z.1*G z.2)=mean F*mean G:=by
 rw [Nj];simp only [g6]
 calc
  mean (λ x=>F x*mean G)=mean (λ x=>mean G*F x):=by congr 1; funext x; ring
  _=mean G*mean F:=g6 _ _
  _=_:=Y1 _ _
lemma B7 [U3 X] (B:Finset X):
  mean (λ x=>if x∈B then (1:zP) else 0)=(B.card:zP)/y9 X:=by
 classical
 simp [mean]
lemma Bw [Nonempty X] (F:X->zP) (B:Finset X) {c M:zP}
  (hF:∀x,0<=F x/\F x<=M) (hc:0<=c) (hcM:c<=M)
  (cv:∀x,x∉B->F x=c):
  |mean F-c| <=((B.card:zP)/y9 X)*M:=by
 classical
 have he:mean F-c=mean (λ x=>F x-c):=by rw [Xv,kB]
 rw [he]
 calc
  _<=mean (λ x=> |F x-c|):=Mv _
  _<=mean (λ x=>M*(if x∈B then 1 else 0)):=by
   apply j5;intro x
   by_cases o:x∈B
   ·
    simp only [o,Zr,Yp]
    exact abs_le.mpr ⟨by linarith [(hF x).1],by linarith [(hF x).2]⟩
   ·
    simp [o,cv x o]
  _=_:=by rw [g6,B7]; ring
lemma oR (V:Ω->zP) (C:X->Ω->zP):
  mean (λ ω=>V ω*mean (λ x=>C x ω))=
   mean (λ x=>mean (λ ω=>V ω*C x ω)):=by
 have he (ω:Ω):V ω*mean (λ x=>C x ω)=mean (λ x=>V ω*C x ω):=
  (g6 _ _).symm
 simp only [he];exact WA _
lemma zE (V:Ω->zP) (C:X->Ω->zP):
  mean (λ ω=>V ω*(mean (λ x=>C x ω))^2)=
   mean (λ z:X × X=>mean (λ ω=>V ω*(C z.1 ω*C z.2 ω))):=by
 have he (ω:Ω):(mean (λ x=>C x ω))^2=
   mean (λ z:X × X=>C z.1 ω*C z.2 ω):=by
  simpa only [abt] using (RK (λ x=>C x ω) (λ x=>C x ω)).symm
 simp only [he];exact oR V _
lemma Ak (V Z:Ω->zP) (c:zP):
  mean (λ ω=>V ω*(Z ω-c)^2)=
   mean (λ ω=>V ω*(Z ω)^2)-2*c*mean (λ ω=>V ω*Z ω)+c^2*mean V:=by
 have he:(λ ω=>V ω*(Z ω-c)^2)=
   (λ ω=>(V ω*(Z ω)^2-2*c*(V ω*Z ω))+c^2*V ω):=by funext ω; ring
 rw [he,VJ,Xv,g6,g6]
lemma rG [Nonempty X]
  (V:Ω->zP) (C:X->Ω->zP) (dv:Finset X) (dA:Finset (X × X))
  (hV:∀ω,0<=V ω) (hC:∀x ω,0<=C x ω/\C x ω<=1)
  {c:zP} (hc:0<=c) (gn:c<=1)
  (bj:∀x,x∉dv->mean (λ ω=>V ω*C x ω)=c*mean V)
  (cl:∀z:X × X,z∉dA->
   mean (λ ω=>V ω*(C z.1 ω*C z.2 ω))=c^2*mean V):
  mean (λ ω=>V ω*(mean (λ x=>C x ω)-c)^2)<=
   ((dA.card:zP)/(y9 X:zP)^2+
    2*c*((dv.card:zP)/y9 X))*mean V:=by
 have o:=Nb hV
 have J:=Bw (λ x=>mean (λ ω=>V ω*C x ω)) dv
  (λ x=>⟨Nb (λ ω=>U4 (hV ω) (hC x ω).1),
   j5 (λ ω=>abw (hV ω) (hC x ω).2)⟩)
  (U4 hc o) (ZL o gn) bj
 have iD:c^2<=1:=by nlinarith
 have t:=Bw (λ z:X × X=>mean (λ ω=>V ω*(C z.1 ω*C z.2 ω))) dA
  (λ z=>⟨Nb (λ ω=>U4 (hV ω) (U4 (hC z.1 ω).1 (hC z.2 ω).1)),
   j5 (λ ω=>abw (hV ω)
    ((Zn (hC z.1 ω).2 (hC z.2 ω).2 (hC z.2 ω).1 YV).trans_eq (Zd 1)))⟩)
  (U4 (X7 c) o) (ZL o iD) cl
 rw [<-oR] at J;rw [<-zE] at t;simp only [aaw,ZU] at t;rw [<-abt (y9 X:zP)] at t;rw [Ak]
 have hl:=(abs_le.mp J).1
 have O:=(abs_le.mp t).2
 have cL:=EH hl (by positivity:0<=2*c)
 nlinarith only [O,cL]
end aR.aD
noncomputable section
open scoped BigOperators
namespace aR.aD
variable {ι κ S:Type*} [Fintype ι] [Fintype κ] [U3 κ]
 [Fintype S] [Nonempty S]
lemma pO (am:κ) (j:ι->κ)
  (hj:Xi j) (b8:∀i,j i ≠ am)
  (V:S->zP) (F:ι->S->zP):
  mean (λ ω:κ->S=>V (ω am)*(∏ i,F i (ω (j i))))=
   mean V*(∏ i,mean (F i)):=by
 classical
 let k:Option ι->κ:=Option.elim' am j
 let G:Option ι->S->zP:=Option.elim' V F
 have t:Xi k:=by
  intro a b o
  cases a with
  | none=>
   cases b with
   | none=>rfl
   | some b=>exact aaz (b8 b o.symm)
  | some a=>
   cases b with
   | none=>exact aaz (b8 a o)
   | some b=>exact congrArg some (hj o)
 have h:=y5 k t G
 simpa only [Fintype.prod_option,k,G,Option.elim'_none,Option.elim'_some] using h
lemma pD (am:κ) (j:ι->κ)
  (hj:Xi j) (b8:∀i,j i ≠ am)
  (V:S->zP) (F:ι->S->zP) (p:zP) (hF:∀i,mean (F i)=p):
  mean (λ ω:κ->S=>V (ω am)*(∏ i,F i (ω (j i))))=
   mean V*p^y9 ι:=by
 rw [pO am j hj b8 V F];simp only [hF,adl,Xm]
lemma wY [U3 S] (s:S):
  mean (λ x:S=>if x=s then (1:zP) else 0)=1/y9 S:=by
 simpa using B7 ({s}:Finset S)
lemma Ew [U3 S] (am:κ) (j:ι->κ)
  (hj:Xi j) (b8:∀i,j i ≠ am)
  (V:S->zP) (state:ι->S):
  mean (λ ω:κ->S=>V (ω am)*
   (∏ i,if ω (j i)=state i then (1:zP) else 0))=
   mean V*(1/(y9 S:zP))^y9 ι:=by
 exact pD am j hj b8 V
  (λ i x=>if x=state i then 1 else 0) _ (λ i=>wY (state i))
end aR.aD
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
 (L:ι->UZ) [NeZero (period L)] {q:UZ} [NeZero q]
abbrev aY:=Me (period L)× Bool
def lO (i:ι) (a:Me q):aY L:=
 (((FiniteField.folded a:Fd)-(offset L i:Fd)-((L i:Fd)-1)/2:Fd),
  decide (0< a.valMinAbs))
def iG (R:UZ) (i:ι) (a:Me q):Prop:=
 ((FiniteField.chunk R a*R+1:UZ):Fd)<=
   (FiniteField.folded a:Fd)-((L i:Fd)-1)/2/\
  (FiniteField.folded a:Fd)+((L i:Fd)-1)/2<=
   (((FiniteField.chunk R a+1)*R:UZ):Fd)
def e5 (R:UZ) (i:ι) (a:Me q) (u:aY L):zP:=by
 classical
 exact if iG L R i a then if u=lO L i a then 1 else 0 else 0
def aZ (R K:UZ) (i:ι) (a:Me q) (ω:Fin K->aY L):zP:=
 if h:FiniteField.chunk R a< K then e5 L R i a (ω ⟨FiniteField.chunk R a,h⟩) else 0
lemma jd (R K:UZ) (i:ι) (a:Me q) (ω:Fin K->aY L):
  0<=aZ L R K i a ω/\aZ L R K i a ω<=1:=by
 classical
 unfold aZ e5
 split_ifs<;>norm_num
lemma g5 (R K:UZ) (i:ι) (a:Me q)
  (hk:FiniteField.chunk R a< K) (ω:Fin K->aY L):
  aZ L R K i a ω=e5 L R i a (ω ⟨FiniteField.chunk R a,hk⟩):=by
 simp only [aZ,hk,dif_pos]
lemma qy (R K:UZ) (i:ι) (a:Me q)
  (hk:FiniteField.chunk R a< K) (hm:iG L R i a)
  (ω:Fin K->aY L):
  aZ L R K i a ω=
   if ω ⟨FiniteField.chunk R a,hk⟩=lO L i a then 1 else 0:=by
 classical
 simp only [g5 L R K i a hk,e5,hm,Zr]
lemma T8 (R:UZ) (i:ι) (hi:0< L i) (a:Me q)
  (a1:(FiniteField.chunk R a*R+1)+period L<=FiniteField.folded a)
  (aG:FiniteField.folded a+period L<=(FiniteField.chunk R a+1)*R):
  iG L R i a:=by
 apply Iq L i hi
 ·
  exact_mod_cast a1
 ·
  exact_mod_cast aG
lemma M7:y9 (aY L)=2*period L:=by
 simp only [aY,aaw,abF,Fintype.card_bool,adf]
lemma n8 (R:UZ) (i:ι) (a:Me q)
  (hm:iG L R i a):
  aD.mean (e5 L R i a)=1/(2*(period L:zP)):=by
 classical
 have he:e5 L R i a=λ u=>if u=lO L i a then 1 else 0:=by
  funext u;simp only [e5,hm,Zr]
 rw [he,aD.wY,M7];push_cast;rfl
lemma p9 {J:Type*} [Fintype J]
  (R K:UZ) (am:Fin K) (i:J->ι) (a:J->Me q)
  (hk:∀j,FiniteField.chunk R (a j)< K)
  (hm:∀j,iG L R (i j) (a j))
  (hinj:Xi (λ j=>FiniteField.chunk R (a j)))
  (b8:∀j,FiniteField.chunk R (a j)≠ am.val)
  (V:aY L->zP):
  aD.mean (λ ω:Fin K->aY L=>V (ω am)*
   (∏ j,aZ L R K (i j) (a j) ω))=
   aD.mean V*(1/(2*(period L:zP)))^y9 J:=by
 classical
 let k:J->Fin K:=λ j=>⟨FiniteField.chunk R (a j),hk j⟩
 have t:Xi k:=λ x y h=>hinj (congrArg Fin.val h)
 have o:∀j,k j ≠ am:=λ j h=>b8 j (congrArg Fin.val h)
 have h:=aD.Ew am k t o V (λ j=>lO L (i j) (a j))
 have he (ω:Fin K->aY L):
   (∏ j,aZ L R K (i j) (a j) ω)=
   ∏ j,if ω (k j)=lO L (i j) (a j) then (1:zP) else 0:=by
  apply abD rfl;intro j _;exact qy L R K (i j) (a j) (hk j) (hm j) ω
 simp only [he];simpa only [M7,ZU,Nat.cast_two] using h
lemma lX (R K:UZ) (i:ι) (hi:0< L i/\Odd (L i))
  (a:Me q) (ω:Fin K->aY L)
  (h:aZ L R K i a ω=1):
  ∃hk:FiniteField.chunk R a< K,∃z:Fd,
   (FiniteField.folded a:Fd)=aa L ((ω ⟨FiniteField.chunk R a,hk⟩).1.val:Fd) z i/\
   z∈c7 L ((ω ⟨FiniteField.chunk R a,hk⟩).1.val:Fd) i
    (FiniteField.chunk R a*R+1) ((FiniteField.chunk R a+1)*R):=by
 classical
 by_cases hk:FiniteField.chunk R a< K
 ·
  rw [g5 L R K i a hk] at h
  have hm:iG L R i a:=by
   by_contra hm
   simp [e5,hm] at h
  have o:ω ⟨FiniteField.chunk R a,hk⟩=lO L i a:=by
   by_contra o
   simp [e5,hm,o] at h
  have J:(((FiniteField.folded a:Fd)-(offset L i:Fd)-((L i:Fd)-1)/2:Fd):
    Me (period L))=(ω ⟨FiniteField.chunk R a,hk⟩).1:=
   (congrArg Prod.fst o).symm
  obtain ⟨z,t⟩:=(BZ L i _ _).mp J;refine ⟨hk,z,t,?_⟩;rw [n7 L _ i hi,<-t];exact hm
 ·
  simp [aZ,hk] at h
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:UZ} [NeZero q]
def i7 (b:Bool) (c:Fd):Me q:=if b then (c:Me q) else (-c:Me q)
lemma q8 (b:Bool) {c:Fd} (hc:0< c) (hq:2*c< q):
  (i7 (q:=q) b c).valMinAbs=if b then c else -c:=by
 cases b<;>simp only [i7,XD,Wv,Zr]
 ·
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by simp,by omega,by omega⟩
 ·
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨rfl,by omega,by omega⟩
lemma LQ (b:Bool) {c:Fd} (hc:0< c) (hq:2*c< q):
  (FiniteField.folded (i7 (q:=q) b c):Fd)=c:=by
 rw [FiniteField.folded,q8 b hc hq]
 cases b<;>simp [KO hc]
lemma OP (b:Bool) {c:Fd} (hc:0< c) (hq:2*c< q):
  decide (0< (i7 (q:=q) b c).valMinAbs)=b:=by
 rw [q8 b hc hq]
 cases b<;>simp [hc,hc.le]
omit [NeZero q] in
lemma kN (a:Me q):
  i7 (decide (0< a.valMinAbs)) (FiniteField.folded a:Fd)=a:=by
 by_cases h:0< a.valMinAbs
 ·
  simp [i7,FiniteField.folded,h,KO h]
 ·
  simp [i7,FiniteField.folded,h,
   aaJ (abg h)]
omit [NeZero q] in
lemma I7 {R k:UZ} (hR:0< R) (a:Me q)
  (cC:k*R+1<=FiniteField.folded a)
  (dU:FiniteField.folded a<=(k+1)*R):FiniteField.chunk R a=k:=by
 unfold FiniteField.chunk
 apply (Nat.div_eq_iff hR).mpr;rw [Nat.add_mul,Nat.one_mul] at dU
 constructor<;>omega
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
 (L:ι->UZ) [NeZero (period L)]
def mC (_R K:UZ) (i:ι) (ω:Fin K->aY L) (k:Fin K) (z:Fd):Me q:=
 i7 (ω k).2 (aa L ((ω k).1.val:Fd) z i)
omit [NeZero q] [NeZero (period L)] in
lemma tM {R K:UZ} {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) (k:Fin K) {z:Fd}
  (hz:z∈c7 L ((ω k).1.val:Fd) i (k.val*R+1) ((k.val+1)*R)):
  0< aa L ((ω k).1.val:Fd) z i/\
   2*aa L ((ω k).1.val:Fd) z i< q:=by
 have o:=B3 L _ i hi hz
 have J:=abP R (aac k.isLt)
 have t:((k.val+1:UZ):Fd)*R<=(K:Fd)*R:=by exact_mod_cast J
 push_cast at t
 have cp:(2:Fd)*K*R< q:=by exact_mod_cast hq
 constructor
 ·
  have O:(0:Fd)<=(k.val:Fd)*R:=U4 (aaE _) (aaE _)
  linarith only [o.1,O]
 ·
  nlinarith only [o.2,t,cp]
lemma jN {R K:UZ} {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) (k:Fin K) {z:Fd}
  (hz:z∈c7 L ((ω k).1.val:Fd) i (k.val*R+1) ((k.val+1)*R)):
  (FiniteField.folded (mC (q:=q) L R K i ω k z):Fd)=
   aa L ((ω k).1.val:Fd) z i:=by
 have o:=tM L hi hq ω k hz
 exact LQ _ o.1 o.2
lemma lP {R K:UZ} (hR:0< R) {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) (k:Fin K) {z:Fd}
  (hz:z∈c7 L ((ω k).1.val:Fd) i (k.val*R+1) ((k.val+1)*R)):
  FiniteField.chunk R (mC (q:=q) L R K i ω k z)=k.val:=by
 have hf:=jN L hi hq ω k hz
 have o:=B3 L _ i hi hz
 rw [<-hf] at o;apply I7 hR
 ·
  exact_mod_cast o.1
 ·
  exact_mod_cast o.2
theorem Eh {R K:UZ} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q)
  (ω:Fin K->aY L) (k:Fin K) {z:Fd}
  (hz:z∈c7 L ((ω k).1.val:Fd) i (k.val*R+1) ((k.val+1)*R)):
  aZ L R K i (mC (q:=q) L R K i ω k z) ω=1:=by
 classical
 let a:Me q:=mC L R K i ω k z
 have hf:(FiniteField.folded a:Fd)=aa L ((ω k).1.val:Fd) z i:=
  jN L hi hq ω k hz
 have o:FiniteField.chunk R a=k.val:=lP L hR hi hq ω k hz
 have J:FiniteField.chunk R a< K:=o.trans_lt k.isLt
 have t:(⟨FiniteField.chunk R a,J⟩:Fin K)=k:=abl o
 have hm:iG L R i a:=by
  unfold iG
  rw [o,hf];exact (n7 L _ i hi _ _ z).mp hz
 have ht:lO L i a=ω k:=by
  apply aaK
  ·
   change (((FiniteField.folded a:Fd) - (offset L i:Fd) - ((L i:Fd) - 1)/2:Fd):
    Me (period L))=(ω k).1
   rw [hf];exact (BZ L i (ω k).1 _).mpr ⟨z,rfl⟩
  ·
   have O:=tM L hi hq ω k hz
   exact OP _ O.1 O.2
 change aZ L R K i a ω=1;rw [qy L R K i a J hm,t,ht];simp
def cV (R K:UZ) (i:ι) (ω:Fin K->aY L):Finset (Me q):=
 Finset.univ.filter (λ a=>aZ L R K i a ω=1)
omit [NeZero (period L)] in
@[simp] lemma gT (R K:UZ) (i:ι) (ω:Fin K->aY L) (a:Me q):
  a∈cV L R K i ω↔aZ L R K i a ω=1:=by
 simp [cV]
abbrev wB (R K:UZ) (i:ι) (ω:Fin K->aY L):=
 (k:Fin K)× ↥(c7 L ((ω k).1.val:Fd) i (k.val*R+1) ((k.val+1)*R))
lemma Fe (s:Fd) (i:ι):Xi (λ z=>aa L s z i):=by
 intro z o h
 apply mul_right_cancel₀ (show (period L:Fd)≠ 0 by exact_mod_cast NeZero.ne (period L))
 dsimp [aa,start] at h;linarith only [h]
lemma D9 {R K:UZ} {i:ι} {a:Me q} (ω:Fin K->aY L)
  (hk:FiniteField.chunk R a< K) (h:aZ L R K i a ω=1):
  ω ⟨FiniteField.chunk R a,hk⟩=lO L i a:=by
 classical
 rw [g5 L R K i a hk] at h
 by_contra o
 simp [e5,o] at h
def sw (R K:UZ) (i:ι) (ω:Fin K->aY L)
  (p:wB L R K i ω):Me q:=mC L R K i ω p.1 p.2.val
lemma zG {R K:UZ} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q) (ω:Fin K->aY L):
  Xi (sw (q:=q) L R K i ω):=by
 rintro ⟨k,z⟩ ⟨l,t⟩ he
 have hk:=lP L hR hi hq ω k z.property
 have hl:=lP L hR hi hq ω l t.property
 have O:k=l:=abl (hk.symm.trans ((congrArg (FiniteField.chunk R) he).trans hl))
 cases O
 have hf:=jN L hi hq ω k z.property
 have cm:=jN L hi hq ω k t.property
 have o:aa L ((ω k).1.val:Fd) z.val i=aa L ((ω k).1.val:Fd) t.val i:=
  hf.symm.trans ((congrArg (λ a:Me q=>(FiniteField.folded a:Fd)) he).trans cm)
 have J:z=t:=aal (Fe L _ i o)
 cases J;rfl
lemma AQ {R K:UZ} {i:ι}
  (hi:0< L i/\Odd (L i)) (ω:Fin K->aY L) {a:Me q}
  (ha:a∈cV L R K i ω):
  ∃p:wB L R K i ω,sw L R K i ω p=a:=by
 have hp:=(gT L R K i ω a).mp ha
 obtain ⟨o,z,hf,J⟩:=lX L R K i hi a ω hp
 have O:=D9 L ω o hp
 refine ⟨⟨⟨FiniteField.chunk R a,o⟩,⟨z,J⟩⟩,?_⟩
 change i7 (ω ⟨FiniteField.chunk R a,o⟩).2
  (aa L ((ω ⟨FiniteField.chunk R a,o⟩).1.val:Fd) z i)=a
 rw [<-hf]
 have t:=congrArg acU O
 change (ω ⟨FiniteField.chunk R a,o⟩).2=decide (0< a.valMinAbs) at t;rw [t,kN]
theorem Mh {R K:UZ} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q) (ω:Fin K->aY L):
  (cV (q:=q) L R K i ω).card=
   ∑ k:Fin K,(c7 L ((ω k).1.val:Fd) i
    (k.val*R+1) ((k.val+1)*R)).card:=by
 classical
 let f:wB L R K i ω->↥(cV (q:=q) L R K i ω):=
  λ p=>⟨sw L R K i ω p,
   (gT L R K i ω _).mpr (Eh L hR hi hq ω p.1 p.2.property)⟩
 have hf:acz f:=by
  constructor
  ·
   intro p o he;exact zG L hR hi hq ω (congrArg Subtype.val he)
  ·
   intro a;obtain ⟨p,hp⟩:=AQ L hi ω a.property;exact ⟨p,aal hp⟩
 calc
  _=y9 ↥(cV (q:=q) L R K i ω):=(abH _).symm
  _=y9 (wB L R K i ω):=(ab4 (adp f hf)).symm
  _=∑ k:Fin K,y9 ↥(c7 L ((ω k).1.val:Fd) i
    (k.val*R+1) ((k.val+1)*R)):=Fintype.card_sigma
  _=_:=UG rfl (λ _ _=>abH _)
theorem zL {R K:UZ} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q) (ω:Fin K->aY L):
  (K:zP)*((R:zP)/period L - 2)<=(cV (q:=q) L R K i ω).card/\
   ((cV (q:=q) L R K i ω).card:zP)<=
    (K:zP)*((R:zP)/period L+1):=by
 have he (k:Fin K):=JN L ((ω k).1.val:Fd) i hi.1
  (k.val*R+1) ((k.val+1)*R) (by have h:=aaE R; nlinarith)
 simp only [Int.cast_mul,adk,Y8,Int.cast_one] at he
 have o (k:Fin K):
   (R:zP)/period L - 2<=((c7 L ((ω k).1.val:Fd) i
    (k.val*R+1) ((k.val+1)*R)).card:zP)/\
   ((c7 L ((ω k).1.val:Fd) i (k.val*R+1) ((k.val+1)*R)).card:zP)<=
    (R:zP)/period L+1:=by
  have h:=he k
  have hw:((k.val:zP)+1)*R - ((k.val:zP)*R+1)+1=R:=by ring
  rw [hw] at h;exact h
 rw [Mh L hR hi hq ω,adh];constructor
 ·
  have h:=S6 (λ k (_:k∈(Zt:Finset (Fin K)))=>(o k).1)
  simpa only [Xg,Xm,aaZ,Yd] using h
 ·
  have h:=S6 (λ k (_:k∈(Zt:Finset (Fin K)))=>(o k).2)
  simpa only [Xg,Xm,aaZ,Yd] using h
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.Matching
variable {E:Type*} [Fintype E] [U3 E]
def average (p:zP) (F:(E->Bool)->zP):zP:=
 ∑ b:E->Bool,Rounding.mass (λ _:E=>p) b*F b
def avoid (A:Finset E) (b:E->Bool):zP:=
 if∀e∈A,b e=false then 1 else 0
theorem average_const (p c:zP):average (E:=E) p (λ _=>c)=c:=by
 rw [average,<-Zu,Rounding.Xr,Zd]
theorem Ni (p:zP) (F G:(E->Bool)->zP):
  average p (λ b=>F b+G b)=average p F+average p G:=by
 simp only [average,abT,XL]
theorem rD (p:zP) (F G:(E->Bool)->zP):
  average p (λ b=>F b - G b)=average p F - average p G:=by
 simp only [average,abJ,Ww]
theorem jR (p c:zP) (F:(E->Bool)->zP):
  average p (λ b=>c*F b)=c*average p F:=by
 simp only [average,Nk];apply UG rfl;intro b _;ring
theorem xB {K:Type*} [Fintype K] (p:zP) (F:K->(E->Bool)->zP):
  average p (λ b=>∑ i,F i b)=∑ i,average p (F i):=by
 simp only [average,Nk];rw [aai]
theorem kV {p:zP} (hp:0<=p) (bw:p<=1)
  {F G:(E->Bool)->zP} (hFG:∀b,F b<=G b):average p F<=average p G:=
 S6 λ b _=>EH (hFG b)
  (Rounding.SX (λ _=>hp) (λ _=>bw) b)
theorem W8 (p:zP) (f:E->Bool->zP):
  average p (λ b=>∏ e,f e (b e))=
   ∏ e,∑ c:Bool,Rounding.weight p c*f e c:=by
 rw [average,abG];apply UG rfl;intro b _;simp only [Rounding.XS,ZO]
theorem Wq (A:Finset E) (b:E->Bool):
  avoid A b=∏ e,if e∈A then (if b e=false then (1:zP) else 0) else 1:=by
 rw [Fintype.prod_ite_mem,Finset.prod_boole]
 by_cases h:∀e∈A,b e=false<;>simp [avoid,h]
theorem UC (e:E) (b:E->Bool):
  avoid {e} b=if b e=false then 1 else 0:=by
 cases h:b e<;>simp [avoid,h]
theorem Ym (A B:Finset E) (b:E->Bool):
  avoid A b*avoid B b=avoid (A∪B) b:=by
 have h:(∀e∈A∪B,b e=false)↔
   (∀e∈A,b e=false)/\(∀e∈B,b e=false):=by
  simp only [Finset.mem_union,or_imp,forall_and]
 unfold avoid
 simp only [h]
 split_ifs<;>simp_all
theorem m6 (p:zP) (A:Finset E):
  average p (avoid A)=(1 - p)^A.card:=by
 have h:avoid A=λ b=>
   ∏ e,if e∈A then (if b e=false then (1:zP) else 0) else 1:=
  funext (Wq A)
 rw [h,W8 p (λ e c=>if e∈A then (if c=false then (1:zP) else 0) else 1)]
 calc
  (∏ e,∑ c:Bool,Rounding.weight p c*
   (if e∈A then (if c=false then (1:zP) else 0) else 1))=
    ∏ e,if e∈A then 1 - p else 1:=by
   apply abD rfl;intro e _
   by_cases he:e∈A<;>simp [he,Rounding.weight_apply]
  _=(1 - p)^A.card:=by rw [Fintype.prod_ite_mem]; simp
theorem Dk (p:zP) (A B:Finset E):
  average p (λ b=>avoid A b*avoid B b)=(1 - p)^(A∪B).card:=by
 simp only [Ym,m6]
theorem nS (p:zP) (A B:Finset E):
  (1 - p)^(A∪B).card - (1 - p)^A.card*(1 - p)^B.card=
   (1 - p)^(A∪B).card*(1 - (1 - p)^(A∩B).card):=by
 have h:(1 - p)^A.card*(1 - p)^B.card=
   (1 - p)^(A∪B).card*(1 - p)^(A∩B).card:=by
  rw [<-pow_add,<-pow_add,adn]
 rw [h];ring
theorem Fn {p:zP} (hp:0<=p) (bw:p<=1)
    (A B:Finset E):
    (1 - p)^(A∪B).card - (1 - p)^A.card*(1 - p)^B.card<=
      p*(A∩B).card:=by
  rw [nS]
  have hq:0<=1 - p:=by linarith
  have o:1 - p<=1:=by linarith
  have J:=one_add_mul_le_pow (by linarith: -2<= -p) (A∩B).card
  have t:1 - (1 - p)^(A∩B).card<=p*(A∩B).card:=by
    simpa only [sub_eq_add_neg,ac6,neg_add_rev] using (by linarith:
      1 - (1+ -p)^(A∩B).card<=p*(A∩B).card)
  calc
    _<=1 - (1 - p)^(A∩B).card:=by
      exact ZL (sub_nonneg.mpr (Z1 hq o))
        (Z1 hq o)
    _<=_:=t
theorem Mr (p:zP) (F G:(E->Bool)->zP):
  average p (λ b=>(F b - average p F)*(G b - average p G))=
   average p (λ b=>F b*G b) - average p F*average p G:=by
 have h:(λ b=>(F b - average p F)*(G b - average p G))=
   (λ b=>((F b*G b - average p G*F b) - average p F*G b)+
    average p F*average p G):=by funext b; ring
 rw [h,Ni,rD,rD,jR,
  jR,average_const]
 ring
theorem variance_sum {K:Type*} [Fintype K] (p:zP) (F:K->(E->Bool)->zP):
  average p (λ b=>((∑ i,F i b) - ∑ i,average p (F i))^2)=
   ∑ i,∑ j,(average p (λ b=>F i b*F j b) - average p (F i)*average p (F j)):=by
 have h:(λ b=>((∑ i,F i b) - ∑ i,average p (F i))^2)=
   (λ b=>∑ i,∑ j,(F i b - average p (F i))*(F j b - average p (F j))):=by
  funext b;rw [<-Ww,abt,Zu];simp only [Nk]
 rw [h,xB];apply UG rfl;intro i _;rw [xB];simp only [Mr]
theorem K5 {K:Type*} [Fintype K]
  {p:zP} (hp:0<=p) (bw:p<=1) (A:K->Finset E):
  average p (λ b=>((∑ i,avoid (A i) b) - ∑ i,(1 - p)^(A i).card)^2)<=
   p*∑ i,∑ j,((A i∩A j).card:zP):=by
 have h:=variance_sum p (λ i=>avoid (A i))
 simp only [m6,Dk] at h;rw [h,Nk];apply S6;intro i _;rw [Nk]
 exact S6 λ j _=>Fn hp bw (A i) (A j)
def multiplicity {K:Type*} [Fintype K] (A:K->Finset E) (e:E):UZ:=
 (Finset.univ.filter λ i=>e∈A i).card
theorem uq (A:Finset E):
  (A.card:zP)=∑ e:E,if e∈A then 1 else 0:=by
 simp
theorem gY {K:Type*} [Fintype K] (A:K->Finset E) (e:E):
  (multiplicity A e:zP)=∑ i:K,if e∈A i then 1 else 0:=by
 simp [multiplicity]
theorem Ru {K:Type*} [Fintype K] (A:K->Finset E):
  (∑ e:E,(multiplicity A e:zP))=∑ i:K,((A i).card:zP):=by
 simp only [gY,uq];rw [aai]
theorem zW (A B:Finset E):
  ((A∩B).card:zP)=
   ∑ e:E,(if e∈A then (1:zP) else 0)*(if e∈B then 1 else 0):=by
 rw [uq];apply UG rfl;intro e _
 by_cases o:e∈A<;>by_cases t:e∈B<;>simp [o,t]
theorem nC {K:Type*} [Fintype K]
  (A:K->Finset E):
  (∑ i:K,∑ j:K,((A i∩A j).card:zP))=
   ∑ e:E,(multiplicity A e:zP)^2:=by
 simp only [zW,gY]
 calc
  (∑ i:K,∑ j:K,∑ e:E,
   (if e∈A i then (1:zP) else 0)*(if e∈A j then 1 else 0))=
    ∑ i:K,∑ e:E,∑ j:K,
     (if e∈A i then (1:zP) else 0)*(if e∈A j then 1 else 0):=by
   apply UG rfl;intro i _;rw [aai]
  _=∑ e:E,∑ i:K,∑ j:K,
    (if e∈A i then (1:zP) else 0)*(if e∈A j then 1 else 0):=by
   rw [aai]
  _=_:=by
   apply UG rfl;intro e _;rw [abt,Zu];simp only [Nk]
theorem o7 {K:Type*} [Fintype K]
  (A:K->Finset E) {M:zP} (hM:∀e,(multiplicity A e:zP)<=M):
  (∑ i:K,∑ j:K,((A i∩A j).card:zP))<=
   M*∑ i:K,((A i).card:zP):=by
 rw [nC]
 calc
  (∑ e:E,(multiplicity A e:zP)^2)<=
    ∑ e:E,M*(multiplicity A e:zP):=by
   apply S6;intro e _
   have h:=sW (hM e) (VO (multiplicity A e))
   simpa only [abt] using h
  _=_:=by rw [<-Nk,Ru]
theorem jM {K:Type*} [Fintype K]
  {p:zP} (hp:0<=p) (bw:p<=1) (A:K->Finset E)
  {M:zP} (hM:∀e,(multiplicity A e:zP)<=M):
  average p (λ b=>((∑ i,avoid (A i) b) - ∑ i,(1 - p)^(A i).card)^2)<=
   p*M*∑ i:K,((A i).card:zP):=by
 refine (K5 hp bw A).trans ?_
 have h:=EH (o7 A hM) hp
 simpa only [Wr] using h
theorem jA {K:Type*} [Fintype K]
  {p:zP} (hp:0<=p) (bw:p<=1) (A:K->Finset E)
  {M D:zP} (hM0:0<=M) (hM:∀e,(multiplicity A e:zP)<=M)
  (hD:∀i,((A i).card:zP)<=D):
  average p (λ b=>((∑ i,avoid (A i) b) - ∑ i,(1 - p)^(A i).card)^2)<=
   p*M*y9 K*D:=by
 refine (jM hp bw A hM).trans ?_
 have o:(∑ i:K,((A i).card:zP))<=y9 K*D:=by
  simpa only [Xg,Xm,Yd] using
   (S6 λ i (_:i∈(Zt:Finset K))=>hD i)
 have h:=EH o (U4 hp hM0)
 simpa only [Wr] using h
theorem Ri {p:zP} (hp:0<=p) (bw:p<=1)
  (F:(E->Bool)->zP) (hF:∀b,0<=F b) (t:zP):
  t*average p (λ b=>if t<=F b then 1 else 0)<=average p F:=by
 rw [<-jR];apply kV hp bw;intro b
 by_cases h:t<=F b<;>simp [h,hF b]
theorem yQ {p:zP} (hp:0<=p) (bw:p<=1)
  (F:(E->Bool)->zP) (c:zP) {t:zP} (ht:0<=t):
  t^2*average p (λ b=>if t<= |F b - c| then 1 else 0)<=
   average p (λ b=>(F b - c)^2):=by
 rw [<-jR];apply kV hp bw;intro b
 by_cases h:t<= |F b - c|
 ·
  simp only [h,↓reduceIte,Yp]
  have o:=mul_self_le_mul_self ht h
  simpa only [<-abt,sq_abs] using o
 ·
  simp only [h,↓reduceIte,mul_zero];exact X7 _
theorem tA {K:Type*} [Fintype K]
  {p:zP} (hp:0<=p) (bw:p<=1)
  (Bad:K->(E->Bool)->Prop) [∀i,DecidablePred (Bad i)]
  (hBad:(∑ i,average p (λ b=>if Bad i b then 1 else 0))< 1):
  ∃b:E->Bool,∀i,¬Bad i b:=by
 classical
 by_contra h
 push Not at h
 have o:∀b:E->Bool,(1:zP)<=∑ i:K,if Bad i b then 1 else 0:=by
  intro b;obtain ⟨i,hi⟩:=h b
  have J:(if Bad i b then (1:zP) else 0)<=∑ j:K,if Bad j b then 1 else 0:=
   Yz (f:=λ j=>if Bad j b then (1:zP) else 0)
    (λ j _=>by split_ifs<;>norm_num) (Kq i)
  simpa only [hi,↓reduceIte] using J
 have t:=kV hp bw o
 rw [average_const,xB] at t;linarith
end aR.Matching
noncomputable section
open scoped BigOperators
namespace aR.Packing
variable {V E:Type*} [U3 V] [U3 E]
def IsMatching (ab:E->Finset V) (S:Finset E):Prop:=
 (S:Set E).PairwiseDisjoint ab
def conflicts (ab:E->Finset V) (S:Finset E) (e:E):Finset E:=
 S.filter λ f=>f ≠ e/\¬VZ (ab e) (ab f)
def isolated (ab:E->Finset V) (S:Finset E):Finset E:=
 S.filter λ e=>∀f∈S,e ≠ f->VZ (ab e) (ab f)
def dD (ab:E->Finset V) (S:Finset E):UZ:=
 ∑ e∈S,(conflicts ab S e).card
theorem yJ (ab:E->Finset V) (S:Finset E):isolated ab S ⊆ S:=
 aaW _ _
theorem y6 (ab:E->Finset V) (S:Finset E):
  IsMatching ab (isolated ab S):=by
 intro e he f hf o;exact (Finset.mem_filter.mp he).2 f (yJ ab S hf) o
theorem qN (ab:E->Finset V) (S:Finset E)
  {e:E} (he:e∈S) (a6:e∉isolated ab S):(conflicts ab S e).Nonempty:=by
 have h:¬∀f∈S,e ≠ f->VZ (ab e) (ab f):=by
  intro h;exact a6 (Finset.mem_filter.mpr ⟨he,h⟩)
 push Not at h
 obtain ⟨f,hf,a6,o⟩:=h;exact ⟨f,Finset.mem_filter.mpr ⟨hf,a6.symm,o⟩⟩
theorem kG (ab:E->Finset V) (S:Finset E):
  (S\isolated ab S).card<=dD ab S:=by
 calc
  (S\isolated ab S).card=∑ _e∈S\isolated ab S,1:=by simp
  _<=∑ e∈S\isolated ab S,(conflicts ab S e).card:=by
   apply S6;intro e he;obtain ⟨t,o⟩:=Finset.mem_sdiff.mp he;exact Finset.card_pos.mpr (qN ab S t o)
  _<=∑ e∈S,(conflicts ab S e).card:=
   aa0 YS (λ _ _ _=>Nat.zero_le _)
  _=_:=rfl
theorem NY {ab:E->Finset V} {S:Finset E}
  (hS:IsMatching ab S) {r:UZ} (hr:∀e∈S,(ab e).card=r):
  (S.biUnion ab).card=S.card*r:=by
 rw [Finset.card_biUnion hS]
 calc
  (∑ e∈S,(ab e).card)=∑ _e∈S,r:=UG rfl hr
  _=_:=by simp
theorem V5 (ab:E->Finset V) (S:Finset E):
  S.biUnion ab\(isolated ab S).biUnion ab ⊆ (S\isolated ab S).biUnion ab:=by
 intro v O;obtain ⟨J,t⟩:=Finset.mem_sdiff.mp O;obtain ⟨e,he,o⟩:=Finset.mem_biUnion.mp J
 have it:e∉isolated ab S:=by
  intro h;exact t (Finset.mem_biUnion.mpr ⟨e,h,o⟩)
 exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,it⟩,o⟩
theorem Mz {ab:E->Finset V} (S:Finset E) {r:UZ}
  (hr:∀e∈S,(ab e).card<=r):
  (S.biUnion ab\(isolated ab S).biUnion ab).card<=r*dD ab S:=by
 calc
  _<=((S\isolated ab S).biUnion ab).card:=K6 (V5 ab S)
  _<=∑ e∈S\isolated ab S,(ab e).card:=Zk
  _<=∑ _e∈S\isolated ab S,r:=
   S6 λ e he=>hr e (Finset.mem_sdiff.mp he).1
  _=r*(S\isolated ab S).card:=by simp [adf]
  _<=_:=Nat.mul_le_mul_left r (kG ab S)
section RandomSelection
variable [Fintype E]
def present (e:E) (b:E->Bool):zP:=if b e=true then 1 else 0
theorem kZ (e:E) (b:E->Bool):
  present e b=1 - Matching.avoid {e} b:=by
 rw [Matching.UC]
 cases h:b e<;>simp [present,h]
theorem zB (p:zP) {e f:E} (fR:e ≠ f):
  Matching.average p (λ b=>present e b*present f b)=p^2:=by
 have h:(λ b=>present e b*present f b)=λ b=>
   ((1 - Matching.avoid {e} b) - Matching.avoid {f} b)+
    Matching.avoid {e} b*Matching.avoid {f} b:=by
  funext b;rw [kZ,kZ];ring
 rw [h,Matching.Ni,Matching.rD,Matching.rD,
  Matching.average_const,Matching.m6,Matching.m6,
  Matching.Dk]
 simp [fR];ring
theorem kR (ab:E->Finset V) (S:Finset E):
  (dD ab S:zP)=
   ∑ e∈S,∑ f∈S,if f ≠ e/\¬VZ (ab e) (ab f) then 1 else 0:=by
 simp [dD,conflicts]
end RandomSelection
end aR.Packing
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E ι:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [Fintype ι] [U3 K] [U3 E] [U3 ι]
def cW (aB:ι->E→ₗ[K] K) (y:E):Finset (ι × K):=
 Finset.univ.image λ i=>(i,aB i y)
@[simp] lemma f5 (aB:ι->E→ₗ[K] K) (y:E) (i:ι) (a:K):
  (i,a)∈cW aB y↔aB i y=a:=by
 simp [cW]
lemma Ol (aB:ι->E→ₗ[K] K) (y:E):
  (cW aB y).card=y9 ι:=by
 rw [cW,Y9]
 ·
  exact Xm
 ·
  intro i j h;exact congrArg Prod.fst h
def i6 (aB:ι->E→ₗ[K] K) (C:ι->Finset K):Finset E:=
 Finset.univ.filter λ y=>∀i,aB i y∈C i
def je (C:ι->Finset K):Finset (ι × K):=
 Finset.univ.biUnion λ i=>(C i).image λ a=>(i,a)
@[simp] lemma Bv (C:ι->Finset K) (i:ι) (a:K):
  (i,a)∈je C↔a∈C i:=by simp [je]
lemma KQ {aB:ι->E→ₗ[K] K} {C:ι->Finset K}
  {y:E} (hy:y∈i6 aB C):cW aB y ⊆ je C:=by
 intro v o;rcases v with ⟨i,a⟩
 have h:=(Finset.mem_filter.mp hy).2 i
 rw [(f5 aB y i a).mp o] at h;exact (Bv C i a).mpr h
lemma zA (C:ι->Finset K):
  (je C).card=∑ i,(C i).card:=by
 rw [je,Finset.card_biUnion]
 ·
  apply UG rfl;intro i _
  exact Y9 _ (λ a b h=>(Prod.mk.inj h).2)
 ·
  intro i _ j _ t;apply Finset.disjoint_left.mpr;intro v o hw;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp o;obtain ⟨b,_,h⟩:=Finset.mem_image.mp hw;exact t (congrArg Prod.fst h).symm
lemma I8 (C:ι->Finset K):
  (je C).card<=y9 ι*y9 K:=by
 rw [zA]
 calc
  (∑ i,(C i).card)<=∑ _i:ι,y9 K:=
   S6 (λ i _=>Finset.card_le_univ _)
  _=_:=by simp
lemma L9 (aB:ι->E→ₗ[K] K) (C:ι->Finset K) (i:ι)
  {a:K} (ha:a∈C i):
  (i6 aB C).filter (λ y=>(i,a)∈cW aB y)=
   (fiber (aB i) a).filter (λ y=>∀j,j ≠ i->aB j y∈C j):=by
 ext y
 simp only [ZD,i6,Kq,ac5,
  f5,mem_fiber]
 constructor
 ·
  rintro ⟨h,o⟩
  exact ⟨o,λ j _=>h j⟩
 ·
  rintro ⟨o,h⟩
  refine ⟨λ j=>?_,o⟩
  by_cases hj:j=i
  ·
   subst j;simpa only [o] using ha
  ·
   exact h j hj
lemma wO (aB:ι->E→ₗ[K] K)
  (a6:∀i,aB i ≠ 0)
  (bP:XO (λ i j=>∀c:K,aB j ≠ c • aB i))
  (S:Finset E) (u v:ι × K) (huv:u ≠ v):
  ((S.filter (λ y=>u∈cW aB y/\v∈cW aB y)).card:zP)<=
   (y9 E:zP)/(y9 K:zP)^2:=by
 rcases u with ⟨i,a⟩;rcases v with ⟨j,b⟩
 by_cases aM:i=j
 ·
  subst j
  have he:S.filter (λ y=>(i,a)∈cW aB y/\(i,b)∈cW aB y)=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro y O;obtain ⟨_,t,J⟩:=Finset.mem_filter.mp O
   have h:=((f5 aB y i a).mp t).symm.trans ((f5 aB y i b).mp J)
   exact huv (congrArg (Prod.mk i) h)
  rw [he,ZE,ZJ];positivity
 ·
  have hc:(S.filter (λ y=>(i,a)∈cW aB y/\
    (j,b)∈cW aB y)).card<=
    y9 {y:E//aB i y=a/\aB j y=b}:=by
   rw [abQ];apply K6;intro y O;obtain ⟨_,t,J⟩:=Finset.mem_filter.mp O
   exact Finset.mem_filter.mpr ⟨Kq _,
    (f5 aB y i a).mp t,(f5 aB y j b).mp J⟩
  have he:=lQ (a6 i) (bP aM) a b
  have hq:(0:zP)< y9 K:=by exact_mod_cast YH (α:=K)
  apply (XF (aax hq)).mpr
  have o:(y9 E:zP)=(y9 K:zP)^2*
    (y9 {y:E//aB i y=a/\aB j y=b}:zP):=by exact_mod_cast he
  have aa:((S.filter (λ y=>(i,a)∈cW aB y/\
    (j,b)∈cW aB y)).card:zP)<=
    (y9 {y:E//aB i y=a/\aB j y=b}:zP):=by exact_mod_cast hc
  nlinarith only [o,sW aa (X7 (y9 K:zP))]
lemma K3 {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f):(y9 K)^2<=y9 E:=by
 obtain ⟨x,J⟩:=Jq hf bQ (0,0)
 have t:f x=0/\g x=0:=by
  simpa only [LinearMap.prod_apply,Function.prod_apply,Prod.mk.injEq] using J
 let _:Nonempty {y:E//f y=0/\g y=0}:=⟨⟨x,t⟩⟩
 have o:=YH (α:={y:E//f y=0/\g y=0})
 rw [lQ hf bQ 0 0];exact Nat.le_mul_of_pos_right _ o
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:UZ} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (Me q) E] [Fintype E] [U3 E]
 {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->UZ) [NeZero (period L)]
def f6 (R K:UZ) (f:ι->E→ₗ[Me q] Me q)
  (i:ι) (a:Me q) (ω:Fin K->aY L):zP:=
 aD.mean (λ x:{y:E//f i y=a}=>
  ∏ j:{j:ι//j ≠ i},aZ L R K j.val (f j.val x.val) ω)
def c8 (R K:UZ) (f:ι->E→ₗ[Me q] Me q)
  (t:zP) (ω:Fin K->aY L):Finset (ι × Me q):=by
 classical
 exact (FiniteField.je (λ i=>cV L R K i ω)).filter
  (λ v=>t<= |f6 L R K f v.1 v.2 ω -
   (1/(2*(period L:zP)))^(y9 ι - 1)|)
@[simp] lemma jt (R K:UZ) (f:ι->E→ₗ[Me q] Me q)
  (t:zP) (ω:Fin K->aY L) (i:ι) (a:Me q):
  (i,a)∈c8 L R K f t ω↔aZ L R K i a ω=1/\
   t<= |f6 L R K f i a ω -
    (1/(2*(period L:zP)))^(y9 ι - 1)| :=by
 simp [c8,FiniteField.je,cV]
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [U3 V] [U3 E]
def incident (ab:E->Finset V) (S:Finset E) (v:V):Finset E:=
 S.filter λ e=>v∈ab e
def aO (ab:E->Finset V) (S:Finset E) (v:V) (e:E):
  Finset E:=(ab e).biUnion (incident ab S)\incident ab S v
def d5 (S:Finset E) (b:E->Bool):Finset E:=
 S.filter λ e=>b e=true
def survivors (ab:E->Finset V) (W:Finset V) (S:Finset E) (b:E->Bool):
  Finset V:=W\(d5 S b).biUnion ab
def aV (ab:E->Finset V) (S:Finset E) (W:Finset V):Finset E:=
 S.filter λ e=>ab e ⊆ W
def jZ [Fintype E] (ab:E->Finset V) (S:Finset E) (v:V) (b:E->Bool):zP:=
 ∑ e∈incident ab S v,Matching.avoid (aO ab S v e) b
def iF (ab:E->Finset V) (S:Finset E) (v:V) (p:zP):zP:=
 ∑ e∈incident ab S v,(1 - p)^(aO ab S v e).card
omit [U3 E] in
lemma gQ (ab:E->Finset V) (S:Finset E) (v:V) (e:E):
  e∈incident ab S v↔e∈S/\v∈ab e:=ZD
omit [U3 E] in
lemma mD (ab:E->Finset V) (S:Finset E) (v:V):
  incident ab S v ⊆ S:=aaW _ _
omit [U3 E] in
lemma Ec (ab:E->Finset V) {S S':Finset E} (h:S' ⊆ S) (v:V):
  incident ab S' v ⊆ incident ab S v:=Finset.filter_subset_filter _ h
lemma zH (ab:E->Finset V) (S:Finset E) (v:V) (e:E):
  aO ab S v e ⊆ S:=by
 intro g o;obtain ⟨u,_,t⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp o).1;exact mD ab S u t
lemma rH (ab:E->Finset V) (S:Finset E)
  (v:V) (e:E) {g:E} (hg:g∈aO ab S v e):
  g∉incident ab S v:=(Finset.mem_sdiff.mp hg).2
lemma xP {ab:E->Finset V} {S:Finset E}
  {v:V} {e:E} {r:UZ} {D:zP} (hr:(ab e).card<=r)
  (hD:∀u∈ab e,((incident ab S u).card:zP)<=D) (bb:0<=D):
  ((aO ab S v e).card:zP)<=r*D:=by
 have o:(aO ab S v e).card<=
   ∑ u∈ab e,(incident ab S u).card:=
  (K6 YS).trans Zk
 calc
  _<=∑ u∈ab e,((incident ab S u).card:zP):=by exact_mod_cast o
  _<=∑ _u∈ab e,D:=S6 hD
  _=(ab e).card*D:=by simp
  _<=_:=sW (by exact_mod_cast hr) bb
lemma Gv (ab:E->Finset V) (S:Finset E) (v:V) (g:E):
  (incident ab S v).filter (λ e=>g∈aO ab S v e)⊆
   (ab g).biUnion (λ u=>incident ab S v∩incident ab S u):=by
 intro e he;obtain ⟨O,J⟩:=Finset.mem_filter.mp he;obtain ⟨u,eg,t⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp J).1
 have o:=(gQ ab S u g).mp t
 exact Finset.mem_biUnion.mpr ⟨u,o.2,
  Finset.mem_inter.mpr ⟨O,(gQ ab S u e).mpr
   ⟨mD ab S v O,eg⟩⟩⟩
lemma Ek {ab:E->Finset V} {S:Finset E}
  {v:V} {g:E} {r:UZ} {Λ:zP} (bd:0<=Λ)
  (hr:∀e∈S,(ab e).card<=r)
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:zP)<=Λ):
  (((incident ab S v).filter
   (λ e=>g∈aO ab S v e)).card:zP)<=r*Λ:=by
 by_cases J:g∈incident ab S v
 ·
  have he:(incident ab S v).filter
    (λ e=>g∈aO ab S v e)=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro e he;exact rH ab S v e (Finset.mem_filter.mp he).2 J
  rw [he,ZE,ZJ];positivity
 by_cases o:g∈S
 ·
  have t:v∉ab g:=by
   intro t;exact J ((gQ ab S v g).mpr ⟨o,t⟩)
  have hc:(((incident ab S v).filter
    (λ e=>g∈aO ab S v e)).card:zP)<=
    ∑ u∈ab g,((incident ab S v∩incident ab S u).card:zP):=by
   exact_mod_cast (K6 (Gv ab S v g)).trans
    Zk
  calc
   _<=∑ u∈ab g,((incident ab S v∩incident ab S u).card:zP):=hc
   _<=∑ _u∈ab g,Λ:=by
    apply S6;intro u O
    exact ap u (λ h=>t (h.symm ▸ O))
   _=(ab g).card*Λ:=by simp
   _<=_:=sW (by exact_mod_cast hr g o) bd
 ·
  have he:(incident ab S v).filter
    (λ e=>g∈aO ab S v e)=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro e he;exact o (zH ab S v e (Finset.mem_filter.mp he).2)
  rw [he,ZE,ZJ];positivity
omit [U3 E] in
lemma v7 (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (b:E->Bool) (v:V):
  v∈survivors ab W S b↔v∈W/\∀e∈incident ab S v,b e=false:=by
 constructor
 ·
  intro O;obtain ⟨J,eP⟩:=Finset.mem_sdiff.mp O;refine ⟨J,?_⟩;intro e he;obtain ⟨fx,t⟩:=(gQ ab S v e).mp he;cases h:b e
  ·
   rfl
  ·
   exact aaz (eP (Finset.mem_biUnion.mpr
    ⟨e,Finset.mem_filter.mpr ⟨fx,h⟩,t⟩))
 ·
  rintro ⟨J,O⟩;apply Finset.mem_sdiff.mpr;refine ⟨J,?_⟩;intro h;obtain ⟨e,he,t⟩:=Finset.mem_biUnion.mp h;obtain ⟨fx,o⟩:=Finset.mem_filter.mp he
  have fR:=O e ((gQ ab S v e).mpr ⟨fx,t⟩)
  simp only [o,Bool.true_eq_false] at fR
lemma QX {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {b:E->Bool} {v:V} {e:E} (hv:v∈survivors ab W S b)
  (heW:ab e ⊆ W):
  ab e ⊆ survivors ab W S b↔
   ∀g∈aO ab S v e,b g=false:=by
 constructor
 ·
  intro he g O;obtain ⟨u,t,o⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp O).1;exact ((v7 ab W S b u).mp (he t)).2 g o
 ·
  intro he u t;apply (v7 ab W S b u).mpr;refine ⟨heW t,?_⟩;intro g o
  by_cases J:g∈incident ab S v
  ·
   exact ((v7 ab W S b v).mp hv).2 g J
  ·
   exact he g (Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨u,t,o⟩,J⟩)
lemma OV [Fintype E] {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {b:E->Bool} {v:V} (ah:∀e∈S,ab e ⊆ W)
  (hv:v∈survivors ab W S b):
  ((incident ab (aV ab S (survivors ab W S b)) v).card:zP)=
   jZ ab S v b:=by
 have o:incident ab (aV ab S (survivors ab W S b)) v=
   (incident ab S v).filter (λ e=>ab e ⊆ survivors ab W S b):=by
  ext e;simp only [incident,aV,ZD];tauto
 rw [o]
 calc
  _=∑ e∈incident ab S v,
    if ab e ⊆ survivors ab W S b then (1:zP) else 0:=by simp
  _=jZ ab S v b:=by
   apply UG rfl;intro e he
   simp only [QX hv (ah e (mD ab S v he)),
    Matching.avoid]
section Averages
variable [Fintype E]
lemma Dq {ab:E->Finset V} {S:Finset E}
  {v:V} {r:UZ} {Λ:zP} (bd:0<=Λ)
  (hr:∀e∈S,(ab e).card<=r)
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:zP)<=Λ)
  (g:E):
  (Matching.multiplicity
   (λ e:incident ab S v=>aO ab S v e) g:zP)<=r*Λ:=by
 rw [Matching.gY]
 have o:(∑ e:incident ab S v,
   if g∈aO ab S v e then (1:zP) else 0)=
   ∑ e∈incident ab S v,
    if g∈aO ab S v e then (1:zP) else 0:=
  Zm (incident ab S v)
   (λ e:E=>if g∈aO ab S v e then (1:zP) else 0)
 rw [o]
 have he:(∑ e∈incident ab S v,
   if g∈aO ab S v e then (1:zP) else 0)=
   (((incident ab S v).filter
    (λ e=>g∈aO ab S v e)).card:zP):=by simp
 rw [he];exact Ek bd hr ap
theorem Lj {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {v:V} {r:UZ} {D Λ p:zP}
  (ah:∀e∈S,ab e ⊆ W) (hv:v∈W)
  (hr:∀e∈S,(ab e).card<=r) (bb:0<=D) (bd:0<=Λ)
  (hD:∀u∈W,((incident ab S u).card:zP)<=D)
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:zP)<=Λ)
  (hp:0<=p) (ax:p<=1):
  Matching.average p (λ b=>(jZ ab S v b - iF ab S v p)^2)<=
   p*(r:zP)^2*Λ*D^2:=by
 have h:=Matching.jA hp ax
  (λ e:incident ab S v=>aO ab S v e)
  (by positivity:0<=(r:zP)*Λ)
  (Dq bd hr ap)
  (λ e=>xP (v:=v)
   (hr e (mD ab S v e.property))
   (λ u J=>hD u (ah e (mD ab S v e.property) J)) bb)
 have o (b:E->Bool):(∑ e:incident ab S v,
   Matching.avoid (aO ab S v e) b)=jZ ab S v b:=
  Zm (incident ab S v)
   (λ e:E=>Matching.avoid (aO ab S v e) b)
 have t:(∑ e:incident ab S v,
   (1 - p)^(aO ab S v e).card)=iF ab S v p:=
  Zm (incident ab S v)
   (λ e:E=>(1 - p)^(aO ab S v e).card)
 simp only [o,t,abH] at h;refine h.trans ?_
 have O:=EH (hD v hv)
  (by positivity:0<=p*((r:zP)*Λ)*((r:zP)*D))
 convert O using 1<;>ring
end Averages
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [U3 V] [U3 E]
omit [U3 E] in
lemma kC (ab:E->Finset V) (S:Finset E) (W:Finset V):
  aV ab S W ⊆ S:=aaW _ _
omit [U3 E] in
lemma kD (ab:E->Finset V) (S:Finset E) (W:Finset V)
  {e:E} (he:e∈aV ab S W):ab e ⊆ W:=
 (Finset.mem_filter.mp he).2
lemma e6 (ab:E->Finset V) (S:Finset E) (W:Finset V) (v:V):
  incident ab (aV ab S W) v ⊆ incident ab S v:=
 Ec ab (kC ab S W) v
lemma LD {ab:E->Finset V} {S:Finset E} {W W':Finset V}
  (ah:∀e∈S,ab e ⊆ W) (v:V):
  incident ab S v\incident ab (aV ab S W') v ⊆
   (W\W').biUnion (λ u=>incident ab S v∩incident ab S u):=by
 intro e he;obtain ⟨iI,o⟩:=Finset.mem_sdiff.mp he;obtain ⟨O,J⟩:=(gQ ab S v e).mp iI
 have hn:¬ab e ⊆ W':=by
  intro h
  exact o ((gQ ab (aV ab S W') v e).mpr
   ⟨Finset.mem_filter.mpr ⟨O,h⟩,J⟩)
 obtain ⟨u,eg,t⟩:=Finset.not_subset.mp hn
 exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_sdiff.mpr ⟨ah e O eg,t⟩,
  Finset.mem_inter.mpr ⟨iI,(gQ ab S u e).mpr ⟨O,eg⟩⟩⟩
theorem w6 {ab:E->Finset V} {S:Finset E} {W W':Finset V}
  {v:V} {Λ:zP} (ah:∀e∈S,ab e ⊆ W) (hv:v∈W')
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:zP)<=Λ):
  ((incident ab S v).card:zP) - (W\W').card*Λ<=
   (incident ab (aV ab S W') v).card:=by
 have o:((incident ab S v\incident ab (aV ab S W') v).card:zP)<=
   (W\W').card*Λ:=by
  calc
   _<=∑ u∈W\W',((incident ab S v∩incident ab S u).card:zP):=by
    exact_mod_cast (K6 (LD ah v)).trans
     Zk
   _<=∑ _u∈W\W',Λ:=by
    apply S6;intro u t
    exact ap u (λ h=>(Finset.mem_sdiff.mp t).2 (h ▸ hv))
   _=_:=by simp
 have J:((incident ab S v\incident ab (aV ab S W') v).card:zP)+
   (incident ab (aV ab S W') v).card=(incident ab S v).card:=by
  exact_mod_cast acA (e6 ab S W' v)
 linarith
lemma Aw {I A:Type*} [U3 I] [U3 A]
  (s:Finset I) (f:I->Finset A) {Λ:zP} (bd:0<=Λ)
  (eI:∀i∈s,∀j∈s,i ≠ j->((f i∩f j).card:zP)<=Λ):
  (∑ i∈s,((f i).card:zP))<=(s.biUnion f).card+(s.card:zP)^2*Λ:=by
 induction s using ac3 with
 | empty=>simp
 | @insert i s hi ih=>
  have dt:∀a∈s,∀b∈s,a ≠ b->((f a∩f b).card:zP)<=Λ:=
   λ a O b hb J=>eI a (abW O)
    b (abW hb) J
  have hold:=ih dt
  have o:((f i∩s.biUnion f).card:zP)<=s.card*Λ:=by
   rw [Finset.inter_biUnion]
   calc
    _<=∑ j∈s,((f i∩f j).card:zP):=by
     exact_mod_cast (Zk (s:=s) (t:=λ j=>f i∩f j))
    _<=∑ _j∈s,Λ:=by
     apply S6;intro j hj
     exact eI i (Finset.mem_insert_self _ _) j (abW hj)
      (λ h=>hi (h ▸ hj))
    _=_:=by simp
  have a5:((f i∪s.biUnion f).card:zP)+(f i∩s.biUnion f).card=
    (f i).card+(s.biUnion f).card:=by
   exact_mod_cast adn (f i) (s.biUnion f)
  rw [aaS hi,Finset.biUnion_insert,Finset.card_insert_of_notMem hi,
   abA,Nat.cast_one]
  nlinarith [U4 (VO (α:=zP) s.card) bd]
lemma o8 (ab:E->Finset V) (S:Finset E)
  (v:V) (e:E):
  aO ab S v e=
   ((ab e).erase v).biUnion (λ u=>incident ab S u\incident ab S v):=by
 ext g;constructor
 ·
  intro t;obtain ⟨o,J⟩:=Finset.mem_sdiff.mp t;obtain ⟨u,eg,o⟩:=Finset.mem_biUnion.mp o
  have huv:u ≠ v:=by
   intro h;exact J (h ▸ o)
  exact Finset.mem_biUnion.mpr
   ⟨u,Finset.mem_erase.mpr ⟨huv,eg⟩,Finset.mem_sdiff.mpr ⟨o,J⟩⟩
 ·
  intro t;obtain ⟨u,O,o⟩:=Finset.mem_biUnion.mp t
  exact Finset.mem_sdiff.mpr
   ⟨Finset.mem_biUnion.mpr ⟨u,(Finset.mem_erase.mp O).2,(Finset.mem_sdiff.mp o).1⟩,
    (Finset.mem_sdiff.mp o).2⟩
theorem rS {ab:E->Finset V} {S:Finset E}
  {v:V} {e:E} {D δ Λ:zP} (bd:0<=Λ)
  (as:∀u∈(ab e).erase v,
   (1 - δ)*D<=((incident ab S u).card:zP)/\
    ((incident ab S u).card:zP)<=(1+δ)*D)
  (ap:∀u∈ab e,∀z∈ab e,u ≠ z->
   ((incident ab S u∩incident ab S z).card:zP)<=Λ)
  (hv:v∈ab e):
  (((ab e).erase v).card:zP)*((1 - δ)*D) -
    ((((ab e).erase v).card:zP)^2+((ab e).erase v).card)*Λ<=
   (aO ab S v e).card/\
  ((aO ab S v e).card:zP)<=
   ((ab e).erase v).card*((1+δ)*D):=by
 let I:=(ab e).erase v
 let B:=λ u=>incident ab S u\incident ab S v
 have bq:aO ab S v e=I.biUnion B:=
  o8 ab S v e
 have dt:∀u∈I,∀z∈I,u ≠ z->((B u∩B z).card:zP)<=Λ:=by
  intro u O z hz ac
  have aq:B u∩B z ⊆ incident ab S u∩incident ab S z:=
   aa3 YS YS
  have hc:((B u∩B z).card:zP)<=(incident ab S u∩incident ab S z).card:=by
   exact_mod_cast K6 aq
  exact hc.trans (ap u (Finset.mem_erase.mp O).2 z (Finset.mem_erase.mp hz).2 ac)
 have J:=Aw I B bd dt
 have o:(I.card:zP)*((1 - δ)*D)<=
   (∑ u∈I,((B u).card:zP))+I.card*Λ:=by
  calc
   _=∑ _u∈I,(1 - δ)*D:=by simp
   _<=∑ u∈I,(((B u).card:zP)+Λ):=by
    apply S6;intro u O
    have hc:((B u).card:zP)+(incident ab S u∩incident ab S v).card=
      (incident ab S u).card:=by
     exact_mod_cast Finset.card_sdiff_add_card_inter (incident ab S u) (incident ab S v)
    have hi:=ap u (Finset.mem_erase.mp O).2 v hv (Finset.mem_erase.mp O).1
    linarith [(as u O).1]
   _=_:=by simp [XL]
 have cK:((I.biUnion B).card:zP)<=I.card*((1+δ)*D):=by
  calc
   _<=∑ u∈I,((B u).card:zP):=by exact_mod_cast (Zk (s:=I) (t:=B))
   _<=∑ _u∈I,(1+δ)*D:=by
    apply S6;intro u O
    have hc:((B u).card:zP)<=(incident ab S u).card:=by
     exact_mod_cast K6 (YS:B u ⊆ incident ab S u)
    exact hc.trans (as u O).2
   _=_:=by simp
 rw [bq]
 exact ⟨by dsimp [I] at J o ⊢; nlinarith,cK⟩
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [U3 V] [U3 E]
omit [U3 E] in
lemma Gk {ab:E->Finset V} {W:Finset V} {S:Finset E}
  (ah:∀e∈S,ab e ⊆ W) (f:V->zP):
  (∑ e∈S,∑ v∈ab e,f v)=
   ∑ v∈W,((incident ab S v).card:zP)*f v:=by
 have he (e:E) (fx:e∈S):
   (∑ v∈ab e,f v)=∑ v∈W,if v∈ab e then f v else 0:=by
  rw [<-ach]
  have hf:W.filter (λ v=>v∈ab e)=ab e:=by
   ext v;simp only [ZD]
   exact ⟨λ h=>h.2,λ h=>⟨ah e fx h,h⟩⟩
  rw [hf]
 calc
  _=∑ e∈S,∑ v∈W,if v∈ab e then f v else 0:=UG rfl he
  _=∑ v∈W,∑ e∈S,if v∈ab e then f v else 0:=aai
  _=_:=by
   apply UG rfl;intro v _;rw [<-ach];simp [incident]
lemma tD (ab:E->Finset V) (S:Finset E) (e:E):
  (Packing.conflicts ab S e).card<=∑ v∈ab e,(incident ab S v).card:=by
 have hs:Packing.conflicts ab S e ⊆ (ab e).biUnion (incident ab S):=by
  intro g O;obtain ⟨J,_,bG⟩:=Finset.mem_filter.mp O;obtain ⟨v,t,o⟩:=Finset.not_disjoint_iff.mp bG;exact Finset.mem_biUnion.mpr ⟨v,t,(gQ ab S v g).mpr ⟨J,o⟩⟩
 exact (K6 hs).trans Zk
theorem tJ {ab:E->Finset V} {W:Finset V} {S:Finset E}
  (ah:∀e∈S,ab e ⊆ W):
  (Packing.dD ab S:zP)<=
   ∑ v∈W,((incident ab S v).card:zP)^2:=by
 have o:(Packing.dD ab S:zP)=
   ∑ e∈S,((Packing.conflicts ab S e).card:zP):=by
  simp only [Packing.dD,adh]
 rw [o]
 calc
  _<=∑ e∈S,∑ v∈ab e,((incident ab S v).card:zP):=by
   apply S6;intro e _;exact_mod_cast tD ab S e
  _=_:=by rw [Gk ah]; simp only [abt]
theorem Sd {ab:E->Finset V} {W:Finset V} {S:Finset E} {D:zP}
  (ah:∀e∈S,ab e ⊆ W)
  (hD:∀v∈W,((incident ab S v).card:zP)<=D):
  (Packing.dD ab S:zP)<=W.card*D^2:=by
 refine (tJ ah).trans ?_
 calc
  _<=∑ _v∈W,D^2:=by
   apply S6;intro v o;exact Yc (VO _) (hD v o) 2
  _=_:=by simp
section Random
variable [Fintype E]
lemma qZ {K:Type*} [U3 K] (p:zP) (s:Finset K)
  (F:K->(E->Bool)->zP):
  Matching.average p (λ b=>∑ i∈s,F i b)=∑ i∈s,Matching.average p (F i):=by
 induction s using ac3 with
 | empty=>simp [Matching.average_const]
 | @insert i s hi ih=>
  simp only [aaS hi,Matching.Ni,ih]
lemma tL (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (b:E->Bool):
  ((survivors ab W S b).card:zP)=
   ∑ v∈W,Matching.avoid (incident ab S v) b:=by
 have o:survivors ab W S b=W.filter
   (λ v=>∀e∈incident ab S v,b e=false):=by
  ext v;simp only [v7,ZD]
 rw [o];simp [Matching.avoid]
def iE (ab:E->Finset V) (W:Finset V) (S:Finset E) (p:zP):zP:=
 ∑ v∈W,(1 - p)^(incident ab S v).card
lemma CX {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:UZ} (hr:∀e∈S,(ab e).card<=r) (g:E):
  (Matching.multiplicity (λ v:W=>incident ab S v) g:zP)<=r:=by
 rw [Matching.gY]
 have J:(∑ v:W,if g∈incident ab S v then (1:zP) else 0)=
   ∑ v∈W,if g∈incident ab S v then (1:zP) else 0:=
  Zm W (λ v:V=>if g∈incident ab S v then (1:zP) else 0)
 rw [J]
 by_cases o:g∈S
 ·
  simp only [gQ,o,ac5]
  have t:(∑ v∈W,if v∈ab g then (1:zP) else 0)=
    ((W.filter λ v=>v∈ab g).card:zP):=by
   rw [<-ach];simp only [Xg,Yd,Yp]
  rw [t]
  have aq:W.filter (λ v=>v∈ab g)⊆ ab g:=by
   intro v O;exact (Finset.mem_filter.mp O).2
  exact_mod_cast (K6 aq).trans (hr g o)
 ·
  simp only [gQ,o,false_and,Wv,aaM];positivity
theorem JK {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:UZ} {D p:zP} (hr:∀e∈S,(ab e).card<=r)
  (hD:∀v∈W,((incident ab S v).card:zP)<=D)
  (hp:0<=p) (ax:p<=1):
  Matching.average p (λ b=>
   (((survivors ab W S b).card:zP) - iE ab W S p)^2)<=
    p*r*W.card*D:=by
 have h:=Matching.jA hp ax
  (λ v:W=>incident ab S v) (VO r)
  (CX hr) (λ v=>hD v v.property)
 have o (b:E->Bool):(∑ v:W,Matching.avoid (incident ab S v) b)=
   ((survivors ab W S b).card:zP):=
  (Zm W (λ v:V=>Matching.avoid (incident ab S v) b)).trans
   (tL ab W S b).symm
 have hm:(∑ v:W,(1 - p)^(incident ab S v).card)=iE ab W S p:=
  Zm W (λ v:V=>(1 - p)^(incident ab S v).card)
 simpa only [o,hm,abH] using h
lemma pW (ab:E->Finset V) (S:Finset E) (b:E->Bool):
  (Packing.dD ab (d5 S b):zP)=
   ∑ e∈S,∑ f∈S,
    if f ≠ e/\¬VZ (ab e) (ab f) then
     Packing.present e b*Packing.present f b else 0:=by
 rw [Packing.kR];simp only [d5,ach];apply UG rfl;intro e _
 by_cases he:b e=true
 ·
  simp only [he,Zr];apply UG rfl;intro f _
  by_cases hf:b f=true<;>
   by_cases o:f ≠ e/\¬VZ (ab e) (ab f)<;>
    simp [Packing.present,he,hf,o]
 ·
  simp [Packing.present,he]
theorem pG (ab:E->Finset V) (S:Finset E) (p:zP):
  Matching.average p (λ b=>(Packing.dD ab (d5 S b):zP))=
   p^2*(Packing.dD ab S:zP):=by
 conv_lhs=>
  arg 2
  ext b;rw [pW]
 rw [Packing.kR];simp only [qZ,Nk];apply UG rfl;intro e _;apply UG rfl;intro f _
 by_cases h:f ≠ e/\¬VZ (ab e) (ab f)
 ·
  simpa [h.1,h.2] using Packing.zB p h.1.symm
 ·
  simp only [h,Wv,Matching.average_const,mul_zero]
theorem average_wasted_card_le {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:UZ} {D p:zP} (ah:∀e∈S,ab e ⊆ W)
  (hr:∀e∈S,(ab e).card<=r)
  (hD:∀v∈W,((incident ab S v).card:zP)<=D)
  (hp:0<=p) (ax:p<=1):
  Matching.average p (λ b=>
   (((d5 S b).biUnion ab\
    (Packing.isolated ab (d5 S b)).biUnion ab).card:zP))<=
   r*p^2*W.card*D^2:=by
 calc
  _<=Matching.average p (λ b=>
    (r:zP)*(Packing.dD ab (d5 S b):zP)):=by
   apply Matching.kV hp ax;intro b
   exact_mod_cast Packing.Mz (d5 S b)
    (λ e he=>hr e (Finset.mem_filter.mp he).1)
  _=(r:zP)*p^2*(Packing.dD ab S:zP):=by
   rw [Matching.jR,pG];ring
  _<=_:=by
   have h:=EH (Sd ah hD)
    (by positivity:0<=(r:zP)*p^2)
   simpa only [Wr] using h
end Random
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
lemma yI {p:zP} (hp:0<=p) (ax:p<=1) (n:UZ):
  0<=1 - (1 - p)^n/\1 - (1 - p)^n<=p*n:=by
 refine ⟨sub_nonneg.mpr (Z1 (by linarith) (by linarith)),?_⟩
 have h:=one_add_mul_le_pow (by linarith:(-2:zP)<= -p) n
 have he:(1+ -p:zP)=1 - p:=by ring
 rw [he] at h;linarith
lemma JR {p:zP} (hp:0<=p) (ax:p<=1) (a b:UZ):
  |(1 - p)^a - (1 - p)^b| <=p* |(a:zP) - b| :=by
 have t (a b:UZ) (aj:a<=b):
   |(1 - p)^a - (1 - p)^b| <=p* |(a:zP) - b| :=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le aj
  have o:=yI hp ax d
  have he:(1 - p)^a - (1 - p)^(a+d)=
    (1 - p)^a*(1 - (1 - p)^d):=by rw [pow_add]; ring
  rw [he,Wt,VK (aay (by linarith:0<=1 - p) a),
   VK o.1]
  calc
   _<=1 - (1 - p)^d:=ZL o.1
    (Z1 (by linarith) (by linarith))
   _<=p*d:=o.2
   _=_:=by
    rw [abA,show (a:zP) - ((a:zP)+d)= -(d:zP) by ring,
     aas,VK (VO d)]
 rcases aa6 a b with aj | fN
 ·
  exact t a b aj
 ·
  simpa only [abh] using t b a fN
lemma zO {p:zP} (hp:0<=p) (ax:p<=1) (n:UZ):
  (1 - p)^n<=1 - n*p+((n:zP)*p)^2/2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have h:=sW ih (sub_nonneg.mpr ax)
  rw [abN];push_cast;nlinarith [U4 (X7 ((n:zP)*p)) hp,X7 p]
variable {V E:Type*} [U3 V] [U3 E]
theorem uZ {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {v:V} {e:E} {r:UZ} {D δ Λ:zP}
  (ah:∀f∈S,ab f ⊆ W) (bx:1<=r)
  (hr:∀f∈S,(ab f).card=r) (bb:0<=D) (aw:0<=δ) (bd:0<=Λ)
  (as:∀u∈W,(1 - δ)*D<=((incident ab S u).card:zP)/\
   ((incident ab S u).card:zP)<=(1+δ)*D)
  (ap:∀u∈W,∀z∈W,u ≠ z->
   ((incident ab S u∩incident ab S z).card:zP)<=Λ)
  (he:e∈incident ab S v):
  |((aO ab S v e).card:zP) -
   aad (((r - 1:UZ):zP)*D)| <=r*δ*D+2*(r:zP)^2*Λ+1:=by
 obtain ⟨t,o⟩:=(gQ ab S v e).mp he
 let m:zP:=((ab e).erase v).card
 have hm:m=((r - 1:UZ):zP):=by
  simp only [m,Finset.card_erase_of_mem o,hr e t]
 have fj:0<=m:=VO _
 have iK:m<=(r:zP):=by rw [hm]; exact_mod_cast Nat.sub_le r 1
 have ge:(1:zP)<=r:=by exact_mod_cast bx
 have hb:=rS bd
  (λ u J=>as u (ah e t (Finset.mem_erase.mp J).2))
  (λ u J z hz O=>ap u (ah e t J) z (ah e t hz) O) o
 have bt: |((aO ab S v e).card:zP) - m*D| <=
   m*δ*D+(m^2+m)*Λ:=by
  apply abs_le.mpr
  have hz:0<=(m^2+m)*Λ:=U4 (by positivity) bd
  change m*((1 - δ)*D) - (m^2+m)*Λ<=
    (aO ab S v e).card/\
   ((aO ab S v e).card:zP)<=m*((1+δ)*D) at hb
  constructor<;>nlinarith [hb.1,hb.2]
 have b4:m*δ*D+(m^2+m)*Λ<=
   (r:zP)*δ*D+2*(r:zP)^2*Λ:=by
  apply JH
  ·
   exact sW (sW iK aw) bb
  ·
   apply sW _ bd
   have ae:=Yc fj iK 2
   nlinarith [U4 (VO (α:=zP) r) (sub_nonneg.mpr ge)]
 have dF:=Nat.abs_sub_floor_le (U4 (VO (r - 1)) bb)
 calc
  _<= |((aO ab S v e).card:zP) - m*D| +
    |m*D - aad (((r - 1:UZ):zP)*D)| :=abs_sub_le _ _ _
  _<=(r:zP)*δ*D+2*(r:zP)^2*Λ+1:=
   JH (bt.trans b4) (by simpa only [hm] using dF)
def Jk (r:UZ) (D p:zP):zP:=
 D*(1 - p)^aad (((r - 1:UZ):zP)*D)
lemma Qu {r:UZ} {D p:zP} (hD:0<=D)
  (hp:0<=p) (ax:p<=1) (an:p*r*D<=1/2):
  D/2<=Jk r D p/\Jk r D p<=D:=by
 let a:=aad (((r - 1:UZ):zP)*D)
 have t:(a:zP)<=(r:zP)*D:=
  (Nat.floor_le (by positivity)).trans
   (sW (by exact_mod_cast Nat.sub_le r 1) hD)
 have J:=EH t hp
 have hq:=yI hp ax a
 have o:(1/2:zP)<=(1 - p)^a:=by nlinarith
 constructor
 ·
  have h:=EH o hD
  change D/2<=D*(1 - p)^a;linarith
 ·
  exact abw hD (Z1 (by linarith) (by linarith))
section Random
variable [Fintype E]
lemma Lk {ab:E->Finset V} {S:Finset E} {v:V}
  {D δ κ p:zP} {a:UZ} (hp:0<=p) (ax:p<=1) (hκ:0<=κ)
  (dw: |((incident ab S v).card:zP) - D| <=δ*D)
  (as:((incident ab S v).card:zP)<=2*D)
  (bJ:∀e∈incident ab S v,
   |((aO ab S v e).card:zP) - a| <=κ):
  |iF ab S v p - D*(1 - p)^a| <=δ*D+2*D*p*κ:=by
 have t:0<=(1 - p)^a:=aay (by linarith) _
 have o:(1 - p)^a<=1:=Z1 (by linarith) (by linarith)
 have he:iF ab S v p - D*(1 - p)^a=
   (∑ e∈incident ab S v,
    ((1 - p)^(aO ab S v e).card - (1 - p)^a))+
    (((incident ab S v).card:zP) - D)*(1 - p)^a:=by
  simp only [iF,Ww,Xg,Yd];ring
 have J:(∑ e∈incident ab S v,
   |(1 - p)^(aO ab S v e).card - (1 - p)^a|)<=
    ((incident ab S v).card:zP)*(p*κ):=by
  calc
   _<=∑ _e∈incident ab S v,p*κ:=by
    apply S6;intro e he
    exact (JR hp ax _ _).trans
     (EH (bJ e he) hp)
   _=_:=by simp
 rw [he]
 calc
  _<= |∑ e∈incident ab S v,
    ((1 - p)^(aO ab S v e).card - (1 - p)^a)| +
    |(((incident ab S v).card:zP) - D)*(1 - p)^a| :=abs_add_le _ _
  _<=((incident ab S v).card:zP)*(p*κ)+δ*D:=by
   apply JH ((Finset.abs_sum_le_sum_abs _ _).trans J);rw [Wt,VK t];exact (abw (XC _) o).trans dw
  _<=_:=by
   have h:=sW as (U4 hp hκ)
   nlinarith
theorem O1 {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {v:V} {r:UZ} {D δ Λ p:zP}
  (ah:∀e∈S,ab e ⊆ W) (hv:v∈W) (bx:1<=r)
  (hr:∀e∈S,(ab e).card=r) (bb:0<=D)
  (aw:0<=δ) (a7:δ<=1) (bd:0<=Λ)
  (as:∀u∈W,(1 - δ)*D<=((incident ab S u).card:zP)/\
   ((incident ab S u).card:zP)<=(1+δ)*D)
  (ap:∀u∈W,∀z∈W,u ≠ z->
   ((incident ab S u∩incident ab S z).card:zP)<=Λ)
  (hp:0<=p) (ax:p<=1):
  |iF ab S v p - Jk r D p| <=
   δ*D+2*D*p*((r:zP)*δ*D+2*(r:zP)^2*Λ+1):=by
 apply Lk hp ax (by positivity)
 ·
  exact abs_le.mpr ⟨by nlinarith [(as v hv).1],by nlinarith [(as v hv).2]⟩
 ·
  nlinarith [(as v hv).2]
 ·
  exact λ e he=>uZ ah bx hr bb aw bd as ap he
end Random
theorem Np {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {D p η:zP} (hp:0<=p) (ax:p<=1)
  (bE:0<=η) (b1:η<=1/16) (er:p*D=η)
  (as:∀v∈W,D/2<=((incident ab S v).card:zP)/\
   ((incident ab S v).card:zP)<=2*D):
  (1 - 2*η)*W.card<=iE ab W S p/\
   iE ab W S p<=(1 - η/4)*W.card:=by
 have aU (v:V) (J:v∈W):
   1 - 2*η<=(1 - p)^(incident ab S v).card/\
    (1 - p)^(incident ab S v).card<=1 - η/4:=by
  let d:zP:=(incident ab S v).card
  have t:0<=d:=VO _
  have fe:η/2<=p*d:=by
   have h:=EH (as v J).1 hp
   dsimp [d];nlinarith
  have o:p*d<=2*η:=by
   have h:=EH (as v J).2 hp
   dsimp [d];nlinarith
  have hg:=yI hp ax (incident ab S v).card
  have hu:=zO hp ax (incident ab S v).card
  have fS:=Yc (U4 hp t) o 2
  have O:=U4 bE (sub_nonneg.mpr b1)
  constructor<;>dsimp [d] at*<;>nlinarith
 constructor
 ·
  calc
   _=∑ _v∈W,(1 - 2*η):=by simp only [Xg,Yd]; ring
   _<=_:=S6 (λ v J=>(aU v J).1)
 ·
  calc
   _<=∑ _v∈W,(1 - η/4):=S6 (λ v J=>(aU v J).2)
   _=_:=by simp only [Xg,Yd]; ring
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [U3 V] [U3 E]
omit [U3 E] in
lemma l8 {ab:E->Finset V} {W:Finset V} {S:Finset E}
  (ah:∀e∈S,ab e ⊆ W) {v:V} (hv:v∉W):incident ab S v=∅:=by
 apply Finset.eq_empty_iff_forall_notMem.mpr;intro e he;obtain ⟨t,o⟩:=(gQ ab S v e).mp he;exact hv (ah e t o)
lemma BW {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {Λ:zP} (ah:∀e∈S,ab e ⊆ W) (bd:0<=Λ)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:zP)<=Λ):
  ∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:zP)<=Λ:=by
 intro u v huv
 by_cases o:u∈W
 ·
  by_cases t:v∈W
  ·
   exact ap u o v t huv
  ·
   rw [l8 ah t,Finset.inter_empty,ZE,
    ZJ]
   exact bd
 ·
  rw [l8 ah o,Finset.empty_inter,ZE,
   ZJ]
  exact bd
def oz (ab:E->Finset V) (S:Finset E) (b:E->Bool):Finset V:=
 (d5 S b).biUnion ab\(Packing.isolated ab (d5 S b)).biUnion ab
variable [Fintype E]
def badVertices (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (p t:zP) (b:E->Bool):Finset V:=
 W.filter (λ v=>t<= |jZ ab S v b - iF ab S v p|)
lemma Fk (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (p t:zP) (b:E->Bool):
  ((badVertices ab W S p t b).card:zP)=
   ∑ v∈W,if t<= |jZ ab S v b - iF ab S v p| then 1 else 0:=by
 simp [badVertices]
theorem C4 {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:UZ} {D Λ p t:zP}
  (ah:∀e∈S,ab e ⊆ W) (hr:∀e∈S,(ab e).card<=r)
  (bb:0<=D) (bd:0<=Λ)
  (hD:∀v∈W,((incident ab S v).card:zP)<=D)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:zP)<=Λ)
  (hp:0<=p) (ax:p<=1) (ht:0<=t):
  t^2*Matching.average p (λ b=>((badVertices ab W S p t b).card:zP))<=
   p*(r:zP)^2*Λ*D^2*W.card:=by
 simp only [Fk,qZ,Nk]
 calc
  _<=∑ _v∈W,p*(r:zP)^2*Λ*D^2:=by
   apply S6;intro v o
   exact (Matching.yQ hp ax (jZ ab S v)
    (iF ab S v p) ht).trans
    (Lj ah o hr bb bd hD
     (BW ah bd ap v) hp ax)
  _=_:=by simp only [Xg,Yd]; ring
theorem KD {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:UZ} {D Λ p η τ ρ:zP}
  (ah:∀e∈S,ab e ⊆ W) (bx:1<=r)
  (hr:∀e∈S,(ab e).card<=r) (bb:0< D) (bd:0<=Λ)
  (hD:∀v∈W,((incident ab S v).card:zP)<=2*D)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:zP)<=Λ)
  (hp:0<=p) (ax:p<=1) (bE:0< η) (er:p*D=η)
  (cy:0< τ) (cq:0< ρ)
  (bt:1024*(r:zP)<=η*W.card)
  (an:32*η*(r:zP)^2*Λ<=ρ*τ^2*D):
  ∃b:E->Bool,
   |((survivors ab W S b).card:zP) - iE ab W S p| < η*W.card/8/\
   ((badVertices ab W S p (τ*D) b).card:zP)< ρ*W.card/\
   ((oz ab S b).card:zP)< 32*r*η^2*W.card:=by
 classical
 have ge:(0:zP)< r:=by exact_mod_cast (XB XG bx)
 have hN:(0:zP)< W.card:=
  pos_of_mul_pos_right ((by positivity:(0:zP)< 1024*r).trans_le bt) bE.le
 let O (b:E->Bool):Prop:=η*W.card/8<=
  |((survivors ab W S b).card:zP) - iE ab W S p|
 let dv (b:E->Bool):Prop:=ρ*W.card<=
  ((badVertices ab W S p (τ*D) b).card:zP)
 let dA (b:E->Bool):Prop:=32*r*η^2*W.card<=
  ((oz ab S b).card:zP)
 have eS:Matching.average p (λ b=>if O b then 1 else 0)<=1/8:=by
  have t:(0:zP)< η*W.card/8:=by positivity
  apply (Zq (aaB t 2)).mp
  have hc:=Matching.yQ hp ax
   (λ b=>((survivors ab W S b).card:zP)) (iE ab W S p) t.le
  have J:Matching.average p (λ b=>
    (((survivors ab W S b).card:zP) - iE ab W S p)^2)<=
    2*η*r*W.card:=by
   refine (JK hr hD hp ax).trans_eq ?_;rw [<-er];ring
  have hs:=sW bt (by positivity:0<=η*W.card)
  exact (hc.trans J).trans (by nlinarith)
 have az:Matching.average p (λ b=>if dv b then 1 else 0)<=1/8:=by
  have t:0< τ*D:=Yo cy bb
  have fK:(0:zP)< ρ*W.card:=Yo cq hN
  apply (Zq (Yo (aaB t 2) fK)).mp
  have hm:=Matching.Ri hp ax
   (λ b=>((badVertices ab W S p (τ*D) b).card:zP))
   (λ b=>VO _) (ρ*W.card)
  have J:(τ*D)^2*Matching.average p
    (λ b=>((badVertices ab W S p (τ*D) b).card:zP))<=
    4*η*(r:zP)^2*Λ*D*W.card:=by
   refine (C4 ah hr (by positivity) bd hD ap hp ax t.le).trans_eq ?_
   rw [<-er];ring
  have e7:=EH hm (X7 (τ*D))
  have hs:=sW an (by positivity:0<=D*W.card)
  change (τ*D)^2*(ρ*W.card)*
   Matching.average p (λ b=>if ρ*W.card<=
    ((badVertices ab W S p (τ*D) b).card:zP) then 1 else 0)<=_
  nlinarith [e7.trans J]
 have au:Matching.average p (λ b=>if dA b then 1 else 0)<=1/8:=by
  have t:(0:zP)< 32*r*η^2*W.card:=by positivity
  apply (Zq t).mp
  have hm:=Matching.Ri hp ax
   (λ b=>((oz ab S b).card:zP)) (λ b=>VO _)
   (32*r*η^2*W.card)
  have J:Matching.average p (λ b=>((oz ab S b).card:zP))<=
    4*r*η^2*W.card:=by
   refine (average_wasted_card_le ah hr hD hp ax).trans_eq ?_;rw [<-er];ring
  exact (hm.trans J).trans (by ring_nf; rfl)
 let o (i:Fin 3) (b:E->Bool):Prop:=
  if i=0 then O b else if i=1 then dv b else dA b
 have cn:(∑ i:Fin 3,Matching.average p (λ b=>if o i b then 1 else 0))< 1:=by
  rw [acB]
  change Matching.average p (λ b=>if O b then 1 else 0)+
   Matching.average p (λ b=>if dv b then 1 else 0)+
   Matching.average p (λ b=>if dA b then 1 else 0)< 1
  linarith
 obtain ⟨b,hb⟩:=Matching.tA hp ax o cn;refine ⟨b,?_,?_,?_⟩
 ·
  exact Ws (by simpa only [o,O,aa7 rfl] using hb 0)
 ·
  exact Ws (by simpa [o,dv] using hb 1)
 ·
  exact Ws (by simpa [o,dA] using hb 2)
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [U3 V] [U3 E] [Fintype E]
omit [U3 E] [Fintype E] in
lemma Ej {ab:E->Finset V} (S:Finset E)
  {W W':Finset V} (hW:W' ⊆ W):
  aV ab (aV ab S W) W'=aV ab S W':=by
 ext e;simp only [aV,ZD]
 exact ⟨λ h=>⟨h.1.1,h.2⟩,λ h=>⟨⟨h.1,h.2.trans hW⟩,h.2⟩⟩
set_option maxHeartbeats 600000 in
theorem LY {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:UZ} {D δ Λ p η τ ρ:zP}
  (ah:∀e∈S,ab e ⊆ W) (bx:1<=r)
  (hr:∀e∈S,(ab e).card=r) (hD:0< D)
  (aw:0<=δ) (a7:δ<=1/2) (bd:0<=Λ)
  (as:∀v∈W, |((incident ab S v).card:zP) - D| <=δ*D)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:zP)<=Λ)
  (hp:0<=p) (ax:p<=1) (bE:0< η) (b1:η<=1/16)
  (ei:4*η*(r:zP)<=1) (er:p*D=η)
  (cy:0< τ) (cq:0< ρ) (cT:ρ<=1/8)
  (bt:1024*(r:zP)<=η*W.card)
  (an:32*η*(r:zP)^2*Λ<=ρ*τ^2*D)
  (ce:2*τ*D+8*η*(r:zP)^2*Λ+4*η+
   2*ρ*W.card*Λ<=δ*D):
  ∃(W':Finset V) (M:Finset E) (D':zP),
   W' ⊆ W/\M ⊆ S/\Packing.IsMatching ab M/\
   VZ W' (M.biUnion ab)/\D/2<=D'/\D'<=D/\
   (W.card:zP)/2<=W'.card/\
   (W'.card:zP)<=(1 - η/8)*W.card/\
   (W.card:zP)<=W'.card+(M.biUnion ab).card+
    (32*r*η^2+ρ)*W.card/\
   ∀v∈W', |((incident ab (aV ab S W') v).card:zP) - D'| <=
    (4*δ)*D':=by
 have eN:∀v∈W,(1 - δ)*D<=((incident ab S v).card:zP)/\
   ((incident ab S v).card:zP)<=(1+δ)*D:=by
  intro v hv
  have h:=abs_le.mp (as v hv)
  constructor<;>nlinarith [h.1,h.2]
 have b4:∀v∈W,D/2<=((incident ab S v).card:zP)/\
   ((incident ab S v).card:zP)<=2*D:=by
  intro v hv
  have hd:=sW a7 hD.le
  constructor<;>nlinarith [(eN v hv).1,(eN v hv).2]
 obtain ⟨b,am,cn,af⟩:=KD ah bx
  (λ e he=>(hr e he).le) hD bd (λ v hv=>(b4 v hv).2)
  ap hp ax bE er cy cq bt an
 let o:=survivors ab W S b
 let B:=badVertices ab W S p (τ*D) b
 let W':=o\B
 let M:=Packing.isolated ab (d5 S b)
 let D':=Jk r D p
 let μ:=δ*D+2*η*((r:zP)*δ*D+2*(r:zP)^2*Λ+1)
 have fs:o ⊆ W:=YS
 have gt:W' ⊆ o:=YS
 have iT:M ⊆ d5 S b:=Packing.yJ _ _
 have fX:M ⊆ S:=iT.trans (aaW _ _)
 have bG:VZ W' (M.biUnion ab):=by
  apply Finset.disjoint_left.mpr;intro v hv aA
  have eP:=(Finset.mem_sdiff.mp (gt hv)).2
  obtain ⟨e,he,aF⟩:=Finset.mem_biUnion.mp aA;exact eP (Finset.mem_biUnion.mpr ⟨e,iT he,aF⟩)
 have iC:D/2<=D'/\D'<=D:=by
  apply Qu hD.le hp ax
  rw [show p*(r:zP)*D=η*r by rw [<-er]; ring]
  nlinarith only [ei]
 have bB:=Np hp ax bE.le b1 er b4
 have dC:=abs_lt.mp am
 have cu:(o.card:zP)<=W'.card+B.card:=by
  exact_mod_cast (aaF (s:=o) (t:=B))
 have ad:(W'.card:zP)<=o.card:=by exact_mod_cast K6 gt
 have eE:(W.card:zP)/2<=W'.card/\
   (W'.card:zP)<=(1 - η/8)*W.card:=by
  have aq:=sW b1 (VO (α:=zP) W.card)
  have fK:=sW cT (VO (α:=zP) W.card)
  change (B.card:zP)< ρ*W.card at cn
  change -(η*W.card/8)< (o.card:zP) - iE ab W S p/\
   (o.card:zP) - iE ab W S p< η*W.card/8 at dC
  constructor<;>nlinarith only
   [bB.1,bB.2,dC.1,dC.2,cu,ad,aq,fK,cn]
 have cJ:(W.card:zP)<=W'.card+(M.biUnion ab).card+
   (32*r*η^2+ρ)*W.card:=by
  have az:(W.card:zP)<=o.card+((d5 S b).biUnion ab).card:=by
   exact_mod_cast (aaF
    (s:=W) (t:=(d5 S b).biUnion ab))
  have au:(((d5 S b).biUnion ab).card:zP)<=
    (oz ab S b).card+(M.biUnion ab).card:=by
   exact_mod_cast (aaF
    (s:=(d5 S b).biUnion ab) (t:=M.biUnion ab))
  change (B.card:zP)< ρ*W.card at cn;nlinarith only [az,au,cu,cn,af]
 refine ⟨W',M,D',gt.trans fs,fX,Packing.y6 _ _,bG,
  iC.1,iC.2,eE.1,eE.2,cJ,?_⟩
 intro v hv
 have d1:=gt hv
 have iR:=fs d1
 have al: |jZ ab S v b - iF ab S v p| < τ*D:=by
  apply Ws;intro h;exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨iR,h⟩)
 have hm: |iF ab S v p - D'| <=μ:=by
  refine (O1 ah iR bx hr hD.le aw (by linarith) bd
   eN ap hp ax).trans_eq ?_
  dsimp [μ];rw [<-er];ring
 have ac: |((incident ab (aV ab S o) v).card:zP) - D'| <=
   τ*D+μ:=by
  rw [OV ah d1];exact (abs_sub_le _ (iF ab S v p) _).trans (JH al.le hm)
 have O:∀u,v ≠ u->
   ((incident ab (aV ab S o) v∩
    incident ab (aV ab S o) u).card:zP)<=Λ:=by
  intro u aD
  have hc:((incident ab (aV ab S o) v∩
    incident ab (aV ab S o) u).card:zP)<=
    (incident ab S v∩incident ab S u).card:=by
   exact_mod_cast K6 (aa3
    (e6 ab S o v) (e6 ab S o u))
  exact hc.trans (BW ah bd ap v u aD)
 have eq:=w6
  (λ e he=>kD ab S o he) hv O
 have da:aV ab (aV ab S o) W'=
   aV ab S W':=Ej S gt
 rw [da] at eq
 have ae:((incident ab (aV ab S W') v).card:zP)<=
   (incident ab (aV ab S o) v).card:=by
  rw [<-da]
  exact_mod_cast K6
   (e6 ab (aV ab S o) W' v)
 have av:o\W' ⊆ B:=by
  intro u hu;obtain ⟨fi,aj⟩:=Finset.mem_sdiff.mp hu
  by_contra aC
  exact aj (Finset.mem_sdiff.mpr ⟨fi,aC⟩)
 have J:((o\W').card:zP)*Λ<=ρ*W.card*Λ:=by
  apply sW _ bd
  have hc:((o\W').card:zP)<=B.card:=by exact_mod_cast K6 av
  exact hc.trans cn.le
 have hb:=abs_le.mp ac
 have ag: |((incident ab (aV ab S W') v).card:zP) - D'| <=
   τ*D+μ+ρ*W.card*Λ:=by
  apply abs_le.mpr
  have aQ:0<=ρ*W.card*Λ:=by positivity
  constructor<;>linarith only [hb.1,hb.2,eq,J,ae,aQ]
 have ak:=sW ei (U4 aw hD.le)
 have ha:τ*D+μ+ρ*W.card*Λ<=2*δ*D:=by
  dsimp [μ];nlinarith only [ce,ak]
 have ai:=EH iC.1 (by positivity:0<=4*δ)
 exact ag.trans (ha.trans (by nlinarith only [ai]))
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [U3 V] [U3 E] [Fintype E]
theorem TY (t:UZ) {ab:E->Finset V} {W:Finset V} {S:Finset E}
    {r:UZ} {D δ Λ η τ ρ:zP}
    (ah:∀e∈S,ab e ⊆ W) (bx:1<=r)
    (hr:∀e∈S,(ab e).card=r) (hD:0< D) (aw:0<=δ) (bd:0<=Λ)
    (as:∀v∈W, |((incident ab S v).card:zP) - D| <=δ*D)
    (ap:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:zP)<=Λ)
    (bE:0< η) (b1:η<=1/16) (ei:4*η*(r:zP)<=1)
    (cy:0< τ) (cq:0< ρ) (cT:ρ<=1/8)
    (bV:(4:zP)^t*δ<=1/2)
    (a9:η*(2:zP)^t<=D)
    (bW:1024*(r:zP)*(2:zP)^t<=η*W.card)
    (bv:32*η*(r:zP)^2*Λ*(2:zP)^t<=ρ*τ^2*D)
    (bK:(2*τ*D+8*η*(r:zP)^2*Λ+4*η+
      2*ρ*W.card*Λ)*(2:zP)^t<=δ*D):
    ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
      (1 - (1 - η/8)^t - 8*(32*r*η^2+ρ)/η)*W.card<=
        ((M.biUnion ab).card:zP):=by
  induction t generalizing W S D δ with
  | zero=>
    refine ⟨∅,Finset.empty_subset _,?_,?_⟩
    · simp [Packing.IsMatching]
    · simp only [pow_zero,abo,abn,Finset.biUnion_empty,ZE,
        ZJ]
      have hc:0<=8*(32*(r:zP)*η^2+ρ)/η:=by positivity
      nlinarith [U4 hc (VO (α:=zP) W.card)]
  | succ t ih=>
    have cj:(1:zP)<=2^(t+1):=acp (by norm_num)
    have am:(0:zP)<=2^t:=by positivity
    have aC:(1:zP)<=4^(t+1):=acp (by norm_num)
    have a7:δ<=1/2:=by
      have h:=sW aC aw
      nlinarith only [h,bV]
    have aJ:η<=D:=by
      have h:=EH cj bE.le
      nlinarith only [h,a9]
    have ay:0<=η/D:=Zy bE.le hD.le
    have ax:η/D<=1:=(ZS hD).mpr aJ
    have er:η/D*D=η:=Zz η hD.ne'
    have bt:1024*(r:zP)<=η*W.card:=by
      have h:=EH cj (by positivity:0<=1024*(r:zP))
      nlinarith only [h,bW]
    have an:32*η*(r:zP)^2*Λ<=ρ*τ^2*D:=by
      have h:=EH cj
        (by positivity:0<=32*η*(r:zP)^2*Λ)
      nlinarith only [h,bv]
    have ce:2*τ*D+8*η*(r:zP)^2*Λ+4*η+
        2*ρ*W.card*Λ<=δ*D:=by
      have h:=EH cj
        (by positivity:0<=2*τ*D+8*η*(r:zP)^2*Λ+4*η+
          2*ρ*W.card*Λ)
      nlinarith only [h,bK]
    obtain ⟨o,cz,aa,az,fh,aG,ar,J,aq,
      al,ad,cJ,aM⟩:=LY ah bx hr hD aw a7 bd
        as (λ u _ v _ huv=>ap u v huv) ay ax bE b1 ei er
        cy cq cT bt an ce
    have aB:0< aa:=(half_pos hD).trans_le J
    have aT:0<=4*δ:=by positivity
    have av:∀e∈aV ab S o,ab e ⊆ o:=
      λ e he=>kD ab S o he
    have aX:∀e∈aV ab S o,(ab e).card=r:=
      λ e he=>hr e (kC ab S o he)
    have aD:∀u v,u ≠ v->
        ((incident ab (aV ab S o) u∩
          incident ab (aV ab S o) v).card:zP)<=Λ:=by
      intro u v huv
      have hc:((incident ab (aV ab S o) u∩
          incident ab (aV ab S o) v).card:zP)<=
          (incident ab S u∩incident ab S v).card:=by
        exact_mod_cast K6 (aa3
          (e6 ab S o u) (e6 ab S o v))
      exact hc.trans (ap u v huv)
    have af:(4:zP)^t*(4*δ)<=1/2:=by
      simpa only [abN,Wr] using bV
    have ac:η*(2:zP)^t<=aa:=by
      rw [abN (2:zP) t] at a9
      nlinarith only [a9,J]
    have ak:1024*(r:zP)*(2:zP)^t<=η*o.card:=by
      have h:=EH al bE.le
      rw [abN (2:zP) t] at bW
      nlinarith only [h,bW]
    have ae:32*η*(r:zP)^2*Λ*(2:zP)^t<=ρ*τ^2*aa:=by
      have h:=EH J (by positivity:0<=ρ*τ^2)
      rw [abN (2:zP) t] at bv
      nlinarith only [h,bv]
    have au:(o.card:zP)<=W.card:=by exact_mod_cast K6 az
    have aj:(2*τ*aa+8*η*(r:zP)^2*Λ+4*η+
        2*ρ*o.card*Λ)*(2:zP)^t<=(4*δ)*aa:=by
      have ao:2*τ*aa+8*η*(r:zP)^2*Λ+4*η+
          2*ρ*o.card*Λ<=2*τ*D+8*η*(r:zP)^2*Λ+4*η+
            2*ρ*W.card*Λ:=by
        have hd:=EH aq (by positivity:0<=2*τ)
        have hn:=EH au (by positivity:0<=2*ρ*Λ)
        nlinarith only [hd,hn]
      have ai:=sW ao am
      have aI:=EH J aw
      have aQ:=U4 aw aB.le
      rw [abN (2:zP) t] at bK
      nlinarith only [ai,aI,aQ,bK]
    have hrec:∃M:Finset E,M ⊆ aV ab S o/\Packing.IsMatching ab M/\
        (1 - (1 - η/8)^t - 8*(32*r*η^2+ρ)/η)*o.card<=
          ((M.biUnion ab).card:zP):=by
      apply ih (W:=o) (S:=aV ab S o) (D:=aa) (δ:=4*δ)
      all_goals assumption
    obtain ⟨ct,en,aA,O⟩:=hrec
    have ag:ct.biUnion ab ⊆ o:=by
      intro v hv
      obtain ⟨e,he,aE⟩:=Finset.mem_biUnion.mp hv
      exact kD ab S o (en he) aE
    have bG:VZ (cz.biUnion ab) (ct.biUnion ab):=
      ar.symm.mono_right ag
    have hm:Packing.IsMatching ab (cz∪ct):=by
      change ((cz∪ct:Finset E):Set E).PairwiseDisjoint ab
      rw [Finset.coe_union]
      apply Set.PairwiseDisjoint.union aG aA
      intro e he f hf _
      apply Finset.disjoint_left.mpr
      intro v aE aO
      exact Finset.disjoint_left.mp bG
        (Finset.mem_biUnion.mpr ⟨e,he,aE⟩) (Finset.mem_biUnion.mpr ⟨f,hf,aO⟩)
    refine ⟨cz∪ct,Finset.union_subset fh (en.trans (kC ab S o)),hm,?_⟩
    rw [Finset.union_biUnion,Finset.card_union_of_disjoint bG,abA]
    let q:=1 - η/8
    let c:=8*(32*(r:zP)*η^2+ρ)/η
    let w:=32*(r:zP)*η^2+ρ
    have hq:0<=q:=by dsimp [q]; linarith
    have hc:0<=c:=by dsimp [c]; positivity
    have gp:c*(1 - q)=w:=by dsimp [c,q,w]; field_simp; ring
    have aK:=congrArg (λ x:zP=>x*W.card) gp
    change (o.card:zP)<=q*W.card at ad
    change (W.card:zP)<=o.card+(cz.biUnion ab).card+w*W.card at cJ
    change (1 - q^t - c)*o.card<=((ct.biUnion ab).card:zP) at O
    change (1 - q^(t+1) - c)*W.card<=
      ((cz.biUnion ab).card:zP)+(ct.biUnion ab).card
    have hw:=EH ad (aa9 (aay hq t) hc)
    rw [abN q t]
    nlinarith only [cJ,O,hw,aK]
end aR.bY
end
noncomputable section
universe u v
namespace aR.bY
theorem wI (r:UZ) (bx:1<=r) {ε K:zP}
  (de:0< ε) (hK:0< K):
  ∃δ θ b6:zP,0< δ/\0< θ/\0< b6/\
   ∀(V:Type u) (E:Type v) [U3 V] [U3 E] [Fintype E]
    (ab:E->Finset V) (W:Finset V) (S:Finset E) (D Λ:zP),
    (∀e∈S,ab e ⊆ W)->(∀e∈S,(ab e).card=r)->
    0< D->0<=Λ->
    (∀x∈W, |((incident ab S x).card:zP) - D| <=δ*D)->
    (∀x y,x ≠ y->((incident ab S x∩incident ab S y).card:zP)<=Λ)->
    b6<=W.card->Λ<=θ*D->1<=θ*D->(W.card:zP)*Λ<=K*D->
    ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
     (1 - ε)*W.card<=((M.biUnion ab).card:zP):=by
 have ge:(0:zP)< r:=by exact_mod_cast (XB XG bx)
 have aa:(1:zP)<=r:=by exact_mod_cast bx
 let η:=min (1/(16*(r:zP))) (ε/(2048*(r:zP)))
 have bE:0< η:=by dsimp [η]; positivity
 have ax:η<=1/(16*(r:zP)):=ZP _ _
 have aE:η<=ε/(2048*(r:zP)):=YJ _ _
 have ar:=(XF (by positivity:0< 16*(r:zP))).mp ax
 have b1:η<=1/16:=by
  have h:=EH aa bE.le
  nlinarith only [h,ar]
 have ei:4*η*(r:zP)<=1:=by nlinarith [U4 bE.le ge.le]
 obtain ⟨T,hT⟩:=exists_pow_lt_of_lt_one (by positivity:0< ε/2)
  (by linarith:1 - η/8< 1)
 let B:zP:=2^T
 let δ:zP:=1/(4*4^T)
 let τ:zP:=δ/(8*B)
 let t:zP:=min (1/8) (min (ε*η/64) (δ/(8*B*K)))
 have hB:0< B:=by dsimp [B]; positivity
 have aw:0< δ:=by dsimp [δ]; positivity
 have cy:0< τ:=by dsimp [τ]; positivity
 have cq:0< t:=by dsimp [t]; positivity
 have cT:t<=1/8:=ZP _ _
 have ai:t<=ε*η/64:=(YJ _ _).trans (ZP _ _)
 have aD:t<=δ/(8*B*K):=(YJ _ _).trans (YJ _ _)
 let θ:zP:=min (1/(η*B))
  (min (t*τ^2/(32*η*(r:zP)^2*B))
   (δ/(2*B*(8*η*(r:zP)^2+4*η))))
 let b6:zP:=1024*r*B/η
 have h7:0< θ:=by dsimp [θ]; positivity
 have ca:0< b6:=by dsimp [b6]; positivity
 have aA:θ<=1/(η*B):=ZP _ _
 have aH:θ<=t*τ^2/(32*η*(r:zP)^2*B):=
  (YJ _ _).trans (ZP _ _)
 have ay:θ<=δ/(2*B*(8*η*(r:zP)^2+4*η)):=
  (YJ _ _).trans (YJ _ _)
 have cM:(4:zP)^T*δ<=1/2:=by
  have he:(4:zP)^T*δ=1/4:=by dsimp [δ]; field_simp
  rw [he];norm_num
 have aj:2*τ*B=δ/4:=by dsimp [τ]; field_simp; ring
 have al:2*t*K*B<=δ/4:=by
  have h:=(XF (by positivity:0< 8*B*K)).mp aD
  nlinarith only [h]
 have ak:η*B*θ<=1:=by
  have h:=(XF (Yo bE hB)).mp aA
  nlinarith only [h]
 have aq:32*η*(r:zP)^2*B*θ<=t*τ^2:=by
  have h:=(XF (by positivity:0< 32*η*(r:zP)^2*B)).mp aH
  nlinarith only [h]
 have av:(8*η*(r:zP)^2+4*η)*B*θ<=δ/2:=by
  have h:=(XF
   (by positivity:0< 2*B*(8*η*(r:zP)^2+4*η))).mp ay
  nlinarith only [h]
 have ao:8*(32*(r:zP)*η^2+t)/η<=ε/2:=by
  apply (k4 bE).mpr
  have am:=(XF (by positivity:0< 2048*(r:zP))).mp aE
  have ae:=sW am bE.le
  have ag:=(XF (by norm_num:(0:zP)< 64)).mp ai
  nlinarith only [ae,ag,U4 de.le bE.le]
 refine ⟨δ,θ,b6,aw,h7,ca,?_⟩;intro V E _ _ _ ab W S D Λ ah hr hD bd as ap hN db ef aI
 have o:η*(2:zP)^T<=D:=by
  have az:=EH ef (U4 bE.le hB.le)
  have au:=sW ak hD.le
  change η*B<=D;nlinarith only [az,au]
 have bt:1024*(r:zP)*(2:zP)^T<=η*W.card:=by
  have he:η*b6=1024*(r:zP)*B:=by dsimp [b6]; field_simp
  have h:=EH hN bE.le
  rw [he] at h;exact h
 have an:32*η*(r:zP)^2*Λ*(2:zP)^T<=t*τ^2*D:=by
  have az:=EH db
   (by positivity:0<=32*η*(r:zP)^2*B)
  have au:=sW aq hD.le
  change 32*η*(r:zP)^2*Λ*B<=t*τ^2*D;nlinarith only [az,au]
 have ce:(2*τ*D+8*η*(r:zP)^2*Λ+4*η+
   2*t*W.card*Λ)*(2:zP)^T<=δ*D:=by
  have az:=EH db (by positivity:0<=8*η*(r:zP)^2)
  have au:=EH ef (by positivity:0<=4*η)
  have ad:=sW (JH az au) hB.le
  have J:=sW av hD.le
  have ac:=EH aI (by positivity:0<=2*t*B)
  have af:=sW al hD.le
  have O:=congrArg (λ x:zP=>x*D) aj
  change (2*τ*D+8*η*(r:zP)^2*Λ+4*η+
   2*t*W.card*Λ)*B<=δ*D
  nlinarith only [ad,J,ac,af,O]
 obtain ⟨M,fX,hm,aC⟩:=TY T ah bx hr hD aw.le bd
  as ap bE b1 ei cy cq cT cM o bt an ce
 refine ⟨M,fX,hm,?_⟩
 have eA:1 - ε<=1 - (1 - η/8)^T -
   8*(32*(r:zP)*η^2+t)/η:=by linarith only [hT,ao]
 exact (sW eA (VO W.card)).trans aC
end aR.bY
end
end
noncomputable section
namespace aR.bY
variable {V E:Type*} [U3 V] [U3 E]
lemma Gt {ab:E->Finset V} {S S':Finset E}
  (hS:S' ⊆ S) {Λ:zP}
  (hc:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:zP)<=Λ):
  ∀u v,u ≠ v->((incident ab S' u∩incident ab S' v).card:zP)<=Λ:=by
 intro u v huv
 have h:(incident ab S' u∩incident ab S' v).card<=
   (incident ab S u∩incident ab S v).card:=
  K6 (aa3 (Ec ab hS u) (Ec ab hS v))
 exact (show ((incident ab S' u∩incident ab S' v).card:zP)<=
  (incident ab S u∩incident ab S v).card by exact_mod_cast h).trans (hc u v huv)
lemma O4 {ab:E->Finset V} {S:Finset E} {W W':Finset V}
  {D e Λ:zP} (bd:0<=Λ) (ah:∀a∈S,ab a ⊆ W)
  (eN:∀v∈W', |((incident ab S v).card:zP)-D| <=e)
  (hc:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:zP)<=Λ):
  ∀v∈W', |((incident ab (aV ab S W') v).card:zP)-D| <=
   e+(W\W').card*Λ:=by
 intro v o
 have t:=abs_le.mp (eN v o)
 have J:=w6 ah o (hc v)
 have O:((incident ab (aV ab S W') v).card:zP)<=
   (incident ab S v).card:=by
  exact_mod_cast K6 (e6 ab S W' v)
 have he:0<=((W\W').card:zP)*Λ:=U4 (VO _) bd
 exact abs_le.mpr ⟨by linarith [t.1],by linarith [t.2]⟩
theorem Ih [Fintype E] {r:UZ} {ε δ θ b6 K:zP}
  (dJ:∀(ab:E->Finset V) (W:Finset V) (S:Finset E) (D Λ:zP),
   (∀e∈S,ab e ⊆ W)->(∀e∈S,(ab e).card=r)->
   0< D->0<=Λ->
   (∀x∈W, |((incident ab S x).card:zP)-D| <=δ*D)->
   (∀x y,x ≠ y->((incident ab S x∩incident ab S y).card:zP)<=Λ)->
   b6<=W.card->Λ<=θ*D->1<=θ*D->(W.card:zP)*Λ<=K*D->
   ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
    (1-ε)*W.card<=((M.biUnion ab).card:zP))
  {ab:E->Finset V} {W:Finset V} {S:Finset E} {B:Finset V}
  {D Λ e:zP} (ah:∀a∈S,ab a ⊆ W)
  (hr:∀a∈S,(ab a).card=r) (hD:0< D) (bd:0<=Λ)
  (as:∀v∈W\B, |((incident ab S v).card:zP)-D| <=e)
  (ap:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:zP)<=Λ)
  (an:e+B.card*Λ<=δ*D) (hN:b6<=(W\B).card)
  (db:Λ<=θ*D) (ef:1<=θ*D) (hK:(W.card:zP)*Λ<=K*D):
  ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
   (1-ε)*(W\B).card<=(M.card:zP)*r:=by
 let S':=aV ab S (W\B)
 have J:S' ⊆ S:=kC ab S (W\B)
 have ac:((W\(W\B)).card:zP)*Λ<=(B.card:zP)*Λ:=by
  apply sW _ bd
  exact_mod_cast K6 (show W\(W\B)⊆ B by
   intro v t
   by_contra hn
   exact (Finset.mem_sdiff.mp t).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp t).1,hn⟩))
 have cM (v) (t:v∈W\B): |((incident ab S' v).card:zP)-D| <=δ*D:=
  (O4 bd ah as ap v t).trans (by linarith)
 have O:((W\B).card:zP)*Λ<=K*D:=
  (sW (by exact_mod_cast K6 YS) bd).trans hK
 obtain ⟨M,hM,hm,aC⟩:=dJ ab (W\B) S' D Λ
  (λ a o=>kD ab S (W\B) o)
  (λ a o=>hr a (J o)) hD bd cM
  (Gt J ap) hN db ef O
 refine ⟨M,hM.trans J,hm,?_⟩
 rwa [Packing.NY hm (λ a o=>hr a (J (hM o))),ZU] at aC
end aR.bY
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:UZ} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (Me q) E] [Fintype E] [U3 E]
 {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->UZ) [NeZero (period L)]
lemma Od (R K:UZ) (i:ι) (a:Me q) (ω:Fin K->aY L):
  aZ L R K i a ω=if a∈cV L R K i ω then 1 else 0:=by
 classical
 have h:aZ L R K i a ω=0\/aZ L R K i a ω=1:=by
  unfold aZ e5
  split_ifs<;>simp
 simp only [gT]
 rcases h with h | h<;>simp [h]
theorem yD (R K:UZ) (f:ι->E→ₗ[Me q] Me q)
  (i:ι) (hf:f i ≠ 0) (a:Me q) (ω:Fin K->aY L)
  (ha:a∈cV L R K i ω):
  ((bY.incident (FiniteField.cW f)
   (FiniteField.i6 f (λ j=>cV L R K j ω)) (i,a)).card:zP)=
    ((y9 E:zP)/q)*f6 L R K f i a ω:=by
 classical
 let C:ι->Finset (Me q):=λ j=>cV L R K j ω
 let F:=FiniteField.fiber (f i) a
 have t (x:E):(∏ j:{j:ι//j ≠ i},aZ L R K j.val (f j.val x) ω)=
   if∀j,j ≠ i->f j x∈C j then (1:zP) else 0:=by
  simp only [Od,Fintype.prod_boole,Subtype.forall,C]
 have O:(∑ x:{y:E//f i y=a},
   ∏ j:{j:ι//j ≠ i},aZ L R K j.val (f j.val x.val) ω)=
   ((F.filter λ x=>∀j,j ≠ i->f j x∈C j).card:zP):=by
  simp_rw [t]
  rw [<-Finset.sum_subtype F (λ x=>FiniteField.mem_fiber (f i) a x)
   (λ x=>if∀j,j ≠ i->f j x∈C j then (1:zP) else 0)]
  simp
 have hF:(0:zP)< F.card:=by
  exact_mod_cast (FiniteField.Ci (f i) a).symm ▸ FiniteField.MZ hf a
 have hq:(0:zP)< q:=by exact_mod_cast p8 q
 have J:(y9 E:zP)=(q:zP)*F.card:=by
  have h:=FiniteField.p7 hf a
  rw [abF,<-FiniteField.Ci] at h;exact_mod_cast h
 have o:=FiniteField.L9 f C i ha
 change (bY.incident (FiniteField.cW f)
  (FiniteField.i6 f C) (i,a))=F.filter (λ x=>∀j,j ≠ i->f j x∈C j) at o
 rw [o,f6,aD.mean,O,<-FiniteField.Ci,J];change _=((q:zP)*F.card/q)*(_/(F.card:zP));field_simp
end aR.Slots
noncomputable section
open scoped BigOperators
universe u v
namespace aR.Slots
variable {ι:Type u} [Fintype ι] [LinearOrder ι] [Nontrivial ι]
 (L:ι->UZ) [NeZero (period L)]
theorem tq (hL:∀i,0< L i/\Odd (L i))
  {η:zP} (bE:0< η) (hO:η<=1/4):
  ∃t β Q:zP,0< t/\0< β/\
   ∀(q:UZ) [Fact q.Prime] (E:Type v) [AddCommGroup E] [Module (Me q) E]
    [Fintype E] [U3 E] (f:ι->E→ₗ[Me q] Me q),
    (∀i,f i ≠ 0)->XO (λ i j=>∀c:Me q,f j ≠ c • f i)->
    Q<=q->∀(R K:UZ),0< R->2*K*R< q->
    (1-η/4)*(q:zP)/(2*period L)<=(K:zP)*((R:zP)/period L-2)->
    ∀(ω:Fin K->aY L),
    ((c8 L R K f t ω).card:zP)<=β*q->
    ∃M:Finset E,
     M ⊆ FiniteField.i6 f (λ i=>cV L R K i ω)/\
     Packing.IsMatching (FiniteField.cW f) M/\
     (1-η)*(q:zP)/(2*period L)<=M.card:=by
 classical
 let r:=y9 ι
 have hr:1<=r:=(YH (α:=ι))
 have ge:(0:zP)< r:=by exact_mod_cast hr
 have iv:(1:zP)<=r:=by exact_mod_cast hr
 let P:zP:=period L
 have hP:0< P:=by dsimp [P]; exact_mod_cast p8 (period L)
 let c:zP:=(1/(2*P))^(r-1)
 have hc:0< c:=by dsimp [c]; positivity
 obtain ⟨δ,θ,b6,aw,h7,ca,hm⟩:=bY.wI
  r hr (ε:=η/4) (K:=(r:zP)/c) (by positivity) (aaP ge hc)
 let t:=δ*c/4
 let β:=min t (η*r/(8*P))
 let Q:=max (4*P*b6) (1/(θ*c))
 have ht:0< t:=by dsimp [t]; positivity
 have aX:0< β:=lt_min ht (by positivity)
 refine ⟨t,β,Q,ht,aX,?_⟩;intro q _ E _ _ _ _ f hf bP fv R K hR hq cu ω cn
 let C:ι->Finset (Me q):=λ i=>cV L R K i ω
 let W:=FiniteField.je C
 let S:=FiniteField.i6 f C
 let B:=c8 L R K f t ω
 let ab:=FiniteField.cW f
 let o:zP:=(y9 E:zP)/q
 let D:=c*o
 let O:=o/q
 let base:zP:=(r:zP)*q/(2*P)
 have cp:(0:zP)< q:=by exact_mod_cast p8 q
 have bb:0< o:=aaP (by exact_mod_cast YH (α:=E)) cp
 have hD:0< D:=Yo hc bb
 have bd:0<=O:=(aaP bb cp).le
 have cx:0< base:=by dsimp [base]; positivity
 have ae:B ⊆ W:=aaW _ _
 have aN:(1-η/4)*base<=(W.card:zP):=by
  rw [FiniteField.zA,adh]
  calc
   _=∑ _i:ι,(1-η/4)*(q:zP)/(2*P):=by
    simp only [Xg,Xm,Yd];dsimp [base,r];ring
   _<=_:=S6 (λ i _=>
    cu.trans (zL L hR (hL i) hq ω).1)
 have aj:(B.card:zP)<=(η/4)*base:=by
  have hb:=sW (YJ t (η*r/(8*P))) cp.le
  have h:=cn.trans hb
  apply h.trans_eq;change (η*(r:zP)/(8*P))*(q:zP)=(η/4)*((r:zP)*q/(2*P));ring
 have gs:(1-η/2)*base<=((W\B).card:zP):=by
  have he:((W\B).card:zP)+(B.card:zP)=W.card:=by
   exact_mod_cast acA ae
  linarith
 have ac:(q:zP)/(4*P)<=((W\B).card:zP):=by
  apply acP _ gs
  have hb:(q:zP)/(2*P)<=base:=by
   dsimp [base]
   exact S7
    (by simpa only [Zd] using sW iv cp.le) (by positivity)
  calc
   _=(1/2)*((q:zP)/(2*P)):=by ring
   _<=(1-η/2)*base:=Zn (by linarith) hb (by positivity) (by linarith)
 have hN:b6<=((W\B).card:zP):=by
  apply acP _ ac
  apply (XF (by positivity:0< 4*P)).mpr
  have h:=(YC (4*P*b6) (1/(θ*c))).trans fv
  nlinarith only [h]
 obtain ⟨i,j,aM⟩:=Fintype.exists_pair_of_one_lt_card (Fintype.one_lt_card (α:=ι))
 have ad:(q:zP)<=o:=by
  have h:=FiniteField.K3 (hf i) (bP aM)
  rw [abF] at h
  have h':(q:zP)^2<=y9 E:=by exact_mod_cast h
  apply (XF cp).mpr;nlinarith only [h']
 have gq:1<=θ*c*q:=by
  have h:=(YM (4*P*b6) (1/(θ*c))).trans fv
  have h':=(k4 (Yo h7 hc)).mp h
  nlinarith only [h']
 have db:O<=θ*D:=by
  apply (k4 cp).mpr
  have h:=sW gq bb.le
  dsimp [D];nlinarith only [h]
 have ef:1<=θ*D:=by
  have h:=EH ad (Yo h7 hc).le
  dsimp [D];nlinarith only [h,gq]
 have ah:∀e∈S,ab e ⊆ W:=λ _ he=>FiniteField.KQ he
 have J:∀e∈S,(ab e).card=r:=λ e _=>FiniteField.Ol f e
 have ap:∀u v,u ≠ v->
   ((bY.incident ab S u∩bY.incident ab S v).card:zP)<=O:=by
  intro u v huv
  have h:=FiniteField.wO f hf bP S u v huv
  rw [abF] at h;simp only [Finset.filter_and] at h
  change ((S.filter (λ y=>u∈FiniteField.cW f y)∩
   S.filter (λ y=>v∈FiniteField.cW f y)).card:zP)<=O
  calc
   _<=(y9 E:zP)/(q:zP)^2:=h
   _=_:=by simp only [O,o]; ring
 have as (v) (hv:v∈W\B):
   |((bY.incident ab S v).card:zP)-D| <=t*o:=by
  obtain ⟨iR,ay⟩:=Finset.mem_sdiff.mp hv
  have ha:v.2∈C v.1:=(FiniteField.Bv C v.1 v.2).mp iR
  have cH: |f6 L R K f v.1 v.2 ω-c| <=t:=by
   apply acQ (Ws _);intro hh
   exact ay ((jt L R K f t ω v.1 v.2).mpr
    ⟨(gT L R K v.1 ω v.2).mp ha,hh⟩)
  rw [yD L R K f v.1 (hf v.1) v.2 ω ha];change |o*f6 L R K f v.1 v.2 ω-c*o| <=t*o
  rw [show o*f6 L R K f v.1 v.2 ω-c*o=
   o*(f6 L R K f v.1 v.2 ω-c) by ring,Wt,KO bb]
  nlinarith only [EH cH bb.le]
 have an:t*o+(B.card:zP)*O<=δ*D:=by
  have hb:(B.card:zP)*O<=β*o:=by
   calc
    _<=(β*q)*O:=sW cn bd
    _=_:=by dsimp [O]; field_simp
  have d3:=sW (ZP t (η*r/(8*P))) bb.le
  have he:δ*D=4*t*o:=by dsimp [D,t]; ring
  rw [he];nlinarith [U4 ht.le bb.le]
 have hK:(W.card:zP)*O<=((r:zP)/c)*D:=by
  have hW:(W.card:zP)<=(r:zP)*q:=by
   exact_mod_cast (by simpa only [abF] using FiniteField.I8 C)
  calc
   _<=((r:zP)*q)*O:=sW hW bd
   _=_:=by dsimp [O,D]; field_simp
 obtain ⟨M,fX,gw,aC⟩:=bY.Ih
  (hm (ι × Me q) E) ah J hD bd as ap an hN db ef hK
 refine ⟨M,fX,gw,?_⟩
 have aa:(1-η)*base<=(1-η/4)*((W\B).card:zP):=by
  have h:=EH gs (show 0<=1-η/4 by linarith)
  have az:=U4 bE.le cx.le
  have au:=U4 (X7 η) cx.le
  nlinarith only [h,az,au]
 have dm:=aa.trans aC
 apply (Zq ge).mp;change (r:zP)*((1-η)*(q:zP)/(2*P))<=(r:zP)*M.card
 calc
  _=(1-η)*base:=by
   change (r:zP)*((1-η)*(q:zP)/(2*P))=(1-η)*((r:zP)*q/(2*P));ring
  _<=(M.card:zP)*r:=dm
  _=_:=Y1 _ _
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:UZ} [NeZero q]
lemma Fh (U:Finset UZ):
  (Finset.univ.filter (λ a:Me q=>folded a∈U)).card<=2*U.card:=by
 have t:Finset.univ.filter (λ a:Me q=>folded a∈U)⊆
   U.image (λ n:UZ=>(n:Me q))∪U.image (λ n:UZ=> -(n:Me q)):=by
  intro a J
  have o:=(Finset.mem_filter.mp J).2
  rcases Dl a with h | h
  ·
   exact aaN _ (Finset.mem_image.mpr ⟨folded a,o,h⟩)
  ·
   apply aak
   exact Finset.mem_image.mpr ⟨folded a,o,by rw [h,aaO]⟩
 have az:=(K6 t).trans (aaX _ _)
 have au:=Finset.card_image_le (s:=U) (f:=λ n:UZ=>(n:Me q))
 have O:=Finset.card_image_le (s:=U) (f:=λ n:UZ=> -(n:Me q))
 omega
def qC (P R K c:UZ):Prop:=
 1<=c/\c<=K*R/\P<=(c-1)%R/\(c-1)%R+P< R
def wA (P R K n:UZ):Finset UZ:=by
 classical
 exact (aa1 (n+1)).filter λ c=>¬qC P R K c
def Ac (P R k:UZ):Finset UZ:=
 Xd (k*R+1) (k*R+P)∪Xd ((k+1)*R-P+1) ((k+1)*R)
lemma Q8 {P R:UZ} (hP:P<=R) (k:UZ):
  (Ac P R k).card<=2*P:=by
 have J:P<=(k+1)*R:=hP.trans (Nat.le_mul_of_pos_left R (acH k))
 have t:(Xd (k*R+1) (k*R+P)).card=P:=by rw [Nat.card_Icc]; omega
 have o:(Xd ((k+1)*R-P+1) ((k+1)*R)).card=P:=by rw [Nat.card_Icc]; omega
 have h:=aaX (Xd (k*R+1) (k*R+P))
  (Xd ((k+1)*R-P+1) ((k+1)*R))
 rw [t,o] at h
 exact h.trans_eq (by omega)
lemma Ml {P R K n:UZ} (hR:0< R) (hP:P<=R):
  wA P R K n ⊆ ({0}∪Xd (K*R+1) n)∪
   (aa1 K).biUnion (Ac P R):=by
 classical
 intro c hc;obtain ⟨O,cn⟩:=Finset.mem_filter.mp hc
 have O:c<=n:=by simpa only [Finset.mem_range,Nat.lt_add_one_iff] using O
 by_cases af:c=0
 ·
  subst c;simp
 by_cases ab:K*R< c
 ·
  exact aaN _ (aak _
   (Finset.mem_Icc.mpr ⟨by omega,O⟩))
 have gn:1<=c:=by omega
 have t:c<=K*R:=by omega
 let k:=(c-1)/R
 let m:=(c-1)%R
 have hk:k< K:=by
  apply (Nat.div_lt_iff_lt_mul hR).mpr;omega
 have hm:m< R:=acy _ hR
 have he:c=k*R+m+1:=by
  have h:=aaC (c-1) R
  dsimp [k,m];nlinarith only [h,ab2 gn]
 have o:¬(P<=m/\m+P< R):=by
  intro h;exact cn ⟨gn,t,h⟩
 apply aak;apply Finset.mem_biUnion.mpr;refine ⟨k,Finset.mem_range.mpr hk,?_⟩;dsimp [Ac]
 by_cases a1:m< P
 ·
  apply aaN;apply Finset.mem_Icc.mpr
  constructor<;>omega
 ·
  have aG:R<=m+P:=by
   by_contra hr
   exact o ⟨Nat.le_of_not_gt a1,Nat.lt_of_not_ge hr⟩
  have J:P<=(k+1)*R:=hP.trans (Nat.le_mul_of_pos_left R (acH k))
  apply aak;apply Finset.mem_Icc.mpr
  constructor<;>nlinarith [ab2 J]
lemma K4 {P R K n:UZ} (hR:0< R) (hP:P<=R) (hn:K*R<=n):
  (wA P R K n).card<=1+(n-K*R)+2*K*P:=by
 have aq:=K6 (Ml (K:=K) (n:=n) hR hP)
 have O:=aaX ({0}∪Xd (K*R+1) n)
  ((aa1 K).biUnion (Ac P R))
 have J:=aaX ({0}:Finset UZ) (Xd (K*R+1) n)
 have t:(Xd (K*R+1) n).card=n-K*R:=by rw [Nat.card_Icc]; omega
 have o:((aa1 K).biUnion (Ac P R)).card<=2*K*P:=by
  calc
   _<=∑ k∈aa1 K,(Ac P R k).card:=Zk
   _<=∑ _k∈aa1 K,2*P:=
    S6 (λ k _=>Q8 hP k)
   _=_:=by simp [Nat.mul_assoc,adf,Nat.mul_left_comm]
 rw [Finset.card_singleton,t] at J;omega
lemma QI {P R K c:UZ} (hR:0< R) (h:qC P R K c):
  (c-1)/R< K:=by
 apply (Nat.div_lt_iff_lt_mul hR).mpr;rcases h with ⟨t,o,_,_⟩;omega
lemma RV {P R K c:UZ} (hR:0< R) (h:qC P R K c):
  (c-1)/R*R+1+P<=c/\c+P<=((c-1)/R+1)*R:=by
 have he:=aaC (c-1) R
 rcases h with ⟨o,_,J,t⟩
 constructor<;>nlinarith only [he,ab2 o,J,t]
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι J X:Type*} [Fintype ι] [LinearOrder ι] [Fintype J] [Fintype X]
 (L:ι->UZ) [NeZero (period L)] {q:UZ} [NeZero q]
def kW (R K:UZ) (am:Fin K) (i:J->ι) (a:J->Me q):Prop:=
 (∀j,FiniteField.chunk R (a j)< K)/\
  (∀j,iG L R (i j) (a j))/\
  Xi (λ j=>FiniteField.chunk R (a j))/\
  ∀j,FiniteField.chunk R (a j)≠ am.val
def g7 (R K:UZ) (i:J->ι) (a:X->J->Me q)
  (x:X) (ω:Fin K->aY L):zP:=∏ j,aZ L R K (i j) (a x j) ω
def lZ (R K:UZ) (am:Fin K) (i:J->ι) (a:X->J->Me q):Finset X:=by
 classical
 exact Finset.univ.filter λ x=>¬kW L R K am i (a x)
def lH (R K:UZ) (am:Fin K) (i:J->ι) (a:X->J->Me q):
  Finset (X × X):=by
 classical
 exact Finset.univ.filter λ z=>¬kW L R K am (ZG i i)
  (ZG (a z.1) (a z.2))
lemma Lh (R K:UZ) (i:J->ι) (a:X->J->Me q)
  (x:X) (ω:Fin K->aY L):
  0<=g7 L R K i a x ω/\g7 L R K i a x ω<=1:=by
 constructor
 ·
  exact Finset.prod_nonneg λ j _=>(jd L R K (i j) (a x j) ω).1
 ·
  exact Finset.prod_le_one (λ j _=>(jd L R K (i j) (a x j) ω).1)
   (λ j _=>(jd L R K (i j) (a x j) ω).2)
lemma qI {κ S:Type*} [Fintype κ] [U3 κ] [Fintype S] [Nonempty S]
  (k:κ) (V:S->zP):aD.mean (λ ω:κ->S=>V (ω k))=aD.mean V:=by
 classical
 have h:=aD.y5 (λ _:Unit=>k)
  (λ a b _=>Subsingleton.elim a b) (λ _:Unit=>V)
 simpa using h
lemma Tz [Nonempty X] (R K:UZ) (am:Fin K)
  (i:J->ι) (a:X->J->Me q) (V:aY L->zP) (hV:∀u,0<=V u):
  let p:zP:=1/(2*(period L:zP))
  aD.mean (λ ω:Fin K->aY L=>V (ω am)*
   (aD.mean (λ x=>g7 L R K i a x ω)-p^y9 J)^2)<=
   (((lH L R K am i a).card:zP)/(y9 X:zP)^2+
    2*p^y9 J*((lZ L R K am i a).card:zP)/y9 X)*aD.mean V:=by
 classical
 dsimp only
 let p:zP:=1/(2*(period L:zP))
 have hp:0<=p:=by dsimp [p]; positivity
 have ij:p<=1:=by
  have hP:(1:zP)<=period L:=by exact_mod_cast (p8 (period L))
  apply (ZS (by positivity:(0:zP)< 2*(period L:zP))).mpr
  linarith
 have bj (x:X) (hx:x∉lZ L R K am i a):
   aD.mean (λ ω:Fin K->aY L=>V (ω am)*g7 L R K i a x ω)=
    p^y9 J*aD.mean (λ ω:Fin K->aY L=>V (ω am)):=by
  have hg:kW L R K am i (a x):=by
   simpa only [lZ,ZD,Kq,ac5,not_not] using hx
  rw [qI]
  have h:=p9 L R K am i (a x) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 V
  change aD.mean (λ ω=>V (ω am)*g7 L R K i a x ω)=
   aD.mean V*p^y9 J at h
  exact h.trans (Y1 _ _)
 have cl (z:X × X) (hz:z∉lH L R K am i a):
   aD.mean (λ ω:Fin K->aY L=>V (ω am)*
    (g7 L R K i a z.1 ω*g7 L R K i a z.2 ω))=
    (p^y9 J)^2*aD.mean (λ ω:Fin K->aY L=>V (ω am)):=by
  have hg:kW L R K am (ZG i i) (ZG (a z.1) (a z.2)):=by
   simpa only [lH,ZD,Kq,ac5,not_not] using hz
  have h:=p9 L R K am (ZG i i) (ZG (a z.1) (a z.2))
   hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 V
  simp only [Fintype.prod_sum_type,abk,abj,Fintype.card_sum,pow_add] at h
  change aD.mean (λ ω:Fin K->aY L=>V (ω am)*
   (g7 L R K i a z.1 ω*g7 L R K i a z.2 ω))=
    aD.mean V*(p^y9 J*p^y9 J) at h
  rw [qI]
  exact h.trans (by ring)
 have h:=aD.rG
  (λ ω:Fin K->aY L=>V (ω am)) (g7 L R K i a)
  (lZ L R K am i a) (lH L R K am i a)
  (λ ω=>hV (ω am)) (Lh L R K i a) (aay hp _)
  (Z1 hp ij) bj cl
 rw [qI] at h
 exact h.trans_eq (by ring)
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [U3 K] [U3 E]
lemma Fw (f g:E→ₗ[K] K) (a:K) (B:Finset K):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1∈B then (1:zP) else 0)=
   (((fiber f a).filter λ x=>g x∈B).card:zP)/(fiber f a).card:=by
 have o:(∑ x:{y:E//f y=a},if g x.1∈B then (1:zP) else 0)=
   (((fiber f a).filter λ x=>g x∈B).card:zP):=by
  rw [<-Finset.sum_subtype (fiber f a) (λ x=>mem_fiber f a x)
   (λ x=>if g x∈B then (1:zP) else 0)]
  simp
 rw [aD.mean,o,<-Ci]
lemma wZ {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (B:Finset K):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1∈B then (1:zP) else 0)=
   (B.card:zP)/y9 K:=by
 rw [Fw];exact kH hf bQ a B
lemma RM {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a v:K) (B:Finset K):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1+v∈B then (1:zP) else 0)=
   (B.card:zP)/y9 K:=by
 let t:=B.image (λ b=>b-v)
 have cB (x:E):g x+v∈B↔g x∈t:=by
  constructor
  ·
   intro o;exact Finset.mem_image.mpr ⟨g x+v,o,add_sub_cancel_right _ _⟩
  ·
   intro o;obtain ⟨b,O,he⟩:=Finset.mem_image.mp o
   have J:g x+v=b:=by rw [<-he]; exact acN _ _
   simpa only [J] using O
 simp only [cB];rw [wZ hf bQ];dsimp [t];rw [Y9 _ sub_left_injective]
lemma r4 {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (h:E->K) (B:Finset K):
  aD.mean (λ z:{y:E//f y=a}× {y:E//f y=a}=>
   if g z.1.1+h z.2.1∈B then (1:zP) else 0)=(B.card:zP)/y9 K:=by
 obtain ⟨x,o⟩:=linearForm_surjective hf a
 let _:Nonempty {y:E//f y=a}:=⟨⟨x,o⟩⟩
 rw [aD.Nj,aD.WA];simp only [RM hf bQ,aD.kB]
def cI (f g:E→ₗ[K] K) (B:Finset K):Finset K:=by
 classical
 exact Finset.univ.filter λ a=>∃c:K,g=c • f/\c*a∈B
lemma lT (f g:E→ₗ[K] K) (B:Finset K) (a:K):
  a∈cI f g B↔∃c:K,g=c • f/\c*a∈B:=by
 classical
 simp [cI]
lemma oa {f g:E→ₗ[K] K} (hf:f ≠ 0) (hg:g ≠ 0)
  (B:Finset K):(cI f g B).card<=B.card:=by
 classical
 by_cases h:∃c:K,g=c • f
 ·
  obtain ⟨c,o⟩:=h
  have J:=RI hg o
  have aq:(cI f g B).image (λ a=>c*a)⊆ B:=by
   intro y O;obtain ⟨a,t,rfl⟩:=Finset.mem_image.mp O;obtain ⟨d,hd,eF⟩:=(lT f g B a).mp t;rwa [<-TQ hf o hd] at eF
  have a5:=K6 aq
  rwa [Y9 _ (λ x y h=>acv J h)] at a5
 ·
  have he:cI f g B=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro a t;obtain ⟨c,o,_⟩:=(lT f g B a).mp t;exact h ⟨c,o⟩
  rw [he,ZE];exact Nat.zero_le _
lemma o9 {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (a:K) (B:Finset K) (ha:a∉cI f g B):
  (((fiber f a).filter λ x=>g x∈B).card:zP)/(fiber f a).card<=
   (B.card:zP)/y9 K:=by
 apply j6 hf a B;intro c t o;exact ha ((lT f g B a).mpr ⟨c,t,o⟩)
lemma kF {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (a:K) (B:Finset K) (ha:a∉cI f g B):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1∈B then (1:zP) else 0)<=
   (B.card:zP)/y9 K:=by
 rw [Fw];exact o9 hf a B ha
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:UZ} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (Me q) E] [Fintype E] [U3 E]
lemma DA {f g h:E→ₗ[Me q] Me q}
  (hf:f ≠ 0) {R:UZ} (hR:0< R) (a:Me q)
  (hm:a∉cI f (g-h) (b9 q R))
  (hp:a∉cI f (g+h) (b9 q R)):
  aD.mean (λ x:{y:E//f y=a}=>
   if g x.1 ≠ 0/\h x.1 ≠ 0/\chunk R (g x.1)=chunk R (h x.1) then (1:zP) else 0)<=
   2*(2*(R:zP)+1)/q:=by
 classical
 have aU (x:{y:E//f y=a}):
   (if g x.1 ≠ 0/\h x.1 ≠ 0/\chunk R (g x.1)=chunk R (h x.1) then (1:zP) else 0)<=
   (if (g-h) x.1∈b9 q R then 1 else 0)+
    (if (g+h) x.1∈b9 q R then 1 else 0):=by
  by_cases o:g x.1 ≠ 0/\h x.1 ≠ 0/\chunk R (g x.1)=chunk R (h x.1)
  ·
   have t:=j7 hR o.1 o.2.1 o.2.2
   simp only [o,Zr,LinearMap.sub_apply,LinearMap.add_apply]
   rcases t with t | t<;>simp [t]<;>split_ifs<;>norm_num
  ·
   simp only [o,Wv]
   split_ifs<;>norm_num
 have e7:=kF hf a (b9 q R) hm
 have J:=kF hf a (b9 q R) hp
 have O:=aD.j5 aU
 rw [aD.VJ] at O
 have a5:((b9 q R).card:zP)<=2*(R:zP)+1:=by
  exact_mod_cast qX (q:=q) R
 have hq:(0:zP)< q:=by exact_mod_cast (Fact.out:q.Prime).pos
 have ej:=S7 a5 hq.le
 simp only [abF] at e7 J;rw [Yt];linarith only [O,e7,J,ej]
lemma j8 {f g:E→ₗ[Me q] Me q}
  (hf:f ≠ 0) (bQ:∀c:Me q,g ≠ c • f) (h:E->Me q)
  {R:UZ} (hR:0< R) (a:Me q):
  aD.mean (λ z:{y:E//f y=a}× {y:E//f y=a}=>
   if g z.1.1 ≠ 0/\h z.2.1 ≠ 0/\chunk R (g z.1.1)=chunk R (h z.2.1)
    then (1:zP) else 0)<=2*(2*(R:zP)+1)/q:=by
 classical
 have aU (z:{y:E//f y=a}× {y:E//f y=a}):
   (if g z.1.1 ≠ 0/\h z.2.1 ≠ 0/\chunk R (g z.1.1)=chunk R (h z.2.1) then (1:zP) else 0)<=
   (if g z.1.1-h z.2.1∈b9 q R then 1 else 0)+
    (if g z.1.1+h z.2.1∈b9 q R then 1 else 0):=by
  by_cases o:g z.1.1 ≠ 0/\h z.2.1 ≠ 0/\chunk R (g z.1.1)=chunk R (h z.2.1)
  ·
   have t:=j7 hR o.1 o.2.1 o.2.2
   simp only [o,Zr]
   rcases t with t | t<;>simp [t]<;>split_ifs<;>norm_num
  ·
   simp only [o,Wv]
   split_ifs<;>norm_num
 have e7:=r4 hf bQ a (λ x=> -h x) (b9 q R)
 have J:=r4 hf bQ a h (b9 q R)
 have O:=aD.j5 aU
 rw [aD.VJ] at O
 have a5:((b9 q R).card:zP)<=2*(R:zP)+1:=by
  exact_mod_cast qX (q:=q) R
 have hq:(0:zP)< q:=by exact_mod_cast (Fact.out:q.Prime).pos
 have ej:=S7 a5 hq.le
 simp only [abF,<-sub_eq_add_neg] at e7 J;rw [Yt];linarith only [O,e7,J,ej]
lemma uW {g h:E→ₗ[Me q] Me q}
  (iu:∀c:Me q,h ≠ c • g):g+h ≠ 0:=by
 intro he;apply iu (-1)
 have o:h= -g:=eq_neg_of_add_eq_zero_left (by simpa only [qO] using he)
 rw [o];ext x;simp only [acV,LinearMap.neg_apply,Zb,neg_mul,Zd]
lemma uY {g h:E→ₗ[Me q] Me q}
  (iu:∀c:Me q,h ≠ c • g):g-h ≠ 0:=by
 intro he;apply iu 1;simpa only [abX] using (sub_eq_zero.mp he).symm
end aR.FiniteField
noncomputable section
open scoped BigOperators Classical
namespace aR.Slots
lemma jF {X:Type*} [Fintype X] {P Q:X->Prop}
  [DecidablePred P] [DecidablePred Q] (h:∀x,P x↔Q x):
  aD.mean (λ x=>if P x then (1:zP) else 0)=
   aD.mean (λ x=>if Q x then 1 else 0):=by
 apply congrArg aD.mean;funext x
 exact ite_congr (propext (h x)) (λ _=>rfl) (λ _=>rfl)
private lemma Ud {X T:Type*} [Fintype T]
  (B:X->Prop) (A:T->X->Prop) (h:∀x,B x->∃t,A t x) (x:X):
  (if B x then (1:zP) else 0)<=∑ t,if A t x then 1 else 0:=by
 by_cases o:B x
 ·
  obtain ⟨t,J⟩:=h x o
  simpa only [o,J,Zr] using
   (Yz (f:=λ u=>if A u x then (1:zP) else 0)
    (λ u (_:u∈(Zt:Finset T))=>
    by split_ifs<;>norm_num) (Kq t))
 ·
  simp only [o,Wv]
  exact aaf (λ _ _=>by split_ifs<;>norm_num)
variable {ι J X:Type*} [Fintype ι] [LinearOrder ι] [Fintype J] [Fintype X]
 (L:ι->UZ) [NeZero (period L)] {q:UZ} [NeZero q]
private def kT (R K:UZ) (am:Fin K) (a:X->J->Me q):
  (J ⊕ (J × J)⊕ J)->X->Prop
 | .inl j,x=>¬FiniteField.qC (period L) R K (FiniteField.folded (a x j))
 | .inr (.inl (j,l)),x=>j ≠ l/\a x j ≠ 0/\a x l ≠ 0/\
   FiniteField.chunk R (a x j)=FiniteField.chunk R (a x l)
 | .inr (.inr j),x=>a x j ≠ 0/\FiniteField.chunk R (a x j)=am.val
private lemma Vq {R K:UZ} (hR:0< R) (am:Fin K)
  (i:J->ι) (hi:∀j,0< L (i j)) (a:X->J->Me q) (x:X)
  (hx:¬kW L R K am i (a x)):
  ∃t,kT L R K am a t x:=by
 by_cases o:∀j,FiniteField.qC (period L) R K (FiniteField.folded (a x j))
 ·
  have O (j:J):a x j ≠ 0:=by
   intro h
   have h1:=(o j).1
   simpa [h] using h1
  by_cases he:Xi (λ j=>FiniteField.chunk R (a x j))
  ·
   by_cases ha:∀j,FiniteField.chunk R (a x j)≠ am.val
   ·
    apply aaz;apply hx
    refine ⟨λ j=>FiniteField.QI hR (o j),?_,he,ha⟩
    intro j
    have hm:=FiniteField.RV hR (o j)
    exact T8 L R (i j) (hi j) (a x j) hm.1 hm.2
   ·
    obtain ⟨j,hj⟩:=not_forall.mp ha;exact ⟨.inr (.inr j),O j,not_not.mp hj⟩
  ·
   obtain ⟨j,l,gk,a6⟩:=Function.not_injective_iff.mp he;exact ⟨.inr (.inl (j,l)),a6,O j,O l,gk⟩
 ·
  obtain ⟨j,hj⟩:=not_forall.mp o;exact ⟨.inl j,hj⟩
theorem r8 {R K:UZ} (hR:0< R) (am:Fin K)
  (i:J->ι) (hi:∀j,0< L (i j)) (a:X->J->Me q)
  {b c:zP} (hc:0<=c)
  (hsite:∀j,aD.mean (λ x=>
   if¬FiniteField.qC (period L) R K (FiniteField.folded (a x j)) then 1 else 0)<=b)
  (dt:∀j l,j ≠ l->aD.mean (λ x=>
   if a x j ≠ 0/\a x l ≠ 0/\FiniteField.chunk R (a x j)=FiniteField.chunk R (a x l)
    then 1 else 0)<=c)
  (hanchor:∀j,aD.mean (λ x=>
   if a x j ≠ 0/\FiniteField.chunk R (a x j)=am.val then 1 else 0)<=c):
  ((lZ L R K am i a).card:zP)/y9 X<=
   y9 J*b+((y9 J:zP)^2+y9 J)*c:=by
 have h:aD.mean (λ x=>if¬kW L R K am i (a x) then 1 else 0)<=
   aD.mean (λ x=>∑ t,if kT L R K am a t x then 1 else 0):=by
  apply aD.j5;intro x
  have hx:=Ud (λ x=>¬kW L R K am i (a x))
   (kT L R K am a) (Vq L hR am i hi a) x
  by_cases o:¬kW L R K am i (a x)<;>simpa only [o,Zr,Wv] using hx
 have hm:aD.mean (λ x=>if¬kW L R K am i (a x) then 1 else 0)=
   ((lZ L R K am i a).card:zP)/y9 X:=by
  simpa only [lZ,ZD,Kq,ac5]
   using aD.B7 (lZ L R K am i a)
 rw [aD.Xt] at h
 let bound:(J ⊕ (J × J)⊕ J)->zP:=ZG (λ _=>b) (λ _=>c)
 have O:∑ t,aD.mean (λ x=>if kT L R K am a t x then 1 else 0)<=
   ∑ t,bound t:=by
  apply S6;intro t _;rcases t with j | ⟨j,l⟩ | j
  ·
   exact (jF (P:=λ x=>kT L R K am a (.inl j) x)
    (Q:=λ x=>¬FiniteField.qC (period L) R K (FiniteField.folded (a x j)))
    (λ _=>Iff.rfl)).le.trans (hsite j)
  ·
   by_cases he:j=l
   ·
    simp only [kT,he,ne_eq,not_true_eq_false,false_and,Wv,
     aD.mean,aaM,zero_div]
    exact hc
   ·
    exact (jF
     (P:=λ x=>kT L R K am a (.inr (.inl (j,l))) x)
     (Q:=λ x=>a x j ≠ 0/\a x l ≠ 0/\
      FiniteField.chunk R (a x j)=FiniteField.chunk R (a x l))
     (λ _=>⟨And.right,λ h=>⟨he,h⟩⟩)).le.trans (dt j l he)
  ·
   exact (jF (P:=λ x=>kT L R K am a (.inr (.inr j)) x)
    (Q:=λ x=>a x j ≠ 0/\FiniteField.chunk R (a x j)=am.val)
    (λ _=>Iff.rfl)).le.trans (hanchor j)
 refine hm.symm.trans_le (h.trans (O.trans_eq ?_))
 simp only [bound,acW,abk,abj,
  Xg,Xm,Fintype.card_sum,aaw,
  Yd,abA,ZU]
 ring
end aR.Slots
end
noncomputable section
open scoped BigOperators Classical
namespace aR.Slots
def f8 (P R K q:UZ):zP:=
 (2:zP)*(1+(q/2 - K*R:UZ)+2*K*P)/q
def e4 (R q:UZ):zP:=2*(2*(R:zP)+1)/q
lemma lB (P R K q:UZ):0<=f8 P R K q:=by
 unfold f8
 positivity
lemma g4 (R q:UZ):0<=e4 R q:=by
 unfold e4
 positivity
private lemma Xw {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty Y] (F:X->zP):
  aD.mean (λ z:X × Y=>F z.1)=aD.mean F:=by
 rw [aD.Nj];simp only [aD.kB]
private lemma Yw {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty X] (F:Y->zP):
  aD.mean (λ z:X × Y=>F z.2)=aD.mean F:=by
 rw [aD.Nj]
 change aD.mean (λ _:X=>aD.mean F)=aD.mean F
 exact aD.kB _
private lemma Nc {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty Y]
  {F:X->zP} {b:zP} (h:aD.mean F<=b):
  aD.mean (λ z:X × Y=>F z.1)<=b:=(Xw F).le.trans h
private lemma M8 {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty X]
  {F:Y->zP} {b:zP} (h:aD.mean F<=b):
  aD.mean (λ z:X × Y=>F z.2)<=b:=(Yw F).le.trans h
variable {q:UZ} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (Me q) E] [Fintype E] [U3 E]
lemma Kh {f g:E→ₗ[Me q] Me q} (hf:f ≠ 0)
  (bQ:∀c:Me q,g ≠ c • f) {P R K:UZ}
  (hR:0< R) (hP:P<=R) (hK:K*R<=q/2) (a:Me q):
  aD.mean (λ x:{y:E//f y=a}=>
   if¬FiniteField.qC P R K (FiniteField.folded (g x.1)) then 1 else 0)<=
   f8 P R K q:=by
 let U:=FiniteField.wA P R K (q/2)
 let B:Finset (Me q):=Finset.univ.filter (λ z=>FiniteField.folded z∈U)
 have t (z:Me q):z∈B↔¬FiniteField.qC P R K (FiniteField.folded z):=by
  simp only [B,U,ZD,Kq,ac5,
   FiniteField.wA,Finset.mem_range]
  exact and_iff_right (adg (FiniteField.Vk z))
 have hm:=FiniteField.wZ hf bQ a B
 simp only [t,abF] at hm;rw [hm]
 have o:B.card<=2*(1+(q/2 - K*R)+2*K*P):=
  (FiniteField.Fh U).trans
   (Nat.mul_le_mul_left 2 (FiniteField.K4 hR hP hK))
 apply S7 _ (VO q);exact_mod_cast o
lemma A9 {f g:E→ₗ[Me q] Me q} (hf:f ≠ 0)
  (bQ:∀c:Me q,g ≠ c • f) {R:UZ} (hR:0< R)
  (a:Me q) (ha:a ≠ 0):
  aD.mean (λ x:{y:E//f y=a}=>
   if g x.1 ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a then 1 else 0)<=
   e4 R q:=by
 obtain ⟨x,t⟩:=FiniteField.linearForm_surjective hf a
 let _:Nonempty {y:E//f y=a}:=⟨⟨x,t⟩⟩
 have h:=FiniteField.j8 hf bQ (λ _=>a) hR a
 have o:=(Xw (Y:={y:E//f y=a}) (λ x:{y:E//f y=a}=>
  if g x.1 ≠ 0/\a ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a
   then (1:zP) else 0)).symm.le.trans h
 exact (jF (P:=λ x:{y:E//f y=a}=>
   g x.1 ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a)
  (Q:=λ x:{y:E//f y=a}=>
   g x.1 ≠ 0/\a ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a)
  (λ _=>⟨λ h=>⟨h.1,ha,h.2⟩,λ h=>⟨h.1,h.2.2⟩⟩)).le.trans o
variable {ι J:Type*} [Fintype ι] [LinearOrder ι] [Fintype J]
 (L:ι->UZ) [NeZero (period L)]
theorem EW {f:E→ₗ[Me q] Me q} (hf:f ≠ 0)
  (g:J->E→ₗ[Me q] Me q) (bQ:∀j (c:Me q),g j ≠ c • f)
  {R K:UZ} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (a:Me q) (ha:a ≠ 0) (am:Fin K) (hka:FiniteField.chunk R a=am.val)
  (i:J->ι) (hi:∀j,0< L (i j))
  (dy:∀j l,j ≠ l->
   a∉FiniteField.cI f (g j - g l) (FiniteField.b9 q R)/\
   a∉FiniteField.cI f (g j+g l) (FiniteField.b9 q R)):
  let b:=f8 (period L) R K q
  let c:=e4 R q
  let m:zP:=y9 J
  let s:=λ (x:{y:E//f y=a}) j=>g j x.1
  ((lZ L R K am i s).card:zP)/y9 {y:E//f y=a}<=
   m*b+(m^2+m)*c/\
  ((lH L R K am i s).card:zP)/(y9 {y:E//f y=a}:zP)^2<=
   2*m*b+(4*m^2+2*m)*c:=by
 dsimp only;obtain ⟨x,hx⟩:=FiniteField.linearForm_surjective hf a
 let _:Nonempty {y:E//f y=a}:=⟨⟨x,hx⟩⟩
 let s:=λ (x:{y:E//f y=a}) j=>g j x.1
 have hs (j:J):=Kh hf (bQ j) hR hP hK a
 have hp (j l:J) (gk:j ≠ l):=
  FiniteField.DA hf hR a (dy j l gk).1 (dy j l gk).2
 have eF (j:J):=A9 hf (bQ j) hR a ha
 simp only [hka] at eF;constructor
 ·
  exact r8 L hR am i hi s (g4 R q) hs hp eF
 ·
  let du:=λ z:{y:E//f y=a}× {y:E//f y=a}=>
   ZG (s z.1) (s z.2)
  have bS (j:J ⊕ J):aD.mean (λ z=>
    if¬FiniteField.qC (period L) R K (FiniteField.folded (du z j)) then 1 else 0)<=
    f8 (period L) R K q:=by
   cases j with
   | inl j=>exact Nc (hs j)
   | inr j=>exact M8 (hs j)
  have ha₂ (j:J ⊕ J):aD.mean (λ z=>
    if du z j ≠ 0/\FiniteField.chunk R (du z j)=am.val then 1 else 0)<=
    e4 R q:=by
   cases j with
   | inl j=>exact Nc (eF j)
   | inr j=>exact M8 (eF j)
  have eQ (j l:J ⊕ J) (a6:j ≠ l):aD.mean (λ z=>
    if du z j ≠ 0/\du z l ≠ 0/\FiniteField.chunk R (du z j)=FiniteField.chunk R (du z l)
     then 1 else 0)<=e4 R q:=by
   rcases j with j | j<;>rcases l with l | l
   ·
    exact Nc (hp j l (λ h=>a6 (congrArg Sum.inl h)))
   ·
    exact FiniteField.j8 hf (bQ j) (g l) hR a
   ·
    exact (jF
     (P:=λ z:{y:E//f y=a}× {y:E//f y=a}=>
      g j z.2.val ≠ 0/\g l z.1.val ≠ 0/\
      FiniteField.chunk R (g j z.2.val)=FiniteField.chunk R (g l z.1.val))
     (Q:=λ z:{y:E//f y=a}× {y:E//f y=a}=>
      g l z.1.val ≠ 0/\g j z.2.val ≠ 0/\
      FiniteField.chunk R (g l z.1.val)=FiniteField.chunk R (g j z.2.val))
     (λ _=>⟨λ h=>⟨h.2.1,h.1,h.2.2.symm⟩,
      λ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩)).le.trans
      (FiniteField.j8 hf (bQ l) (g j) hR a)
   ·
    exact M8 (hp j l (λ h=>a6 (congrArg Sum.inr h)))
  have h:=r8 L hR am (ZG i i)
   (λ j=>by cases j<;>exact hi _) du (g4 R q) bS eQ ha₂
  simp only [aaw,Fintype.card_sum,ZU,abA] at h;rw [<-abt] at h;change ((lH L R K am i s).card:zP)/_<=_ at h
  exact h.trans_eq (by ring)
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:UZ} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (Me q) E] [Fintype E] [U3 E]
 {ι:Type*} [Fintype ι] [U3 ι]
def e9 (f:ι->E→ₗ[Me q] Me q) (i:ι) (R:UZ):Finset (Me q):=by
 classical
 exact Finset.univ.biUnion λ j=>Finset.univ.biUnion λ l=>if j=l then ∅ else
  FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
  FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)
lemma Eo (f:ι->E→ₗ[Me q] Me q) (i:ι) (R:UZ)
  {a:Me q} (ha:a∉e9 f i R) {j l:ι} (gk:j ≠ l):
  a∉FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)/\
  a∉FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R):=by
 classical
 have o:
   FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
   FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)⊆
   e9 f i R:=by
  intro z t;apply Finset.mem_biUnion.mpr;refine ⟨j,Kq _,Finset.mem_biUnion.mpr ⟨l,Kq _,?_⟩⟩;simpa only [gk,Wv] using t
 exact ⟨λ h=>ha (o (aaN _ h)),
  λ h=>ha (o (aak _ h))⟩
theorem zX (f:ι->E→ₗ[Me q] Me q)
  (a6:∀i,f i ≠ 0) (bP:XO (λ i j=>∀c:Me q,f j ≠ c • f i))
  (i:ι) (R:UZ):
  (e9 f i R).card<=2*(y9 ι)^2*(2*R+1):=by
 classical
 have o (j l:ι):
   (if j=l then ∅ else
    FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
    FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)).card<=
    2*(2*R+1):=by
  by_cases h:j=l
  ·
   simp only [h,Zr,ZE];omega
  ·
   rw [abx h]
   have hm:=FiniteField.oa (a6 i)
    (FiniteField.uY (bP h)) (FiniteField.b9 q R)
   have hp:=FiniteField.oa (a6 i)
    (FiniteField.uW (bP h)) (FiniteField.b9 q R)
   have t:=FiniteField.qX (q:=q) R
   exact (aaX _ _).trans (by omega)
 calc
  _<=∑ j:ι,(Finset.univ.biUnion λ l=>if j=l then ∅ else
    FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
    FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)).card:=
   Zk
  _<=∑ _j:ι,∑ _l:ι,2*(2*R+1):=by
   apply S6;intro j _
   exact Finset.card_biUnion_le.trans (S6 (λ l _=>o j l))
  _=_:=by simp only [Xg,Xm,Yd,Nat.cast_id]; ring
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.Slots
def gI (r P R K q:UZ):zP:=
 4*(r:zP)*f8 P R K q+
  (6*(r:zP)^2+4*r)*e4 R q
lemma wR (r P R K q:UZ):0<=gI r P R K q:=by
 unfold gI
 exact aa9 (U4 (by positivity) (lB _ _ _ _))
  (U4 (by positivity) (g4 _ _))
lemma OJ {m r:UZ} (h:m<=r) (P R K q:UZ):
  gI m P R K q<=gI r P R K q:=by
 have o:(m:zP)<=r:=by exact_mod_cast h
 have t:(m:zP)^2<=(r:zP)^2:=Yc (VO _) o 2
 unfold gI
 exact JH
  (sW (by nlinarith only [o]) (lB _ _ _ _))
  (sW (by nlinarith only [o,t]) (g4 _ _))
private lemma TA {m:UZ} {b c u v p:zP}
  (hb:0<=b) (hc:0<=c) (hp:0<=p) (ij:p<=1)
  (hu:u<=m*b+((m:zP)^2+m)*c)
  (hv:v<=2*m*b+(4*(m:zP)^2+2*m)*c):
  v+2*p^m*u<=4*m*b+(6*(m:zP)^2+4*m)*c:=by
 have hM:0<=(m:zP)*b+((m:zP)^2+m)*c:=by positivity
 have hm:=EH hu (by positivity:0<=2*p^m)
 have o:=sW (Z1 hp ij:p^m<=1)
  (U4 (by norm_num:(0:zP)<=2) hM)
 nlinarith only [hv,hm,o]
variable {q:UZ} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (Me q) E] [Fintype E] [U3 E]
 {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->UZ) [NeZero (period L)]
lemma fD:0< 1/(2*(period L:zP))/\
  1/(2*(period L:zP))<=1:=by
 have hP:(1:zP)<=period L:=by exact_mod_cast p8 (period L)
 constructor
 ·
  positivity
 ·
  apply (ZS (by positivity:(0:zP)< 2*(period L:zP))).mpr
  linarith only [hP]
lemma Ez (R K:UZ) (i:ι) (a:Me q):
  aD.mean (λ ω:Fin K->aY L=>aZ L R K i a ω)<=
   1/(2*(period L:zP)):=by
 classical
 by_cases o:FiniteField.chunk R a< K
 ·
  have he:(λ ω:Fin K->aY L=>aZ L R K i a ω)=
    (λ ω=>e5 L R i a (ω ⟨FiniteField.chunk R a,o⟩)):=by
   funext ω;exact g5 L R K i a o ω
  rw [he,qI]
  by_cases hm:iG L R i a
  ·
   exact (n8 L R i a hm).le
  ·
   have he:e5 L R i a=λ _=>0:=by funext u; simp [e5,hm]
   rw [he,aD.kB];exact (fD L).1.le
 ·
  have he:(λ ω:Fin K->aY L=>aZ L R K i a ω)=λ _=>0:=by
   funext ω;simp [aZ,o]
  rw [he,aD.kB];exact (fD L).1.le
lemma Cr
  (f:ι->E→ₗ[Me q] Me q) (a6:∀i,f i ≠ 0)
  (bP:XO (λ i j=>∀c:Me q,f j ≠ c • f i))
  {R K:UZ} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (hL:∀i,0< L i) (i:ι) (a:Me q) (ha:a ≠ 0)
  (dy:a∉e9 f i R) (hk:FiniteField.chunk R a< K)
  (hm:iG L R i a):
  aD.mean (λ ω:Fin K->aY L=>aZ L R K i a ω*
   (f6 L R K f i a ω -
    (1/(2*(period L:zP)))^(y9 ι - 1))^2)<=
   gI (y9 ι) (period L) R K q*(1/(2*(period L:zP))):=by
 classical
 obtain ⟨x,hx⟩:=FiniteField.linearForm_surjective (a6 i) a
 let _:Nonempty {y:E//f i y=a}:=⟨⟨x,hx⟩⟩
 let o:Fin K:=⟨FiniteField.chunk R a,hk⟩
 let s:=λ (x:{y:E//f i y=a}) (j:{j:ι//j ≠ i})=>f j.val x.val
 let p:zP:=1/(2*(period L:zP))
 have a5:y9 {j:ι//j ≠ i}=y9 ι - 1:=by simp
 have t:=EW L (a6 i) (λ j:{j:ι//j ≠ i}=>f j.val)
  (λ j=>bP (Ne.symm j.property)) hR hP hK a ha o rfl (λ j=>j.val)
  (λ j=>hL j.val) (λ j l h=>Eo f i R dy
   (λ he=>h (aal he)))
 dsimp only at t
 have hV (u:aY L):0<=e5 L R i a u:=by
  unfold e5
  split_ifs<;>norm_num
 have J:=Tz L R K o (λ j:{j:ι//j ≠ i}=>j.val) s
  (e5 L R i a) hV
 dsimp only at J;rw [n8 L R i a hm] at J
 have O:=TA (lB (period L) R K q)
  (g4 R q) (fD L).1.le
  (fD L).2 t.1 t.2
 have he:aD.mean (λ ω:Fin K->aY L=>aZ L R K i a ω*
   (f6 L R K f i a ω - p^(y9 ι - 1))^2)=
   aD.mean (λ ω:Fin K->aY L=>e5 L R i a (ω o)*
    (aD.mean (λ x=>g7 L R K (λ j:{j:ι//j ≠ i}=>j.val) s x ω) -
     p^y9 {j:ι//j ≠ i})^2):=by
  apply congrArg aD.mean;funext ω;rw [g5 L R K i a hk,a5];rfl
 rw [he];apply J.trans
 have fP:=O.trans
  (OJ (Fintype.card_subtype_le (λ j:ι=>j ≠ i)) (period L) R K q)
 simpa only [Yt] using
  sW fP (fD L).1.le
private lemma Ij (R K:UZ) (f:ι->E→ₗ[Me q] Me q)
  (t:zP) (i:ι) (a:Me q) (ω:Fin K->aY L):
  (if (i,a)∈c8 L R K f t ω then (1:zP) else 0)<=
   aZ L R K i a ω:=by
 classical
 by_cases h:(i,a)∈c8 L R K f t ω
 ·
  have o:=((jt L R K f t ω i a).mp h).1
  simp only [h,Zr,o,le_refl]
 ·
  simpa only [h,Wv] using (jd L R K i a ω).1
lemma Kd
  (f:ι->E→ₗ[Me q] Me q) (a6:∀i,f i ≠ 0)
  (bP:XO (λ i j=>∀c:Me q,f j ≠ c • f i))
  {R K:UZ} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (hL:∀i,0< L i) {t:zP} (ht:0< t) (i:ι) (a:Me q)
  (dy:a∉e9 f i R):
  aD.mean (λ ω:Fin K->aY L=>
   if (i,a)∈c8 L R K f t ω then (1:zP) else 0)<=
   gI (y9 ι) (period L) R K q*
    (1/(2*(period L:zP)))/t^2:=by
 classical
 have hb:=wR (y9 ι) (period L) R K q
 have hp:=(fD L).1
 have aN:(0:zP)<=gI (y9 ι) (period L) R K q*
   (1/(2*(period L:zP)))/t^2:=by positivity
 by_cases O:FiniteField.chunk R a< K
 ·
  by_cases hm:iG L R i a
  ·
   have o:a ≠ 0:=by
    intro o
    have hh:=hm.1
    have hz:=Db L i (hL i)
    simp [o,FiniteField.chunk] at hh;linarith only [hh,hz]
   apply (XF (aax ht)).mpr;rw [Y1,<-aD.g6]
   apply (aD.j5 ?_).trans
    (Cr L f a6 bP hR hP hK hL i a o dy O hm)
   intro ω
   by_cases hv:(i,a)∈c8 L R K f t ω
   ·
    obtain ⟨J,dw⟩:=(jt L R K f t ω i a).mp hv;simp only [hv,Zr,Yp,J,Zd]
    have hs:=mul_self_le_mul_self ht.le dw
    simpa only [<-abt,sq_abs] using hs
   ·
    simp only [hv,Wv,mul_zero];exact U4 (jd L R K i a ω).1 (X7 _)
  ·
   have fM (ω:Fin K->aY L):(i,a)∉c8 L R K f t ω:=by
    intro h
    have o:=((jt L R K f t ω i a).mp h).1
    simp [aZ,O,e5,hm] at o
   simpa only [fM,Wv,aD.kB] using aN
 ·
  have fM (ω:Fin K->aY L):(i,a)∉c8 L R K f t ω:=by
   intro h
   have o:=((jt L R K f t ω i a).mp h).1
   simp [aZ,O] at o
  simpa only [fM,Wv,aD.kB] using aN
theorem wJ
  (f:ι->E→ₗ[Me q] Me q) (a6:∀i,f i ≠ 0)
  (bP:XO (λ i j=>∀c:Me q,f j ≠ c • f i))
  {R K:UZ} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (hL:∀i,0< L i) {t:zP} (ht:0< t):
  ∃ω:Fin K->aY L,
   ((c8 L R K f t ω).card:zP)<=
    (y9 ι:zP)*(1/(2*(period L:zP)))*
     (2*(y9 ι:zP)^2*(2*R+1)+
      q*gI (y9 ι) (period L) R K q/t^2):=by
 classical
 let p:zP:=1/(2*(period L:zP))
 let C:=gI (y9 ι) (period L) R K q*p/t^2
 have hp:0<=p:=(fD L).1.le
 have hC:0<=C:=Zy
  (U4 (wR _ _ _ _ _) hp) (X7 t)
 have O (i:ι) (a:Me q):
   aD.mean (λ ω:Fin K->aY L=>
    if (i,a)∈c8 L R K f t ω then (1:zP) else 0)<=
    (if a∈e9 f i R then p else 0)+C:=by
  by_cases J:a∈e9 f i R
  ·
   have h:=(aD.j5 (Ij L R K f t i a)).trans
    (Ez L R K i a)
   simp only [J,Zr];exact h.trans (Zj hC)
  ·
   simp only [J,Wv,ZV];exact Kd L f a6 bP hR hP hK hL ht i a J
 have a5 (ω:Fin K->aY L):
   ((c8 L R K f t ω).card:zP)=
    ∑ v:ι × Me q,if v∈c8 L R K f t ω then (1:zP) else 0:=by
  simp
 have bB:aD.mean (λ ω:Fin K->aY L=>
   ((c8 L R K f t ω).card:zP))<=
    (y9 ι:zP)*p*(2*(y9 ι:zP)^2*(2*R+1)+
     q*gI (y9 ι) (period L) R K q/t^2):=by
  simp only [a5,aD.Xt,Zo]
  calc
   _<=∑ i:ι,∑ a:Me q,((if a∈e9 f i R then p else 0)+C):=
    S6 (λ i _=>S6 (λ a _=>O i a))
   _=∑ i:ι,(((e9 f i R).card:zP)*p+q*C):=by
    apply UG rfl;intro i _;simp [XL,abF]
   _<=∑ _i:ι,((2*(y9 ι:zP)^2*(2*R+1))*p+q*C):=by
    apply S6;intro i _;refine JH ?_ le_rfl;apply sW _ hp;exact_mod_cast zX f a6 bP i R
   _=_:=by
    simp only [Xg,Xm,Yd];dsimp [C];ring
 obtain ⟨ω,o⟩:=aD.Vr (λ ω:Fin K->aY L=>
  ((c8 L R K f t ω).card:zP))
 exact ⟨ω,o.trans bB⟩
end aR.Slots
end
noncomputable section
open Filter
open scoped BigOperators
namespace aR.Slots
def chunks (q R:UZ):UZ:=(q-1)/(2*R)
lemma v9 {q R:UZ} (hq:0< q) (hR:0< R):
  2*chunks q R*R< q/\q<=2*chunks q R*R+2*R:=by
 have t:=acy (q-1) (by omega:0< 2*R)
 have he:=aaC (q-1) (2*R)
 dsimp [chunks]
 have o:=Nat.div_mul_le_self (q-1) (2*R)
 constructor<;>nlinarith [o,ab2 (show 1<=q by omega)]
lemma w8 {q R:UZ} (hq:0< q) (hR:0< R):
  (q:zP)/2-R<=(chunks q R:zP)*R/\
   (chunks q R:zP)*R<=(q:zP)/2:=by
 have h:=v9 hq hR
 have t:(2:zP)*chunks q R*R< q:=by exact_mod_cast h.1
 have o:(q:zP)<=2*chunks q R*R+2*R:=by exact_mod_cast h.2
 constructor<;>linarith
lemma JG {q R:UZ} (hq:0< q) (hR:0< R):
  chunks q R*R<=q/2/\q/2-chunks q R*R<=R:=by
 have h:=v9 hq hR
 simp only [Wr] at h
 have J:chunks q R*R<=q/2:=by omega
 constructor
 ·
  exact J
 ·
  have o:=acy q (by norm_num:0< 2)
  have t:=aaC q 2
  omega
lemma Q6 {q R P:UZ} (hq:0< q) (hR:0< R) (hP:0< P):
  (q:zP)/(2*P)-(R:zP)/P-(q:zP)/R<=
   (chunks q R:zP)*((R:zP)/P-2):=by
 have h:=w8 hq hR
 have o:(0:zP)< R:=by exact_mod_cast hR
 have J:(0:zP)< P:=by exact_mod_cast hP
 have t:=S7 h.1 J.le
 have O:2*(chunks q R:zP)<=(q:zP)/R:=by
  apply (XF o).mpr;linarith [h.2]
 have he:((q:zP)/2-R)/P=(q:zP)/(2*P)-(R:zP)/P:=by ring
 rw [he] at t;rw [abJ,<-Yt];linarith
lemma IT {R P:UZ} (hR:0< R) (hP:0< P)
  {η:zP} (bE:0< η) (dI:4*(P:zP)<=η*R):
  ∀ᶠ q:UZ in atTop,
   (1-η)*(q:zP)/(2*P)<=(chunks q R:zP)*((R:zP)/P-2):=by
 have O:(0:zP)< R:=by exact_mod_cast hR
 have iA:(0:zP)< P:=by exact_mod_cast hP
 obtain ⟨Q,hQ⟩:=abL (4*(R:zP)/η)
 filter_upwards [eventually_ge_atTop (max Q 1)] with q hq
 have fp:0< q:=by omega
 have J:(Q:zP)<=q:=by exact_mod_cast (acP (YC Q 1) hq)
 have t:4*(R:zP)< η*q:=by
  have h:=(aa4 bE).mp (hQ.trans_le J)
  nlinarith only [h]
 have h:=Q6 (P:=P) fp hR hP
 apply acP _ h
 apply (Zq (by positivity:(0:zP)< 2*P*R)).mp
 have cp:(0:zP)<=q:=VO _
 have hp:=sW dI cp
 have o:=sW t.le O.le
 field_simp;nlinarith only [hp,o]
lemma QN {ι:Type*} [Fintype ι] [Nonempty ι]
  (L:ι->UZ) (w:ι->zP) (hL:∀i,0< L i) {P:zP} (hP:0< P)
  (hw:∀i,w i< L i/(2*P)):
  ∃η:zP,0< η/\η<=1/4/\∀i,w i< (1-η)*L i/(2*P):=by
 classical
 let g:ι->zP:=λ i=>1-2*P*w i/L i
 have hg (i:ι):0< g i:=by
  have iB:(0:zP)< L i:=by exact_mod_cast hL i
  have h:=(abK (by positivity:(0:zP)< 2*P)).mp (hw i)
  have O:2*P*w i/(L i:zP)< 1:=(div_lt_one iB).mpr (by nlinarith only [h])
  exact sub_pos.mpr O
 obtain ⟨i,_,o⟩:=abR Zt g abd
 let η:=min (1/4) (g i/2)
 have bE:0< η:=lt_min (by norm_num) (half_pos (hg i))
 refine ⟨η,bE,ZP _ _,?_⟩;intro j
 have J:η< g j:=(YJ _ _).trans_lt ((half_lt_self (hg i)).trans_le (o j (Kq _)))
 have t:(0:zP)< L j:=by exact_mod_cast hL j
 have O:2*P*w j/(L j:zP)< 1-η:=by dsimp [g] at J; linarith
 have hm:=(aa4 t).mp O
 apply (abK (by positivity:(0:zP)< 2*P)).mpr
 nlinarith only [hm]
end aR.Slots
noncomputable section
open Filter
namespace aR.Slots
lemma Bm {q R P:UZ} (hq:0< q) (hR:0< R):
  f8 P R (chunks q R) q<=2*((R:zP)+1)/q+2*(P:zP)/R:=by
 have cp:(0:zP)< q:=by exact_mod_cast hq
 have o:(0:zP)< R:=by exact_mod_cast hR
 have J:((q/2-chunks q R*R:UZ):zP)<=R:=by
  exact_mod_cast (JG hq hR).2
 have t:=(w8 hq hR).2
 have O:=EH J o.le
 have au:=sW t (VO (α:=zP) P)
 unfold f8
 apply (k4 cp).mpr;apply (Zq o).mp;field_simp;nlinarith only [O,au]
def nV (r P R q:UZ) (t:zP):zP:=
 (r:zP)*(1/(2*(P:zP)))*(2*(r:zP)^2*(2*(R:zP)+1)+
  (q:zP)*(4*(r:zP)*f8 P R (chunks q R) q+
   (6*(r:zP)^2+4*r)*e4 R q)/t^2)
theorem vF {r P:UZ} (hP:0< P)
  {t β:zP} (ht:0< t) (aX:0< β) (cN:UZ):
  ∃R:UZ,0< R/\P<=R/\cN<=R/\
   ∀ᶠ q:UZ in atTop,nV r P R q t<=β*q:=by
 have iA:(0:zP)< P:=by exact_mod_cast hP
 obtain ⟨o,O⟩:=abL (8*(r:zP)^2/(β*t^2))
 let R:=max o (max P cN)
 have J:0< R:=hP.trans_le ((YC P cN).trans (YM o _))
 have iN:P<=R:=(YC P cN).trans (YM o _)
 have dz:cN<=R:=(YM P cN).trans (YM o _)
 have fC:(0:zP)< R:=by exact_mod_cast J
 have fP:8*(r:zP)^2/(β*t^2)< R:=O.trans_le (by exact_mod_cast YC o (max P cN))
 have eA:4*(r:zP)^2/((R:zP)*t^2)<=β/2:=by
  apply (k4 (Yo fC (aax ht))).mpr
  have h:=(aa4 (Yo aX (aax ht))).mp fP
  nlinarith only [h]
 let A:zP:=2*(r:zP)^2*(2*(R:zP)+1)
 let C:zP:=8*(r:zP)*((R:zP)+1)+2*(6*(r:zP)^2+4*r)*(2*(R:zP)+1)
 let D:zP:=(r:zP)/(2*(P:zP))*(A+C/t^2)
 obtain ⟨Q,hQ⟩:=abL (2*D/β);refine ⟨R,J,iN,dz,?_⟩
 filter_upwards [eventually_ge_atTop (max Q 1)] with q hq
 have fp:0< q:=by omega
 have cp:(0:zP)< q:=by exact_mod_cast fp
 have fv:(Q:zP)<=q:=by exact_mod_cast (YC Q 1).trans hq
 have hD:D<=β*q/2:=by
  have h:=(aa4 aX).mp (hQ.trans_le fv)
  nlinarith only [h]
 have hv:4*(r:zP)*f8 P R (chunks q R) q+
   (6*(r:zP)^2+4*r)*e4 R q<=
   8*(r:zP)*P/R+C/q:=by
  calc
   _<=4*(r:zP)*(2*((R:zP)+1)/q+2*(P:zP)/R)+
     (6*(r:zP)^2+4*r)*e4 R q:=
    JH (EH (Bm fp J)
     (by positivity:(0:zP)<=4*r)) le_rfl
   _=_:=by dsimp [C,e4]; ring
 have hb:nV r P R q t<=4*(r:zP)^2/((R:zP)*t^2)*q+D:=by
  calc
   _<=(r:zP)*(1/(2*(P:zP)))*(A+
     (q:zP)*(8*(r:zP)*P/R+C/q)/t^2):=by
    unfold nV
    apply EH _ (by positivity)
    refine JH le_rfl ?_;exact S7 (EH hv cp.le) (X7 t)
   _=_:=by
    dsimp [D];field_simp;ring
 exact hb.trans (by have h:=sW eA cp.le; linarith)
end aR.Slots
noncomputable section
open Filter
namespace aR.Slots
variable {ι:Type u} [Fintype ι] [LinearOrder ι]
 (L:ι->UZ) [NeZero (period L)]
theorem zR (hL:∀i,0< L i)
  {t β:zP} (ht:0< t) (aX:0< β) (cN:UZ):
  ∃R:UZ,0< R/\period L<=R/\cN<=R/\
   ∀ᶠ q:UZ in atTop,
    ∀[Fact q.Prime] (E:Type v) [AddCommGroup E] [Module (Me q) E]
     [Fintype E] [U3 E] (f:ι->E→ₗ[Me q] Me q),
     (∀i,f i ≠ 0)->XO (λ i j=>∀c:Me q,f j ≠ c • f i)->
     ∃ω:Fin (chunks q R)->aY L,
      ((c8 L R (chunks q R) f t ω).card:zP)<=β*q:=by
 obtain ⟨R,o,hP,dz,he⟩:=vF
  (r:=y9 ι) (p8 (period L)) ht aX cN
 refine ⟨R,o,hP,dz,?_⟩
 filter_upwards [he] with q hq
 intro _ E _ _ _ _ f a6 O
 obtain ⟨ω,J⟩:=wJ L f a6 O o hP
  (JG (Fact.out:q.Prime).pos o).1 hL ht
 refine ⟨ω,J.trans ?_⟩;simpa only [nV,gI] using hq
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:UZ} [NeZero q] {d:Type*}
def oO (y:d->Me q):YA d:=λ i=>aaq (y i)
lemma Jy (y:d->Me q) (i:d):
  oO y i=((y i).val/(q:zP):zP):=ZMod.toAddCircle_apply _
variable [Fintype d]
theorem vO (a:d->Fd) (y:d->Me q):
  (∑ i,a i • oO y i)=aaq (∑ i,(a i:Me q)*y i):=by
 rw [ac7];apply UG rfl;intro i _;rw [<-zsmul_eq_mul,map_zsmul];rfl
end aR.FiniteField
end
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->UZ)
lemma Nt {R K:UZ} (hL:∀i,0< L i/\Odd (L i))
  (ω:Fin K->aY L) {k l:Fin K} {z z':Fd} {i j:ι}
  (hz:z∈c7 L ((ω k).1.val:Fd) i (k.val*R+1) ((k.val+1)*R))
  (ir:z'∈c7 L ((ω l).1.val:Fd) j (l.val*R+1) ((l.val+1)*R))
  (a6:((k,z),i)≠ ((l,z'),j)):
  (L i:Fd)+L j<=2*|aa L ((ω k).1.val:Fd) z i-
   aa L ((ω l).1.val:Fd) z' j| :=by
 by_cases d4:k=l
 ·
  subst l
  apply pL L _ (λ i=>(hL i).2)
  intro h;obtain ⟨hz,aM⟩:=Prod.mk.inj h
  exact a6 (by cases hz; cases aM; rfl)
 have hU:=(jW L _ i (hL i).1 _ _ _).mp hz
 have O:=(jW L _ j (hL j).1 _ _ _).mp ir
 have hi:=lY L ((ω k).1.val:Fd) z i (hL i).2
 have hj:=lY L ((ω l).1.val:Fd) z' j (hL j).2
 have o:k.val ≠ l.val:=λ h=>d4 (abl h)
 rcases W9 o with h | h
 ·
  have J:((k.val:Fd)+1)*R<=(l.val:Fd)*R:=by
   exact_mod_cast abP R (aac h)
  have t:=aau (aa L ((ω l).1.val:Fd) z' j-
   aa L ((ω k).1.val:Fd) z i)
  rw [abh] at t;linarith only [hU.2,O.1,hi,hj,J,t]
 ·
  have J:((l.val:Fd)+1)*R<=(k.val:Fd)*R:=by
   exact_mod_cast abP R (aac h)
  have t:=aau (aa L ((ω k).1.val:Fd) z i-
   aa L ((ω l).1.val:Fd) z' j)
  linarith only [O.2,hU.1,hi,hj,J,t]
variable [NeZero (period L)] {q:UZ} [NeZero q]
lemma O5 {R K:UZ} (hL:∀i,0< L i/\Odd (L i))
  (ω:Fin K->aY L) {i j:ι} {a b:Me q}
  (ha:a∈cV L R K i ω) (hb:b∈cV L R K j ω)
  (a6:(i,a)≠ (j,b)):
  (L i:zP)+L j<=2*|(FiniteField.folded a:zP)-FiniteField.folded b| :=by
 have gx:=(gT L R K i ω a).mp ha
 have ho:=(gT L R K j ω b).mp hb
 obtain ⟨ka,za,fa,J⟩:=lX L R K i (hL i) a ω gx;obtain ⟨O,zb,fb,t⟩:=lX L R K j (hL j) b ω ho
 have o:(((⟨FiniteField.chunk R a,ka⟩:Fin K),za),i)≠
   (((⟨FiniteField.chunk R b,O⟩:Fin K),zb),j):=by
  intro h;obtain ⟨az,au⟩:=Prod.mk.inj h
  have hk:=congrArg Prod.fst az
  have hz:=congrArg acU az
  dsimp only at hk hz
  have cm:FiniteField.folded a=FiniteField.folded b:=by
   have he:(FiniteField.folded a:Fd)=FiniteField.folded b:=by
    rw [fa,fb,hk,hz,au]
   exact_mod_cast he
  have i3:=congrArg acU (D9 L ω ka gx)
  have i2:=congrArg acU (D9 L ω O ho)
  have bc:decide (0< a.valMinAbs)=decide (0< b.valMinAbs):=by
   change (ω ⟨FiniteField.chunk R a,ka⟩).2=decide (0< a.valMinAbs) at i3;change (ω ⟨FiniteField.chunk R b,O⟩).2=decide (0< b.valMinAbs) at i2
   exact i3.symm.trans ((congrArg (λ k=>(ω k).2) hk).trans i2)
  have he:a=b:=by
   rw [<-kN a,<-kN b,cm,bc]
  exact a6 (aaK au he)
 have iS:=Nt L hL ω J t o
 rw [<-fa,<-fb] at iS;exact_mod_cast iS
lemma Nv {R K:UZ} {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) {a:Me q}
  (ha:a∈cV L R K i ω):
  (L i:zP)/2< FiniteField.folded a/\
   (FiniteField.folded a:zP)+L i/2<=(q:zP)/2:=by
 obtain ⟨t,z,hf,hz⟩:=lX L R K i hi a ω
  ((gT L R K i ω a).mp ha)
 have O:=(jW L _ i hi.1 _ _ _).mp hz
 have o:=lY L ((ω ⟨FiniteField.chunk R a,t⟩).1.val:Fd) z i hi.2
 rw [<-hf] at o
 have ii:((FiniteField.chunk R a:Fd)+1)*R<=(K:Fd)*R:=by
  exact_mod_cast abP R (aac t)
 have c5:(2:Fd)*K*R+1<=q:=by
  exact_mod_cast (show 2*K*R+1<=q by omega)
 have aQ:(0:Fd)<=(FiniteField.chunk R a:Fd)*R:=by positivity
 have cC:(L i:Fd)< 2*FiniteField.folded a:=by linarith only [O.1,o,aQ]
 have dU:(2:Fd)*FiniteField.folded a+L i<=q:=by
  linarith only [O.2,o,ii,c5]
 have J:(L i:zP)< 2*FiniteField.folded a:=by exact_mod_cast cC
 have aa:(2:zP)*FiniteField.folded a+L i<=q:=by exact_mod_cast dU
 constructor<;>linarith
end aR.Slots
namespace aR.Intervals
def mirror (b:Bool) (c:zP):zP:=if b then c else 1-c
lemma Qb (b:Bool) (c:zP):mirror (!b) c=1-mirror b c:=by
 cases b<;>simp [mirror]
lemma XR (b:Bool) (c:zP):
  (mirror b c:wP)=if b then (c:wP) else -(c:wP):=by
 cases b
 ·
  simp only [mirror,XD,Wv,aco,
   AddCircle.coe_period,abn]
 ·
  rfl
lemma r6 {c d r s:zP} (h:r+s< |c-d|):
  VZ (ZT (c-r) (c+r)) (ZT (d-s) (d+s)):=by
 apply Set.disjoint_left.mpr;intro t J o
 have O: |c-d| <=r+s:=abs_le.mpr ⟨by linarith [J.2,o.1],by linarith [J.1,o.2]⟩
 exact (not_lt_of_ge O) h
lemma Ie {c r:zP} (h:0< c-r/\c+r< 1/2) (b:Bool):
  0< mirror b c-r/\mirror b c+r< 1:=by
 cases b<;>simp only [mirror,XD,Wv,Zr]<;>
  constructor<;>linarith [h.1,h.2]
lemma O2 {α:Type*} {c r:α->zP}
  (br:∀i,0< c i-r i/\c i+r i< 1/2)
  (bg:XO (λ i j=>r i+r j< |c i-c j|)):
  XO (λ u v:α × Bool=>
   VZ (ZT (mirror u.2 (c u.1)-r u.1) (mirror u.2 (c u.1)+r u.1))
    (ZT (mirror v.2 (c v.1)-r v.1) (mirror v.2 (c v.1)+r v.1))):=by
 rintro ⟨i,b⟩ ⟨j,d⟩ O;dsimp only
 cases b<;>cases d
 ·
  apply r6
  have aM:i ≠ j:=λ h=>O (aaK h rfl)
  have he:mirror false (c i)-mirror false (c j)= -(c i-c j):=by
   simp only [mirror,XD,Wv];ring
  rw [he,aas];exact bg aM
 ·
  apply Set.disjoint_left.mpr;intro t J o;simp only [mirror,XD,Wv,Zr] at J o;linarith [(br i).2,(br j).2,J.1,o.2]
 ·
  apply Set.disjoint_left.mpr;intro t J o;simp only [mirror,XD,Wv,Zr] at J o;linarith [(br i).2,(br j).2,J.2,o.1]
 ·
  apply r6
  exact bg (λ h=>O (aaK h rfl))
end aR.Intervals
noncomputable section
namespace aR.Slots
open Intervals
variable {q:UZ} [NeZero q]
def orientation (a:Me q):Bool:=decide (0< a.valMinAbs)
def kS (a:Me q) (s:Bool):Bool:=if s then orientation a else !orientation a
def gP (a:Me q) (s:Bool):zP:=
 mirror (kS a s) ((FiniteField.folded a:zP)/q)
lemma G8 (a:Me q):Xi (kS a):=by
 intro b c h
 cases hb:orientation a<;>cases b<;>cases c<;>simp [kS,hb] at h ⊢
lemma Rw (a:Me q) (s:Bool):
  gP a (!s)=1-gP a s:=by
 cases s<;>simp only [gP,kS,Bool.not_true,Bool.not_false,
  XD,Wv,Zr,Qb]<;>ring
lemma r3 (a:Me q):
  (mirror (orientation a) ((FiniteField.folded a:zP)/q):wP)=
   aaq a:=by
 have o:=congrArg (aaq:Me q->wP) (kN a)
 rw [XR];dsimp only [orientation]
 by_cases h:0< a.valMinAbs<;>
  simpa only [i7,h,decide_true,decide_false,XD,Wv,Zr,
   map_neg,Y8,ZMod.toAddCircle_natCast] using o
lemma Ry (a:Me q) (s:Bool):
  (gP a s:wP)=
   if s then aaq a else -aaq a:=by
 cases s
 ·
  simp only [gP,kS,XD,Wv,Qb,
   aco,AddCircle.coe_period,abn,r3]
 ·
  exact r3 a
variable {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->UZ) [NeZero (period L)]
theorem JL {α:Type*} {R K:UZ}
  (hL:∀i,0< L i/\Odd (L i)) (hq:2*K*R< q)
  (ω:Fin K->aY L) (i:α->ι) (a:α->Me q)
  (hi:Xi (λ x=>(i x,a x)))
  (ha:∀x,a x∈cV L R K (i x) ω)
  (r:ι->zP) (hr:∀j,(q:zP)*r j< L j/2):
  (∀x s,0< gP (a x) s-r (i x)/\
   gP (a x) s+r (i x)< 1)/\
  XO (λ u v:α × Bool=>
   VZ (ZT (gP (a u.1) u.2-r (i u.1))
    (gP (a u.1) u.2+r (i u.1)))
    (ZT (gP (a v.1) v.2-r (i v.1))
     (gP (a v.1) v.2+r (i v.1)))):=by
 have o:(0:zP)< q:=by exact_mod_cast p8 q
 let c:α->zP:=λ x=>(FiniteField.folded (a x):zP)/q
 have J (x:α):0< c x-r (i x)/\c x+r (i x)< 1/2:=by
  have h:=Nv L (hL (i x)) hq ω (ha x)
  have cC:r (i x)< c x:=(abK o).mpr (by nlinarith [hr (i x),h.1])
  have hu:((FiniteField.folded (a x):zP)+(q:zP)*r (i x))/q< 1/2:=by
   apply (aa4 o).mpr;linarith [hr (i x),h.2]
  have he:((FiniteField.folded (a x):zP)+(q:zP)*r (i x))/q=c x+r (i x):=by
   dsimp [c];field_simp [o.ne']
  exact ⟨sub_pos.mpr cC,he ▸ hu⟩
 have hs:XO (λ x y=>r (i x)+r (i y)< |c x-c y|):=by
  intro x y ev
  have h:=O5 L hL ω (ha x) (ha y) (λ he=>ev (hi he))
  dsimp only [c];rw [<-sub_div,aaQ,KO o];apply (abK o).mpr;nlinarith [hr (i x),hr (i y)]
 constructor
 ·
  intro x s;exact Ie (J x) (kS (a x) s)
 ·
  intro u v huv
  apply @O2 α c (λ x=>r (i x)) J hs
   (u.1,kS (a u.1) u.2) (v.1,kS (a v.1) v.2)
  intro h
  have t:=congrArg Prod.fst h
  have O:=congrArg acU h
  dsimp only at t O
  have d3:u.2=v.2:=G8 (a v.1) (t ▸ O)
  exact huv (aaK t d3)
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E ι:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [Fintype ι] [U3 K] [U3 E] [U3 ι]
lemma vh (f:ι->E→ₗ[K] K) (M:Finset E)
  (hM:Packing.IsMatching (cW f) M):
  Xi (λ u:↥M × ι=>(u.2,f u.2 u.1.val)):=by
 rintro ⟨x,i⟩ ⟨y,j⟩ he;obtain ⟨aM,o⟩:=Prod.mk.inj he;dsimp only at aM o;subst j
 have J:x.val=y.val:=by
  by_contra O
  have t:=hM x.property y.property O
  exact (Finset.disjoint_left.mp t) ((f5 f x.val i _).mpr rfl)
   ((f5 f y.val i _).mpr o.symm)
 exact aaK (aal J) rfl
end aR.FiniteField
namespace aR.Slots
variable {q:UZ} [Fact q.Prime] {E ι:Type*} [AddCommGroup E] [Module (Me q) E]
 [Fintype E] [U3 E] [Fintype ι] [LinearOrder ι]
 (L:ι->UZ) [NeZero (period L)]
theorem Cw {R K:UZ}
  (hL:∀i,0< L i/\Odd (L i)) (hq:2*K*R< q)
  (ω:Fin K->aY L) (f:ι->E→ₗ[Me q] Me q)
  (M:Finset E) (hM:Packing.IsMatching (FiniteField.cW f) M)
  (aq:M ⊆ FiniteField.i6 f (λ i=>cV L R K i ω))
  (w:ι->zP) (a5:0< M.card)
  (ba:∀i,(q:zP)*w i< (M.card:zP)*L i):
  let c:(↥M × ι)× Bool->zP:=λ u=>gP (f u.1.2 u.1.1.val) u.2
  let r:↥M × ι->zP:=λ u=>w u.2/(2*(M.card:zP))
  (∀u,0< c u-r u.1/\c u+r u.1< 1)/\
  XO (λ u v=>VZ (ZT (c u-r u.1) (c u+r u.1))
   (ZT (c v-r v.1) (c v+r v.1)))/\
  (∀u:↥M × ι,c (u,false)=1-c (u,true))/\
  (∀u:↥M × ι,(c (u,true):wP)=aaq (f u.2 u.1.val)):=by
 have js:(0:zP)< M.card:=by exact_mod_cast a5
 have hw (i:ι):(q:zP)*(w i/(2*(M.card:zP)))< L i/2:=by
  apply (mul_lt_mul_iff_right₀ (by positivity:(0:zP)< 2*M.card)).mp
  have he:(2*(M.card:zP))*((q:zP)*(w i/(2*(M.card:zP))))=(q:zP)*w i:=by
   field_simp
  rw [he];nlinarith [ba i]
 have hp (u:↥M × ι):f u.2 u.1.val∈cV L R K u.2 ω:=
  (Finset.mem_filter.mp (aq u.1.property)).2 u.2
 have h:=JL L hL hq ω acU (λ u:↥M × ι=>f u.2 u.1.val)
  (FiniteField.vh f M hM) hp
  (λ i=>w i/(2*(M.card:zP))) hw
 dsimp only
 exact ⟨λ u=>h.1 u.1 u.2,h.2,
  λ u=>Rw (f u.2 u.1.val) true,
  λ u=>Ry (f u.2 u.1.val) true⟩
end aR.Slots
noncomputable section
open Filter Set
open scoped BigOperators
namespace aR.Slots
lemma Gz {x y:zP} (h:(x:wP)=(y:wP)):
  ∃z:Fd,x=y+z:=by
 have o:((x-y:zP):wP)=0:=by rw [aco,h,abo]
 obtain ⟨z,o⟩:=(AddCircle.coe_eq_zero_iff (1:zP)).mp o;simp only [zsmul_eq_mul,Yp] at o
 exact ⟨z,by linarith only [o]⟩
lemma W3 {d:Type*} [Fintype d] (a:d->Fd) (x:d->zP):
  ((∑ k,(a k:zP)*x k:zP):wP)=∑ k,a k • (x k:wP):=by
 have he:=ac7 (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:zP)))
  (λ k=>(a k:zP)*x k) Zt
 change ((∑ k,(a k:zP)*x k:zP):wP)=
  ∑ k,(((a k:zP)*x k:zP):wP) at he
 rw [he];apply UG rfl;intro k _;rw [<-zsmul_eq_mul,AddCircle.coe_zsmul]
set_option maxHeartbeats 600000 in
theorem IL {ι d:Type*} [Fintype ι] [LinearOrder ι] [Nontrivial ι]
  [Fintype d] (a:ι->d->Fd)
  (a6:∀i,(λ k=>(a i k:zP))≠ 0)
  (bP:XO (λ i j=>∀c:zP,
   (λ k=>(a j k:zP))≠ c • (λ k=>(a i k:zP))))
  (w:ι->zP) (hw:∀i,0< w i) (hs:2*(∑ i,w i)< 1):
  ∃H:UZ,0< H/\∃(aK:Fin H->d->zP) (c:(Fin H × ι)× Bool->zP),
   (∀u,0< c u-w u.1.2/(2*(H:zP))/\c u+w u.1.2/(2*(H:zP))< 1)/\
   XO (λ u v=>VZ
    (Icc (c u-w u.1.2/(2*(H:zP))) (c u+w u.1.2/(2*(H:zP))))
    (Icc (c v-w v.1.2/(2*(H:zP))) (c v+w v.1.2/(2*(H:zP)))))/\
   (∀h i,c ((h,i),false)=1-c ((h,i),true))/\
   (∀h i,∃z:Fd,c ((h,i),true)= -(∑ k,(a i k:zP)*aK h k)+z):=by
 classical
 obtain ⟨L,hL,ba⟩:=Pk w hw hs
 have hP:0< period L:=period_pos L (Classical.arbitrary ι) (hL _).1
 letI:NeZero (period L):=⟨hP.ne'⟩
 have dj:(0:zP)< period L:=by exact_mod_cast hP
 have ac (i):w i< (L i:zP)/(2*(period L:zP)):=by
  simpa only [period,adh] using ba i
 obtain ⟨η,bE,hO,aa⟩:=QN L w (λ i=>(hL i).1) dj ac
 obtain ⟨t,β,Q,ht,aX,O⟩:=tq L hL bE hO;obtain ⟨cN,dz⟩:=abL (16*(period L:zP)/η)
 obtain ⟨R,hR,iN,af,ck⟩:=zR L
  (λ i=>(hL i).1) ht aX cN
 have ad:4*(period L:zP)<=(η/4)*R:=by
  have hh:16*(period L:zP)/η< R:=dz.trans_le (by exact_mod_cast af)
  have an:=(aa4 bE).mp hh
  nlinarith only [an]
 have cu:=IT hR hP (by positivity:0< η/4) ad
 obtain ⟨J,hJ⟩:=eventually_atTop.mp (ck.and cu);obtain ⟨ae,es⟩:=abL Q
 obtain ⟨q,ag,o,ah,aj⟩:=FiniteField.pU
  a a6 bP (max J ae)
 letI:Fact q.Prime:=⟨o⟩
 have fp:0< q:=o.pos
 have cp:(0:zP)< q:=by exact_mod_cast fp
 have fv:Q<=q:=es.le.trans (by exact_mod_cast (YM J ae).trans ag)
 have cv:=hJ q ((YC J ae).trans ag)
 let K:=chunks q R
 let f:ι->(d->Me q)→ₗ[Me q] Me q:=
  λ i=>FiniteField.dotForm (λ k=>(a i k:Me q))
 have hf:∀i,f i ≠ 0:=λ i=>FiniteField.dotForm_ne_zero (ah i)
 have jk:XO (λ i j=>∀c:Me q,f j ≠ c • f i):=
  λ i j aM=>FiniteField.E5 (aj aM)
 obtain ⟨ω,cn⟩:=cv.1 (d->Me q) f hf jk
 obtain ⟨M,fX,hM,ai⟩:=O q (d->Me q) f hf jk fv R K hR
  (v9 fp hR).1 cv.2 ω cn
 have js:(0:zP)< M.card:=(aaP (Yo (by linarith) cp) (by positivity)).trans_le ai
 have iX:0< M.card:=by exact_mod_cast js
 have am (i:ι):(q:zP)*w i< (M.card:zP)*L i:=by
  have ar:=mul_lt_mul_of_pos_left (aa i) cp
  have cL:=sW ai (VO (α:=zP) (L i))
  calc
   _< (q:zP)*((1-η)*L i/(2*(period L:zP))):=ar
   _=((1-η)*(q:zP)/(2*(period L:zP)))*L i:=by ring
   _<=_:=cL
 obtain ⟨ab,bG,aS,ao⟩:=Cw L hL
  (v9 fp hR).1 ω f M hM fX w iX am
 let e:Fin M.card ≃ ↥M:=M.equivFin.symm
 let u:((Fin M.card × ι)× Bool)≃ ((↥M × ι)× Bool):=
  Equiv.prodCongr (Equiv.prodCongr e (Equiv.refl ι)) (Equiv.refl Bool)
 let aK:Fin M.card->d->zP:=λ h k=> -(((e h).val k).val:zP)/(q:zP)
 let c:(Fin M.card × ι)× Bool->zP:=λ v=>
  gP (f v.1.2 (e v.1.1).val) v.2
 refine ⟨M.card,iX,aK,c,?_,?_,?_,?_⟩
 ·
  intro v;exact ab (u v)
 ·
  intro v z aq;exact bG (i:=u v) (j:=u z) (u.injective.ne aq)
 ·
  intro h i;exact aS (e h,i)
 ·
  intro h i;apply Gz
  calc
   (c ((h,i),true):wP)=aaq (f i (e h).val):=ao (e h,i)
   _=∑ k,a i k • (((((e h).val k).val:zP)/(q:zP):zP):wP):=by
    simpa only [FiniteField.Jy,f,FiniteField.dotForm_apply,aar] using
     (FiniteField.vO (a i) (e h).val).symm
   _=((∑ k,(a i k:zP)*((((e h).val k).val:zP)/(q:zP)):zP):wP):=
    (W3 (a i) (λ k=>(((e h).val k).val:zP)/(q:zP))).symm
   _=((-(∑ k,(a i k:zP)*aK h k):zP):wP):=by
    congr 1;simp only [aK,neg_div,ac6,abC,aaO]
end aR.Slots
open MeasureTheory Set
open scoped Topology Interval
namespace aR.cQ
lemma n6 {x:zP} (hx:x< 0):
  Zw SI x=0:=by
 have he:SI=ᶠ[𝓝 x] λ _=>(0:zP):=by
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact aaj hy.le
 simpa using he.deriv_eq
lemma nL {x:zP} (hx:1< x):
  Zw SI x=0:=by
 have he:SI=ᶠ[𝓝 x] λ _=>(1:zP):=by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact aan hy.le
 simpa using he.deriv_eq
lemma pZ:HasCompactSupport (Zw SI):=by
 have hs:Function.support (Zw SI)⊆ Icc 0 1:=by
  intro x O
  by_contra hn
  have J:x< 0\/1< x:=by
   by_cases o:0<=x
   ·
    exact Or.inr (Ws λ t=>hn ⟨o,t⟩)
   ·
    exact Or.inl (Ws o)
  rcases J with J | J
  ·
   exact O (n6 J)
  ·
   exact O (nL J)
 exact isCompact_Icc.of_isClosed_subset isClosed_closure
  (closure_minimal hs isClosed_Icc)
lemma g8:∃C:zP,0< C/\
  (∀x, |Zw SI x| <=C)/\
  (∀x, |Zw (Zw SI) x| <=C):=by
 have hc:ContDiff zP 2 SI:=Y7
 have o:Continuous (Zw SI):=hc.continuous_deriv (by norm_num)
 have t:Continuous (Zw (Zw SI)):=
  hc.deriv'.continuous_deriv_one
 obtain ⟨O,bm⟩:=pZ.exists_bound_of_continuous o;obtain ⟨J,bX⟩:=pZ.deriv.exists_bound_of_continuous t;refine ⟨max (max O J) 1,XB zero_lt_one (YM _ _),?_,?_⟩
 ·
  intro x;exact (bm x).trans ((YC _ _).trans (YC _ _))
 ·
  intro x;exact (bX x).trans ((YM _ _).trans (YC _ _))
noncomputable def rise (w x:zP):zP:=
 SI ((x+1/2 - w)/w)
noncomputable def fall (w x:zP):zP:=
 SI ((x - 1/2+2*w)/w)
noncomputable def value (w x:zP):zP:=rise w x - fall w x
noncomputable def first (w x:zP):zP:=
 (Zw SI ((x+1/2 - w)/w) -
  Zw SI ((x - 1/2+2*w)/w))/w
noncomputable def second (w x:zP):zP:=
 (Zw (Zw SI) ((x+1/2 - w)/w) -
  Zw (Zw SI) ((x - 1/2+2*w)/w))/w^2
lemma value_bounds {w:zP} (hw:0< w) (ad:w<=1/8) (x:zP):
  0<=value w x/\value w x<=1:=by
 refine ⟨sub_nonneg.mpr (Real.smoothTransition.monotone ?_),?_⟩
 ·
  apply (div_le_div_iff_of_pos_right hw).mpr;linarith
 ·
  have t:=abf ((x+1/2 - w)/w)
  have o:=abe ((x - 1/2+2*w)/w)
  dsimp [value,rise,fall];linarith
lemma g9 {w x:zP} (hw:0< w) (ad:w<=1/8)
  (hx:x<= -1/2+w):value w x=0:=by
 unfold value rise fall
 rw [aaj (Ze (by linarith) hw.le),
  aaj (Ze (by linarith) hw.le)]
 ring
lemma gO {w x:zP} (hw:0< w) (ad:w<=1/8)
  (hx:1/2 - w<=x):value w x=0:=by
 unfold value rise fall
 rw [aan ((XF hw).mpr (by linarith)),
  aan ((XF hw).mpr (by linarith))]
 ring
lemma Sm {w x:zP} (hw:0< w)
  (hx:x∈Icc (-1/2+2*w) (1/2-2*w)):value w x=1:=by
 unfold value rise fall
 rw [aan ((XF hw).mpr (by linarith [hx.1])),
  aaj (Ze (by linarith [hx.2]) hw.le)]
 ring
lemma Cd (w:zP) {n:ℕ∞}:ContDiff zP n (value w):=by
 unfold value rise fall
 fun_prop
lemma Jw (w x:zP):UO (rise w)
  (Zw SI ((x+1/2-w)/w)/w) x:=by
 have t (y:zP):=((Y7 (n:=1)).differentiable_one y).hasDerivAt
 have o:UO (λ y:zP=>(y+1/2-w)/w) (1/w) x:=by
  convert (((Wz x).add_const (1/2)).sub_const w).div_const w using 1<;>rfl
 convert ((t _).comp x o) using 1<;>first | rfl | simp [ZF]
lemma Jx (w x:zP):UO (fall w)
  (Zw SI ((x-1/2+2*w)/w)/w) x:=by
 have t (y:zP):=((Y7 (n:=1)).differentiable_one y).hasDerivAt
 have o:UO (λ y:zP=>(y-1/2+2*w)/w) (1/w) x:=by
  convert (((Wz x).sub_const (1/2)).add_const (2*w)).div_const w using 1<;>rfl
 convert ((t _).comp x o) using 1<;>first | rfl | simp [ZF]
lemma hasDerivAt_value (w x:zP):UO (value w) (first w x) x:=by
 convert (Jw w x).sub (Jx w x) using 1<;>
  first | rfl | (dsimp [first]; ring)
lemma FH (w x:zP):UO (first w) (second w x) x:=by
 have o (y:zP):=((Y7 (n:=2)).differentiable_deriv_two y).hasDerivAt
 have t:UO (λ y:zP=>(y+1/2-w)/w) (1/w) x:=by
  convert (((Wz x).add_const (1/2)).sub_const w).div_const w using 1<;>rfl
 have J:UO (λ y:zP=>(y-1/2+2*w)/w) (1/w) x:=by
  convert (((Wz x).sub_const (1/2)).add_const (2*w)).div_const w using 1<;>rfl
 convert (((o _).comp x t).sub ((o _).comp x J)).div_const w using 1<;>
  first | rfl | (dsimp [second]; ring)
lemma continuous_value (w:zP):Continuous (value w):=(Cd w (n:=0)).continuous
lemma continuous_first (w:zP):Continuous (first w):=by
 have he:first w=Zw (value w):=funext λ x=>(hasDerivAt_value w x).deriv.symm
 rw [he];exact (Cd w (n:=1)).continuous_deriv_one
lemma QZ (w:zP):Continuous (second w):=by
 have he:first w=Zw (value w):=funext λ x=>(hasDerivAt_value w x).deriv.symm
 have o:second w=Zw (first w):=funext λ x=>(FH w x).deriv.symm
 rw [o,he];exact (Cd w (n:=2)).deriv'.continuous_deriv_one
lemma first_bound {C w:zP} (hw:0< w)
  (hC:∀x, |Zw SI x| <=C) (x:zP):
  |first w x| <=2*C/w:=by
 rw [first,aaQ,KO hw];apply S7 _ hw.le
 exact (abs_sub _ _).trans (by linarith [hC ((x+1/2-w)/w),hC ((x-1/2+2*w)/w)])
lemma WK {C w:zP} (_hw:0< w)
  (hC:∀x, |Zw (Zw SI) x| <=C) (x:zP):
  |second w x| <=2*C/w^2:=by
 rw [second,aaQ,VK (X7 w)];apply S7 _ (X7 w)
 exact (abs_sub _ _).trans (by linarith [hC ((x+1/2-w)/w),hC ((x-1/2+2*w)/w)])
lemma Tj {C w:zP} (hw:0< w)
  (hC:∀x, |Zw SI x| <=C) (x y:zP):
  |value w x-value w y| <=(2*C/w)*|x-y| :=by
 exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ t _=>(hasDerivAt_value w t).hasDerivWithinAt)
  (λ t _=>first_bound hw hC t) (mem_univ y) (mem_univ x)
lemma variation_bound {w a b:zP} (hw:0< w) (aj:a<=b):
  (∫ x in a..b, |first w x|)<=2:=by
 let u:zP->zP:=λ x=>Zw SI ((x+1/2-w)/w)/w
 let v:zP->zP:=λ x=>Zw SI ((x-1/2+2*w)/w)/w
 have hc:Continuous (Zw SI):=
  (Y7 (n:=1)).continuous_deriv_one
 have t:Continuous u:=by dsimp [u]; fun_prop
 have J:Continuous v:=by dsimp [v]; fun_prop
 have o:(∫ x in a..b,u x)=rise w b-rise w a:=
  aR.aP.jB aj
   (λ x _=>(Jw w x).hasDerivWithinAt) t.continuousOn
 have O:(∫ x in a..b,v x)=fall w b-fall w a:=
  aR.aP.jB aj
   (λ x _=>(Jx w x).hasDerivWithinAt) J.continuousOn
 have fl:(∫ x in a..b, |first w x|)<=∫ x in a..b,u x+v x:=by
  apply Zl aj
   ((continuous_first w).abs.intervalIntegrable a b) ((t.add J).intervalIntegrable a b)
  intro x _
  have az:0<=u x:=Zy Real.smoothTransition.monotone.deriv_nonneg hw.le
  have au:0<=v x:=Zy Real.smoothTransition.monotone.deriv_nonneg hw.le
  have he:first w x=u x-v x:=by dsimp [first,u,v]; ring
  rw [he];change |u x-v x| <=u x+v x;simpa only [VK az,VK au] using abs_sub (u x) (v x)
 rw [Yy (t.intervalIntegrable a b) (J.intervalIntegrable a b),o,O] at fl
 have az:=abf ((b+1/2-w)/w)
 have au:=abf ((b-1/2+2*w)/w)
 have fW:=abe ((a+1/2-w)/w)
 have gV:=abe ((a-1/2+2*w)/w)
 dsimp [rise,fall] at fl;linarith
lemma energy_lower_bound {w:zP} (hw:0< w) (ad:w<=1/8):
  1-4*w<=∫ x in (-1/2:zP)..(1/2),(value w x)^2:=by
 have o: -1/2+2*w<=1/2-2*w:=by linarith
 have he:(∫ x in (-1/2+2*w)..(1/2-2*w),(value w x)^2)=1-4*w:=by
  calc
   _=∫ _ in (-1/2+2*w)..(1/2-2*w),(1:zP):=by
    apply Km;intro x t;rw [uIcc_of_le o] at t;change value w x^2=1;rw [Sm hw t,one_pow]
   _=_:=by rw [aaA]; simp only [Zb]; ring
 rw [<-he]
 exact intervalIntegral.integral_mono_interval (by linarith) o (by linarith)
  (Filter.Eventually.of_forall λ x=>X7 (value w x))
  (((continuous_value w).pow 2).intervalIntegrable _ _)
lemma JE {w x:zP} (hw:0< w) (ad:w<=1/8)
  (hx:x< -1/2+w):first w x=0:=by
 have he:value w=ᶠ[𝓝 x] λ _=>(0:zP):=by
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact g9 hw ad hy.le
 rw [<-(hasDerivAt_value w x).deriv];simpa using he.deriv_eq
lemma F7 {w x:zP} (hw:0< w) (ad:w<=1/8)
  (hx:1/2-w< x):first w x=0:=by
 have he:value w=ᶠ[𝓝 x] λ _=>(0:zP):=by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact gO hw ad hy.le
 rw [<-(hasDerivAt_value w x).deriv];simpa using he.deriv_eq
lemma Um {w:zP} (hw:0< w) (ad:w<=1/8):
  value w (-1/2)=0/\value w (1/2)=0/\
  first w (-1/2)=0/\first w (1/2)=0:=
 ⟨g9 hw ad (by linarith),gO hw ad (by linarith),
  JE hw ad (by linarith),F7 hw ad (by linarith)⟩
lemma fO {j:UZ} (hj:1<=j):
  0< 1/(8*(j:zP))/\1/(8*(j:zP))<=1/8:=by
 have o:1<=(j:zP):=by exact_mod_cast hj
 constructor
 ·
  positivity
 ·
  apply (k4 (by positivity:0< 8*(j:zP))).mpr
  linarith
lemma LI {j:UZ} (hj:1<=j):
  1-1/(j:zP)<=∫ x in (-1/2:zP)..(1/2),(value (1/(8*(j:zP))) x)^2:=by
 rcases fO hj with ⟨hw,o⟩
 have t:=energy_lower_bound hw o
 have J:0< (j:zP):=by exact_mod_cast (XB XG hj)
 apply acP _ t;apply sub_le_sub_left;field_simp;nlinarith
end aR.cQ
open MeasureTheory Set
open scoped Interval Topology
namespace aR.cQ
noncomputable def coefficient (w A u:zP):S8:=
 ∫ t:zP,(value w t:S8)*VT (Ro*((A*t^2/2-u*t:zP):S8))
theorem xQ {C w A r:zP}
  (bl:0<=C) (hC:∀x, |Zw SI x| <=C)
  (hw:0< w) (ad:w<=1/8) (hA:A ≠ 0) (hr:0< r) (u:zP):
  (xG (|A|/2)/xG RJ)*‖coefficient w A u‖<=
   1+(xG (|A|/2)/xG RJ)*(4*C*r^2/w+16/(|A| *r)):=by
 have hg:∀t,UO (λ x=>(value w x:S8)) (first w t:S8) t:=
  λ t=>(hasDerivAt_value w t).ofReal_comp
 have J:Continuous (λ t=>(first w t:S8)):=
  Complex.continuous_ofReal.comp (continuous_first w)
 have bk:∀t,t<=(-1/2:zP)\/1/2<=t->(value w t:S8)=0:=by
  intro t o;rcases o with o | o
  ·
   rw [g9 hw ad (by linarith),XM]
  ·
   rw [gO hw ad (by linarith),XM]
 have ag:∀t,‖(value w t:S8)‖<=1:=by
  intro t;rw [VN,SK,VK (value_bounds hw ad t).1];exact (value_bounds hw ad t).2
 have bL:∀x y:zP,‖(value w x:S8)-(value w y:S8)‖<=(2*C/w)*|x-y| :=by
  intro x y;rw [<-Complex.ofReal_sub,VN,SK];exact Tj hw hC x y
 have bf:∀a b:zP,a<=b->(∫ t in a..b,‖(first w t:S8)‖)<=2:=by
  intro a b O;simpa only [VN,SK] using variation_bound hw O
 have h:=aR.Quadratic.Dw hA (by norm_num:(-1/2:zP)<=1/2)
  hr (by positivity:0<=2*C/w) (by norm_num:(0:zP)<=1) u
  hg J bk ag bL bf
 change (xG (|A|/2)/xG RJ)*‖coefficient w A u‖<=_ at h;convert h using 1;ring
theorem pC {C A r:zP} {j:UZ}
  (bl:0<=C) (hC:∀x, |Zw SI x| <=C)
  (hj:1<=j) (hA:A ≠ 0) (hr:0< r) (u:zP):
  (xG (|A|/2)/xG RJ)*‖coefficient (1/(8*(j:zP))) A u‖<=
   1+(xG (|A|/2)/xG RJ)*(32*C*j*r^2+16/(|A| *r)):=by
 rcases fO hj with ⟨hw,o⟩
 have h:=xQ bl hC hw o hA hr u
 have he:4*C*r^2/(1/(8*(j:zP)))=32*C*j*r^2:=by
  rw [div_div_eq_mul_div,div_one];ring
 simpa only [he] using h
lemma Xo {β:zP} {j:UZ} (_hj:1<=j):
  xG (|2*RJ*β*(j:zP)^1000|/2)/xG RJ=
   xG |β| *(j:zP)^500:=by
 have o:0<=(j:zP):=VO j
 have hp:0< xG RJ:=Real.sqrt_pos.mpr ZQ
 have t: |2*RJ*β*(j:zP)^1000|/2=RJ*(|β| *((j:zP)^500)^2):=by
  rw [Wt,Wt,Wt,KO (by norm_num:(0:zP)< 2),
   KO ZQ,VK (aay o 1000)]
  ring
 rw [t,aam Real.pi_pos.le,aam (XC β),
  aby (aay o 500)]
 field_simp
theorem qL {C β:zP} {j:UZ}
  (bl:0<=C) (hC:∀x, |Zw SI x| <=C)
  (hj:1<=j) (aX:β ≠ 0) (u:zP):
  (xG |β| *(j:zP)^500)*
   ‖coefficient (1/(8*(j:zP))) (2*RJ*β*(j:zP)^1000) u‖<=
   1+32*C*xG |β| /(j:zP)^299+8/(RJ*xG |β| *(j:zP)^100):=by
 have ek:0< (j:zP):=by exact_mod_cast (XB XG hj)
 have o:0< |β| :=abs_pos.mpr aX
 have hs:0< xG |β| :=Real.sqrt_pos.mpr o
 have J:(xG |β|)^2= |β| :=YO o.le
 have O:2*RJ*β*(j:zP)^1000 ≠ 0:=by positivity
 have t:0< 1/(j:zP)^400:=by positivity
 have h:=pC bl hC hj O t u
 rw [Xo hj] at h
 have ha: |2*RJ*β*(j:zP)^1000| =2*RJ*|β| *(j:zP)^1000:=by
  rw [Wt,Wt,Wt,KO (by norm_num:(0:zP)< 2),
   KO ZQ,VK (aay ek.le 1000)]
 rw [ha] at h
 have he:(xG |β| *(j:zP)^500)*
   (32*C*j*(1/(j:zP)^400)^2+16/((2*RJ*|β| *(j:zP)^1000)*(1/(j:zP)^400)))=
   32*C*xG |β| /(j:zP)^299+8/(RJ*xG |β| *(j:zP)^100):=by
  rw [<-J];simp only [aby hs.le];field_simp;ring
 rw [he] at h;linarith
theorem oG {C β:zP}
  (bl:0<=C) (hC:∀x, |Zw SI x| <=C) (aX:β ≠ 0):
  ∀ᶠ j:UZ in Filter.atTop,∀u:zP,
   (xG |β| *(j:zP)^500)*
    ‖coefficient (1/(8*(j:zP))) (2*RJ*β*(j:zP)^1000) u‖<=
    1+1/(4*(j:zP)):=by
 let a:=32*C*xG |β|
 let b:=8/(RJ*xG |β|)
 have J:Filter.Tendsto (λ j:UZ=>4*a/(j:zP)^298+4*b/(j:zP)^99)
   Filter.atTop (𝓝 0):=by
  simpa only [ZV] using
   (aR.jh.eD (4*a) (k:=298) (by norm_num)).add
   (aR.jh.eD (4*b) (k:=99) (by norm_num))
 have he:=J.eventually (acT (by norm_num:(0:zP)< 1))
 filter_upwards [he,Filter.eventually_ge_atTop (1:UZ)] with j hj hj₁
 intro u
 have ek:0< (j:zP):=by exact_mod_cast (XB XG hj₁)
 have h:=qL bl hC hj₁ aX u
 have t:a/(j:zP)^299+b/(j:zP)^100=
   (4*a/(j:zP)^298+4*b/(j:zP)^99)/(4*(j:zP)):=by
  field_simp
 have o:a/(j:zP)^299+b/(j:zP)^100<=1/(4*(j:zP)):=by
  rw [t]
  exact S7 hj.le (by positivity)
 have O:8/(RJ*xG |β| *(j:zP)^100)=b/(j:zP)^100:=by
  dsimp [b];rw [div_div]
 rw [O] at h;dsimp [a] at o;linarith
end aR.cQ
open MeasureTheory Set
open scoped Interval Topology ComplexConjugate
namespace aR.cQ
noncomputable def e8 (w A t:zP):S8:=
 (value w t:S8)*VT (Ro*((A*t^2/2:zP):S8))
lemma Mb (w A:zP):Continuous (e8 w A):=by
 unfold e8
 exact (Complex.continuous_ofReal.comp (continuous_value w)).mul (by fun_prop)
lemma MO (w A t:zP):‖e8 w A t‖= |value w t| :=by
 rw [e8,Gq,Complex.norm_exp_I_mul_ofReal,Yp,
  VN,SK]
lemma Vc {w:zP} (hw:0< w) (ad:w<=1/8) (A:zP):
  e8 w A (-1/2)=e8 w A (-1/2+1):=by
 have he:=Um hw ad
 rw [show (-1/2+1:zP)=1/2 by ring]
 simp only [e8,he.1,he.2.1,XM,zero_mul]
noncomputable def gd {w:zP} (hw:0< w) (ad:w<=1/8) (A:zP):
  C(wP,S8) where
 toFun:=acn 1 (-1/2) (e8 w A)
 continuous_toFun:=AddCircle.liftIoc_continuous (Vc hw ad A)
  (Mb w A).continuousOn
lemma KX {w x:zP} (hw:0< w) (ad:w<=1/8) (A:zP)
  (hx:x∈Ioc (-1/2:zP) (1/2)):
  gd hw ad A (x:wP)=e8 w A x:=by
 change acn (1:zP) (-1/2) (e8 w A) (x:wP)=_;apply AddCircle.liftIoc_coe_apply;convert hx using 1;norm_num
lemma NR {w:zP} (hw:0< w) (ad:w<=1/8)
  (A:zP) (t:wP):‖gd hw ad A t‖<=1:=by
 change ‖e8 w A (aaH 1 (-1/2) t)‖<=1;rw [MO,VK (value_bounds hw ad _).1];exact (value_bounds hw ad _).2
lemma BX {w:zP} (hw:0< w) (ad:w<=1/8) (A:zP):
  (∫ t:wP,‖gd hw ad A t‖^2 ∂U6)=
   ∫ x in (-1/2:zP)..(1/2),(value w x)^2:=by
 have he:(λ t:wP=>‖gd hw ad A t‖^2)=
   acn 1 (-1/2) (λ x:zP=>‖e8 w A x‖^2):=by
  funext t;change ‖acn (1:zP) (-1/2) (e8 w A) t‖^2=_
  exact (AddCircle.liftIoc_comp_apply (p:=(1:zP)) (a:= -1/2)
   (f:=e8 w A) (g:=λ z:S8=>‖z‖^2) (x:=t)).symm
 rw [he,AddCircle.integral_haarAddCircle,inv_one,abX,
  AddCircle.integral_liftIoc_eq_intervalIntegral]
 rw [show (-1/2+1:zP)=1/2 by ring]
 simp_rw [MO,sq_abs]
lemma qo {w:zP} (hw:0< w) (ad:w<=1/8)
  (A:zP) (k:Fd):
  VY (gd hw ad A) k=coefficient w A (2*RJ*k):=by
 rw [ada _ k (-1/2)]
 rw [one_div_one,abX,show (-1/2+1:zP)=1/2 by ring]
 unfold coefficient
 have J:∀t,t<=(-1/2:zP)\/1/2<=t->(value w t:S8)=0:=by
  intro t o;rcases o with o | o
  ·
   rw [g9 hw ad (by linarith),XM]
  ·
   rw [gO hw ad (by linarith),XM]
 rw [<-aR.Quadratic.jE J]
 apply acJ (by norm_num:(-1/2:zP)<=1/2)
 intro t o;change WH (-k) (t:wP)*gd hw ad A (t:wP)=_
 rw [KX hw ad A (Ioo_subset_Ioc_self o),e8,
  acg]
 have he:(2*(RJ:S8)*Ro*(-k)*(t:S8)/1)+Ro*((A*t^2/2:zP):S8)=
   Ro*((A*t^2/2-(2*RJ*k)*t:zP):S8):=by
  push_cast;ring
 calc
  _=(value w t:S8)*(VT (2*(RJ:S8)*Ro*(-k)*(t:S8)/1)*
    VT (Ro*((A*t^2/2:zP):S8))):=by push_cast; ring
  _=_:=by rw [<-ZW,he]
lemma Wa (w A t:zP):e8 w (-A) t=conj (e8 w A t):=by
 rw [e8,e8,ZR,YU,<-abI];congr 2;simp only [ZR,acY,YU];push_cast;ring
lemma Ur {w:zP} (hw:0< w) (ad:w<=1/8) (A:zP)
  (t:wP):gd hw ad (-A) t=conj (gd hw ad A t):=by
 change e8 w (-A) (aaH 1 (-1/2) t)=
  conj (e8 w A (aaH 1 (-1/2) t))
 exact Wa _ _ _
end aR.cQ
namespace aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology
lemma Tf (A B C t:zP):
  UO (wave A B C)
   (Ro*((2*A*t+B:zP):S8)*wave A B C t) t:=by
 have hp:UO (λ t:zP=>A*t^2+B*t+C) (2*A*t+B) t:=by
  refine ((((Wz t).pow 2).const_mul A).add
   ((Wz t).const_mul B) |>.add_const C).congr_deriv ?_
  dsimp;ring
 have he:wave A B C=λ t:zP=>VT (Ro*((A*t^2+B*t+C:zP):S8)):=
  funext (wave_eq A B C)
 rw [he]
 exact ((hp.ofReal_comp.const_mul Ro).cexp).congr_deriv (by ring)
lemma ND {a b:zP} (aj:a<=b)
  {f f' f'' E:zP->S8} {v q q' q'':zP->zP}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:∀t∈Icc a b,vq f' (f'' t) (Icc a b) t)
  (eu:NV f'' (Icc a b))
  (hE:∀t∈Icc a b,
   vq E (Ro*(v t:S8)*E t) (Icc a b) t)
  (hq:∀t∈Icc a b,vq q (q' t) (Icc a b) t)
  (c5:∀t∈Icc a b,vq q' (q'' t) (Icc a b) t)
  (ga:NV q'' (Icc a b))
  (bI:∀t∈Icc a b,v t*q t=1)
  (gl:f a=0) (eU:f b=0) (f3:f' a=0) (gg:f' b=0):
  ‖∫ t in a..b,f t*E t‖=
   ‖∫ t in a..b,E t*(f'' t*(q t:S8)^2+3*f' t*(q t:S8)*(q' t:S8)+
    f t*((q t:S8)*(q'' t:S8)+(q' t:S8)^2))‖:=by
 have c3:NV f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have gA:NV f' (Icc a b):=λ t o=>(cm t o).continuousWithinAt
 have ex:NV q (Icc a b):=λ t o=>(hq t o).continuousWithinAt
 have fV:NV q' (Icc a b):=λ t o=>(c5 t o).continuousWithinAt
 have af:NV (λ t=>(q t:S8)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn ex
 have ac:NV (λ t=>(q' t:S8)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn fV
 have aa:NV (λ t=>(q'' t:S8)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn ga
 let H:zP->S8:=λ t=>f' t*(q t:S8)+f t*(q' t:S8)
 let H':zP->S8:=λ t=>f'' t*(q t:S8)+2*f' t*(q' t:S8)+f t*(q'' t:S8)
 have hH:∀t∈Icc a b,vq H (H' t) (Icc a b) t:=by
  intro t o
  refine (((cm t o).mul (hq t o).ofReal_comp).add
   ((hf t o).mul (c5 t o).ofReal_comp)).congr_deriv ?_
  dsimp [H'];ring
 have ah:NV H' (Icc a b):=
  ((eu.mul af).add ((continuousOn_const.mul gA).mul ac)).add (c3.mul aa)
 have ae:H a=0:=by simp [H,gl,f3]
 have ag:H b=0:=by simp [H,eU,gg]
 have az:=aR.aP.jq aj hf gA hE hq fV bI
 have au:=aR.aP.jq aj hH ah hE hq fV bI
 simp only [gl,eU,zero_mul,abo,abn] at az;simp only [ae,ag,zero_mul,abo,abn] at au
 have O:‖∫ t in a..b,f t*E t‖=‖∫ t in a..b,E t*H t‖:=by
  simpa only [Gq,ab7,Zd,acO,H] using congrArg norm az
 have J:‖∫ t in a..b,H t*E t‖=
   ‖∫ t in a..b,E t*(H' t*(q t:S8)+H t*(q' t:S8))‖:=by
  simpa only [Gq,ab7,Zd,acO] using congrArg norm au
 rw [O]
 calc
  _=‖∫ t in a..b,H t*E t‖:=by
   congr 1;apply Km;intro t _;ring
  _=_:=J
  _=_:=by
   congr 1;apply Km;intro t _;dsimp [H,H'];ring
theorem Ds {a b d dx cz ct A B C:zP}
  (aj:a<=b) (hd:0< d) (eK:0<=dx) (fh:0<=cz) (en:0<=ct)
  {f f' f'':zP->S8}
  (hf:∀t∈Icc a b,vq f (f' t) (Icc a b) t)
  (cm:∀t∈Icc a b,vq f' (f'' t) (Icc a b) t)
  (eu:NV f'' (Icc a b))
  (gl:f a=0) (eU:f b=0) (f3:f' a=0) (gg:f' b=0)
  (eS:∀t∈Icc a b,‖f t‖<=dx)
  (az:∀t∈Icc a b,‖f' t‖<=cz)
  (au:∀t∈Icc a b,‖f'' t‖<=ct)
  (bJ:∀t∈Icc a b,d<= |2*A*t+B|):
  ‖∫ t in a..b,f t*wave A B C t‖<=
   (b-a)*(ct/d^2+6*|A| *cz/d^3+12*A^2*dx/d^4):=by
 let v:zP->zP:=λ t=>2*A*t+B
 let q:zP->zP:=λ t=>(v t)⁻¹
 let O:zP->zP:=λ t=> -(2*A)/(v t)^2
 let J:zP->zP:=λ t=>8*A^2/(v t)^3
 have a6 (t:zP) (o:t∈Icc a b):v t ≠ 0:=
  abs_pos.mp (hd.trans_le (bJ t o))
 have hv (t:zP):UO v (2*A) t:=by
  simpa only [v,Yp,id_eq] using! ((Wz t).const_mul (2*A)).add_const B
 have io:NV v (Icc a b):=λ t _=>(hv t).continuousAt.continuousWithinAt
 have hq:∀t∈Icc a b,vq q (O t) (Icc a b) t:=
  λ t o=>(hv t).hasDerivWithinAt.inv (a6 t o)
 have c5:∀t∈Icc a b,vq O (J t) (Icc a b) t:=by
  intro t o
  refine ((hasDerivWithinAt_const t (Icc a b) (-(2*A))).div
   ((hv t).hasDerivWithinAt.pow 2) (Yx _ (a6 t o))).congr_deriv ?_
  dsimp [J];field_simp [a6 t o];ring
 have ga:NV J (Icc a b):=
  continuousOn_const.div (io.pow 3) (λ t o=>Yx _ (a6 t o))
 have bI (t:zP) (o:t∈Icc a b):v t*q t=1:=mul_inv_cancel₀ (a6 t o)
 have he:=ND aj hf cm eu
  (λ t _=>(Tf A B C t).hasDerivWithinAt) hq c5 ga bI
  gl eU f3 gg
 have es (t:zP) (o:t∈Icc a b): |q t| <=1/d:=by
  dsimp [q];rw [ade,<-ace];exact Za hd (bJ t o)
 have aa (t:zP) (o:t∈Icc a b): |O t| <=2*|A|/d^2:=by
  dsimp [O]
  rw [aaQ,aas,Wt,KO (show (0:zP)< 2 by norm_num),adb]
  exact lA (by positivity) (aaB hd 2)
   (Yc hd.le (bJ t o) 2)
 have ab (t:zP) (o:t∈Icc a b): |J t| <=8*A^2/d^3:=by
  dsimp [J]
  rw [aaQ,VK (by positivity:0<=8*A^2),adb]
  exact lA (by positivity) (aaB hd 3)
   (Yc hd.le (bJ t o) 3)
 have aU (t:zP) (o:t∈Icc a b):
   ‖wave A B C t*(f'' t*(q t:S8)^2+3*f' t*(q t:S8)*(O t:S8)+
    f t*((q t:S8)*(J t:S8)+(O t:S8)^2))‖<=
    ct/d^2+6*|A| *cz/d^3+12*A^2*dx/d^4:=by
  rw [Gq,norm_wave,Zd]
  have af:=eS t o
  have ad:=az t o
  have ae:=au t o
  have dX:=es t o
  have c6:=aa t o
  have ag:=ab t o
  calc
   _<=‖f'' t*(q t:S8)^2‖+‖3*f' t*(q t:S8)*(O t:S8)‖+
     ‖f t‖*(‖(q t:S8)*(J t:S8)‖+‖(O t:S8)^2‖):=by
    refine (Yr _ _).trans (JH (Yr _ _) ?_);rw [Gq];exact EH (Yr _ _) (X8 _)
   _<=ct*(1/d)^2+3*cz*(1/d)*(2*|A|/d^2)+
     dx*((1/d)*(8*A^2/d^3)+(2*|A|/d^2)^2):=by
    simp only [Gq,norm_pow,VN,SK,aaG]
    gcongr
   _=_:=by
    simp only [div_pow,mul_pow,sq_abs];field_simp;ring
 rw [he]
 calc
  _<=(ct/d^2+6*|A| *cz/d^3+12*A^2*dx/d^4)*|b-a| :=by
   apply Xb;intro t o;exact aU t ((uIcc_of_le aj)▸ uIoc_subset_uIcc o)
  _=_:=by rw [VK (sub_nonneg.mpr aj),Y1]
end aR.Quadratic
namespace aR.cQ
open MeasureTheory Set
open scoped Interval Topology BigOperators
lemma Qj (A u t:zP):aR.Quadratic.wave (A/2) (-u) 0 t=
  VT (Ro*((A*t^2/2-u*t:zP):S8)):=by
 rw [aR.Quadratic.wave_eq];congr 1;push_cast;ring
lemma WX {w A u t:zP} (hw:0< w) (ad:w<=1/8)
  (hu: |A|/2<= |u|) (ht:t∈Icc (-1/2+w/2) (1/2-w/2)):
  (w/3)*(|A|+|u|)<= |A*t-u| :=by
 have J: |t| <=1/2-w/2:=abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
 have O: |A*t| <= |A| *(1/2-w/2):=by
  rw [Wt];exact EH J (XC A)
 have o: |u| <= |A*t-u|+|A*t| :=by
  calc
   _= |-(A*t-u)+A*t| :=by congr 1; ring
   _<= |-(A*t-u)|+|A*t| :=abs_add_le _ _
   _=_:=by rw [aas]
 have hm:=U4 (show 0<=1-w/3 by linarith) (sub_nonneg.mpr hu)
 nlinarith
theorem KR {C w A u:zP}
  (bl:0<=C)
  (bm:∀x, |Zw SI x| <=C)
  (bX:∀x, |Zw (Zw SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hA:A ≠ 0) (hu: |A|/2<= |u|):
  ‖∫ t:zP,(value w t:S8)*VT (Ro*((A*t^2/2-u*t:zP):S8))‖<=
   (180*C+243)/(w^4*(|A|+|u|)^2):=by
 let a:zP:= -1/2+w/2
 let b:zP:=1/2-w/2
 let S:zP:= |A|+|u|
 let d:zP:=(w/3)*S
 have hS:0< S:=(abs_pos.mpr hA).trans_le (Zj (XC u))
 have hd:0< d:=by dsimp [d]; positivity
 have aj:a<=b:=by dsimp [a,b]; linarith
 have ai:b-a<=1:=by dsimp [a,b]; linarith
 have hf (t:zP):UO (λ x=>(value w x:S8)) (first w t:S8) t:=
  (hasDerivAt_value w t).ofReal_comp
 have cm (t:zP):UO (λ x=>(first w x:S8)) (second w t:S8) t:=
  (FH w t).ofReal_comp
 have eu:NV (λ x=>(second w x:S8)) (Icc a b):=
  (Complex.continuous_ofReal.comp (QZ w)).continuousOn
 have aa:(value w a:S8)=0:=by
  rw [g9 hw ad (by dsimp [a]; linarith),XM]
 have hvb:(value w b:S8)=0:=by
  rw [gO hw ad (by dsimp [b]; linarith),XM]
 have gl:(first w a:S8)=0:=by
  rw [JE hw ad (by dsimp [a]; linarith),XM]
 have eU:(first w b:S8)=0:=by
  rw [F7 hw ad (by dsimp [b]; linarith),XM]
 have eS (t:zP) (_ht:t∈Icc a b):‖(value w t:S8)‖<=1:=by
  rw [VN,SK,VK (value_bounds hw ad t).1];exact (value_bounds hw ad t).2
 have az (t:zP) (_ht:t∈Icc a b):‖(first w t:S8)‖<=2*C/w:=by
  simpa only [VN,SK] using first_bound hw bm t
 have au (t:zP) (_ht:t∈Icc a b):‖(second w t:S8)‖<=2*C/w^2:=by
  simpa only [VN,SK] using WK hw bX t
 have bJ (t:zP) (O:t∈Icc a b):d<= |2*(A/2)*t+(-u)| :=by
  have he:2*(A/2)*t+(-u)=A*t-u:=by ring
  rw [he];exact WX hw ad hu O
 have aT:=aR.Quadratic.Ds
  (A:=A/2) (B:= -u) (C:=0) aj hd (by norm_num:(0:zP)<=1)
  (by positivity:0<=2*C/w) (by positivity:0<=2*C/w^2)
  (λ t _=>(hf t).hasDerivWithinAt) (λ t _=>(cm t).hasDerivWithinAt) eu
  aa hvb gl eU eS az au bJ
 have bk:∀t,t<=a\/b<=t->(value w t:S8)=0:=by
  intro t O;rcases O with O | O
  ·
   rw [g9 hw ad (by dsimp [a] at O; linarith),XM]
  ·
   rw [gO hw ad (by dsimp [b] at O; linarith),XM]
 rw [aR.Quadratic.jE bk] at aT
 let K:zP:=(2*C/w^2)/d^2+6*|A/2| *(2*C/w)/d^3+12*(A/2)^2*1/d^4
 have hK:0<=K:=by dsimp [K]; positivity
 have i1: |A| <=S:=Zj (XC u)
 have fA: |A/2| <=S/2:=by
  rw [aaQ,KO (show (0:zP)< 2 by norm_num)]
  exact S7 i1 (by norm_num)
 have fS:(A/2)^2<=S^2/4:=by
  have h:=Yc (XC A) i1 2
  rw [sq_abs] at h;nlinarith
 have b4:K<=(180*C+243)/(w^4*S^2):=by
  calc
   _<=(2*C/w^2)/d^2+6*(S/2)*(2*C/w)/d^3+12*(S^2/4)*1/d^4:=by
    dsimp [K]
    gcongr
   _=_:=by
    dsimp [d];field_simp;ring
 have o:(b-a)*K<=(180*C+243)/(w^4*S^2):=
  ((sW ai hK).trans_eq (Zd K)).trans b4
 have J:=aT.trans o
 simpa only [Qj] using J
theorem xO {C w T β k:zP}
  (bl:0<=C)
  (bm:∀x, |Zw SI x| <=C)
  (bX:∀x, |Zw (Zw SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hT:0< T) (aX:β ≠ 0)
  (hk:T*|β|/2<= |k|):
  ‖∫ t:zP,(value w t:S8)*VT
    (Ro*(((2*RJ*β*T)*t^2/2-(2*RJ*k)*t:zP):S8))‖<=
   (45*C+61)/(w^4*(T*|β|+|k|)^2):=by
 let S:zP:=T*|β|+|k|
 have hS:0< S:=(Yo hT (abs_pos.mpr aX)).trans_le
  (Zj (XC k))
 have hp:0< 2*RJ:=by positivity
 have hA:2*RJ*β*T ≠ 0:=by positivity
 have J: |2*RJ*β*T| =2*RJ*(T*|β|):=by
  rw [Wt,Wt,Wt,KO (show (0:zP)< 2 by norm_num),
   KO ZQ,KO hT]
  ring
 have o: |2*RJ*k| =2*RJ*|k| :=by
  rw [Wt,KO hp]
 have bJ: |2*RJ*β*T|/2<= |2*RJ*k| :=by
  rw [J,o];nlinarith [EH hk hp.le]
 have h:=KR bl bm bX hw ad hA bJ
 have he: |2*RJ*β*T|+|2*RJ*k| =2*RJ*S:=by
  rw [J,o];dsimp [S];ring
 rw [he] at h
 have eQ:1<=RJ^2:=by nlinarith [abY]
 have O:4*w^4*S^2<=w^4*(2*RJ*S)^2:=by
  calc
   _=(4*w^4*S^2)*1:=by ring
   _<=(4*w^4*S^2)*RJ^2:=EH eQ (by positivity)
   _=_:=by ring
 refine h.trans ?_
 calc
  _<=(180*C+243)/(4*w^4*S^2):=
   lA (by positivity) (by positivity) O
  _<=(180*C+244)/(4*w^4*S^2):=
   S7 (by linarith) (by positivity)
  _=(45*C+61)/(w^4*S^2):=by field_simp; ring
lemma Cm {s:zP} (hs:0< s):
  Y3 (λ n:UZ=>1/(s+n+1)^2)/\(∑' n:UZ,1/(s+n+1)^2)<=1/s:=by
 let u:UZ->zP:=λ n=>1/(s+n+1)^2
 let v:UZ->zP:=λ n=>1/(s+n)
 have O (n:UZ):u n<=v n-v (n+1):=by
  have hn:0< s+(n:zP):=by positivity
  dsimp [u,v];push_cast;simp only [<-add_assoc]
  have he:1/(s+(n:zP))-1/(s+(n:zP)+1)=
    1/((s+n)*(s+n+1)):=by field_simp; ring
  rw [he]
  apply lA YV (Yo hn (by positivity))
  nlinarith
 have t (N:UZ):(∑ n∈aa1 N,u n)<=1/s:=by
  have h:=S6 (λ n (_:n∈aa1 N)=>O n)
  have ht:=Finset.sum_range_sub' v N
  have d1:v 0=1/s:=by simp [v]
  have J:0<=v N:=by dsimp [v]; positivity
  rw [ht,d1] at h;linarith
 have o (n:UZ):0<=u n:=by dsimp [u]; positivity
 exact ⟨summable_of_sum_range_le o t,Real.tsum_le_of_sum_range_le o t⟩
noncomputable def bU (s:zP) (k:Fd):zP:=
 if k=0 then 0 else 1/(s+|(k:zP)|)^2
lemma u9 (s:zP) (k:Fd):
  0<=bU s k:=by
 unfold bU
 split_ifs<;>positivity
lemma Cn {s:zP} (hs:0< s):
  Y3 (bU s)/\(∑' k:Fd,bU s k)<=2/s:=by
 obtain ⟨hu,J⟩:=Cm hs
 have hp:(λ n:UZ=>bU s (n+1))=
   (λ n:UZ=>1/(s+n+1)^2):=by
  funext n
  have o:(n:Fd)+1 ≠ 0:=ne_of_gt (by positivity)
  simp [bU,o,VK (by positivity:0<=(n:zP)+1),add_assoc]
 have o:(λ n:UZ=>bU s (-(n+1)))=
   (λ n:UZ=>1/(s+n+1)^2):=by
  funext n
  have o: -((n:Fd)+1)≠ 0:=neg_ne_zero.mpr (ne_of_gt (by positivity))
  simp only [bU,abx o,abB,adk,
   Y8,Int.cast_one,aas]
  rw [VK (by positivity:0<=(n:zP)+1)]
  congr 2;ring
 have t:Y3 (λ n:UZ=>bU s (n+1)):=hp.symm ▸ hu
 have O:Y3 (λ n:UZ=>bU s (-(n+1))):=o.symm ▸ hu
 refine ⟨t.of_add_one_of_neg_add_one O,?_⟩;rw [tsum_of_add_one_of_neg_add_one t O,hp,o]
 have aN:bU s 0=0:=by simp [bU]
 rw [aN,aaI]
 calc
  _<=1/s+1/s:=JH J J
  _=2/s:=by ring
noncomputable def dS (w T β:zP) (k:Fd):zP:=
 if T*|β|/2< |(k:zP)| then
  ‖∫ t:zP,(value w t:S8)*VT
   (Ro*(((2*RJ*β*T)*t^2/2-(2*RJ*(k:zP))*t:zP):S8))‖
 else 0
lemma LW (w T β:zP) (k:Fd):dS w T β k=
  if T*|β|/2< |(k:zP)| then
   ‖∫ t:zP,(value w t:S8)*VT
    (Ro*(((2*RJ*β*T)*t^2/2-(2*RJ*(k:zP))*t:zP):S8))‖
  else 0:=by
 unfold dS
 rfl
theorem AG {C w T β:zP}
  (bl:0<=C)
  (bm:∀x, |Zw SI x| <=C)
  (bX:∀x, |Zw (Zw SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hT:0< T) (aX:β ≠ 0):
  Y3 (dS w T β)/\
   (∑' k:Fd,dS w T β k)<=
    2*(45*C+61)/(w^4*(T*|β|)):=by
 let s:zP:=T*|β|
 let K:zP:=(45*C+61)/w^4
 have hs:0< s:=Yo hT (abs_pos.mpr aX)
 have hK:0<=K:=by dsimp [K]; positivity
 obtain ⟨t,a2⟩:=Cn hs
 have eC:Y3 (λ k:Fd=>K*bU s k):=
  t.mul_left K
 have b5 (k:Fd):0<=dS w T β k:=by
  unfold dS
  split_ifs<;>positivity
 have aU (k:Fd):dS w T β k<=K*bU s k:=by
  by_cases O:T*|β|/2< |(k:zP)|
  ·
   have J:k ≠ 0:=by
    intro he;subst k;simp only [Int.cast_zero,abs_zero] at O
    have:0< T*|β| :=hs
    linarith
   rw [dS,aa7 O,bU,abx J]
   calc
    _<=(45*C+61)/(w^4*(T*|β|+|(k:zP)|)^2):=
     xO bl bm bX hw ad hT aX O.le
    _=K*(1/(s+|(k:zP)|)^2):=by
     dsimp [K,s];simp only [ZF,mul_inv_rev,Zd];ring
  ·
   rw [dS,abx O];exact U4 hK (u9 s k)
 have o:Y3 (dS w T β):=
  Summable.of_nonneg_of_le b5 aU eC
 refine ⟨o,?_⟩
 calc
  _<=∑' k:Fd,K*bU s k:=
   o.tsum_le_tsum aU eC
  _=K*(∑' k:Fd,bU s k):=tsum_mul_left
  _<=K*(2/s):=EH a2 hK
  _=2*(45*C+61)/(w^4*(T*|β|)):=by dsimp [K,s]; ring
end aR.cQ
noncomputable section
open MeasureTheory
open scoped BigOperators Topology
namespace aR.Fourier
def partialSum (S:Finset Fd) (F:C(wP,S8)):C(wP,S8):=
 ∑ k∈S,VY F k • WH k
@[simp] lemma RG (S:Finset Fd) (F:C(wP,S8)) (x:wP):
  partialSum S F x=∑ k∈S,VY F k*WH k x:=by
 simp [partialSum,Zb]
def nJ (S:Finset Fd) (F:C(wP,S8)):zP:=
 ∑' k:{k:Fd//k∉S},‖VY F k.1‖
lemma Wh (S:Finset Fd) (F:C(wP,S8)):0<=nJ S F:=
 tsum_nonneg (λ _=>X8 _)
theorem nO (S:Finset Fd) (F:C(wP,S8))
  (bO:Y3 (λ k:Fd=>‖VY F k‖)):
  ‖partialSum S F - F‖<=nJ S F:=by
 have t:=hasSum_fourier_series_of_summable (Summable.of_norm bO)
 have o:=t.summable.sum_add_tsum_compl (s:=S)
 rw [t.tsum_eq] at o
 change partialSum S F+
  (∑' k:{k:Fd//k∉S},VY F k.1 • WH k.1)=F at o
 have he:partialSum S F - F=
   -(∑' k:{k:Fd//k∉S},VY F k.1 • WH k.1):=by
  calc
   _=partialSum S F - (partialSum S F+
     ∑' k:{k:Fd//k∉S},VY F k.1 • WH k.1):=
    congrArg (λ G:C(wP,S8)=>partialSum S F - G) o.symm
   _=_:=by simp
 have J:Y3 (λ k:{k:Fd//k∉S}=>
   ‖VY F k.1 • (WH k.1:C(wP,S8))‖):=by
  simpa only [acZ,fourier_norm,Yp,aae] using! bO.subtype (λ k=>k∉S)
 rw [he,acO]
 have h:=norm_tsum_le_tsum_norm J
 simpa only [acZ,fourier_norm,Yp,nJ] using h
theorem AY (S:Finset Fd) (F:C(wP,S8))
  (bO:Y3 (λ k:Fd=>‖VY F k‖)) (x:wP):
  ‖partialSum S F x - F x‖<=nJ S F:=
 ((partialSum S F - F).norm_coe_le_norm x).trans (nO S F bO)
lemma Dz (F:C(wP,S8))
  (hF:∀x,‖F x‖<=1) (k:Fd):‖VY F k‖<=1:=by
 unfold VY
 have ag:∀ᵐ x:wP ∂U6,
   ‖WH (-k) x • F x‖<=1:=by
  filter_upwards [] with x
  rw [acZ,show ‖WH (-k) x‖=(1:zP) from aaD _,Zd];exact hF x
 simpa using norm_integral_le_of_norm_le_const ag
lemma rJ (F:C(wP,S8)):
  HasSum (λ k:Fd=>‖VY F k‖^2)
   (∫ x:wP,‖F x‖^2 ∂U6):=by
 have h:=hasSum_sq_fourierCoeff (F.toLp 2 U6 S8)
 simp_rw [fourierCoeff_toLp] at h
 have he:(∫ x:wP,‖(F.toLp 2 U6 S8) x‖^2
   ∂U6)=∫ x:wP,‖F x‖^2 ∂U6:=by
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) U6 (𝕜:=S8) F]
   with x hx
  rw [hx]
 rwa [he] at h
theorem qK (S:Finset Fd) (F:C(wP,S8))
  (hF:∀x,‖F x‖<=1) (bO:Y3 (λ k:Fd=>‖VY F k‖)):
  (∫ x:wP,‖F x‖^2 ∂U6) - nJ S F<=
   ∑ k∈S,‖VY F k‖^2:=by
 have o:=rJ F
 have t:=o.summable.sum_add_tsum_compl (s:=S)
 rw [o.tsum_eq] at t
 change (∑ k∈S,‖VY F k‖^2)+
  (∑' k:{k:Fd//k∉S},‖VY F k.1‖^2)=
   ∫ x:wP,‖F x‖^2 ∂U6 at t
 have J:(∑' k:{k:Fd//k∉S},‖VY F k.1‖^2)<=nJ S F:=by
  apply Summable.tsum_le_tsum
   (hf:=o.summable.subtype (λ k=>k∉S))
   (hg:=bO.subtype (λ k=>k∉S))
  intro k;change ‖VY F k.1‖^2<=‖VY F k.1‖
  have O:=Dz F hF k.1
  nlinarith only [U4 (X8 (VY F k.1)) (sub_nonneg.mpr O)]
 linarith only [t,J]
theorem Lb (S:Finset Fd) (F:C(wP,S8))
  (hF:∀x,‖F x‖<=1) (bO:Y3 (λ k:Fd=>‖VY F k‖))
  {q:zP} (aT:nJ S F<=q)
  (a0:1 - q<=∫ x:wP,‖F x‖^2 ∂U6):
  ‖partialSum S F - F‖<=q/\1 - 2*q<=∑ k∈S,‖VY F k‖^2:=by
 refine ⟨(nO S F bO).trans aT,?_⟩
 have h:=qK S F hF bO
 linarith only [h,aT,a0]
theorem wD (h:UZ) (F:C(wP,S8))
  (hF:∀x,‖F x‖<=1) (bO:Y3 (λ k:Fd=>‖VY F k‖))
  {q:zP} (aT:nJ (Xd (-(h:Fd)) h) F<=q)
  (a0:1 - q<=∫ x:wP,‖F x‖^2 ∂U6):
  ‖partialSum (Xd (-(h:Fd)) h) F - F‖<=q/\
   1 - 2*q<=∑ k∈Xd (-(h:Fd)) h,‖VY F k‖^2:=
 Lb _ F hF bO aT a0
end aR.Fourier
end
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace aR.bC
def d6 (s:zP):Finset Fd:=
 Xd (-(aad (s/2):Fd)) (aad (s/2):Fd)
lemma C8 {s:zP} (hs:0<=s) (k:Fd):
  k∈d6 s↔ |(k:zP)| <=s/2:=by
 rw [d6,ab6,<-abs_le,
  <-Int.natCast_natAbs,Nat.cast_le,Nat.le_floor_iff (by positivity:0<=s/2)]
 simp only [Nat.cast_natAbs,Int.cast_abs]
lemma JT {s:zP} (hs:0<=s) (k:Fd):
  k∉d6 s↔s/2< |(k:zP)| :=by
 rw [C8 hs,not_le]
lemma P8 (s:zP):
  (d6 s).card=2*aad (s/2)+1:=by
 rw [d6,Int.card_Icc];omega
lemma D6 (β:zP) (j:UZ):
  (d6 (aE.scale β j)).card=aE.count β j:=
 P8 _
lemma jV {w T β:zP}
  (hw:0< w) (ad:w<=1/8) (hT:0<=T) (k:Fd):
  cQ.dS w T β k=
   if k∈d6 (T* |β|) then 0
   else ‖VY (cQ.gd hw ad (2*RJ*β*T)) k‖:=by
 have J:0<=T* |β| :=U4 hT (XC β)
 rw [cQ.LW,cQ.qo]
 change (if T* |β| /2< |(k:zP)| then
   ‖cQ.coefficient w (2*RJ*β*T) (2*RJ*k)‖ else 0)=_
 by_cases o:k∈d6 (T* |β|)
 ·
  have t:¬T* |β| /2< |(k:zP)| :=
   not_lt.mpr ((C8 J k).mp o)
  simp only [o,t,Zr,Wv]
 ·
  have t:=(JT J k).mp o
  simp only [o,t,Zr,Wv]
lemma ED {w T β:zP}
  (hw:0< w) (ad:w<=1/8) (hT:0<=T):
  Fourier.nJ (d6 (T* |β|))
   (cQ.gd hw ad (2*RJ*β*T))=
   ∑' k:Fd,cQ.dS w T β k:=by
 unfold Fourier.nJ
 refine (tsum_subtype {k:Fd | k∉d6 (T* |β|)}
  (λ k:Fd=>‖VY (cQ.gd hw ad (2*RJ*β*T)) k‖)).trans ?_
 apply tsum_congr;intro k;rw [jV hw ad hT]
 by_cases o:k∈d6 (T* |β|)<;>
  simp only [Set.indicator_apply,Set.mem_setOf_eq,o,not_true_eq_false,
   not_false_eq_true,Zr,Wv]
lemma nZ {w T β:zP}
  (hw:0< w) (ad:w<=1/8) (hT:0<=T)
  (a2:Y3 (cQ.dS w T β)):
  Y3 (λ k:Fd=>
   ‖VY (cQ.gd hw ad (2*RJ*β*T)) k‖):=by
 apply (d6 (T* |β|)).summable_compl_iff.mp
 have o:=a2.subtype (λ k=>k∉d6 (T* |β|))
 apply o.congr;intro k
 simp only [Function.comp_apply,jV hw ad hT,
  k.property,Wv]
theorem wQ {C w T β:zP}
  (bl:0<=C) (bm:∀x, |Zw SI x| <=C)
  (bX:∀x, |Zw (Zw SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hT:0< T) (aX:β ≠ 0):
  Y3 (λ k:Fd=>
   ‖VY (cQ.gd hw ad (2*RJ*β*T)) k‖)/\
   Fourier.nJ (d6 (T* |β|))
     (cQ.gd hw ad (2*RJ*β*T))<=
    2*(45*C+61)/(w^4*(T* |β|)):=by
 have h:=cQ.AG bl bm bX hw ad hT aX
 refine ⟨nZ hw ad hT.le h.1,?_⟩;rw [ED hw ad hT.le];exact h.2
lemma Dv {β:zP} (aX:β ≠ 0) {j:UZ} (hj:1<=j)
  (C:zP):
  2*(45*C+61)/
    ((1/(8*(j:zP)))^4*((j:zP)^1000* |β|))=
   (8192*(45*C+61)/ |β|)/(j:zP)^996:=by
 have t:(j:zP)≠ 0:=by exact_mod_cast (Nat.ne_of_gt (by omega:0< j))
 have o: |β| ≠ 0:=abs_ne_zero.mpr aX
 field_simp;ring
def jo (β:zP) (j:UZ) (hj:1<=j):C(wP,S8):=
 cQ.gd (cQ.fO hj).1
  (cQ.fO hj).2 (2*RJ*β*(j:zP)^1000)
lemma PW (β:zP) (j:UZ) (hj:1<=j) (k:Fd):
  VY (jo β j hj) k=
   cQ.coefficient (1/(8*(j:zP)))
    (2*RJ*β*(j:zP)^1000) (2*RJ*k):=
 cQ.qo _ _ _ _
lemma OH (β:zP) (j:UZ) (hj:1<=j) (t:wP):
  ‖jo β j hj t‖<=1:=cQ.NR _ _ _ _
lemma P7 (β:zP) (j:UZ) (hj:1<=j):
  1 - 1/(j:zP)<=
   ∫ t:wP,‖jo β j hj t‖^2 ∂U6:=by
 rw [jo,cQ.BX];exact cQ.LI hj
theorem qM {β:zP} (aX:β ≠ 0):
  ∀ᶠ j:UZ in atTop,∀hj:1<=j,
   Y3 (λ k:Fd=>‖VY (jo β j hj) k‖)/\
    Fourier.nJ (d6 (aE.scale β j))
     (jo β j hj)<=1/(j:zP):=by
 obtain ⟨C,o,O,bX⟩:=cQ.g8
 filter_upwards [jh.zj
  (8192*(45*C+61)/ |β|)] with j aT
 intro hj
 have J:0< (j:zP):=by exact_mod_cast (XB XG hj)
 have h:=wQ o.le O bX
  (cQ.fO hj).1 (cQ.fO hj).2
  (aaB J 1000) aX
 rw [Dv aX hj C] at h
 have t:(j:zP)^1000* |β| =aE.scale β j:=by
  unfold aE.scale
  ring
 rw [t] at h;exact ⟨h.1,h.2.trans aT⟩
theorem wN {β:zP} (aX:β ≠ 0):
  ∀ᶠ j:UZ in atTop,∃hj:1<=j,
   (∀t:wP,‖jo β j hj t‖<=1)/\
   (1 - 1/(j:zP)<=
    ∫ t:wP,‖jo β j hj t‖^2 ∂U6)/\
   (∀k:Fd,xG (aE.count β j)*
    ‖VY (jo β j hj) k‖<=1+1/(j:zP))/\
   Y3 (λ k:Fd=>‖VY (jo β j hj) k‖)/\
   Fourier.nJ (d6 (aE.scale β j))
    (jo β j hj)<=1/(j:zP):=by
 obtain ⟨C,o,J,_⟩:=cQ.g8
 filter_upwards [eventually_ge_atTop (1:UZ),
  cQ.oG o.le J aX,
  aE.Bd aX 4,
  qM aX] with j hj df dP aT
 refine ⟨hj,OH β j hj,P7 β j hj,?_,(aT hj).1,
  (aT hj).2⟩
 intro k;rw [PW];exact aE.N6 aX hj dP (df (2*RJ*k))
end aR.bC
end
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace aR.Fourier
def cw (h:UZ) (i:Fin (2*h+1)):Fd:=(i:Fd) - h
lemma ju (h:UZ) (i:Fin (2*h+1)):
  cw h i∈Xd (-(h:Fd)) h:=by
 have hi:=i.isLt
 simp only [cw,ab6];omega
lemma EK (h:UZ) (i:Fin (2*h+1)):
  |(cw h i:zP)| <=(2*h+1:UZ):=by
 have hi:=Finset.mem_Icc.mp (ju h i)
 have t: -(h:zP)<=(cw h i:zP):=by exact_mod_cast hi.1
 have o:(cw h i:zP)<=(h:zP):=by exact_mod_cast hi.2
 apply (abs_le.mpr ⟨t,o⟩).trans;norm_num;linarith [VO (α:=zP) h]
lemma nF {M:Type*} [AddCommMonoid M] (h:UZ) (f:Fd->M):
  (∑ i:Fin (2*h+1),f (cw h i))=
   ∑ k∈Xd (-(h:Fd)) h,f k:=by
 apply Finset.sum_bij (λ i _=>cw h i)
 ·
  intro i _;exact ju h i
 ·
  intro i _ j _ t;apply abl;dsimp [cw] at t;omega
 ·
  intro k o
  have o:=Finset.mem_Icc.mp o
  refine ⟨⟨(k+h).toNat,?_⟩,Kq _,?_⟩
  ·
   omega
  ·
   dsimp [cw];omega
 ·
  intro i _;rfl
lemma w9 (k:Fd) (x:zP):
  eo.character k x=WH k (x:wP):=by
 rw [eo.Uv];rw [acg];congr 1;push_cast;ring
def dK (h:UZ) (a:Fin (2*h+1)->S8):C(wP,S8):=
 ∑ i,a i • WH (cw h i)
@[simp] lemma g3 (h:UZ) (a:Fin (2*h+1)->S8)
  (x:wP):
  dK h a x=∑ i,a i*WH (cw h i) x:=by
 simp [dK,Zb]
def qA (n:UZ) (q:zP):zP:=
 8*xG (2*q*Xf (4*((n:zP)^3+1)))+
  4*Xf (4*((n:zP)^3+1))/xG n+
   4*RJ/((n:zP)*xG n)
lemma O7 {z w:S8} {q t:zP} (hq:0<=q) (ht:0<=t)
  (hw:‖w‖<=1) (hzw:‖z - w‖<=t):
  ‖z/(1+(q:S8)) - w‖<=t+q:=by
 have o:0< 1+q:=by linarith
 have J:1+(q:S8)≠ 0:=by exact_mod_cast o.ne'
 have O:‖1+(q:S8)‖=1+q:=by
  rw [<-acC,<-acD,VN,
   SK,KO o]
 have he:z/(1+(q:S8)) - w=
   ((z - w) - (q:S8)*w)/(1+(q:S8)):=by
  field_simp;ring
 rw [he,abp,O];apply (k4 o).mpr
 calc
  ‖z - w - (q:S8)*w‖<=‖z - w‖+‖(q:S8)*w‖:=aaT _ _
  _=‖z - w‖+q*‖w‖:=by
   rw [Gq,VN,SK,VK hq]
  _<=t+q:=by nlinarith only [hzw,hw,U4 hq (sub_nonneg.mpr hw)]
  _<=(t+q)*(1+q):=by nlinarith only [U4 (aa9 ht hq) hq]
theorem nD (h:UZ) (F:C(wP,S8))
  (hF:∀x,‖F x‖<=1) (bO:Y3 (λ k:Fd=>‖VY F k‖))
  {q:zP} (hq:0<=q)
  (df:∀k∈Xd (-(h:Fd)) h,
   xG (2*h+1:UZ)*‖VY F k‖<=1+q)
  (aT:nJ (Xd (-(h:Fd)) h) F<=q)
  (a0:1 - q<=∫ x:wP,‖F x‖^2 ∂U6):
  ∃a:Fin (2*h+1)->S8,
   (∀i,‖a i‖=1/xG (2*h+1:UZ))/\
   ‖dK h a - F‖<=
    q+nJ (Xd (-(h:Fd)) h) F+qA (2*h+1) q:=by
 let c:Fin (2*h+1)->S8:=λ i=>VY F (cw h i)
 have he:1 - 2*q<=∑ i,‖c i‖^2:=by
  dsimp [c]
  rw [nF h (λ k:Fd=>‖VY F k‖^2)]
  exact (wD h F hF bO aT a0).2
 obtain ⟨a,J,hb⟩:=Jg.jL
  (n:=2*h+1) (k:=cw h) (by omega) hq
  (λ i=>df _ (ju h i)) (EK h) he
 refine ⟨a,J,(ContinuousMap.norm_le_of_nonempty _).mpr ?_⟩;intro y
 let u:=aaH (1:zP) 0 y
 have t:(u:zP)∈ZT (0:zP) 1:=by
  exact ⟨u.property.1.le,by simpa using u.property.2⟩
 have O:((u:zP):wP)=y:=AddCircle.coe_equivIoc
 have o:=hb (u:zP) t
 have bM:
   (∑ i,eo.character (cw h i) (u:zP)*
    (a i - c i/(1+q:S8)))=
   dK h a y - partialSum (Xd (-(h:Fd)) h) F y/
    (1+q:S8):=by
  rw [g3,RG,
   <-nF h (λ k=>VY F k*WH k y)]
  simp_rw [abJ,Ww,w9,O];rw [ab5]
  congr 1<;>apply UG rfl<;>intro i _<;>dsimp [c]<;>ring
 rw [bM] at o;change ‖dK h a y - F y‖<=_
 calc
  _<=‖dK h a y -
    partialSum (Xd (-(h:Fd)) h) F y/(1+q:S8)‖+
    ‖partialSum (Xd (-(h:Fd)) h) F y/(1+q:S8) - F y‖:=
   acG _ _ _
  _<=qA (2*h+1) q+
    (nJ (Xd (-(h:Fd)) h) F+q):=
   JH o (O7 hq (Wh _ F) (hF y)
    (AY _ F bO y))
  _=_:=by ring
theorem lK (h:UZ) (F:C(wP,S8))
  (hF:∀x,‖F x‖<=1) (bO:Y3 (λ k:Fd=>‖VY F k‖))
  {q:zP} (hq:0<=q)
  (df:∀k∈Xd (-(h:Fd)) h,
   xG (2*h+1:UZ)*‖VY F k‖<=1+q)
  (aT:nJ (Xd (-(h:Fd)) h) F<=q)
  (a0:1 - q<=∫ x:wP,‖F x‖^2 ∂U6):
  ∃a:Fin (2*h+1)->S8,
   (∀i,‖a i‖=1/xG (2*h+1:UZ))/\
   ‖dK h a - F‖<=2*q+qA (2*h+1) q:=by
 obtain ⟨a,t,o⟩:=nD h F hF bO hq
  df aT a0
 refine ⟨a,t,o.trans ?_⟩;linarith only [aT]
end aR.Fourier
end
noncomputable section
open Filter
open scoped Topology
namespace aR.Spreading
def radius (β:zP) (j:UZ):UZ:=aad (aE.scale β j/2)
def polynomial (β:zP) (j:UZ) (a:Fin (aE.count β j)->S8):
  C(wP,S8):=Fourier.dK (radius β j) a
def Qa (β:zP) (j:UZ):zP:=2/(j:zP)+aE.error β j
lemma Ee {β:zP} (aX:β ≠ 0):
  Tendsto (Qa β) atTop (𝓝 0):=by
 unfold Qa
 simpa only [ZV] using
  (tendsto_const_div_atTop_nhds_zero_nat (2:zP)).add (aE.BU aX)
theorem Py {β:zP} (aX:β ≠ 0):
  ∀ᶠ j:UZ in atTop,∀hj:1<=j,
   ∃a:Fin (aE.count β j)->S8,
    (∀i,‖a i‖=1/xG (aE.count β j))/\
    ‖polynomial β j a-bC.jo β j hj‖<=Qa β j:=by
 filter_upwards [bC.wN aX] with j hjdata
 intro hj;obtain ⟨_,O,a0,df,bO,aT⟩:=hjdata
 have t:∀k∈Xd (-(radius β j:Fd)) (radius β j),
   xG (2*(radius β j)+1:UZ)*
    ‖VY (bC.jo β j hj) k‖<=1+1/(j:zP):=by
  intro k _;exact df k
 have o:Fourier.nJ (Xd (-(radius β j:Fd)) (radius β j))
   (bC.jo β j hj)<=1/(j:zP):=aT
 obtain ⟨a,ha,J⟩:=Fourier.lK
  (radius β j) (bC.jo β j hj) O bO
   (by positivity:(0:zP)<=1/(j:zP)) t o a0
 refine ⟨a,ha,?_⟩
 change ‖Fourier.dK (radius β j) a-bC.jo β j hj‖<=
  2/(j:zP)+aE.error β j
 have he:Fourier.qA (2*(radius β j)+1) (1/(j:zP))=
   aE.error β j:=by
  unfold Fourier.qA aE.error aE.logarithm
  rfl
 rw [he] at J
 convert J using 1<;>first | rfl | ring
theorem DN {β:zP} (aX:β ≠ 0) {ε:zP} (de:0< ε):
  ∀ᶠ j:UZ in atTop,∀hj:1<=j,
   ∃a:Fin (aE.count β j)->S8,
    (∀i,‖a i‖=1/xG (aE.count β j))/\
    ‖polynomial β j a-bC.jo β j hj‖< ε:=by
 filter_upwards [Py aX,
  (Ee aX).eventually (acT de)] with j hj an
 intro o;obtain ⟨a,J,t⟩:=hj o;exact ⟨a,J,t.trans_lt an⟩
theorem zV {ι:Type*} [Fintype ι]
  (β:ι->zP) (aX:∀i,β i ≠ 0) {ε:zP} (de:0< ε) (J:UZ):
  ∃j:UZ,J<=j/\∃hj:1<=j,
   ∃a:∀i,Fin (aE.count (β i) j)->S8,
    (∀i k,‖a i k‖=1/xG (aE.count (β i) j))/\
    ∀i,‖polynomial (β i) j (a i)-bC.jo (β i) j hj‖< ε:=by
 classical
 have O:∀ᶠ j:UZ in atTop,∀i,∀hj:1<=j,
   ∃a:Fin (aE.count (β i) j)->S8,
    (∀k,‖a k‖=1/xG (aE.count (β i) j))/\
    ‖polynomial (β i) j a-bC.jo (β i) j hj‖< ε:=
  eventually_all.mpr λ i=>DN (aX i) de
 have he:∀ᶠ j:UZ in atTop,J<=j/\1<=j/\
   ∀i,∀hj:1<=j,
    ∃a:Fin (aE.count (β i) j)->S8,
     (∀k,‖a k‖=1/xG (aE.count (β i) j))/\
     ‖polynomial (β i) j a-bC.jo (β i) j hj‖< ε:=by
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:UZ),O]
   with j t hj o
  exact ⟨t,hj,o⟩
 obtain ⟨j,t,hj,o⟩:=he.exists
 choose a ha hb using λ i=>o i hj
 exact ⟨j,t,hj,a,ha,hb⟩
end aR.Spreading
end
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
def m4 (h:UZ) (k:Fd) (hk:k∈Xd (-(h:Fd)) h):
  Fin (2*h+1):=
 ⟨(k+h).toNat,by have hkm:=Finset.mem_Icc.mp hk; omega⟩
lemma EI (h:UZ) (i:Fin (2*h+1)):
  m4 h (Fourier.cw h i) (Fourier.ju h i)=i:=by
 apply abl
 have hi:=i.isLt
 dsimp [m4,Fourier.cw];omega
def eO (h:UZ) (a:Fin (2*h+1)->S8) (k:Fd):S8:=
 if hk:k∈Xd (-(h:Fd)) h then a (m4 h k hk) else 0
lemma qd (h:UZ) (a:Fin (2*h+1)->S8) (k:Fd)
  (hk:k∈Xd (-(h:Fd)) h):
  eO h a k=a (m4 h k hk):=by
 simp [eO,hk]
lemma xT (h:UZ) (a:Fin (2*h+1)->S8) (k:Fd)
  (hk:k∉Xd (-(h:Fd)) h):eO h a k=0:=by
 simp [eO,hk]
lemma vk (h:UZ) (a:Fin (2*h+1)->S8)
  (i:Fin (2*h+1)):
  eO h a (Fourier.cw h i)=a i:=by
 rw [qd _ _ _ (Fourier.ju h i),
  EI]
def vZ (β:zP) (j:UZ):Finset Fd:=
 bC.d6 (aE.scale β j)
lemma vQ (β:zP) (j:UZ):
  vZ β j=Xd (-(Spreading.radius β j:Fd)) (Spreading.radius β j):=rfl
@[simp] lemma Xy (β:zP) (j:UZ):vZ (-β) j=vZ β j:=by
 simp [vZ,aE.scale]
@[simp] lemma YP (β:zP) (j:UZ):
  aE.count (-β) j=aE.count β j:=by
 simp [aE.count,aE.scale]
@[simp] lemma Jb (β:zP) (j:UZ) (k:Fd): -k∈vZ β j↔k∈vZ β j:=by
 rw [vQ];simp only [ab6];omega
lemma WJ {M:Type*} [AddCommMonoid M] (β:zP) (j:UZ) (f:Fd->M):
  (∑ k∈vZ β j,f (-k))=∑ k∈vZ β j,f k:=by
 apply Finset.sum_bij (λ k _=> -k)
 ·
  intro k o;exact (Jb β j k).mpr o
 ·
  intro k _ l _ t;exact neg_injective t
 ·
  intro k o;exact ⟨-k,(Jb β j k).mpr o,aaO k⟩
 ·
  intro k _;rfl
def factor (β:zP) (j:UZ) (c:Fd->S8):C(wP,S8):=
 ∑ k∈vZ β j,c k • WH k
@[simp] lemma z9 (β:zP) (j:UZ) (c:Fd->S8) (x:wP):
  factor β j c x=∑ k∈vZ β j,c k*WH k x:=by
 simp [factor,Zb]
lemma zQ (β:zP) (j:UZ)
  (a:Fin (aE.count β j)->S8):
  factor β j (eO (Spreading.radius β j) a)=Spreading.polynomial β j a:=by
 change Fin (2*Spreading.radius β j+1)->S8 at a;ext x;rw [z9,vQ,<-Fourier.nF];simp only [vk];exact (Fourier.g3 _ a x).symm
lemma Uj {c:zP->Fd->S8}
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (β:zP) (j:UZ) (x:wP):
  factor (-β) j (c (-β)) x=conj (factor β j (c β) x):=by
 rw [z9,z9,Xy,ac7]
 rw [<-WJ β j (λ k=>c (-β) k*WH k x)]
 apply UG rfl;intro k _;rw [hc,fourier_neg,ZR]
def f4 (P:Finset zP) (c:P->Fd->S8) (β:zP) (k:Fd):S8:=
 if aX: |β| ∈P then
  if 0< β then c ⟨|β|,aX⟩ k else conj (c ⟨|β|,aX⟩ (-k))
 else 0
lemma DZ (P:Finset zP) (hP:∀r∈P,0< r)
  (c:P->Fd->S8) (β:zP) (k:Fd):
  f4 P c (-β) (-k)=conj (f4 P c β k):=by
 by_cases hm: |β| ∈P
 ·
  have o:β ≠ 0:=abs_pos.mp (hP _ hm)
  rcases W9 o with aS | aQ
  ·
   simp [f4,aas,hm,aS.not_gt,neg_pos.mpr aS]
  ·
   simp [f4,aas,hm,aQ,not_lt.mpr (neg_nonpos.mpr aQ.le)]
 ·
  simp [f4,aas,hm]
lemma DY (P:Finset zP) (c:P->Fd->S8) {β:zP}
  (aX:0< β) (hm:β∈P) (k:Fd):
  f4 P c β k=c ⟨β,hm⟩ k:=by
 simp [f4,KO aX,aX,hm]
lemma Yl (β:zP) (j:UZ) (hj:1<=j) (x:wP):
  bC.jo (-β) j hj x=conj (bC.jo β j hj x):=by
 unfold bC.jo
 rw [show 2*RJ* -β*(j:zP)^1000=
  -(2*RJ*β*(j:zP)^1000) by ring]
 exact cQ.Ur _ _ _ _
lemma Cu {c:zP->Fd->S8}
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (β:zP) (j:UZ) (hj:1<=j):
  ‖factor (-β) j (c (-β)) - bC.jo (-β) j hj‖=
   ‖factor β j (c β) - bC.jo β j hj‖:=by
 have he:factor (-β) j (c (-β)) - bC.jo (-β) j hj=
   star (factor β j (c β) - bC.jo β j hj):=by
  ext x
  change factor (-β) j (c (-β)) x - bC.jo (-β) j hj x=
   conj (factor β j (c β) x - bC.jo β j hj x)
  rw [Uj hc,Yl,ac8]
 rw [he];exact norm_star (factor β j (c β) - bC.jo β j hj)
theorem E3 (B:Finset zP) (hB:∀β∈B,β ≠ 0)
  {ε:zP} (de:0< ε) (J:UZ):
  ∃j:UZ,J<=j/\∃hj:1<=j,∃c:zP->Fd->S8,
   (∀β k,c (-β) (-k)=conj (c β k))/\
   ∀β∈B,
    (∀k,k∉vZ β j->c β k=0)/\
    (∀k∈vZ β j,‖c β k‖=1/xG (aE.count β j))/\
    ‖factor β j (c β) - bC.jo β j hj‖< ε:=by
 classical
 let P:Finset zP:=B.image abs
 have hP:∀r∈P,0< r:=by
  intro r hr;obtain ⟨β,t,rfl⟩:=Finset.mem_image.mp hr;exact abs_pos.mpr (hB β t)
 obtain ⟨j,hJ,hj,a,ha,ds⟩:=Spreading.zV
  (λ r:P=>r.val) (λ r=>(hP r.val r.property).ne') de J
 let O:P->Fd->S8:=λ r=>eO (Spreading.radius r.val j) (a r)
 let c:zP->Fd->S8:=f4 P O
 have hc:∀β k,c (-β) (-k)=conj (c β k):=
  DZ P hP O
 have eL (β:zP) (k:Fd):c β k=conj (c (-β) (-k)):=by
  simpa using hc (-β) (-k)
 have aQ (β:zP) (hm:β∈P) (t:0< β):
   (∀k,k∉vZ β j->c β k=0)/\
   (∀k∈vZ β j,‖c β k‖=1/xG (aE.count β j))/\
   ‖factor β j (c β) - bC.jo β j hj‖< ε:=by
  have he:c β=O ⟨β,hm⟩:=funext (DY P O t hm)
  rw [he];refine ⟨?_,?_,?_⟩
  ·
   intro k o;exact xT _ _ k o
  ·
   intro k o
   let ar:Fin (2*Spreading.radius β j+1)->S8:=a ⟨β,hm⟩
   change ‖eO (Spreading.radius β j) ar k‖=_;rw [qd _ ar k o];exact ha ⟨β,hm⟩ _
  ·
   rw [show O ⟨β,hm⟩=eO (Spreading.radius β j) (a ⟨β,hm⟩) from rfl,
    zQ]
   exact ds ⟨β,hm⟩
 refine ⟨j,hJ,hj,c,hc,?_⟩;intro β t
 have hm: |β| ∈P:=Finset.mem_image.mpr ⟨β,t,rfl⟩
 rcases W9 (hB β t) with aS | hpositive
 ·
  have e7: -β∈P:=by rwa [abs_of_neg aS] at hm
  obtain ⟨hz,hn,he⟩:=aQ (-β) e7 (neg_pos.mpr aS);refine ⟨?_,?_,?_⟩
  ·
   intro k o;rw [eL]
   have fI: -k∉vZ (-β) j:=by simpa using o
   rw [hz (-k) fI,map_zero]
  ·
   intro k o;rw [eL,aag]
   simpa using hn (-k) (by simpa using o)
  ·
   rwa [Cu hc β j hj] at he
 ·
  exact aQ β (by simpa [KO hpositive] using hm) hpositive
end aR.Boxes
end
namespace aR.Seed
noncomputable section
open Filter MeasureTheory
open scoped Topology
def update (r c:zP):zP:=r+(1 - r^2)*c/2
lemma iO {r:zP} (hr: |r| <=1):r^2<=1:=by
 obtain ⟨t,o⟩:=abs_le.mp hr
 nlinarith [U4 (sub_nonneg.mpr o) (show 0<=r+1 by linarith)]
lemma U8 {r c:zP} (hr:r∈ZT (-1:zP) 1)
  (hc:c∈ZT (-1:zP) 1):update r c∈ZT (-1:zP) 1:=by
 have o:0<=1 - r^2:=sub_nonneg.mpr (iO (abs_le.mpr hr))
 have t:=U4 o (show 0<=c+1 by linarith [hc.1])
 have J:=U4 o (show 0<=1 - c by linarith [hc.2])
 constructor<;>dsimp [update]
 ·
  nlinarith only [t,X7 (r+1)]
 ·
  nlinarith only [J,X7 (r - 1)]
lemma sO {r c:zP} (hr: |r| <=1) (hc: |c| <=1):
  |update r c| <=1:=
 abs_le.mpr (U8 (abs_le.mp hr) (abs_le.mp hc))
lemma Yf (r c:zP):
  update r c^2=r^2+r*(1 - r^2)*c+(1 - r^2)^2*c^2/4:=by
 dsimp [update];ring
section Integrals
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
lemma Ju (r c:Ω->zP) (hr:Integrable r μ)
  (hp:Integrable (λ x=>(1 - r x^2)*c x) μ):
  (∫ x,update (r x) (c x)∂μ)=
   (∫ x,r x ∂μ)+(∫ x,(1 - r x^2)*c x ∂μ)/2:=by
 simp only [update];rw [integral_add hr (hp.div_const 2),integral_div]
lemma Bz (r c:Ω->zP)
  (hr:Integrable (λ x=>r x^2) μ)
  (dd:Integrable (λ x=>r x*(1 - r x^2)*c x) μ)
  (hquad:Integrable (λ x=>(1 - r x^2)^2*c x^2) μ):
  (∫ x,update (r x) (c x)^2 ∂μ)=
   (∫ x,r x^2 ∂μ)+(∫ x,r x*(1 - r x^2)*c x ∂μ)+
    (∫ x,(1 - r x^2)^2*c x^2 ∂μ)/4:=by
 simp_rw [Yf]
 rw [integral_add (f:=λ x=>r x^2+r x*(1 - r x^2)*c x)
  (hr.add dd) (hquad.div_const 4),integral_add hr dd,
  integral_div]
variable [IsProbabilityMeasure μ]
lemma Az (f:Ω->zP) (hf:Integrable f μ)
  (ie:Integrable (λ x=>f x^2) μ):
  (∫ x,f x ∂μ)^2<=∫ x,f x^2 ∂μ:=by
 let a:zP:=∫ x,f x ∂μ
 have o:0<=∫ x,(f x - a)^2 ∂μ:=integral_nonneg (λ _=>X7 _)
 have t:(λ x=>(f x - a)^2)=
   (λ x=>f x^2 - (2*a)*f x+a^2):=by
  funext x;ring
 rw [t,integral_add (f:=λ x=>f x^2 - (2*a)*f x)
  (ie.sub (hf.const_mul (2*a))) (integrable_const (a^2)),
  integral_sub ie (hf.const_mul (2*a)),integral_const_mul,integral_const] at o
 simp only [probReal_univ,abX] at o;change 0<=(∫ x,f x^2 ∂μ) - 2*a*a+a^2 at o;change a^2<=_;nlinarith only [o]
lemma Ow (r:Ω->zP) (hr:Integrable (λ x=>r x^2) μ)
  (hb:∀x, |r x| <=1):
  0<=(∫ x,r x^2 ∂μ)/\(∫ x,r x^2 ∂μ)<=1:=by
 refine ⟨integral_nonneg (λ _=>X7 _),?_⟩
 have h:=integral_mono hr (integrable_const (1:zP))
  (λ x=>iO (hb x))
 simpa using h
lemma oY (r:Ω->zP)
  (hr:Integrable (λ x=>r x^2) μ)
  (hd:Integrable (λ x=>(1 - r x^2)^2) μ):
  (1 - ∫ x,r x^2 ∂μ)^2<=∫ x,(1 - r x^2)^2 ∂μ:=by
 have h:=Az μ (λ x=>1 - r x^2)
  ((integrable_const 1).sub hr) hd
 rw [integral_sub (integrable_const 1) hr] at h;simpa using h
end Integrals
section Sequences
private lemma Uq {x y:zP} (_hx:0<=x) (ev:x<=y) (hy:y<=1):
  x - x^2/8<=y - y^2/8:=by
 have h:=U4 (sub_nonneg.mpr ev)
  (show 0<=8 - x - y by linarith only [_hx,ev,hy])
 nlinarith only [h]
private lemma TD {a:zP} (ha:0< a):
  8/a - (8/a)^2/8<=8/(a+1):=by
 have o:8/a - (8/a)^2/8=8*(a - 1)/a^2:=by
  field_simp
 rw [o,div_le_div_iff₀ (aax ha) (by linarith:0< a+1)]
 nlinarith
variable (M:UZ->zP)
 (aN:M 0=0)
 (ag:∀n,0<=M n/\M n<=1)
 (d8:∀n,M n+(1 - M n)^2/8<=M (n+1))
include aN ag d8
lemma Qg (n:UZ):1 - M n<=8/((n:zP)+8):=by
 induction n with
 | zero=>simp [aN]
 | succ n ih=>
  have o:0< (n:zP)+8:=by positivity
  have t:8/((n:zP)+8)<=1:=(ZS o).mpr (by
   linarith only [(VO n:(0:zP)<=(n:zP))])
  calc
   1 - M (n+1)<=(1 - M n) - (1 - M n)^2/8:=by
    linarith only [d8 n]
   _<=8/((n:zP)+8) - (8/((n:zP)+8))^2/8:=
    Uq (sub_nonneg.mpr (ag n).2) ih t
   _<=8/((n:zP)+8+1):=TD o
   _=8/(((n+1:UZ):zP)+8):=by push_cast; ring
lemma u7 {δ:zP} (aw:0< δ) {n:UZ}
  (hn:8/δ<=(n:zP)+8):1 - δ<=M n:=by
 have o:8<=((n:zP)+8)*δ:=(k4 aw).mp hn
 have t:8/((n:zP)+8)<=δ:=
  (k4 (by positivity:0< (n:zP)+8)).mpr (by nlinarith only [o])
 linarith only [Qg M aN ag d8 n,t]
lemma l6 {δ:zP} (aw:0< δ) {n:UZ}
  (hn:⌈8/δ⌉₊<=n):1 - δ<=M n:=by
 apply u7 M aN ag d8 aw
 have t:8/δ<=(⌈8/δ⌉₊:zP):=Nat.le_ceil _
 have o:(⌈8/δ⌉₊:zP)<=n:=by exact_mod_cast hn
 linarith only [t,o]
end Sequences
end
end aR.Seed
namespace aR.Seed
noncomputable section
open MeasureTheory
section Product
variable {Ω Ξ:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
 (μ:Measure Ω) (ν:Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
def gJ (r:Ω->zP) (c:Ξ->zP):Ω × Ξ->zP:=
 λ z=>update (r z.1) (c z.2)
private lemma dN {X:Type*} [MeasurableSpace X]
  (ρ:Measure X) [IsFiniteMeasure ρ] {f:X->zP}
  (hf:ab3 f) (hb:∀x, |f x| <=1):Integrable f ρ:=by
 exact Integrable.of_bound hf.aestronglyMeasurable 1
  (ae_of_all _ λ x=>by simpa only [SK] using hb x)
private lemma nY {r:zP} (hr: |r| <=1): |1 - r^2| <=1:=by
 rw [VK (sub_nonneg.mpr (iO hr))];linarith only [X7 r]
private lemma m8 {r:zP} (hr: |r| <=1): |r^2| <=1:=by
 rw [VK (X7 r)];exact iO hr
lemma Iw {r:Ω->zP} {c:Ξ->zP}
  (hr:ab3 r) (hc:ab3 c)
  (eB:∀x, |r x| <=1) (ff:∀y, |c y| <=1)
  (hz:(∫ y,c y ∂ν)=0):
  (∫ z,gJ r c z ∂μ.prod ν)=∫ x,r x ∂μ:=by
 have J:=dN μ hr eB
 have t:=dN ν hc ff
 have o:Integrable (λ x=>1 - r x^2) μ:=
  dN μ (measurable_const.sub (hr.pow_const 2))
   (λ x=>nY (eB x))
 change (∫ z,update (r z.1) (c z.2)∂μ.prod ν)=_
 rw [Ju (μ.prod ν) (λ z=>r z.1) (λ z=>c z.2)
  (J.comp_fst ν) (o.mul_prod t),
  integral_prod_mul (λ x=>1 - r x^2) c,hz,integral_fun_fst r]
 simp
lemma CJ {r:Ω->zP} {c:Ξ->zP}
  (hr:ab3 r) (hc:ab3 c)
  (eB:∀x, |r x| <=1) (ff:∀y, |c y| <=1)
  (hz:(∫ y,c y ∂ν)=0) (hv:(∫ y,c y^2 ∂ν)=1/2):
  (∫ z,gJ r c z^2 ∂μ.prod ν)=
   (∫ x,r x^2 ∂μ)+(∫ x,(1 - r x^2)^2 ∂μ)/8:=by
 have O:=dN μ (hr.pow_const 2) (λ x=>m8 (eB x))
 have J:=dN ν hc ff
 have o:=dN ν (hc.pow_const 2) (λ y=>m8 (ff y))
 have dd:Integrable (λ x=>r x*(1 - r x^2)) μ:=by
  apply dN μ (hr.mul (measurable_const.sub (hr.pow_const 2)));intro x;change |r x*(1 - r x^2)| <=1;rw [Wt]
  exact (Zn (eB x) (nY (eB x)) (XC _) YV).trans_eq
   (Zd 1)
 have t:Integrable (λ x=>(1 - r x^2)^2) μ:=
  dN μ ((measurable_const.sub (hr.pow_const 2)).pow_const 2)
   (λ x=>m8 (nY (eB x)))
 change (∫ z,update (r z.1) (c z.2)^2 ∂μ.prod ν)=_
 rw [Bz (μ.prod ν) (λ z=>r z.1) (λ z=>c z.2)
  (O.comp_fst ν) (dd.mul_prod J) (t.mul_prod o),
  integral_fun_fst (λ x=>r x^2),
  integral_prod_mul (λ x=>r x*(1 - r x^2)) c,
  integral_prod_mul (λ x=>(1 - r x^2)^2) (λ y=>c y^2),hz,hv]
 simp only [probReal_univ,abX,mul_zero,aaI];ring
lemma Nu {r:Ω->zP} {c:Ξ->zP}
  (hr:ab3 r) (hc:ab3 c)
  (eB:∀x, |r x| <=1) (ff:∀y, |c y| <=1)
  (hz:(∫ y,c y ∂ν)=0) (hv:(∫ y,c y^2 ∂ν)=1/2):
  (∫ x,r x^2 ∂μ)+(1 - ∫ x,r x^2 ∂μ)^2/8<=
   ∫ z,gJ r c z^2 ∂μ.prod ν:=by
 rw [CJ μ ν hr hc eB ff hz hv]
 have t:=dN μ (hr.pow_const 2) (λ x=>m8 (eB x))
 have o:=dN μ ((measurable_const.sub (hr.pow_const 2)).pow_const 2)
  (λ x=>m8 (nY (eB x)))
 linarith only [oY μ r t o]
end Product
end
end aR.Seed
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology
namespace aR.Seed
abbrev k7 (n:UZ):=YA (Fin n)
abbrev fq (n:UZ):Measure (k7 n):=
 Measure.pi (λ _:Fin n=>U6)
def lJ (x:wP):zP:=(WH 1 x).re
lemma oq:Continuous lJ:=Complex.continuous_re.comp (WH 1).continuous
lemma ow (x:wP): |lJ x| <=1:=by
 exact (Complex.abs_re_le_norm _).trans (aaD (acF ((1:Fd)• x))).le
lemma kd {k:Fd} (hk:k ≠ 0):
  (∫ x:wP,WH k x ∂U6)=0:=by
 have h:=congrFun (fourierCoeff_fourier (T:=(1:zP)) k) 0
 simpa [VY,fourier_zero,hk,Pi.single_eq_of_ne (Ne.symm hk)] using h
lemma BG:(∫ x,lJ x ∂U6)=0:=by
 have hi:Integrable (λ x:wP=>WH 1 x) U6:=
  Integrable.of_bound (WH 1).continuous.aestronglyMeasurable 1
   (ae_of_all _ λ x=>(aaD (acF ((1:Fd)• x))).le)
 change (∫ x,RCLike.re (WH 1 x)∂U6)=0
 rw [integral_re hi,kd (by norm_num)]
 rfl
lemma W5 (x:wP):
  lJ x^2=((WH 2 x).re+1)/2:=by
 have t:WH 2 x=WH 1 x*WH 1 x:=by
  simpa using (fourier_add (T:=(1:zP)) (m:=1) (n:=1) (x:=x))
 have J:‖WH 1 x‖=(1:zP):=aaD _
 have o:=Complex.sq_norm_sub_sq_re (WH 1 x)
 rw [J] at o;rw [lJ,t,acX];nlinarith only [o]
lemma Ku:
  (∫ x,lJ x^2 ∂U6)=1/2:=by
 have hi:Integrable (λ x:wP=>WH 2 x) U6:=
  Integrable.of_bound (WH 2).continuous.aestronglyMeasurable 1
   (ae_of_all _ λ x=>(aaD (acF ((2:Fd)• x))).le)
 simp_rw [W5]
 change (∫ x:wP,(RCLike.re (WH 2 x)+1)/2
  ∂U6)=1/2
 rw [integral_div,integral_add (f:=λ x=>RCLike.re (WH 2 x))
  hi.re (integrable_const 1),integral_re hi,
  kd (by norm_num)]
 simp
def gR:(n:UZ)->k7 n->zP
 | 0=>λ _=>0
 | n+1=>λ x=>update (gR n (Fin.init x)) (lJ (x (Yq n)))
@[simp] lemma torusSeed_zero (x:k7 0):gR 0 x=0:=rfl
@[simp] lemma U9 (n:UZ) (x:k7 (n+1)):
  gR (n+1) x=update (gR n (Fin.init x)) (lJ (x (Yq n))):=rfl
lemma kQ (n:UZ):Continuous (gR n):=by
 induction n with
 | zero=>exact Y6
 | succ n ih=>
  have o:Continuous (λ x:k7 (n+1)=>Fin.init x):=by
   apply continuous_pi;intro i;exact continuous_apply i.castSucc
  have h:=ih.comp o
  exact h.add (((continuous_const.sub (h.pow 2)).mul
   (oq.comp (continuous_apply (Yq n)))).div_const 2)
lemma iW (n:UZ) (x:k7 n): |gR n x| <=1:=by
 induction n with
 | zero=>simp
 | succ n ih=>exact sO (ih _) (ow _)
lemma OD {E:Type*} [NormedAddCommGroup E] [NormedSpace zP E]
  (n:UZ) (f:k7 (n+1)->E):
  (∫ x,f x ∂fq (n+1))=
   ∫ z:k7 n × wP,f (ZH z.1 z.2)
    ∂(fq n).prod U6:=by
 have h:=(measurePreserving_piFinSuccAbove
  (λ _:Fin (n+1)=>(U6:Measure wP)) (Yq n)).symm
 rw [<-h.integral_comp']
 simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_last,
  Fin.snocEquiv]
 change (∫ z:wP × k7 n,f (ZH z.2 z.1)
  ∂AddCircle.haarAddCircle.prod (fq n))=_
 exact integral_prod_swap (λ z:k7 n × wP=>f (ZH z.1 z.2))
lemma MA (n:UZ) (x:k7 n) (y:wP):
  gR (n+1) (ZH x y)=gJ (gR n) lJ (x,y):=by
 simp [gJ]
lemma Pd (n:UZ):(∫ x,gR n x ∂fq n)=0:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [OD];simp_rw [MA]
  rw [Iw (fq n) U6
   (kQ n).measurable oq.measurable
   (iW n) ow BG]
  exact ih
def f9 (n:UZ):zP:=∫ x,gR n x^2 ∂fq n
@[simp] lemma vI:f9 0=0:=by simp [f9]
lemma ko (n:UZ):0<=f9 n/\f9 n<=1:=by
 exact Ow (fq n) (gR n)
  (Integrable.of_bound ((kQ n).pow 2).aestronglyMeasurable 1
   (ae_of_all _ λ x=>by
    rw [SK,VK (X7 _)]
    exact iO (iW n x)))
  (iW n)
lemma vN (n:UZ):
  f9 n+(1 - f9 n)^2/8<=f9 (n+1):=by
 unfold f9
 rw [OD];simp_rw [MA]
 exact Nu (fq n) U6
  (kQ n).measurable oq.measurable
  (iW n) ow BG Ku
lemma Ql {δ:zP} (aw:0< δ) {n:UZ} (hn:⌈8/δ⌉₊<=n):
  1 - δ<=f9 n:=
 l6 f9 vI ko vN aw hn
section FourierPolynomials
abbrev cO (n:UZ):=Fin n->Fd
abbrev jK (n:UZ):=AddMonoidAlgebra S8 (cO n)
def Rk {n:UZ} (x:k7 n):Multiplicative (cO n)→*S8 where
 toFun k:=Rq k.toAdd x
 map_one':=by simpa using congrArg (λ f:C(k7 n,S8)=>f x) aaV
 map_mul' _ _:=acd
def evalHom {n:UZ} (x:k7 n):jK n→+*S8:=
 AddMonoidAlgebra.liftNCRingHom (RingHom.id S8) (Rk x) (λ _ _=>Commute.all _ _)
lemma B9 {n:UZ} (x:k7 n) (k:cO n) (c:S8):
  evalHom x (Zi k c)=c*Rq k x:=by
 simp [evalHom,Rk]
lemma kA {n:UZ} (x:k7 n) (p:jK n):
  evalHom x p=p.coeff.sum (λ k c=>c*Rq k x):=by
 conv_lhs=>rw [<-AddMonoidAlgebra.sum_coeff_single p]
 rw [map_finsuppSum];simp_rw [B9]
def liftPoly {n:UZ} (p:jK n):jK (n+1):=
 AddMonoidAlgebra.mapDomain (λ k=>ZH k 0) p
lemma Oy {n:UZ} (k:cO n) (a:Fd) (x:k7 (n+1)):
  Rq (ZH k a) x=
   Rq k (Fin.init x)*WH a (x (Yq n)):=by
 simp only [Rq,aaY];rw [Fin.prod_univ_castSucc];simp only [ado,abM];rfl
lemma R6 {n:UZ} (p:jK n) (x:k7 (n+1)):
  evalHom x (liftPoly p)=evalHom (Fin.init x) p:=by
 rw [kA,kA]
 change (p.coeff.mapDomain (λ k:cO n=>
  ZH (α:=λ _:Fin (n+1)=>Fd) k 0)).sum _=_
 rw [Finsupp.sum_mapDomain_index (λ _=>zero_mul _) (λ _ _ _=>add_mul _ _ _)]
 simp_rw [Oy,fourier_zero,Yp]
def iw (n:UZ):jK (n+1):=
 Zi (ZH (0:cO n) 1) 1+
  Zi (ZH (0:cO n) (-1)) 1
lemma E4 (n:UZ) (x:k7 (n+1)):
  evalHom x (iw n)=2*(lJ (x (Yq n)):S8):=by
 simp only [iw,ac9,B9,Zd,Oy,
  aaV,ContinuousMap.one_apply,fourier_neg]
 apply Complex.ext<;>simp [lJ]
 ring
def bF:(n:UZ)->jK n
 | 0=>0
 | n+1=>liftPoly (bF n)+
   Zi 0 (1/4)*(1 - liftPoly (bF n)^2)*iw n
lemma oL (n:UZ) (x:k7 n):
  evalHom x (bF n)=(gR n x:S8):=by
 induction n with
 | zero=>simp [bF]
 | succ n ih=>
  simp only [bF,ac9,ZR,ac8,map_pow,map_one,
   R6,B9,aaV,
   ContinuousMap.one_apply,Yp,E4,ih,U9,update]
  push_cast;ring
lemma zF (n:UZ) (x:k7 n):
  (gR n x:S8)=
   (bF n).coeff.sum (λ k c=>c*Rq k x):=by
 rw [<-kA,oL]
end FourierPolynomials
section Support
open scoped Pointwise
def jX {n:UZ} (k:cO n):Prop:=
 ∃i:Fin n,(k i=1\/k i= -1)/\∀j,i< j->k j=0
lemma jX.ne_zero {n:UZ} {k:cO n} (hk:jX k):k ≠ 0:=by
 obtain ⟨i,hi,_⟩:=hk;intro h;subst k;simp at hi
lemma jX.snoc_zero {n:UZ} {k:cO n} (hk:jX k):
  jX (ZH k (0:Fd)):=by
 obtain ⟨i,hi,o⟩:=hk
 refine ⟨i.castSucc,by simpa only [ado] using hi,?_⟩
 intro j
 refine aap ?_ (λ j=>?_) j
 ·
  intro _;exact abM _ _
 ·
  intro t;rw [ado];exact o j t
lemma RP {n:UZ} {k:cO (n+1)}
  (hk:k (Yq n)=1\/k (Yq n)= -1):jX k:=by
 refine ⟨Yq n,hk,?_⟩;intro j hj;exact aaz ((not_lt_of_ge (Fin.le_last j)) hj)
private def qE {n:UZ} (p:jK (n+1)):Prop:=
 ∀k∈p.coeff.support,k (Yq n)=0
private lemma OC {n:UZ} (p:jK n):qE (liftPoly p):=by
 classical
 intro k o
 have h:k∈p.coeff.support.image (λ k:cO n=>ZH k (0:Fd)):=
  Finsupp.mapDomain_support o
 obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp h;exact abM _ _
private lemma Jr {n:UZ} (c:S8):
  qE (Zi (0:cO (n+1)) c):=by
 classical
 intro k o
 have h:k=0:=Finset.mem_singleton.mp (abb o)
 simp [h]
private lemma WO {n:UZ} {p q:jK (n+1)}
  (hp:qE p) (hq:qE q):qE (p - q):=by
 classical
 intro k o;rcases Finset.mem_union.mp (Finsupp.support_sub o) with h | h
 ·
  exact hp k h
 ·
  exact hq k h
private lemma Rj {n:UZ} {p q:jK (n+1)}
  (hp:qE p) (hq:qE q):qE (p*q):=by
 classical
 intro k o
 obtain ⟨a,t,b,J,rfl⟩:=Finset.mem_add.mp
  (acL p q o)
 simp only [Pi.add_apply,hp a t,hq b J,aaI]
private lemma Lz {n:UZ} {k:cO (n+1)}
  (hk:k∈(iw n).coeff.support):
  k (Yq n)=1\/k (Yq n)= -1:=by
 classical
 rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
 ·
  have he:=Finset.mem_singleton.mp (abb h)
  exact Or.inl (he ▸ abM _ _)
 ·
  have he:=Finset.mem_singleton.mp (abb h)
  exact Or.inr (he ▸ abM _ _)
private lemma Rh {n:UZ} {p:jK (n+1)} (hp:qE p)
  {k:cO (n+1)} (hk:k∈(p*iw n).coeff.support):
  k (Yq n)=1\/k (Yq n)= -1:=by
 classical
 obtain ⟨a,o,b,t,rfl⟩:=Finset.mem_add.mp
  (acL p (iw n) hk)
 simpa only [Pi.add_apply,hp a o,ZV] using Lz t
private lemma wS (n:UZ):
  qE (Zi 0 (1/4:S8)*(1 - liftPoly (bF n)^2)):=by
 apply Rj (Jr _);apply WO
 ·
  exact Jr 1
 ·
  rw [abt];exact Rj (OC _) (OC _)
lemma dY (n:UZ) {k:cO n}
  (hk:k∈(bF n).coeff.support):jX k:=by
 classical
 induction n with
 | zero=>simp [bF] at hk
 | succ n ih=>
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
  ·
   have hm:k∈(bF n).coeff.support.image
     (λ k:cO n=>ZH k (0:Fd)):=Finsupp.mapDomain_support h
   obtain ⟨a,o,rfl⟩:=Finset.mem_image.mp hm;exact (ih o).snoc_zero
  ·
   exact RP (Rh (wS n) h)
lemma jX.y3 {n:UZ} {k l:cO n}
  (hk:jX k) (hl:jX l) {c:zP}
  (d4:∀i,(k i:zP)=c*(l i:zP)):c=1\/c= -1:=by
 obtain ⟨i,hi,J⟩:=hk;obtain ⟨j,hj,hY⟩:=hl
 have t:c ≠ 0:=by
  intro h
  have he:=d4 i
  rw [h,zero_mul] at he
  rcases hi with hi | hi<;>simp [hi] at he
 have o:i=j:=by
  apply aat
  ·
   by_contra h
   have O:j< i:=Ws h
   have he:=d4 i
   rw [hY i O,Int.cast_zero,mul_zero] at he
   rcases hi with hi | hi<;>simp [hi] at he
  ·
   by_contra h
   have o:i< j:=Ws h
   have he:=d4 j
   rw [J j o,Int.cast_zero] at he
   rcases hj with hj | hj<;>simp [hj] at he<;>exact t (by linarith only [he])
 subst j
 have he:=d4 i
 rcases hi with hi | hi<;>rcases hj with hj | hj<;>
  simp only [hi,hj,Int.cast_one,abB,Yp,ac6] at he<;>
  first | exact Or.inl (by linarith only [he]) | exact Or.inr (by linarith only [he])
lemma jX.yF {n:UZ} {k l:cO n}
  (hk:jX k) (hl:jX l) {c:zP}
  (d4:∀i,(k i:zP)=c*(l i:zP)):k=l\/k= -l:=by
 rcases hk.y3 hl d4 with hc | hc
 ·
  left;funext i
  have h:=d4 i
  rw [hc,Zd] at h;exact_mod_cast h
 ·
  right;funext i
  have h:=d4 i
  rw [hc,neg_one_mul] at h;exact_mod_cast h
end Support
section Coefficients
lemma Ou {n:UZ} (k:cO n) (x:k7 n):
  ‖Rq k x‖=1:=by
 simp only [Rq,aaY,norm_prod,fourier_apply,
  aaD,acM]
lemma y8 {n:UZ} (k:cO n):
  Integrable (λ x:k7 n=>Rq k x) (fq n):=
 Integrable.of_bound (Rq k).continuous.aestronglyMeasurable 1
  (ae_of_all _ λ x=>(Ou k x).le)
lemma QD {n:UZ} (k:cO n):
  (∫ x,Rq k x ∂fq n)=if k=0 then 1 else 0:=by
 classical
 by_cases o:k=0
 ·
  simp [o,aaV]
 ·
  simp only [o,Wv];change (∫ x:k7 n,∏ i,WH (k i) (x i)∂fq n)=0;rw [integral_fintype_prod_eq_prod];obtain ⟨i,hi⟩:=Function.ne_iff.mp o;exact Finset.prod_eq_zero (Kq i) (kd hi)
lemma CQ {n:UZ} (p:jK n) (k:cO n):
  Integrable (λ x=>Rq k x*evalHom x p) (fq n):=by
 classical
 simp_rw [kA,Finsupp.sum,Nk];apply integrable_finsetSum;intro l _
 have o:(λ x:k7 n=>Rq k x*
   (p.coeff l*Rq l x))=
   (λ x=>p.coeff l*Rq (k+l) x):=by
  funext x;rw [acd];ring
 rw [o];exact (y8 (k+l)).const_mul _
lemma jr {n:UZ} (p:jK n) (k:cO n):
  (∫ x,Rq (-k) x*evalHom x p ∂fq n)=p.coeff k:=by
 classical
 simp_rw [kA,Finsupp.sum,Nk]
 have t (l:cO n) (x:k7 n):Rq (-k) x*
   (p.coeff l*Rq l x)=
   p.coeff l*Rq (-k+l) x:=by
  rw [acd];ring
 simp_rw [t]
 rw [integral_finsetSum _ (λ l _=>(y8 (-k+l)).const_mul _)]
 simp_rw [integral_const_mul,QD];rw [Finset.sum_eq_single k]
 ·
  simp
 ·
  intro l _ J
  have O: -k+l ≠ 0:=by
   intro h
   have:l=k:=(by simpa only [neg_add_eq_zero] using h:k=l).symm
   exact J this
  simp [O]
 ·
  intro o;simp [Finsupp.notMem_support_iff.mp o]
lemma RH {n:UZ} (p:jK n):
  (∑ k∈p.coeff.support,‖p.coeff k‖^2)=
   ∫ x,‖evalHom x p‖^2 ∂fq n:=by
 classical
 have t (x:k7 n):conj (evalHom x p)*evalHom x p=
   ∑ k∈p.coeff.support,conj (p.coeff k)*
    (Rq (-k) x*evalHom x p):=by
  have o:conj (evalHom x p)=
    ∑ k∈p.coeff.support,conj (p.coeff k)*Rq (-k) x:=by
   rw [kA];simp only [Finsupp.sum,ac7,ZR,ab9]
  rw [o,Zu];apply UG rfl;intro k _;ring
 have h:(∫ x,conj (evalHom x p)*evalHom x p ∂fq n)=
   ∑ k∈p.coeff.support,conj (p.coeff k)*p.coeff k:=by
  simp_rw [t]
  rw [integral_finsetSum _ (λ k _=>(CQ p (-k)).const_mul _)]
  simp_rw [integral_const_mul,jr]
 simp only [<-Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
  integral_complex_ofReal,<-Complex.ofReal_sum] at h
 exact_mod_cast h.symm
lemma r9 (n:UZ):
  (∑ k∈(bF n).coeff.support,‖(bF n).coeff k‖^2)=f9 n:=by
 rw [RH];simp only [oL,VN,SK,sq_abs,f9]
lemma qQ (n:UZ) (k:cO n):
  (bF n).coeff (-k)=conj ((bF n).coeff k):=by
 rw [<-jr,<-jr];rw [<-integral_conj];apply integral_congr_ae
 filter_upwards [] with x
 simp only [aaO,oL,ZR,YU,
  ab9,starRingEnd_self_apply]
lemma wT {n:UZ} {k:cO n}
  (hk:k∈(bF n).coeff.support): -k∈(bF n).coeff.support:=by
 rw [ab0,qQ];intro h;apply Finsupp.mem_support_iff.mp hk
 have he:=congrArg (conj:S8->S8) h
 simpa using he
end Coefficients
section Witnesses
lemma oT (n:UZ) (k:cO n):
  (bF (n+1)).coeff (ZH k (0:Fd))=(bF n).coeff k:=by
 classical
 have o:(Zi 0 (1/4:S8)*
   (1 - liftPoly (bF n)^2)*iw n).coeff (ZH k (0:Fd))=0:=by
  by_contra h
  have he:=Rh (wS n) (Finsupp.mem_support_iff.mpr h)
  norm_num [abM] at he
 rw [bF,ab8,Finsupp.add_apply,o,aaI]
 exact Finsupp.mapDomain_apply
  (Fin.snoc_left_injective (α:=λ _:Fin (n+1)=>Fd) (0:Fd)) _ _
def rF:(n:UZ)->cO (n+1)
 | 0=>ZH (0:cO 0) 1
 | n+1=>ZH (rF n) 0
def oE:(n:UZ)->cO (n+2)
 | 0=>ZH (0:cO 1) 1
 | n+1=>ZH (oE n) 0
lemma Vm (n:UZ):rF n 0=1:=by
 induction n with
 | zero=>simp [rF,ZH]
 | succ n ih=>simpa only [rF,Fin.snoc_apply_zero] using ih
lemma Tw (n:UZ):oE n 0=0:=by
 induction n with
 | zero=>simp [oE]
 | succ n ih=>simpa only [oE,Fin.snoc_apply_zero] using ih
lemma Rb:bF 1=
  Zi (ZH (0:cO 0) 1) (1/4)+
   Zi (ZH (0:cO 0) (-1)) (1/4):=by
 simp [bF,liftPoly,iw,abT,acE]
lemma Kz (n:UZ):
  (bF (n+1)).coeff (rF n)=1/4:=by
 classical
 induction n with
 | zero=>
  rw [Rb]
  norm_num [rF,ab8,AddMonoidAlgebra.coeff_single,
   Finsupp.single_apply,funext_iff,Fin.forall_fin_succ,ZH]
 | succ n ih=>
  rw [rF,oT];exact ih
lemma Gp (n:UZ):
  (bF (n+2)).coeff (oE n)=7/32:=by
 classical
 induction n with
 | zero=>
  rw [bF,Rb]
  norm_num [liftPoly,iw,oE,AddMonoidAlgebra.mapDomain_add,
   AddMonoidAlgebra.mapDomain_single,abt,abT,add_mul,abJ,sub_mul,
   AddMonoidAlgebra.one_def,acE,
   ab8,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_single,
   Finsupp.single_apply,funext_iff,Fin.forall_fin_succ,ZH]
 | succ n ih=>
  rw [oE,oT];exact ih
lemma Dp (n:UZ):
  ∃k l:cO (n+2),k∈(bF (n+2)).coeff.support/\
   l∈(bF (n+2)).coeff.support/\
   ¬∃c:zP,∀i,(k i:zP)=c*(l i:zP):=by
 classical
 refine ⟨rF (n+1),oE n,?_,?_,?_⟩
 ·
  rw [ab0,Kz];norm_num
 ·
  rw [ab0,Gp];norm_num
 ·
  rintro ⟨c,o⟩
  have h:=o 0
  rw [Vm,Tw] at h;norm_num at h
end Witnesses
theorem RZ (δ:zP) (aw:0< δ):
  ∃n:UZ,2<=n/\
   Continuous (gR n)/\(∀x, |gR n x| <=1)/\
   (∫ x,gR n x ∂fq n)=0/\
   1 - δ<=(∑ k∈(bF n).coeff.support,‖(bF n).coeff k‖^2)/\
   (∑ k∈(bF n).coeff.support,‖(bF n).coeff k‖^2)<=1/\
   (∀k∈(bF n).coeff.support,jX k)/\
   ∃k l:cO n,k∈(bF n).coeff.support/\
    l∈(bF n).coeff.support/\
    ¬∃c:zP,∀i,(k i:zP)=c*(l i:zP):=by
 refine ⟨⌈8/δ⌉₊+2,by omega,kQ _,iW _,
  Pd _,?_,?_,(λ k o=>dY _ o),
  Dp _⟩
 ·
  rw [r9]
  exact Ql aw (by omega)
 ·
  rw [r9];exact (ko _).2
end aR.Seed
end
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace aR.Balance
variable {ι E:Type*} [AddCommGroup E] [Module zP E]
lemma exists_apply_ne_zero {f:aao zP E} (hf:f ≠ 0):
  ∃x,f x ≠ 0:=by
 by_contra! h
 exact hf (acs h)
lemma linearForm_surjective {f:aao zP E} (hf:f ≠ 0):
  YQ f:=by
 obtain ⟨v,o⟩:=exists_apply_ne_zero hf;intro a;refine ⟨(a/f v)• v,?_⟩;simp only [aa5,Zb];exact Zz a o
lemma DJ {f g:aao zP E} (hf:f ≠ 0)
  (bQ:∀c:zP,g ≠ c • f):∃x,f x=0/\g x ≠ 0:=by
 by_contra! h
 obtain ⟨v,J⟩:=exists_apply_ne_zero hf;apply bQ (g v/f v);apply acs;intro x
 have t:f (x - (f x/f v)• v)=0:=by
  simp only [ac8,aa5,Zb,Zz _ J,abo]
 have o:=h _ t
 simp only [ac8,aa5,Zb] at o;change g x=(g v/f v)*f x
 calc
  g x=(f x/f v)*g v:=sub_eq_zero.mp o
  _=_:=by ring
section FiniteFamily
variable [Fintype ι]
theorem qu (aB:ι->aao zP E) (a6:∀i,aB i ≠ 0):
  ∃γ:E,∀i,aB i γ ≠ 0:=
 Module.Dual.exists_forall_ne_zero_of_forall_exists aB (λ i=>exists_apply_ne_zero (a6 i))
theorem x9 (aB:ι->aao zP E)
  (a6:∀i,aB i ≠ 0)
  (bP:XO (λ i j=>∀c:zP,aB j ≠ c • aB i)) (i:ι):
  ∃w:E,aB i w=0/\∀j,j ≠ i->aB j w ≠ 0:=by
 let J:={j:ι//j ≠ i}
 have o (j:J):∃x∈LinearMap.ker (aB i),aB j.1 x ≠ 0:=by
  obtain ⟨x,hx,t⟩:=DJ (a6 i) (bP (Ne.symm j.2));exact ⟨x,hx,t⟩
 obtain ⟨w,hw,O⟩:=Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
  (LinearMap.ker (aB i)) (λ j:J=>aB j.1) o
 exact ⟨w,hw,λ j hj=>O ⟨j,hj⟩⟩
variable [U3 ι]
def jv (aB:ι->aao zP E) (W:ι->E) (i:ι):zP:=
 ∏ j∈Finset.univ.erase i, |aB i (W j)|
structure gG (aB:ι->aao zP E) (ao:ι->zP) where
 base:ι->E
 slope:ι->E
 diagonal:∀i,aB i (base i)=0
 off_diagonal:∀i j,i ≠ j->aB i (base j)≠ 0
 slope_diagonal:∀i,aB i (slope i)=ao i/jv aB base i
theorem IE (aB:ι->aao zP E) (a6:∀i,aB i ≠ 0)
  (bP:XO (λ i j=>∀c:zP,aB j ≠ c • aB i)) (ao:ι->zP):
  Nonempty (gG aB ao):=by
 choose W hdiag dy using x9 aB a6 bP
 choose V hV using λ i=>linearForm_surjective (a6 i)
  (ao i/jv aB W i)
 exact ⟨⟨W,V,hdiag,λ i j o=>dy j i o,hV⟩⟩
namespace gG
variable {aB:ι->aao zP E} {ao:ι->zP}
lemma rW (F:gG aB ao) (i:ι):
  0< jv aB F.base i:=by
 apply Finset.prod_pos;intro j hj;exact abs_pos.mpr (F.off_diagonal i j (Ne.symm (Finset.ne_of_mem_erase hj)))
def Rm (F:gG aB ao) (τ:zP) (j:ι):E:=
 F.base j+τ • F.slope j
def product (F:gG aB ao) (τ:zP) (i:ι):zP:=
 ∏ j, |aB i (F.Rm τ j)|
lemma Vd (F:gG aB ao) (ht:∀i,0< ao i)
  (i:ι) {τ:zP} (cy:0< τ):
  F.product τ i/τ=(ao i/jv aB F.base i)*
   ∏ j∈Finset.univ.erase i, |aB i (F.base j)+τ*aB i (F.slope j)| :=by
 have hP:=F.rW i
 have o:0< ao i/jv aB F.base i:=aaP (ht i) hP
 simp only [product,Rm,ac9,aa5,Zb]
 rw [<-Finset.mul_prod_erase _ _ (Kq i),F.diagonal,F.slope_diagonal,
  ZV,Wt,KO cy,KO o]
 field_simp [cy.ne',hP.ne']
theorem AO (F:gG aB ao) (ht:∀i,0< ao i)
  (i:ι):Tendsto (λ τ:zP=>F.product τ i/τ) (𝓝[>] 0) (𝓝 (ao i)):=by
 let G:zP->zP:=λ τ=>(ao i/jv aB F.base i)*
  ∏ j∈Finset.univ.erase i, |aB i (F.base j)+τ*aB i (F.slope j)|
 have t:Continuous G:=by dsimp [G]; fun_prop
 have o:G 0=ao i:=by
  simp only [G,zero_mul,aaI];exact Zz _ (F.rW i).ne'
 have h:Tendsto G (𝓝[>] (0:zP)) (𝓝 (G 0)):=
  t.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 rw [o] at h;apply h.congr'
 filter_upwards [ac1] with τ cy
 exact (F.Vd ht i cy).symm
theorem Bh (F:gG aB ao) (ht:∀i,0< ao i)
  {δ:zP} (aw:0< δ) (bs:δ< 1):
  ∀ᶠ τ:zP in 𝓝[>] 0,0< τ/\
   (∀i j,aB i (F.Rm τ j)≠ 0)/\
   ∀i,(1 - δ)*τ*ao i<=F.product τ i/\
    F.product τ i<=(1+δ)*τ*ao i:=by
 have o (i:ι):∀ᶠ τ:zP in 𝓝[>] 0,
   (1 - δ)*ao i< F.product τ i/τ/\
   F.product τ i/τ< (1+δ)*ao i:=by
  exact (F.AO ht i).eventually
   (Ioo_mem_nhds (by nlinarith only [Yo aw (ht i)])
    (by nlinarith only [Yo aw (ht i)]))
 have O:∀ᶠ τ:zP in 𝓝[>] 0,∀i,(1 - δ)*ao i< F.product τ i/τ/\
   F.product τ i/τ< (1+δ)*ao i:=Filter.eventually_all.2 o
 filter_upwards [O,ac1] with τ hrows cy
 have t (i:ι):(1 - δ)*τ*ao i<=F.product τ i/\
   F.product τ i<=(1+δ)*τ*ao i:=by
  constructor
  ·
   have h:=(XF cy).mp (hrows i).1.le
   nlinarith only [h]
  ·
   have h:=(k4 cy).mp (hrows i).2.le
   nlinarith only [h]
 refine ⟨cy,?_,t⟩;intro i j J
 have aQ:0< F.product τ i:=
  (Yo (Yo (sub_pos.mpr bs) cy) (ht i)).trans_le (t i).1
 have aN:F.product τ i=0:=
  Finset.prod_eq_zero (Kq j) (by rw [J,abs_zero])
 exact aQ.ne' aN
theorem tw (F:gG aB ao)
  (ht:∀i,0< ao i) {δ:zP} (aw:0< δ) (bs:δ< 1):
  ∃τ:zP,0< τ/\(∀i j,aB i (F.Rm τ j)≠ 0)/\
   ∀i,(1 - δ)*τ*ao i<=F.product τ i/\
    F.product τ i<=(1+δ)*τ*ao i:=
 (F.Bh ht aw bs).exists
end gG
theorem DK (aB:ι->aao zP E) (a6:∀i,aB i ≠ 0)
  (bP:XO (λ i j=>∀c:zP,aB j ≠ c • aB i))
  (ao:ι->zP) (ht:∀i,0< ao i) {δ:zP} (aw:0< δ) (bs:δ< 1):
  ∃(τ:zP) (W:ι->E),0< τ/\(∀i j,aB i (W j)≠ 0)/\
   ∀i,(1 - δ)*τ*ao i<=(∏ j, |aB i (W j)|)/\
    (∏ j, |aB i (W j)|)<=(1+δ)*τ*ao i:=by
 obtain ⟨F⟩:=IE aB a6 bP ao;obtain ⟨τ,t,o,J⟩:=F.tw ht aw bs;exact ⟨τ,F.Rm τ,t,o,J⟩
theorem rP (aB:ι->aao zP E)
  (a6:∀i,aB i ≠ 0)
  (bP:XO (λ i j=>∀c:zP,aB j ≠ c • aB i))
  (weight:ι->zP) (hw:∀i,0< weight i) {δ:zP} (aw:0< δ) (bs:δ< 1):
  ∃(γ:E) (τ:zP) (W:ι->E),(∀i,aB i γ ≠ 0)/\0< τ/\
   (∀i j,aB i (W j)≠ 0)/\
   ∀i,(1 - δ)*τ*(weight i/ |aB i γ|)<=(∏ j, |aB i (W j)|)/\
    (∏ j, |aB i (W j)|)<=(1+δ)*τ*(weight i/ |aB i γ|):=by
 obtain ⟨γ,o⟩:=qu aB a6
 obtain ⟨τ,W,J,t,O⟩:=DK aB a6 bP
  (λ i=>weight i/ |aB i γ|) (λ i=>aaP (hw i) (abs_pos.mpr (o i))) aw bs
 exact ⟨γ,τ,W,o,J,t,O⟩
end FiniteFamily
section DotProducts
variable {d:Type*} [Fintype d]
def dotForm (s:d->zP):aao zP (d->zP) where
 toFun x:=aar s x
 map_add' x y:=dotProduct_add s x y
 map_smul' c x:=dotProduct_smul c s x
@[simp] lemma dotForm_apply (s x:d->zP):dotForm s x=aar s x:=rfl
lemma dotForm_injective:Xi (dotForm (d:=d)):=by
 intro s t h
 exact dotProduct_eq s t (λ x=>LinearMap.congr_fun h x)
@[simp] lemma WZ:dotForm (0:d->zP)=0:=by
 ext x;exact zero_dotProduct x
@[simp] lemma W0 (c:zP) (s:d->zP):dotForm (c • s)=c • dotForm s:=by
 ext x;exact smul_dotProduct c s x
lemma dotForm_ne_zero {s:d->zP} (hs:s ≠ 0):dotForm s ≠ 0:=by
 intro h;apply hs;apply dotForm_injective;simpa only [WZ] using h
theorem zS [Fintype ι] [U3 ι]
  (s:ι->d->zP) (hs:∀i,s i ≠ 0)
  (bP:XO (λ i j=>∀c:zP,s j ≠ c • s i))
  (weight:ι->zP) (hw:∀i,0< weight i) {δ:zP} (aw:0< δ) (bs:δ< 1):
  ∃(γ:d->zP) (τ:zP) (W:ι->d->zP),
   (∀i,aar (s i) γ ≠ 0)/\0< τ/\
   (∀i j,aar (s i) (W j)≠ 0)/\
   ∀i,(1 - δ)*τ*(weight i/ |aar (s i) γ|)<=
     (∏ j, |aar (s i) (W j)|)/\
    (∏ j, |aar (s i) (W j)|)<=
     (1+δ)*τ*(weight i/ |aar (s i) γ|):=by
 have o:XO (λ i j=>∀c:zP,dotForm (s j)≠ c • dotForm (s i)):=by
  intro i j t c h;apply bP t c;apply dotForm_injective;rw [W0];exact h
 exact rP (λ i=>dotForm (s i))
  (λ i=>dotForm_ne_zero (hs i)) o weight hw aw bs
end DotProducts
end aR.Balance
end
noncomputable section
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
def eJ {n:UZ} (s:Seed.cO n):Fin n->zP:=λ i=>s i
lemma El {n:UZ}:Xi (@eJ n):=by
 intro s t h;funext i
 have hi:=congrFun h i
 dsimp [eJ] at hi;exact_mod_cast hi
@[simp] lemma XH (n:UZ):eJ (0:Seed.cO n)=0:=by
 ext i;simp [eJ]
@[simp] lemma Qn {n:UZ} (s:Seed.cO n):
  eJ (-s)= -eJ s:=by
 ext i;simp [eJ]
lemma JQ {n:UZ} {s:Seed.cO n} (hs:s ≠ 0):
  eJ s ≠ 0:=by
 intro h;apply hs;apply El;simpa using h
def projection {n:UZ} (s:Seed.cO n) (v:Fin n->zP):zP:=
 aar (eJ s) v
@[simp] lemma kq {n:UZ} (s:Seed.cO n) (v:Fin n->zP):
  projection (-s) v= -projection s v:=by
 simp only [projection,Qn,neg_dotProduct]
structure ProjectionData (n:UZ) (δ:zP) where
 representatives:Finset (Seed.cO n)
 gamma:Fin n->zP
 tau:zP
 vectors:representatives->Fin n->zP
 tau_pos:0< tau
 gamma_ne:∀s∈(Seed.bF n).coeff.support,projection s gamma ≠ 0
 vectors_ne:∀s∈(Seed.bF n).coeff.support,∀i,projection s (vectors i)≠ 0
 product_bounds:∀s∈(Seed.bF n).coeff.support,
  (1 - δ)*tau*(‖(Seed.bF n).coeff s‖^2/ |projection s gamma|)<=
    ∏ i, |projection s (vectors i)| /\
   (∏ i, |projection s (vectors i)|)<=
    (1+δ)*tau*(‖(Seed.bF n).coeff s‖^2/ |projection s gamma|)
theorem KB (n:UZ) {δ:zP} (aw:0< δ) (bs:δ< 1):
  Nonempty (ProjectionData n δ):=by
 classical
 let S:=(Seed.bF n).coeff.support
 have hI (s:S):eJ s.val ≠ 0:=
  JQ (Seed.dY n s.property).ne_zero
 obtain ⟨o,J⟩:=Balance.qu
  (λ s:S=>Balance.dotForm (eJ s.val))
  (λ s=>Balance.dotForm_ne_zero (hI s))
 change∀s:S,projection s.val o ≠ 0 at J
 let R:Finset (Seed.cO n):=S.filter (λ s=>0< projection s o)
 have hR (r:R):r.val∈S/\0< projection r.val o:=Finset.mem_filter.mp r.property
 have bP:XO (λ r t:R=>∀c:zP,
   eJ t.val ≠ c • eJ r.val):=by
  intro r t ai c he
  have ab (i:Fin n):(t.val i:zP)=c*(r.val i:zP):=congrFun he i
  rcases Seed.jX.yF
   (Seed.dY n (hR t).1)
   (Seed.dY n (hR r).1) ab with fn | fn
  ·
   exact ai (aal fn.symm)
  ·
   have ht:=(hR t).2
   rw [fn,kq] at ht;linarith only [ht,(hR r).2]
 have ae (r:R):eJ r.val ≠ 0:=hI ⟨r.val,(hR r).1⟩
 have hb (r:R):0< ‖(Seed.bF n).coeff r.val‖^2:=
  aax (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp (hR r).1))
 obtain ⟨γ,τ,W,ac,cy,hW,be⟩:=Balance.zS
  (λ r:R=>eJ r.val) ae bP
  (λ r=>‖(Seed.bF n).coeff r.val‖^2) hb aw bs
 change∀r:R,projection r.val γ ≠ 0 at ac;change∀r i:R,projection r.val (W i)≠ 0 at hW
 change∀r:R,
  (1 - δ)*τ*(‖(Seed.bF n).coeff r.val‖^2/ |projection r.val γ|)<=
   (∏ i, |projection r.val (W i)|)/\
  (∏ i, |projection r.val (W i)|)<=
   (1+δ)*τ*(‖(Seed.bF n).coeff r.val‖^2/ |projection r.val γ|) at be
 have cg (s:Seed.cO n) (hs:s∈S):
   ∃r:R,s=r.val\/s= -r.val:=by
  by_cases hp:0< projection s o
  ·
   exact ⟨⟨s,Finset.mem_filter.mpr ⟨hs,hp⟩⟩,Or.inl rfl⟩
  ·
   have hn:projection s o< 0:=lt_of_le_of_ne (not_lt.mp hp) (J ⟨s,hs⟩)
   refine ⟨⟨-s,Finset.mem_filter.mpr ⟨Seed.wT hs,?_⟩⟩,Or.inr ?_⟩
   ·
    simpa only [kq] using neg_pos.mpr hn
   ·
    simp
 refine ⟨⟨R,γ,τ,W,cy,?_,?_,?_⟩⟩
 ·
  intro s hs;obtain ⟨r,O | O⟩:=cg s hs
  ·
   rw [O];exact ac r
  ·
   rw [O,kq];exact neg_ne_zero.mpr (ac r)
 ·
  intro s hs i;obtain ⟨r,O | O⟩:=cg s hs
  ·
   rw [O];exact hW r i
  ·
   rw [O,kq];exact neg_ne_zero.mpr (hW r i)
 ·
  intro s hs;obtain ⟨r,O | O⟩:=cg s hs
  ·
   rw [O];exact be r
  ·
   rw [O]
   simpa only [kq,aas,Seed.qQ,aag]
    using be r
end aR.Boxes
end
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
variable {n:UZ} {I:Type*} [Fintype I]
abbrev dQ (n:UZ):=↥(Seed.bF n).coeff.support
abbrev SH (W:I->Fin n->zP) (j:UZ) (s:dQ n):=
 (i:I)->↥(vZ (projection s.val (W i)) j)
abbrev bT (W:I->Fin n->zP) (j:UZ):=
 (s:dQ n)× SH W j s
instance YB (W:I->Fin n->zP) (j:UZ) (s:dQ n):
  Fintype (SH W j s):=by
 classical
 unfold SH
 infer_instance
instance Yn (W:I->Fin n->zP) (j:UZ):Fintype (bT W j):=by
 classical
 unfold bT
 infer_instance
def bD (W:I->Fin n->zP) (j:UZ) (a:bT W j):(Fin n ⊕ I)->Fd:=
 ZG a.1.val (λ i=>(a.2 i).val)
def cD (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8)
  (a:bT W j):S8:=
 (Seed.bF n).coeff a.1.val*∏ i,c (projection a.1.val (W i)) (a.2 i).val
def gN (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8):
  C(YA (Fin n ⊕ I),S8):=
 ∑ a:bT W j,cD W j c a • Rq (bD W j a)
@[simp] lemma pN (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8)
  (x:YA (Fin n ⊕ I)):
  gN W j c x=∑ a:bT W j,
   cD W j c a*Rq (bD W j a) x:=by
 simp [gN,Zb]
omit [Fintype I] in
lemma r7 (W:I->Fin n->zP) (j:UZ):
  Xi (bD W j):=by
 rintro ⟨s,u⟩ ⟨t,v⟩ h
 have o:s=t:=aal (funext (λ i=>congrFun h (Sum.inl i)))
 cases o;congr 1;funext i;exact aal (congrFun h (Sum.inr i))
omit [Fintype I] in
lemma CZ {W:I->Fin n->zP} {j:UZ}
  (a b:bT W j) {r:zP}
  (aj:∀i,(bD W j a i:zP)=r*(bD W j b i:zP)):
  bD W j a=bD W j b\/
   bD W j a= -bD W j b:=by
 have o:=Seed.jX.y3
  (Seed.dY n a.1.property)
  (Seed.dY n b.1.property) (λ i=>aj (Sum.inl i))
 rcases o with hr | hr
 ·
  left;funext i
  have h:=aj i
  rw [hr,Zd] at h;exact_mod_cast h
 ·
  right;funext i
  have h:=aj i
  rw [hr,neg_one_mul] at h;exact_mod_cast h
lemma DB (W:I->Fin n->zP) (j:UZ) (a:bT W j)
  (x:YA (Fin n ⊕ I)):
  Rq (bD W j a) x=
   Rq a.1.val (λ i=>x (Sum.inl i))*
    ∏ i,WH (a.2 i).val (x (Sum.inr i)):=by
 simp only [Rq,aaY,Fintype.prod_sum_type,
  bD,abk,abj]
lemma zY (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8)
  (x:YA (Fin n ⊕ I)):
  gN W j c x=∑ s:dQ n,
   (Seed.bF n).coeff s.val*Rq s.val (λ i=>x (Sum.inl i))*
    ∏ i,factor (projection s.val (W i)) j (c (projection s.val (W i))) (x (Sum.inr i)):=by
 classical
 rw [pN,Fintype.sum_sigma];apply UG rfl;intro s _;simp only [cD,DB,z9]
 simp_rw [<-Zm (vZ _ _) (λ k=>c _ k*WH k _)]
 rw [abG,Nk];apply UG rfl;intro u _;rw [ZO];ring
def s8 (W:I->Fin n->zP) (j:UZ) (s:dQ n):zP:=
 ∏ i,(aE.count (projection s.val (W i)) j:zP)
lemma Rd (W:I->Fin n->zP) (j:UZ) (s:dQ n):0< s8 W j s:=by
 apply Finset.prod_pos;intro i _;exact_mod_cast (XB XG (aE.count_pos _ _))
lemma Xq (W:I->Fin n->zP) (j:UZ) (s:dQ n):
  (y9 (SH W j s):zP)=s8 W j s:=by
 classical
 have t:y9 (SH W j s)=
   ∏ i,y9 ↥(vZ (projection s.val (W i)) j):=
  Fintype.card_pi
 rw [t,Nat.cast_prod];apply abD rfl;intro i _
 have o:y9 ↥(vZ (projection s.val (W i)) j)=
   (vZ (projection s.val (W i)) j).card:=abH _
 have he:=o.trans (bC.D6 (projection s.val (W i)) j)
 exact_mod_cast he
lemma y4 (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8)
  (hc:∀s:dQ n,∀i k,k∈vZ (projection s.val (W i)) j->
   ‖c (projection s.val (W i)) k‖=1/xG (aE.count (projection s.val (W i)) j))
  (a:bT W j):
  ‖cD W j c a‖=‖(Seed.bF n).coeff a.1.val‖/xG (s8 W j a.1):=by
 rw [cD,Gq,norm_prod];simp_rw [hc a.1 _ _ (a.2 _).property];rw [ab1];simp only [acM,ace]
 rw [s8,Real.sqrt_prod _ (λ i _=>VO _)]
 ring
lemma Ja (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8)
  (hc:∀s:dQ n,∀i k,k∈vZ (projection s.val (W i)) j->
   ‖c (projection s.val (W i)) k‖=1/xG (aE.count (projection s.val (W i)) j))
  (a:bT W j):cD W j c a ≠ 0:=by
 apply norm_pos_iff.mp;rw [y4 W j c hc]
 exact aaP (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp a.1.property))
  (Real.sqrt_pos.mpr (Rd W j a.1))
def gX (W:I->Fin n->zP) (j:UZ) (a:bT W j):bT W j:=
 ⟨⟨-a.1.val,Seed.wT a.1.property⟩,
  λ i=>⟨-(a.2 i).val,by simpa only [kq,Xy,Jb]
   using (a.2 i).property⟩⟩
omit [Fintype I] in
lemma gW (W:I->Fin n->zP) (j:UZ) (a:bT W j):
  bD W j (gX W j a)= -bD W j a:=by
 funext i
 cases i<;>rfl
omit [Fintype I] in
lemma jP (W:I->Fin n->zP) (j:UZ):V6 (gX W j):=by
 intro a;apply r7 W j;rw [gW,gW,aaO]
lemma uL (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8)
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (a:bT W j):
  cD W j c (gX W j a)=conj (cD W j c a):=by
 simp only [cD,gX,Seed.qQ,kq,
  hc,ZR,map_prod]
lemma P9 (W:I->Fin n->zP) (j:UZ) (c:zP->Fd->S8)
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (x:YA (Fin n ⊕ I)):
  conj (gN W j c x)=gN W j c x:=by
 rw [pN,ac7]
 have he (a:bT W j):
   conj (cD W j c a*Rq (bD W j a) x)=
    cD W j c (gX W j a)*
     Rq (bD W j (gX W j a)) x:=by
  rw [uL W j c hc,gW,ab9,ZR]
 simp_rw [he]
 exact (jP W j).bijective.sum_comp
  (λ a=>cD W j c a*Rq (bD W j a) x)
lemma V0 (β:zP) (j:UZ):(0:Fd)∈vZ β j:=by
 rw [vQ,ab6]
 constructor<;>omega
def X9 (W:I->Fin n->zP) (j:UZ) (s:dQ n):bT W j:=
 ⟨s,λ _i=>⟨0,V0 _ _⟩⟩
omit [Fintype I] in
lemma Om (W:I->Fin n->zP) (j:UZ)
  (hseed:∃s t:dQ n,
   ¬∃r:zP,∀i,(s.val i:zP)=r*(t.val i:zP)):
  ∃a b:bT W j,
   ¬∃r:zP,∀i,(bD W j a i:zP)=r*(bD W j b i:zP):=by
 obtain ⟨s,t,J⟩:=hseed;refine ⟨X9 W j s,X9 W j t,?_⟩;rintro ⟨r,o⟩
 exact J ⟨r,λ i=>o (Sum.inl i)⟩
end aR.Boxes
end
noncomputable section
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
lemma Oz {D:Type*} [Fintype D] (s:D->Fd) (t:D->zP):
  Rq s (λ i=>(t i:wP))=
   VT (Ro*((2*RJ*(∑ i,(s i:zP)*t i):zP):S8)):=by
 simp only [Rq,aaY,acg,
  acC,div_one]
 rw [<-Complex.exp_sum];congr 1;push_cast;simp only [Nk];apply UG rfl;intro i _;ring
lemma N5 {D:Type*} [Fintype D] (s:D->Fd)
  (x y:YA D):
  Rq s (x+y)=Rq s x*Rq s y:=by
 simp only [Rq,aaY,Pi.add_apply,fourier_apply,
  smul_add,AddCircle.toCircle_add,Circle.coe_mul,ZO]
lemma Qo {n:UZ} {I:Type*} [Fintype I]
  (W:I->Fin n->zP) (s:Seed.cO n) (t:I->zP) (w T:zP):
  (∏ i,cQ.e8 w (2*RJ*projection s (W i)*T) (t i))=
   (∏ i,(cQ.value w (t i):S8))*Rq s
    (λ k=>((T/2*(∑ i,W i k*t i^2):zP):wP)):=by
 have o:(∑ i,projection s (W i)*t i^2)=
   ∑ k,(s k:zP)*(∑ i,W i k*t i^2):=by
  simp only [projection,aar,eJ,Zu,Nk];rw [aai];apply UG rfl;intro k _;apply UG rfl;intro i _;ring
 have J:(∑ i,2*RJ*projection s (W i)*T*t i^2/2)=
   2*RJ*(∑ k,(s k:zP)*(T/2*(∑ i,W i k*t i^2))):=by
  calc
   _=(RJ*T)*(∑ i,projection s (W i)*t i^2):=by
    rw [Nk];apply UG rfl;intro i _;ring
   _=_:=by
    rw [o];simp only [Nk];apply UG rfl;intro k _;ring
 simp only [cQ.e8,ZO];rw [Oz,<-Complex.exp_sum];congr 2
 simpa only [Complex.ofReal_sum,Nk] using
  congrArg (λ r:zP=>Ro*(r:S8)) J
variable {n:UZ} {I:Type*} [Fintype I]
def oC (W:I->Fin n->zP) (j:UZ) (hj:1<=j)
  (x:YA (Fin n ⊕ I)):S8:=
 ∑ s:dQ n,(Seed.bF n).coeff s.val*
  Rq s.val (λ k=>x (Sum.inl k))*
   ∏ i,bC.jo (projection s.val (W i)) j hj (x (Sum.inr i))
lemma Ep (W:I->Fin n->zP) (j:UZ) (hj:1<=j)
  (x:YA (Fin n ⊕ I)):‖oC W j hj x‖<=1:=by
 let t:I->zP:=λ i=>aaH 1 (-1/2) (x (Sum.inr i))
 let v:YA (Fin n):=λ k=>
  (((j:zP)^1000/2*(∑ i,W i k*t i^2):zP):wP)
 let y:YA (Fin n):=λ k=>x (Sum.inl k)
 let amp:S8:=∏ i,(cQ.value (1/(8*(j:zP))) (t i):S8)
 have o (s:dQ n) (i:I):
   bC.jo (projection s.val (W i)) j hj (x (Sum.inr i))=
    cQ.e8 (1/(8*(j:zP)))
     (2*RJ*projection s.val (W i)*(j:zP)^1000) (t i):=rfl
 have O:(∑ s:dQ n,(Seed.bF n).coeff s.val*
   Rq s.val (y+v))=(Seed.gR n (y+v):S8):=by
  rw [Seed.zF]
  exact Zm (Seed.bF n).coeff.support
   (λ k=>(Seed.bF n).coeff k*Rq k (y+v))
 have he:oC W j hj x=amp*(Seed.gR n (y+v):S8):=by
  rw [<-O]
  unfold oC
  simp_rw [o,Qo];rw [Nk];apply UG rfl;intro s _;rw [N5]
  change _=amp*((Seed.bF n).coeff s.val*
   (Rq s.val y*Rq s.val v))
  dsimp [amp,y,v];ring
 have J:‖amp‖<=1:=by
  rw [show amp=∏ i,(cQ.value (1/(8*(j:zP))) (t i):S8) from rfl,norm_prod]
  calc
   _<=∏ _i:I,(1:zP):=by
    apply ac2 (λ i _=>X8 _)
    intro i _
    have h:=cQ.value_bounds (cQ.fO hj).1
     (cQ.fO hj).2 (t i)
    simpa only [VN,SK,VK h.1] using h.2
   _=1:=by simp
 rw [he,Gq,VN,SK]
 exact (Zn J (Seed.iW n (y+v))
  (XC _) YV).trans_eq (Zd 1)
lemma O8 {K:Type*} [Fintype K] (f g:K->S8) {α:zP}
  (eM:0<=α) (dT:α<=1) (hg:∀i,‖g i‖<=1)
  (i5:∀i,‖f i - g i‖<=α):
  ‖(∏ i,f i) - ∏ i,g i‖<=(y9 K:zP)*2^y9 K*α:=by
 classical
 have hf (i:K):‖f i‖<=2:=by
  have h:‖f i‖<=‖f i - g i‖+‖g i‖:=by
   simpa using Yr (f i - g i) (g i)
  linarith only [h,hg i,i5 i,dT]
 have t (S:Finset K):‖∏ i∈S,f i‖<=(2:zP)^S.card:=by
  rw [norm_prod]
  calc
   _<=∏ _i∈S,(2:zP):=ac2 (λ i _=>X8 _) (λ i _=>hf i)
   _=_:=by simp
 have o (S:Finset K):
   ‖(∏ i∈S,f i) - ∏ i∈S,g i‖<=(S.card:zP)*2^S.card*α:=by
  induction S using ac3 with
  | empty=>simp
  | @insert a S ha ih=>
   rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
   have he:f a*(∏ i∈S,f i) - g a*(∏ i∈S,g i)=
     (f a - g a)*(∏ i∈S,f i)+g a*((∏ i∈S,f i) - ∏ i∈S,g i):=by ring
   rw [he]
   calc
    _<=‖(f a - g a)*(∏ i∈S,f i)‖+
      ‖g a*((∏ i∈S,f i) - ∏ i∈S,g i)‖:=Yr _ _
    _=‖f a - g a‖*‖∏ i∈S,f i‖+
      ‖g a‖*‖(∏ i∈S,f i) - ∏ i∈S,g i‖:=by rw [Gq,Gq]
    _<=α*2^S.card+1*((S.card:zP)*2^S.card*α):=
     JH (Zn (i5 a) (t S) (X8 _) eM)
      (Zn (hg a) ih (X8 _) YV)
    _<=_:=by
     rw [abN];push_cast
     have hp:0<=((S.card:zP)+1)*2^S.card*α:=by positivity
     nlinarith only [hp]
 simpa using o Zt
def jI (n:UZ) (I:Type*) [Fintype I]:zP:=
 (∑ s:dQ n,‖(Seed.bF n).coeff s.val‖)*
  ((y9 I:zP)*2^y9 I)
lemma Pz (n:UZ) (I:Type*) [Fintype I]:0<=jI n I:=by
 unfold jI
 positivity
lemma Pq (n:UZ) (I:Type*) [Fintype I] {δ:zP} (aw:0< δ):
  ∃α:zP,0< α/\α<=1/\jI n I*α<=δ:=by
 have t:=Pz n I
 have o:0< jI n I+1:=by linarith
 refine ⟨min 1 (δ/(jI n I+1)),lt_min zero_lt_one (aaP aw o),ZP _ _,?_⟩
 calc
  _<=jI n I*(δ/(jI n I+1)):=
   EH (YJ _ _) t
  _<=δ:=by
   rw [<-Yt,k4 o];nlinarith only [aw]
lemma Oq (W:I->Fin n->zP) (j:UZ) (hj:1<=j)
  (c:zP->Fd->S8) {α:zP} (eM:0<=α) (dT:α<=1)
  (hc:∀s:dQ n,∀i,
   ‖factor (projection s.val (W i)) j (c (projection s.val (W i))) -
    bC.jo (projection s.val (W i)) j hj‖<=α)
  (x:YA (Fin n ⊕ I)):
  ‖gN W j c x - oC W j hj x‖<=jI n I*α:=by
 rw [zY,oC,<-Ww]
 calc
  _<=∑ s:dQ n,
    ‖(Seed.bF n).coeff s.val*Rq s.val (λ k=>x (Sum.inl k))*
     (∏ i,factor (projection s.val (W i)) j (c (projection s.val (W i))) (x (Sum.inr i))) -
     (Seed.bF n).coeff s.val*Rq s.val (λ k=>x (Sum.inl k))*
     (∏ i,bC.jo (projection s.val (W i)) j hj (x (Sum.inr i)))‖:=
   acf _ _
  _<=∑ s:dQ n,‖(Seed.bF n).coeff s.val‖*
    ((y9 I:zP)*2^y9 I*α):=by
   apply S6;intro s _;rw [<-abJ,Gq,Gq,Seed.Ou,Yp];apply EH _ (X8 _);apply O8 _ _ eM dT
   ·
    intro i;exact bC.OH _ _ hj _
   ·
    intro i
    exact ((factor (projection s.val (W i)) j (c (projection s.val (W i))) -
     bC.jo (projection s.val (W i)) j hj).norm_coe_le_norm
      (x (Sum.inr i))).trans (hc s i)
  _=jI n I*α:=by rw [<-Zu]; simp only [jI]; ring
lemma Ka (W:I->Fin n->zP) (j:UZ) (hj:1<=j)
  (c:zP->Fd->S8) {α δ:zP} (eM:0<=α) (dT:α<=1)
  (a8:jI n I*α<=δ)
  (hc:∀s:dQ n,∀i,
   ‖factor (projection s.val (W i)) j (c (projection s.val (W i))) -
    bC.jo (projection s.val (W i)) j hj‖<=α)
  (x:YA (Fin n ⊕ I)):‖gN W j c x‖<=1+δ:=by
 have h:=Yr (gN W j c x - oC W j hj x) (oC W j hj x)
 simp only [acN] at h
 have he:=Oq W j hj c eM dT hc x
 have o:=Ep W j hj x
 linarith only [h,he,o,a8]
end aR.Boxes
end
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace aR.Xz
lemma E9 (β:zP):
  Tendsto (λ j:UZ=>(aE.count β j:zP)/(j:zP)^1000)
   atTop (𝓝 |β|):=by
 have J:=jh.eD (1:zP)
  (k:=1000) (by norm_num)
 have O:Tendsto (λ j:UZ=> |β| - 1/(j:zP)^1000) atTop (𝓝 |β|):=by
  simpa using tendsto_const_nhds.sub J
 have dU:Tendsto (λ j:UZ=> |β| +1/(j:zP)^1000) atTop (𝓝 |β|):=by
  simpa using tendsto_const_nhds.add J
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' O dU
 ·
  filter_upwards [eventually_ge_atTop (1:UZ)] with j hj
  have t:(0:zP)< j:=by exact_mod_cast (XB XG hj)
  have hp:0< (j:zP)^1000:=aaB t _
  have o:=(aE.Nh β j).le
  unfold aE.scale at o
  apply (XF hp).mpr
  calc
   (|β| - 1/(j:zP)^1000)*(j:zP)^1000= |β| *(j:zP)^1000-1:=by
    field_simp
   _<=_:=o
 ·
  filter_upwards [eventually_ge_atTop (1:UZ)] with j hj
  have t:(0:zP)< j:=by exact_mod_cast (XB XG hj)
  have hp:0< (j:zP)^1000:=aaB t _
  have o:=aE.Nd β j
  unfold aE.scale at o
  apply (k4 hp).mpr
  calc
   _<= |β| *(j:zP)^1000+1:=o
   _=(|β|+1/(j:zP)^1000)*(j:zP)^1000:=by field_simp
lemma tj {ι:Type*} [Fintype ι] (β:ι->zP):
  Tendsto (λ j:UZ=>(∏ i,(aE.count (β i) j:zP))/
   ((j:zP)^1000)^y9 ι) atTop (𝓝 (∏ i, |β i|)):=by
 have h:=tendsto_finsetProd (Zt:Finset ι)
  (λ i _=>E9 (β i))
 simpa only [ab1,adl,Xm] using h
lemma tB {ι:Type*} [Fintype ι]
    (β:ι->zP) (aX:∀i,β i ≠ 0) {δ:zP} (aw:0< δ):
    ∀ᶠ j:UZ in atTop,
      (1-δ)*((j:zP)^1000)^y9 ι*(∏ i, |β i|)<=
        (∏ i,(aE.count (β i) j:zP))/\
      (∏ i,(aE.count (β i) j:zP))<=
        (1+δ)*((j:zP)^1000)^y9 ι*(∏ i, |β i|):=by
  have hP:0< ∏ i, |β i| :=Finset.prod_pos (λ i _=>abs_pos.mpr (aX i))
  have t:=(tj β).eventually
    (Ioo_mem_nhds (by nlinarith only [Yo aw hP]:
        (1-δ)*(∏ i, |β i|)< ∏ i, |β i|)
      (by nlinarith only [Yo aw hP]:
        (∏ i, |β i|)< (1+δ)*(∏ i, |β i|)))
  filter_upwards [t,eventually_ge_atTop (1:UZ)] with j h hj
  have J:(0:zP)< j:=by exact_mod_cast (XB XG hj)
  have hp:0< ((j:zP)^1000)^y9 ι:=aaB (aaB J _) _
  constructor
  · have o:=(XF hp).mp h.1.le
    simpa only [Wr,Y1,ac4] using o
  · have o:=(k4 hp).mp h.2.le
    simpa only [Wr,Y1,ac4] using o
lemma n5 {ι κ:Type*} [Fintype ι] [Fintype κ]
  (β:κ->ι->zP) (aX:∀s i,β s i ≠ 0) {δ:zP} (aw:0< δ):
  ∀ᶠ j:UZ in atTop,∀s,
   (1-δ)*((j:zP)^1000)^y9 ι*(∏ i, |β s i|)<=
    (∏ i,(aE.count (β s i) j:zP))/\
   (∏ i,(aE.count (β s i) j:zP))<=
    (1+δ)*((j:zP)^1000)^y9 ι*(∏ i, |β s i|):=
 eventually_all.mpr λ s=>tB (β s) (aX s) aw
end aR.Xz
noncomputable section
namespace aR.s7
lemma Kk {δ:zP} (aw:0<=δ):
  (1-6*δ)*(1+δ)^3<=(1-δ)^3:=by
 have h:=U4 (by positivity:0<=2*δ^2)
  (by positivity:0<=3*δ^2+8*δ+9)
 nlinarith only [h]
lemma GO {δ:zP} (aw:0<=δ) (bs:δ<=1/100):
  (1+δ)^3<=(1+4*δ)^2*(1-δ)^2:=by
 have t:δ^2<=(1/100:zP)^2:=by nlinarith
 have o:0<=16*δ^3-25*δ^2-2*δ+3:=by
  nlinarith [aay aw 3]
 have h:=U4 aw o
 nlinarith only [h]
lemma Qk {δ E W:zP} (aw:0< δ) (bs:δ< 1)
  (hElo:1-δ<=E) (gB:E<=1)
  (hWlo:(1-δ)^2*E<=(1+δ)^3*W)
  (hWhi:(1+δ)*W<=E):1-6*δ<=W/\W< 1:=by
 have hp:0< (1+δ)^3:=by positivity
 have t:(1-δ)^3<=(1+δ)^3*W:=by
  have h:=EH hElo (X7 (1-δ))
  nlinarith only [h,hWlo]
 have o:=Kk aw.le
 constructor
 ·
  apply (Zq hp).mp;nlinarith only [t,o]
 ·
  have h:(1+δ)*W< (1+δ)*1:=by linarith
  exact (mul_lt_mul_iff_right₀ (by positivity:0< 1+δ)).mp h
lemma D4 {δ c n w:zP}
  (aw:0<=δ) (bs:δ<=1/100) (hc:0<=c) (hn:0< n) (hw:0< w)
  (cC:(1-δ)^2*c^2<=(1+δ)^3*(n*w))
  (dU:(1+δ)*(n*w)<=c^2):
  1<=c/(xG n*xG w)/\
   c/(xG n*xG w)<=1+4*δ/\
   c/(xG n*xG w)<=2:=by
 have hs:0< xG n*xG w:=
  Yo (Real.sqrt_pos.mpr hn) (Real.sqrt_pos.mpr hw)
 have fS:(xG n*xG w)^2=n*w:=by
  rw [mul_pow,YO hn.le,YO hw.le]
 have O:xG n*xG w<=c:=by
  have J:=U4 aw (U4 hn.le hw.le)
  nlinarith only [dU,fS,J,hs,hc]
 have hp:0< (1-δ)^2:=by
  have:0< 1-δ:=by linarith
  exact aax this
 have o:=sW (GO aw bs)
  (U4 hn.le hw.le)
 have iD:c^2<=(1+4*δ)^2*(n*w):=by
  apply (Zq hp).mp;nlinarith only [cC,o]
 have cK:c<=(1+4*δ)*(xG n*xG w):=by
  have aQ:0<=(1+4*δ)*(xG n*xG w):=by positivity
  have t:((1+4*δ)*(xG n*xG w))^2=
    (1+4*δ)^2*(n*w):=by rw [mul_pow,fS]
  nlinarith only [iD,aQ,t,hc]
 have dh:=(k4 hs).mpr cK
 exact ⟨(one_le_div hs).mpr O,dh,dh.trans (by linarith)⟩
lemma Dt {δ τ T b ρ Δ n:zP}
  (aw:0<=δ) (bs:δ< 1) (cy:0< τ) (hT:0< T)
  (cq:0< ρ)
  (hΔlo:(1-δ)*τ*(b^2/ρ)<=Δ)
  (hΔhi:Δ<=(1+δ)*τ*(b^2/ρ))
  (hnlo:(1-δ)*T*Δ<=n) (hnhi:n<=(1+δ)*T*Δ):
  (1-δ)^2*b^2<=(1+δ)^3*(n*(ρ/(τ*T*(1+δ)^3)))/\
  (1+δ)*(n*(ρ/(τ*T*(1+δ)^3)))<=b^2:=by
 have f2:0< 1+δ:=by positivity
 have J:0<=1-δ:=by linarith
 have be:0< τ*T:=Yo cy hT
 have bA:n*(ρ/(τ*T*(1+δ)^3))=(n*ρ/(τ*T))/(1+δ)^3:=by
  field_simp [cy.ne',hT.ne',f2.ne']
 rw [bA]
 have t:(1-δ)^2*τ*T*b^2<=n*ρ:=by
  have O:=sW hΔlo cq.le
  simp only [Wr,Zz _ cq.ne'] at O
  have h2:=EH O (U4 J hT.le)
  have h3:=sW hnlo cq.le
  nlinarith only [h2,h3]
 have o:n*ρ<=(1+δ)^2*τ*T*b^2:=by
  have O:=sW hΔhi cq.le
  simp only [Wr,Zz _ cq.ne'] at O
  have h2:=EH O (U4 f2.le hT.le)
  have h3:=sW hnhi cq.le
  nlinarith only [h2,h3]
 have ab:(1-δ)^2*b^2<=n*ρ/(τ*T):=by
  apply (XF be).mpr;nlinarith only [t]
 have aa:n*ρ/(τ*T)<=(1+δ)^2*b^2:=by
  apply (k4 be).mpr;nlinarith only [o]
 constructor
 ·
  convert ab using 1;field_simp
 ·
  have he:(1+δ)*((n*ρ/(τ*T))/(1+δ)^3)=(n*ρ/(τ*T))/(1+δ)^2:=by
   field_simp
  rw [he]
  exact (k4 (aax f2)).mpr (by nlinarith only [aa])
end aR.s7
noncomputable section
open Filter
open scoped BigOperators ComplexConjugate Topology
namespace aR.Boxes
structure d7 {n:UZ} {δ:zP} (P:ProjectionData n δ) where
 j:UZ
 hj:1<=j
 c:zP->Fd->S8
 coherent:∀β k,c (-β) (-k)=conj (c β k)
 modulus:∀s:dQ n,∀i k,k∈vZ (projection s.val (P.vectors i)) j->
  ‖c (projection s.val (P.vectors i)) k‖=
   1/xG (aE.count (projection s.val (P.vectors i)) j)
 norm_bound:∀x,‖gN P.vectors j c x‖<=1+δ
 count_bounds:∀s:dQ n,
  (1 - δ)*((j:zP)^1000)^y9 P.representatives*
   (∏ i, |projection s.val (P.vectors i)|)<=s8 P.vectors j s/\
  s8 P.vectors j s<=(1+δ)*((j:zP)^1000)^y9 P.representatives*
   (∏ i, |projection s.val (P.vectors i)|)
theorem LZ {n:UZ} {δ:zP} (aw:0< δ) (P:ProjectionData n δ):
  Nonempty (d7 P):=by
 classical
 obtain ⟨α,eM,dT,a8⟩:=Pq n P.representatives aw
 have bt:=Xz.n5
  (λ (s:dQ n) (i:P.representatives)=>projection s.val (P.vectors i))
  (λ s i=>P.vectors_ne s.val s.property i) aw
 obtain ⟨J,hJ⟩:=eventually_atTop.mp bt
 let B:Finset zP:=Finset.univ.image
  (λ p:dQ n × P.representatives=>projection p.1.val (P.vectors p.2))
 have hB:∀β∈B,β ≠ 0:=by
  intro β aX;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp aX;exact P.vectors_ne p.1.val p.1.property p.2
 have cB (s:dQ n) (i:P.representatives):projection s.val (P.vectors i)∈B:=
  Finset.mem_image.mpr ⟨(s,i),Kq _,rfl⟩
 obtain ⟨j,t,hj,c,o,O⟩:=E3 B hB eM J;refine ⟨⟨j,hj,c,o,?_,?_,?_⟩⟩
 ·
  intro s i k hk;exact (O _ (cB s i)).2.1 k hk
 ·
  exact Ka P.vectors j hj c eM.le dT a8
   (λ s i=>(O _ (cB s i)).2.2.le)
 ·
  exact hJ j t
namespace ProjectionData
variable {n:UZ} {δ:zP} (P:ProjectionData n δ)
def SM (j:UZ):zP:=((j:zP)^1000)^y9 P.representatives
def jO (j:UZ):zP:=P.tau*P.SM j*(1+δ)^3
def vX (j:UZ) (s:dQ n):zP:=
 |projection s.val P.gamma| /P.jO j
def oM (j:UZ):(Fin n ⊕ P.representatives)->zP:=
 ZG (λ k=>P.gamma k/P.jO j) (λ _=>0)
def bR (j:UZ) (a:bT P.vectors j):zP:=
 |∑ i,(bD P.vectors j a i:zP)*P.oM j i|
lemma Jm {j:UZ} (hj:1<=j):0< P.SM j:=by
 apply aaB;apply aaB;exact_mod_cast (XB XG hj)
lemma tK (aw:0<=δ) {j:UZ} (hj:1<=j):
  0< P.jO j:=
 Yo (Yo P.tau_pos (P.Jm hj)) (aaB (by linarith) _)
lemma D8 (aw:0<=δ) {j:UZ} (hj:1<=j) (s:dQ n):
  0< P.vX j s:=
 aaP (abs_pos.mpr (P.gamma_ne s.val s.property)) (P.tK aw hj)
lemma R7 (j:UZ) (a:bT P.vectors j):
  (∑ i,(bD P.vectors j a i:zP)*P.oM j i)=
   projection a.1.val P.gamma/P.jO j:=by
 rw [acW]
 simp only [bD,oM,abk,abj,
  mul_zero,aaM,aaI]
 change (∑ i,(a.1.val i:zP)*(P.gamma i/P.jO j))=
  (∑ i,(a.1.val i:zP)*P.gamma i)/P.jO j
 rw [ab5];apply UG rfl;intro i _;ring
lemma Aa (aw:0<=δ) {j:UZ} (hj:1<=j) (a:bT P.vectors j):
  P.bR j a=P.vX j a.1:=by
 rw [bR,P.R7,aaQ,KO (P.tK aw hj)];rfl
lemma V7 (j:UZ):
  (∑ a:bT P.vectors j,P.vX j a.1)=
   ∑ s:dQ n,s8 P.vectors j s*P.vX j s:=by
 rw [Fintype.sum_sigma];apply UG rfl;intro s _;change (∑ _y:SH P.vectors j s,P.vX j s)=_;rw [Xg,Xm,Yd,Xq]
end ProjectionData
namespace d7
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} (A:d7 P)
lemma nU (aw:0<=δ) (bs:δ< 1) (s:dQ n):
  (1 - δ)^2*‖(Seed.bF n).coeff s.val‖^2<=
   (1+δ)^3*(s8 P.vectors A.j s*P.vX A.j s)/\
  (1+δ)*(s8 P.vectors A.j s*P.vX A.j s)<=
   ‖(Seed.bF n).coeff s.val‖^2:=by
 exact s7.Dt aw bs P.tau_pos (P.Jm A.hj)
  (abs_pos.mpr (P.gamma_ne s.val s.property))
  (P.product_bounds s.val s.property).1 (P.product_bounds s.val s.property).2
  (A.count_bounds s).1 (A.count_bounds s).2
lemma Nm (aw:0< δ) (bs:δ< 1)
  (a0:1 - δ<=∑ s:dQ n,‖(Seed.bF n).coeff s.val‖^2):
  1 - 6*δ<=(∑ a:bT P.vectors A.j,P.bR A.j a)/\
   (∑ a:bT P.vectors A.j,P.bR A.j a)< 1:=by
 have o:(∑ s:dQ n,‖(Seed.bF n).coeff s.val‖^2)<=1:=by
  rw [Zm (Seed.bF n).coeff.support (λ s=>‖(Seed.bF n).coeff s‖^2),
   Seed.r9]
  exact (Seed.ko n).2
 simp_rw [P.Aa aw.le A.hj];rw [P.V7];apply s7.Qk aw bs a0 o
 ·
  have h:=S6 (λ s (_:s∈(Zt:Finset (dQ n)))=>
    (A.nU aw.le bs s).1)
  simpa only [Nk] using h
 ·
  have h:=S6 (λ s (_:s∈(Zt:Finset (dQ n)))=>
    (A.nU aw.le bs s).2)
  simpa only [Nk] using h
lemma nW (aw:0<=δ) (bs:δ<=1/100)
  (a:bT P.vectors A.j):
  1<=‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)/\
  ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=1+4*δ/\
  ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=2:=by
 rw [y4 P.vectors A.j A.c A.modulus,P.Aa aw A.hj,div_div]
 exact s7.D4 aw bs (X8 _)
  (Rd P.vectors A.j a.1) (P.D8 aw A.hj a.1)
  (A.nU aw (by linarith) a.1).1
  (A.nU aw (by linarith) a.1).2
end d7
theorem KI {δ:zP} (aw:0< δ) (bs:δ<=1/100):
  ∃n:UZ,2<=n/\∃P:ProjectionData n δ,∃A:d7 P,
   (∀x,conj (gN P.vectors A.j A.c x)=gN P.vectors A.j A.c x/\
    ‖gN P.vectors A.j A.c x‖<=1+δ)/\
   (1 - 6*δ<=(∑ a:bT P.vectors A.j,P.bR A.j a)/\
    (∑ a:bT P.vectors A.j,P.bR A.j a)< 1)/\
   (∀a:bT P.vectors A.j,cD P.vectors A.j A.c a ≠ 0/\
    0< P.bR A.j a/\
    1<=‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)/\
    ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=1+4*δ/\
    ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=2)/\
   ∃a b:bT P.vectors A.j,
    ¬∃r:zP,∀i,(bD P.vectors A.j a i:zP)=
     r*(bD P.vectors A.j b i:zP):=by
 classical
 obtain ⟨n,o,_,_,_,a0,_,_,s,t,O,ht,J⟩:=Seed.RZ δ aw
 obtain ⟨P⟩:=KB n aw (by linarith)
 obtain ⟨A⟩:=LZ aw P;refine ⟨n,o,P,A,?_,?_,?_,?_⟩
 ·
  intro x;exact ⟨P9 P.vectors A.j A.c A.coherent x,A.norm_bound x⟩
 ·
  apply A.Nm aw (by linarith)
  rwa [Zm (Seed.bF n).coeff.support
   (λ s=>‖(Seed.bF n).coeff s‖^2)]
 ·
  intro a;refine ⟨Ja P.vectors A.j A.c A.modulus a,?_,A.nW aw.le bs a⟩;rw [P.Aa aw.le A.hj];exact P.D8 aw.le A.hj a.1
 ·
  exact Om P.vectors A.j ⟨⟨s,O⟩,⟨t,ht⟩,J⟩
end aR.Boxes
end
noncomputable section
open scoped BigOperators ComplexConjugate
namespace aR.Signs
variable {A:Type*} (l:A->zP) (n:A->A)
def oQ (u:{a:A//0< l a}× Bool):A:=if u.2 then u.1.val else n u.1.val
lemma C5 (hn:V6 n) (hl:∀a,l (n a)= -l a):
  Xi (oQ l n):=by
 rintro ⟨a,b⟩ ⟨c,d⟩ h
 cases b<;>cases d<;>simp only [oQ,XD,Wv,Zr] at h
 ·
  exact aaK (aal (hn.injective h)) rfl
 ·
  have he:=hl a.val
  rw [h] at he;linarith [a.property,c.property]
 ·
  have he:=hl c.val
  rw [<-h] at he;linarith [a.property,c.property]
 ·
  exact aaK (aal h) rfl
lemma qP (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0):YQ (oQ l n):=by
 intro a
 by_cases h:0< l a
 ·
  exact ⟨(⟨a,h⟩,true),rfl⟩
 ·
  have o:0< l (n a):=by rw [hl]; have:=h0 a; rcases W9 this with h' | h'<;>linarith
  exact ⟨(⟨n a,o⟩,false),hn a⟩
def rE (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0):({a:A//0< l a}× Bool)≃ A:=
 adp (oQ l n) ⟨C5 l n hn hl,qP l n hn hl h0⟩
theorem OO [Fintype A] (hn:V6 n)
  (hl:∀a,l (n a)= -l a) (h0:∀a,l a ≠ 0)
  (w:A->zP) (hw:∀a,w (n a)=w a):
  (∑ a,w a)=2*∑ a:{a:A//0< l a},w a.val:=by
 classical
 have h:=(show acz (oQ l n) from
  ⟨C5 l n hn hl,qP l n hn hl h0⟩).sum_comp w
 rw [Zo] at h
 simp only [oQ,abZ,
  XD,Wv,Zr,hw] at h
 rw [<-h,XL];ring
end aR.Signs
namespace aR.Boxes
variable {n:UZ} {δ:zP} (P:ProjectionData n δ) (A:d7 P)
def dL (a:bT P.vectors A.j):zP:=
 ∑ k,(bD P.vectors A.j a k:zP)*P.oM A.j k
lemma jC (a:bT P.vectors A.j):
  dL P A (gX P.vectors A.j a)= -dL P A a:=by
 simp only [dL,gW,aav,abB,neg_mul,abC]
lemma f7 (aw:0<=δ) (a:bT P.vectors A.j):dL P A a ≠ 0:=by
 apply abs_pos.mp;change 0< P.bR A.j a;rw [P.Aa aw A.hj];exact P.D8 aw A.hj a.1
lemma OI (a:bT P.vectors A.j):
  P.bR A.j (gX P.vectors A.j a)=P.bR A.j a:=by
 change |dL P A (gX P.vectors A.j a)| = |dL P A a|;rw [jC,aas]
lemma u6:XO (λ a b:{a:bT P.vectors A.j//0< dL P A a}=>
  ∀c:zP,(λ k=>(bD P.vectors A.j b.val k:zP))≠
   c • (λ k=>(bD P.vectors A.j a.val k:zP))):=by
 intro a b o c t
 have h:=CZ b.val a.val (λ k=>congrFun t k)
 rcases h with h | h
 ·
  exact o (aal (r7 P.vectors A.j h).symm)
 ·
  have he:dL P A b.val= -dL P A a.val:=by
   simp only [dL,h,aav,abB,neg_mul,abC]
  linarith [a.property,b.property]
lemma En (aw:0<=δ):
  2*(∑ a:{a:bT P.vectors A.j//0< dL P A a},P.bR A.j a.val)=
   ∑ a:bT P.vectors A.j,P.bR A.j a:=by
 classical
 exact (Signs.OO (dL P A) (gX P.vectors A.j)
  (jP P.vectors A.j) (jC P A) (f7 P A aw)
  (P.bR A.j) (OI P A)).symm
lemma O6 (aw:0<=δ)
  (cj:∃a b:bT P.vectors A.j,
   ¬∃r:zP,∀k,(bD P.vectors A.j a k:zP)=
    r*(bD P.vectors A.j b k:zP)):
  ∃a b:{a:bT P.vectors A.j//0< dL P A a},a ≠ b:=by
 obtain ⟨a,b,J⟩:=cj
 have o:=Signs.qP (dL P A) (gX P.vectors A.j)
  (jP P.vectors A.j) (jC P A) (f7 P A aw)
 obtain ⟨⟨x,s⟩,hx⟩:=o a;obtain ⟨⟨y,t⟩,hy⟩:=o b;refine ⟨x,y,?_⟩;intro O;subst y;apply J
 cases s<;>cases t
 ·
  refine ⟨1,λ k=>?_⟩
  rw [<-hx,<-hy];simp only [Signs.oQ,XD,Wv,Zd]
 ·
  refine ⟨-1,λ k=>?_⟩
  rw [<-hx,<-hy]
  simp only [Signs.oQ,XD,Wv,Zr,
   gW,aav,abB,neg_one_mul]
 ·
  refine ⟨-1,λ k=>?_⟩
  rw [<-hx,<-hy]
  simp only [Signs.oQ,XD,Wv,Zr,
   gW,aav,abB,neg_one_mul,aaO]
 ·
  refine ⟨1,λ k=>?_⟩
  rw [<-hx,<-hy];simp only [Signs.oQ,Zr,Zd]
end aR.Boxes
noncomputable section
open Set
open scoped BigOperators
namespace aR.Signs
variable {A:Type*} (l:A->zP) (n:A->A)
lemma Tv (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0) (u:{a:A//0< l a}× Bool):
  rE l n hn hl h0 u=oQ l n u:=rfl
lemma Xj (hn:V6 n) (u:{a:A//0< l a}× Bool):
  oQ l n (u.1,!u.2)=n (oQ l n u):=by
 rcases u with ⟨a,b⟩;cases b
 ·
  exact (hn a.val).symm
 ·
  rfl
lemma OQ (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0) (a:A):
  (rE l n hn hl h0).symm (n a)=
   (((rE l n hn hl h0).symm a).1,!((rE l n hn hl h0).symm a).2):=by
 apply (rE l n hn hl h0).injective;rw [acI,Tv,Xj l n hn];change n a=n (rE l n hn hl h0 ((rE l n hn hl h0).symm a));rw [acI]
end aR.Signs
namespace aR.Boxes
variable {n:UZ} {δ:zP} (P:ProjectionData n δ) (A:d7 P)
theorem Pt (aw:0<=δ)
  (a2:(∑ a:bT P.vectors A.j,P.bR A.j a)< 1)
  (cj:∃a b:bT P.vectors A.j,
   ¬∃r:zP,∀k,(bD P.vectors A.j a k:zP)=
    r*(bD P.vectors A.j b k:zP)):
  ∃H:UZ,0< H/\∃(aK:Fin H->(Fin n ⊕ P.representatives)->zP)
   (ac:Fin H->bT P.vectors A.j->zP)
   (z:Fin H->bT P.vectors A.j->Fd),
   (∀h a,0< ac h a-P.bR A.j a/(2*(H:zP))/\
    ac h a+P.bR A.j a/(2*(H:zP))< 1)/\
   XO (λ u v:Fin H × bT P.vectors A.j=>VZ
    (Icc (ac u.1 u.2-P.bR A.j u.2/(2*(H:zP)))
     (ac u.1 u.2+P.bR A.j u.2/(2*(H:zP))))
    (Icc (ac v.1 v.2-P.bR A.j v.2/(2*(H:zP)))
     (ac v.1 v.2+P.bR A.j v.2/(2*(H:zP)))))/\
   (∀h a,ac h (gX P.vectors A.j a)=1-ac h a)/\
   (∀h a,ac h a= -(∑ k,(bD P.vectors A.j a k:zP)*aK h k)+z h a):=by
 classical
 let I:={a:bT P.vectors A.j//0< dL P A a}
 obtain ⟨a,b,aj⟩:=O6 P A aw cj
 letI:Nontrivial I:=⟨a,b,aj⟩
 letI:LinearOrder I:=LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
 have a6 (a:I):(λ k=>(bD P.vectors A.j a.val k:zP))≠ 0:=by
  intro hz
  have he:dL P A a.val=0:=by
   simp only [dL,congrFun hz,Pi.zero_apply,zero_mul,aaM]
  exact (ne_of_gt a.property) he
 have hs:2*(∑ a:I,P.bR A.j a.val)< 1:=by
  rw [En P A aw];exact a2
 have hw (a:I):0< P.bR A.j a.val:=by
  change 0< |dL P A a.val|;exact abs_pos.mpr a.property.ne'
 obtain ⟨H,hH,aK,c,t,bG,aS,aa⟩:=Slots.IL
  (λ a:I=>bD P.vectors A.j a.val) a6 (u6 P A)
  (λ a:I=>P.bR A.j a.val) hw hs
 let e:(I × Bool)≃ bT P.vectors A.j:=Signs.rE (dL P A)
  (gX P.vectors A.j) (jP P.vectors A.j) (jC P A) (f7 P A aw)
 let u:(Fin H × bT P.vectors A.j)≃ ((Fin H × I)× Bool):=
  (Equiv.prodCongr (Equiv.refl (Fin H)) e.symm).trans (Equiv.prodAssoc (Fin H) I Bool).symm
 let ac:=λ h a=>c (u (h,a))
 have ad (v:I × Bool):P.bR A.j (e v)=P.bR A.j v.1.val:=by
  rcases v with ⟨a,b⟩;change P.bR A.j (if b then a.val else gX P.vectors A.j a.val)=_;cases b
  ·
   exact OI P A a.val
  ·
   rfl
 have eR (a:bT P.vectors A.j):
   P.bR A.j ((e.symm a).1.val)=P.bR A.j a:=by
  rw [<-ad (e.symm a),acI]
 have o (h:Fin H) (a:I) (b:Bool):c ((h,a),!b)=1-c ((h,a),b):=by
  cases b
  ·
   have he:=aS h a
   change c ((h,a),true)=1-c ((h,a),false);linarith only [he]
  ·
   exact aS h a
 have J (h) (a):ac h (gX P.vectors A.j a)=1-ac h a:=by
  have he:=Signs.OQ (dL P A) (gX P.vectors A.j)
   (jP P.vectors A.j) (jC P A) (f7 P A aw) a
  change e.symm (gX P.vectors A.j a)=((e.symm a).1,!(e.symm a).2) at he
  change c ((h,(e.symm (gX P.vectors A.j a)).1),(e.symm (gX P.vectors A.j a)).2)=
   1-c ((h,(e.symm a).1),(e.symm a).2)
  rw [he];exact o h (e.symm a).1 (e.symm a).2
 have O (h) (a:bT P.vectors A.j):
   ∃z:Fd,ac h a= -(∑ k,(bD P.vectors A.j a k:zP)*aK h k)+z:=by
  obtain ⟨⟨b,s⟩,rfl⟩:=e.surjective a
  have he:ac h (e (b,s))=c ((h,b),s):=by
   change c ((h,(e.symm (e (b,s))).1),(e.symm (e (b,s))).2)=_;rw [Equiv.symm_apply_apply]
  rw [he];obtain ⟨z,hz⟩:=aa h b;cases s
  ·
   refine ⟨1-z,?_⟩;rw [aS];rw [show e (b,false)=gX P.vectors A.j b.val from rfl]
   simp only [
    gW,aav,abB,neg_mul,abC,aaO]
   push_cast;linarith only [hz]
  ·
   exact ⟨z,hz⟩
 choose z hz using O
 refine ⟨H,hH,aK,ac,z,?_,?_,J,hz⟩
 ·
  intro h a
  have hi:=t (u (h,a))
  change 0< ac h a-P.bR A.j (e.symm a).1.val/(2*(H:zP))/\
   ac h a+P.bR A.j (e.symm a).1.val/(2*(H:zP))< 1 at hi
  simpa only [eR] using hi
 ·
  intro v w af
  have hd:=bG (u.injective.ne af)
  change VZ
   (Icc (ac v.1 v.2-P.bR A.j (e.symm v.2).1.val/(2*(H:zP)))
    (ac v.1 v.2+P.bR A.j (e.symm v.2).1.val/(2*(H:zP))))
   (Icc (ac w.1 w.2-P.bR A.j (e.symm w.2).1.val/(2*(H:zP)))
    (ac w.1 w.2+P.bR A.j (e.symm w.2).1.val/(2*(H:zP)))) at hd
  simpa only [eR] using hd
end aR.Boxes
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
lemma Bq {r:zP} (hr:0<=r) (z U V:S8):
  ‖(r:S8)*(z*U)-(r:S8)*(z*V)‖=‖z‖*(r*‖U-V‖):=by
 rw [<-abJ,<-abJ,Gq,Gq,VN,SK,VK hr];ring
theorem wM {S:zP ≃o zP} {χ d0 Q G G1:zP->zP}
  {a b η σ ae C D ac:zP} {coeff:S8}
  (bE:0< η) (ba:2*η<=b-a) (aI:0< σ) (ak:ae ≠ 0)
  (hC:0<=C) (hD:0<=D)
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,UO Q (S x) x)
  (bo:∀x,UO χ (d0 x) x)
  (b0:∀x,σ<=χ x/\χ x<=1) (hχ1bound:∀x, |d0 x| <=C)
  (hG:∀x,UO G (G1 x) x) (gi:Continuous G1)
  (hGbound:∀x, |G x| <=1) (hG1bound:∀x, |G1 x| <=D)
  (aN:∀t∈Icc a b,t<=a+η\/b-η<=t->G (aW.inverse S ae ac t)=0)
  (hrange:∀x,G x ≠ 0->∃t∈Icc a b,aW.inverse S ae ac t=x)
  (hcoeff:‖coeff‖/xG |ae| <=2) {ε:zP} (de:0< ε):
  ∀ᶠ N:UZ in atTop,∀x:zP,
   ‖(xG (N:zP):S8)*
    (∫ t in a..b,dG coeff ae*(G (aW.inverse S ae ac t):S8)*
     character ((N:zP)*(aW.phase S Q ae ac t-x*t))) -
    coeff*((G x*χ x:zP):S8)*character ((N:zP)*(-x*ac+ae*Q x))‖<=ε:=by
 let X:=aW.inverse S ae ac
 let O:=aW.phase S Q ae ac
 let q:=aW.second S χ ae ac
 let q1:=aW.third S χ d0 ae ac
 let f:zP->S8:=λ t=>(G (X t):S8)
 let f1:zP->S8:=λ t=>((G1 (X t)*q t:zP):S8)
 let J:zP:=2*RJ
 let L:zP:=D/(|ae| *σ^2)
 let K:zP:=2*C/(ae^2*σ^5)
 have gH:0< J:=by dsimp [J]; positivity
 have c4:0< |ae| :=abs_pos.mpr ak
 have bn (x:zP):χ x ≠ 0:=(aI.trans_le (b0 x).1).ne'
 have hX (t:zP):UO X (q t) t:=aW.jz hS bn ak ac t
 have ik (t:zP):UO O (X t) t:=aW.lD hS hQ bn ak ac t
 have hq (t:zP):UO q (q1 t) t:=aW.C9 hS bo bn ak ac t
 have ex:Continuous q:=continuous_iff_continuousAt.mpr (λ t=>(hq t).continuousAt)
 have ai:Continuous X:=aW.iJ S ae ac
 have hf (t:zP):UO f (f1 t) t:=((hG _).comp t (hX t)).ofReal_comp
 have cX:Continuous f1:=Complex.continuous_ofReal.comp ((gi.comp ai).mul ex)
 have bH (t:zP):‖f t‖<=1:=by
  simpa only [f,VN,SK] using hGbound (X t)
 have bj (t:zP):‖f1 t‖<=L:=by
  dsimp only [f1];rw [VN,SK,Wt]
  calc
   _<=D*(1/(|ae| *σ^2)):=Zn (hG1bound _)
    (aW.lG (S:=S) aI ak b0 ac t).2 (XC _) hD
   _=_:=by dsimp [L]; ring
 have cS (t:zP): |J*q1 t| <=J*K:=by
  rw [Wt,KO gH]
  exact EH
   (aW.SN (S:=S) aI ak hC (λ x=>(b0 x).1) hχ1bound ac t) gH.le
 have aH:(∀t∈Icc a b,J*(1/|ae|)<=J*q t)\/
   (∀t∈Icc a b,J*q t<= -(J*(1/|ae|))):=by
  rcases aW.R9 (S:=S) aI ak b0 ac with aQ | aS
  ·
   exact Or.inl (λ t _=>EH (aQ t) gH.le)
  ·
   exact Or.inr (λ t _=>by simpa only [ac6] using EH (aS t) gH.le)
 have hs:=Stationary.wL
  (φ:=λ t=>J*O t) (p:=λ t=>J*X t)
  (q:=λ t=>J*q t) (q1:=λ t=>J*q1 t) (f:=f) (f1:=f1)
  (M:=1) (L:=L) (K:=J*K) (μ:=J*(1/|ae|))
  bE ba (by positivity) (by norm_num) (by dsimp [L]; positivity) (by dsimp [K]; positivity)
  (λ t _=>((ik t).const_mul J).hasDerivWithinAt)
  (λ t _=>((hX t).const_mul J).hasDerivWithinAt)
  (λ t _=>((hq t).const_mul J).hasDerivWithinAt)
  (λ t _=>(hf t).hasDerivWithinAt) cX.continuousOn
  (λ t _=>bH t) (λ t _=>bj t) (λ t _=>cS t) aH
  (λ t ht hz=>by dsimp [f,X]; rw [aN t ht hz,XM])
  (show 0< ε/2 by positivity)
 have ea (N:UZ) (x t:zP):
   aP.phase ((N:zP)*(J*O t-(J*x)*t))=character ((N:zP)*(O t-x*t)):=by
  rw [character];congr 1;dsimp [J];ring
 have fr:‖dG coeff ae‖<=2:=by rw [B6]; exact hcoeff
 filter_upwards [hs,eventually_ge_atTop (1:UZ)] with N hN hN₁
 intro x
 have hn:0< (N:zP):=by exact_mod_cast (XB XG hN₁)
 let I:S8:=∫ t in a..b,f t*character ((N:zP)*(O t-x*t))
 have hi:(∫ t in a..b,dG coeff ae*(G (X t):S8)*character ((N:zP)*(O t-x*t)))=
   dG coeff ae*I:=by
  dsimp [I,f];simp only [Wr,Xc]
 change ‖(xG (N:zP):S8)*
  (∫ t in a..b,dG coeff ae*(G (X t):S8)*character ((N:zP)*(O t-x*t))) -
  coeff*((G x*χ x:zP):S8)*character ((N:zP)*(-x*ac+ae*Q x))‖<=ε
 rw [hi]
 by_cases ed:∃c∈Icc a b,X c=x
 ·
  obtain ⟨c,hc,bN⟩:=ed
  have dr:=hN.1 (J*x) c hc (by rw [bN])
  simp_rw [ea] at dr
  have bq:(N:zP)*(J*q c)=2*RJ*(N:zP)*q c:=by dsimp [J]; ring
  rw [bq] at dr
  let W:S8:=f c*(character ((N:zP)*(O c-x*c))*
   Quadratic.cE (2*RJ*(N:zP)*q c))
  change xG (N:zP)*‖I-W‖<=ε/2 at dr
  have al:c=aW.transfer S ae ac x:=by
   have h:=aW.vH S ak ac c
   change aW.transfer S ae ac (X c)=c at h;rw [bN] at h;exact h.symm
  have c3:f c=(G x:S8):=by dsimp [f]; rw [bN]
  have eH:(xG (N:zP):S8)*(dG coeff ae*W)=
    coeff*((G x*χ x:zP):S8)*character ((N:zP)*(-x*ac+ae*Q x)):=by
   dsimp only [W];rw [c3,al]
   simpa only [O,q,Wr] using Ld S Q χ hn ak coeff (G x) ac x
    (aI.trans_le (b0 x).1)
  rw [<-eH,Bq (XE _)]
  calc
   _<=2*(ε/2):=Zn fr dr (by positivity) (by norm_num)
   _=ε:=by ring
 ·
  have eV:¬∃c∈Icc a b,J*X c=J*x:=by
   rintro ⟨c,hc,he⟩;exact ed ⟨c,hc,acv gH.ne' he⟩
  have dr:=hN.2 (J*x) eV
  simp_rw [ea] at dr;change xG (N:zP)*‖I‖<=ε/2 at dr
  have am:G x=0:=by
   by_contra h
   exact ed (hrange x h)
  rw [am,zero_mul,XM,mul_zero,zero_mul,abr]
  have ab:‖(xG (N:zP):S8)*(dG coeff ae*I)‖=
    ‖dG coeff ae‖*(xG (N:zP)*‖I‖):=by
   simpa only [mul_zero,abr] using Bq (XE (N:zP)) (dG coeff ae) I 0
  rw [ab]
  calc
   _<=2*(ε/2):=Zn fr dr (by positivity) (by norm_num)
   _=ε:=by ring
end aR.aF
open MeasureTheory Set
open scoped Interval Topology
namespace aR.dM
noncomputable def value (σ w t:zP):zP:=σ+(1-σ)*cQ.value w t
noncomputable def first (σ w t:zP):zP:=(1-σ)*cQ.first w t
lemma hasDerivAt_value (σ w t:zP):UO (value σ w) (first σ w t) t:=by
 simpa only [value,first] using! ((cQ.hasDerivAt_value w t).const_mul (1-σ)).const_add σ
lemma continuous_value (σ w:zP):Continuous (value σ w):=
 continuous_const.add (continuous_const.mul (cQ.continuous_value w))
lemma continuous_first (σ w:zP):Continuous (first σ w):=
 continuous_const.mul (cQ.continuous_first w)
lemma value_bounds {σ w:zP} (_hσ:0<=σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (t:zP):σ<=value σ w t/\value σ w t<=1:=by
 obtain ⟨J,o⟩:=cQ.value_bounds hw ad t
 have hp:=U4 (sub_nonneg.mpr al) J
 have O:=EH o (sub_nonneg.mpr al)
 dsimp [value]
 constructor<;>nlinarith
lemma Nl {σ w t:zP} (hw:0< w) (ad:w<=1/8)
  (ht:t<= -1/2+w):value σ w t=σ:=by
 simp only [value,cQ.g9 hw ad ht,mul_zero,aaI]
lemma La {σ w t:zP} (hw:0< w) (ad:w<=1/8)
  (ht:1/2-w<=t):value σ w t=σ:=by
 simp only [value,cQ.gO hw ad ht,mul_zero,aaI]
lemma first_bound {σ w C:zP} (aI:0<=σ) (al:σ<=1) (hC:0<=C)
  (hw:0< w) (cc:∀x, |Zw SI x| <=C) (t:zP):
  |first σ w t| <=2*C/w:=by
 rw [first,Wt,VK (sub_nonneg.mpr al)]
 calc
  _<=(1-σ)*(2*C/w):=EH (cQ.first_bound hw cc t)
   (sub_nonneg.mpr al)
  _<=1*(2*C/w):=sW (by linarith) (by positivity)
  _=_:=Zd _
lemma energy_lower_bound {σ w:zP} (aI:0<=σ) (_hσ₁:σ<=1)
  (hw:0< w) (ad:w<=1/8):
  1-4*w<=∫ t in (-1/2:zP)..(1/2),(value σ w t)^2:=by
 have o (t:zP):cQ.value w t<=value σ w t:=by
  have h:=U4 aI (sub_nonneg.mpr (cQ.value_bounds hw ad t).2)
  dsimp [value];nlinarith
 have h:=Zl (μ:=volume) (by norm_num:(-1/2:zP)<=1/2)
  ((cQ.continuous_value w).pow 2 |>.intervalIntegrable (-1/2) (1/2))
  ((continuous_value σ w).pow 2 |>.intervalIntegrable (-1/2) (1/2))
  (λ t _=>Yc (cQ.value_bounds hw ad t).1 (o t) 2)
 exact (cQ.energy_lower_bound hw ad).trans h
noncomputable def scaled (σ w af aa t:zP):zP:=value σ w ((t-aa)/af)
noncomputable def j3 (σ w af aa t:zP):zP:=first σ w ((t-aa)/af)/af
lemma Da (σ w af aa t:zP):
  UO (scaled σ w af aa) (j3 σ w af aa t) t:=by
 have h:=(hasDerivAt_value σ w ((t-aa)/af)).comp t
  (((Wz t).sub_const aa).div_const af)
 exact h.congr_deriv (by dsimp [j3]; ring)
lemma sK (σ w af aa:zP):Continuous (scaled σ w af aa):=
 (continuous_value σ w).comp ((continuous_id.sub Y6).div_const af)
lemma IU (σ w af aa:zP):Continuous (j3 σ w af aa):=
 ((continuous_first σ w).comp ((continuous_id.sub Y6).div_const af)).div_const af
lemma k5 {σ w:zP} (aI:0<=σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (af aa t:zP):
  σ<=scaled σ w af aa t/\scaled σ w af aa t<=1:=
 value_bounds aI al hw ad _
lemma Lg {σ w af aa t:zP} (ai:0< af)
  (hw:0< w) (ad:w<=1/8) (ht:t<=aa-af/2+w*af):
  scaled σ w af aa t=σ:=by
 apply Nl hw ad;apply (k4 ai).mpr;nlinarith
lemma JM {σ w af aa t:zP} (ai:0< af)
  (hw:0< w) (ad:w<=1/8) (ht:aa+af/2-w*af<=t):
  scaled σ w af aa t=σ:=by
 apply La hw ad;apply (XF ai).mpr;nlinarith
lemma V9 {σ w af aa:zP} (ai:0< af):
  (∫ t in (aa-af/2)..(aa+af/2),(scaled σ w af aa t)^2)=
   af*(∫ t in (-1/2:zP)..(1/2),(value σ w t)^2):=by
 have h:=acS (f:=λ t=>(value σ w t)^2)
  (a:=aa-af/2) (b:=aa+af/2) (one_div_ne_zero ai.ne') (aa/af)
 have J:(1/af)*(aa-af/2)-aa/af= -1/2:=by field_simp; ring
 have o:(1/af)*(aa+af/2)-aa/af=1/2:=by field_simp; ring
 rw [J,o] at h
 have he (t:zP):(t-aa)/af=(1/af)*t-aa/af:=by ring
 simpa only [scaled,he,ace,inv_inv,Zb] using h
lemma Ck {σ w af aa:zP} (aI:0<=σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (ai:0< af):
  af*(1-4*w)<=∫ t in (aa-af/2)..(aa+af/2),(scaled σ w af aa t)^2:=by
 rw [V9 ai];exact EH (energy_lower_bound aI al hw ad) ai.le
end aR.dM
open MeasureTheory Set
open scoped Interval Topology
namespace aR.dM
noncomputable def inner (w af aa x:zP):zP:=
 cQ.value (w/4) ((x-aa)/af)
noncomputable def q7 (w af aa x:zP):zP:=
 cQ.first (w/4) ((x-aa)/af)/af
lemma Fz (w af aa x:zP):
  UO (inner w af aa) (q7 w af aa x) x:=by
 have h:=(cQ.hasDerivAt_value (w/4) ((x-aa)/af)).comp x
  (((Wz x).sub_const aa).div_const af)
 exact h.congr_deriv (by dsimp [q7]; ring)
lemma continuous_inner (w af aa:zP):Continuous (inner w af aa):=
 (cQ.continuous_value _).comp ((continuous_id.sub Y6).div_const af)
lemma tZ (w af aa:zP):Continuous (q7 w af aa):=
 ((cQ.continuous_first _).comp ((continuous_id.sub Y6).div_const af)).div_const af
lemma z7 {w:zP} (hw:0< w) (ad:w<=1/8) (af aa x:zP):
  0<=inner w af aa x/\inner w af aa x<=1:=
 cQ.value_bounds (by positivity) (by linarith) _
lemma Qd {w af aa x:zP} (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (hx:x<=aa-af/2+w*af/4\/aa+af/2-w*af/4<=x):
  inner w af aa x=0:=by
 rcases hx with hl | hr
 ·
  apply cQ.g9 (by positivity) (by linarith)
  apply (k4 ai).mpr;nlinarith
 ·
  apply cQ.gO (by positivity) (by linarith)
  apply (XF ai).mpr;nlinarith
lemma Yj {w af aa x:zP} (hw:0< w) (ai:0< af)
  (hx:x∈Icc (aa-af/2+w*af/2) (aa+af/2-w*af/2)):
  inner w af aa x=1:=by
 apply cQ.Sm (by positivity)
 constructor
 ·
  apply (XF ai).mpr;nlinarith [hx.1]
 ·
  apply (k4 ai).mpr;nlinarith [hx.2]
lemma Eb {w af aa x:zP} (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (hx:inner w af aa x ≠ 0):x∈Icc (aa-af/2) (aa+af/2):=by
 have hp:0< w*af/4:=by positivity
 constructor
 ·
  by_contra h
  exact hx (Qd hw ad ai (Or.inl (by linarith)))
 ·
  by_contra h
  exact hx (Qd hw ad ai (Or.inr (by linarith)))
lemma RQ {w af C:zP} (hw:0< w) (ai:0< af)
  (hC:∀x, |Zw SI x| <=C) (aa x:zP):
  |q7 w af aa x| <=8*C/(w*af):=by
 rw [q7,aaQ,KO ai]
 have h:=S7 (cQ.first_bound (show 0< w/4 by positivity) hC
  ((x-aa)/af)) ai.le
 exact h.trans_eq (by field_simp; ring)
lemma C7 {σ w af C:zP} (aI:0<=σ) (al:σ<=1)
  (hw:0< w) (ai:0< af) (bl:0<=C)
  (hC:∀x, |Zw SI x| <=C) (aa x:zP):
  |j3 σ w af aa x| <=2*C/(w*af):=by
 rw [j3,aaQ,KO ai]
 have h:=S7 (first_bound aI al bl hw hC ((x-aa)/af)) ai.le
 exact h.trans_eq (by rw [div_div])
lemma QY {w x:zP} (hw:0< w) (ad:w<=1/8):
  (x<=0->0<=cQ.first w x)/\(0<=x->cQ.first w x<=0):=by
 have o (y:zP):0<=Zw SI y:=Real.smoothTransition.monotone.deriv_nonneg
 constructor
 ·
  intro t
  rw [cQ.first,cQ.n6
   (show (x-1/2+2*w)/w< 0 from div_neg_of_neg_of_pos (by linarith) hw),abr]
  exact Zy (o _) hw.le
 ·
  intro t
  rw [cQ.first,cQ.nL
   (show 1< (x+1/2-w)/w by apply (abK hw).mpr; linarith),abn]
  exact Ze (neg_nonpos.mpr (o _)) hw.le
lemma Jv {w af aa x:zP} (hw:0< w) (ad:w<=1/8) (ai:0< af):
  (x<=aa->0<=q7 w af aa x)/\
   (aa<=x->q7 w af aa x<=0):=by
 obtain ⟨t,o⟩:=QY (show 0< w/4 by positivity)
  (show w/4<=1/8 by linarith) (x:=(x-aa)/af)
 constructor
 ·
  intro J
  exact Zy (t (Ze (by linarith) ai.le)) ai.le
 ·
  intro J
  exact Ze (o (Zy (by linarith) ai.le)) ai.le
end aR.dM
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
noncomputable def d9 (S:zP ≃o zP) (ae ac u v:zP):zP:=
 min (transfer S ae ac u) (transfer S ae ac v)
noncomputable def dO (S:zP ≃o zP) (ae ac u v:zP):zP:=
 max (transfer S ae ac u) (transfer S ae ac v)
lemma zo (S:zP ≃o zP) (ae ac:zP):Continuous (transfer S ae ac):=
 continuous_const.sub (continuous_const.mul S.continuous)
lemma B5 (S:zP ≃o zP) (ae ac:zP) {u v:zP} (huv:u<=v):
  transfer S ae ac '' Icc u v=Icc (d9 S ae ac u v) (dO S ae ac u v):=by
 change transfer S ae ac '' Icc u v=uIcc (transfer S ae ac u) (transfer S ae ac v);rw [<-uIcc_of_le huv];rcases aa6 0 ae with hl | hl
 ·
  apply (zo S ae ac).continuousOn.image_uIcc_of_antitoneOn;intro x _ y _ t;exact sub_le_sub_left (EH (S.monotone t) hl) ac
 ·
  apply (zo S ae ac).continuousOn.image_uIcc_of_monotoneOn;intro x _ y _ t;exact sub_le_sub_left (mul_le_mul_of_nonpos_left (S.monotone t) hl) ac
lemma oI (S:zP ≃o zP) {ae:zP} (ak:ae ≠ 0) (ac:zP)
  {u v t:zP} (huv:u<=v):
  inverse S ae ac t∈Icc u v↔t∈Icc (d9 S ae ac u v) (dO S ae ac u v):=by
 constructor
 ·
  intro J
  have h:=mem_image_of_mem (transfer S ae ac) J
  rwa [vH S ak,B5 S ae ac huv] at h
 ·
  intro J;rw [<-B5 S ae ac huv] at J;obtain ⟨x,O,rfl⟩:=J;simpa only [j4 S ak] using O
lemma Qc (S:zP ≃o zP) (ae ac:zP) {u v:zP} (huv:u<=v):
  dO S ae ac u v-d9 S ae ac u v= |ae| *(S v-S u):=by
 rw [dO,d9,max_sub_min_eq_abs];exact Tk S ae ac huv
lemma QC {S:zP ≃o zP} {χ:zP->zP} {σ ae:zP}
  (aI:0< σ) (ak:ae ≠ 0)
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (bo:∀x,σ<=χ x/\χ x<=1) (ac t s:zP):
  |inverse S ae ac t-inverse S ae ac s| <=
   (1/(|ae| *σ^2))*|t-s| :=by
 apply convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ x _=>(jz hS
   (λ x=>(aI.trans_le (bo x).1).ne') ak ac x).hasDerivWithinAt)
  (λ x _=>?_) (mem_univ s) (mem_univ t)
 simpa only [SK] using (lG (S:=S) aI ak bo ac x).2
lemma Kp (S:zP ≃o zP) {ae:zP} (ak:ae ≠ 0) (ac u v:zP):
  (inverse S ae ac (d9 S ae ac u v)=u\/
   inverse S ae ac (d9 S ae ac u v)=v)/\
  (inverse S ae ac (dO S ae ac u v)=u\/
   inverse S ae ac (dO S ae ac u v)=v):=by
 rcases aa6 (transfer S ae ac u) (transfer S ae ac v) with h | h
 ·
  simp only [d9,dO,min_eq_left h,max_eq_right h,j4 S ak,eq_self,true_or,or_true,and_self]
 ·
  simp only [d9,dO,min_eq_right h,max_eq_left h,j4 S ak,eq_self,true_or,or_true,and_self]
lemma Ip {S:zP ≃o zP} {χ G:zP->zP} {σ ae u v gap:zP}
  (aI:0< σ) (ak:ae ≠ 0) (_hgap:0<=gap)
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (bo:∀x,σ<=χ x/\χ x<=1)
  (hG:∀x,x<=u+gap\/v-gap<=x->G x=0) (ac t:zP)
  (ht:t∈Icc (d9 S ae ac u v) (dO S ae ac u v))
  (cr:t<=d9 S ae ac u v+|ae| *σ^2*gap\/
   dO S ae ac u v-|ae| *σ^2*gap<=t):G (inverse S ae ac t)=0:=by
 have J (s:zP) (hs: |t-s| <= |ae| *σ^2*gap)
   (he:inverse S ae ac s=u\/inverse S ae ac s=v):
   G (inverse S ae ac t)=0:=by
  have h:=(QC aI ak hS bo ac t s).trans
   (EH hs (by positivity))
  have bq:(1/(|ae| *σ^2))*(|ae| *σ^2*gap)=gap:=by
   field_simp [abs_ne_zero.mpr ak,aI.ne']
  rw [bq] at h
  rcases he with he | he<;>rw [he] at h
  ·
   exact hG _ (Or.inl (by linarith [(abs_le.mp h).2]))
  ·
   exact hG _ (Or.inr (by linarith [(abs_le.mp h).1]))
 obtain ⟨hl,O⟩:=Kp S ak ac u v;rcases cr with cr | cr
 ·
  exact J _ (by rw [VK (sub_nonneg.mpr ht.1)]; linarith) hl
 ·
  exact J _ (by rw [aaJ (sub_nonpos.mpr ht.2)]; linarith) O
lemma oH (S:zP ≃o zP) (ae ac R x:zP):
  transfer S (-ae) (R-ac) x=R-transfer S ae ac x:=by
 unfold transfer
 ring
lemma Jt (S:zP ≃o zP) (ae ac R t:zP):
  inverse S (-ae) (R-ac) (R-t)=inverse S ae ac t:=by
 unfold inverse
 congr 1;ring
lemma Wg (S:zP ≃o zP) (Q:zP->zP) (ae ac R t:zP):
  phase S Q (-ae) (R-ac) (R-t)= -phase S Q ae ac t:=by
 unfold phase
 rw [Jt];ring
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
theorem r5 {S:zP ≃o zP} {Q χ G G1:zP->zP}
  {ae σ N u v:zP} (ak:ae ≠ 0) (aI:0< σ) (hN:0< N) (huv:u<=v)
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,UO Q (S x) x) (bo:∀x,χ x ≠ 0)
  (hG:∀x,UO G (G1 x) x) (gi:Continuous G1)
  (fE:∀x,0<=G x/\G x<=1) (hsigma:∀x∈Icc u v,χ x=σ)
  (bc:(∀x∈Icc u v,0<=G1 x)\/(∀x∈Icc u v,G1 x<=0))
  (ac k:zP) (coeff:S8):
  xG N*‖∫ t in (transfer S ae ac u)..(transfer S ae ac v),
   dG coeff ae*((1-G (inverse S ae ac t):zP):S8)*
    character (N*phase S Q ae ac t-k*t)‖<=12*‖coeff‖*σ:=by
 let a:=d9 S ae ac u v
 let b:=dO S ae ac u v
 let X:=inverse S ae ac
 let Λ:= -(ae*σ^2)⁻¹
 have O {t:zP} (J:t∈Icc a b):X t∈Icc u v:=
  (oI S ak ac huv).mpr J
 have hX {t:zP} (J:t∈Icc a b):UO X Λ t:=by
  have h:=jz hS bo ak ac t
  have he:χ (inverse S ae ac t)=σ:=hsigma _ (O J)
  simpa only [second,he] using h
 have hg {t:zP} (J:t∈Icc a b):
   UO (λ t=>1-G (X t)) (-(G1 (X t))*Λ) t:=by
  have h:=(Y5 t (1:zP)).sub ((hG _).comp t (hX J))
  exact h.congr_deriv (by ring)
 have e0:(∀t∈Icc a b,0<= -(G1 (X t))*Λ)\/
   (∀t∈Icc a b, -(G1 (X t))*Λ<=0):=by
  rcases bc with hp | hn<;>rcases aa6 0 Λ with bd | bd
  ·
   exact Or.inr (λ t J=>abE (neg_nonpos.mpr (hp _ (O J))) bd)
  ·
   exact Or.inl (λ t J=>mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp _ (O J))) bd)
  ·
   exact Or.inl (λ t J=>U4 (neg_nonneg.mpr (hn _ (O J))) bd)
  ·
   exact Or.inr (λ t J=>mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (hn _ (O J))) bd)
 have h:=N4 (show a<=b from min_le_max) hN ak aI
  (λ t _=>(lD hS hQ bo ak ac t).hasDerivWithinAt)
  (λ t J=>(hX J).hasDerivWithinAt) (λ t J=>(hg J).hasDerivWithinAt)
  (((gi.comp (iJ S ae ac)).neg.mul Y6).continuousOn)
  (λ t _=>abs_le.mpr ⟨by linarith [(fE (X t)).2],by linarith [(fE (X t)).1]⟩)
  e0 coeff (k:=k)
 simpa only [a,b,d9,dO,acR] using h
theorem DU {S:zP ≃o zP} {Q χ G G1:zP->zP}
  {ae σ N u e f v:zP} (ak:ae ≠ 0) (aI:0< σ) (hN:0< N)
  (eg:u<=e) (fR:e<=f) (hfv:f<=v)
  (hS:∀x,UO (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,UO Q (S x) x) (bo:∀x,χ x ≠ 0)
  (hG:∀x,UO G (G1 x) x) (gi:Continuous G1)
  (fE:∀x,0<=G x/\G x<=1) (hGone:∀x∈Icc e f,G x=1)
  (hσl:∀x∈Icc u e,χ x=σ) (hσr:∀x∈Icc f v,χ x=σ)
  (hGl:∀x∈Icc u e,0<=G1 x) (hGr:∀x∈Icc f v,G1 x<=0)
  (ac k:zP) (coeff:S8):
  xG N*‖∫ t in (d9 S ae ac u v)..(dO S ae ac u v),
   dG coeff ae*((1-G (inverse S ae ac t):zP):S8)*
    character (N*phase S Q ae ac t-k*t)‖<=24*‖coeff‖*σ:=by
 let T:=transfer S ae ac
 let X:=inverse S ae ac
 let F:zP->S8:=λ t=>dG coeff ae*((1-G (X t):zP):S8)*
  character (N*phase S Q ae ac t-k*t)
 have ia:Continuous G:=continuous_iff_continuousAt.mpr (λ x=>(hG x).continuousAt)
 have fH:Continuous (phase S Q ae ac):=
  continuous_iff_continuousAt.mpr (λ t=>(lD hS hQ bo ak ac t).continuousAt)
 have eZ:Continuous F:=by
  dsimp [F,character]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
   (continuous_const.sub (ia.comp (iJ S ae ac))))).mul
   (aP.continuous_phase.comp (continuous_const.mul
    ((continuous_const.mul fH).sub (continuous_const.mul ZI))))
 have hi (x y:zP):Xh F volume (T x) (T y):=eZ.intervalIntegrable _ _
 have b7:(∫ t in (T e)..(T f),F t)=0:=by
  calc
   _=∫ _ in (T e)..(T f),(0:S8):=Km (by
    intro t ht
    have hx:=(oI S ak ac fR).mpr ht
    dsimp [F,X]
    rw [hGone _ hx,abo,XM,mul_zero,zero_mul])
   _=0:=by simp
 have O:=S9 (hi u e) (hi e f)
 have J:=S9 (hi u f) (hi f v)
 rw [b7,aaI] at O;rw [<-O] at J
 have hl:=r5 ak aI hN eg hS hQ bo hG gi fE hσl
  (Or.inl hGl) ac k coeff
 have hr:=r5 ak aI hN hfv hS hQ bo hG gi fE hσr
  (Or.inr hGr) ac k coeff
 change xG N*‖∫ t in (min (T u) (T v))..(max (T u) (T v)),F t‖<=_;rw [acR,<-J]
 calc
  _<=xG N*(‖∫ t in (T u)..(T e),F t‖+‖∫ t in (T f)..(T v),F t‖):=
   EH (Yr _ _) (XE _)
  _=xG N*‖∫ t in (T u)..(T e),F t‖+xG N*‖∫ t in (T f)..(T v),F t‖:=by ring
  _<=12*‖coeff‖*σ+12*‖coeff‖*σ:=JH hl hr
  _=_:=by ring
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
structure Cell (σ w af aa:zP) where
 S:zP ≃o zP
 Q:zP->zP
 derivS:∀x,UO (λ y=>S y) ((dM.scaled σ w af aa x)^2) x
 derivQ:∀x,UO Q (S x) x
 difference:∀u v,S v-S u=∫ x in u..v,(dM.scaled σ w af aa x)^2
 bound:∀x, |S x| <= |x-aa|
noncomputable def cell {σ w:zP} (aI:0< σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (af aa:zP):Cell σ w af aa:=by
 let o:=dM.scaled σ w af aa
 have t:Continuous o:=dM.sK _ _ _ _
 have J:∀x,σ<=o x/\o x<=1:=dM.k5 aI.le al hw ad af aa
 let S:=z5 o aa σ aI t (λ x=>(J x).1)
 refine ⟨S,Jp o aa,?_,?_,?_,?_⟩
 ·
  exact EO aI t (λ x=>(J x).1) aa
 ·
  intro x;simpa only [S,lW] using Bc t aa x
 ·
  intro u v;simp only [S,lW];exact Wb t aa u v
 ·
  intro x;simp only [S,lW]
  exact RD (λ x=>abs_le.mpr ⟨by linarith [(J x).1],(J x).2⟩) aa x
lemma Xp {σ w af aa:zP} (D:Cell σ w af aa) (ai:0< af)
  (ae ac:zP):
  dO D.S ae ac (aa-af/2) (aa+af/2)-
   d9 D.S ae ac (aa-af/2) (aa+af/2)=
   |ae| *(∫ x in (aa-af/2)..(aa+af/2),(dM.scaled σ w af aa x)^2):=by
 rw [Qc D.S ae ac (by linarith),D.difference]
lemma Q7 {σ w af aa:zP} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (ae ac:zP):
  |ae| *(af*(1-4*w))<=dO D.S ae ac (aa-af/2) (aa+af/2)-
   d9 D.S ae ac (aa-af/2) (aa+af/2):=by
 rw [Xp D ai];exact EH (dM.Ck aI.le al hw ad ai) (XC _)
lemma Sh {σ w af aa ae:zP} (D:Cell σ w af aa)
  (ai:0< af) (ak:ae ≠ 0) (ac:zP) {t:zP}
  (ht:t∈Icc (d9 D.S ae ac (aa-af/2) (aa+af/2))
   (dO D.S ae ac (aa-af/2) (aa+af/2))):
  |t-ac| <= |ae| *(af/2):=by
 have o:=(oI D.S ak ac (show aa-af/2<=aa+af/2 by linarith)).mpr ht
 have J: |D.S (inverse D.S ae ac t)| <=af/2:=
  (D.bound _).trans (abs_le.mpr ⟨by linarith [o.1],by linarith [o.2]⟩)
 calc
  |t-ac| = |ae| * |D.S (inverse D.S ae ac t)| :=by
   nth_rw 1 [<-vH D.S ak ac t]
   simp only [transfer];rw [sub_sub_cancel_left,aas,Wt]
  _<=_:=EH J (XC _)
lemma Oe {σ w af aa ae:zP} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:zP):
  ∃η:zP,0< η/\
   2*η<=dO D.S ae ac (aa-af/2) (aa+af/2)-
    d9 D.S ae ac (aa-af/2) (aa+af/2)/\
   ∀t∈Icc (d9 D.S ae ac (aa-af/2) (aa+af/2))
    (dO D.S ae ac (aa-af/2) (aa+af/2)),
    t<=d9 D.S ae ac (aa-af/2) (aa+af/2)+η\/
     dO D.S ae ac (aa-af/2) (aa+af/2)-η<=t->
    dM.inner w af aa (inverse D.S ae ac t)=0:=by
 let η:= |ae| *σ^2*(w*af/4)
 have o:=dM.k5 aI.le al hw ad af aa
 have J:σ^2*af<=D.S (aa+af/2)-D.S (aa-af/2):=by
  have h:=Stationary.iQ
   (λ t _=>(D.derivS t).hasDerivWithinAt)
   ((dM.sK σ w af aa).pow 2).continuousOn
   (λ t _=>Yc aI.le (o t).1 2)
   (show aa-af/2∈Icc (aa-af/2) (aa+af/2) by constructor<;>linarith)
   (show aa+af/2∈Icc (aa-af/2) (aa+af/2) by constructor<;>linarith)
   (show aa-af/2<=aa+af/2 by linarith)
  have he:(aa+af/2)-(aa-af/2)=af:=by ring
  simpa only [he] using h
 refine ⟨η,by dsimp [η]; positivity,?_,?_⟩
 ·
  rw [Qc D.S ae ac (by linarith)]
  calc
   2*η=(|ae| *σ^2*af)*(w/2):=by dsimp [η]; ring
   _<=(|ae| *σ^2*af)*1:=EH (by linarith) (by positivity)
   _<= |ae| *(D.S (aa+af/2)-D.S (aa-af/2)):=by
    simpa only [Yp,Wr] using EH J (XC ae)
 ·
  intro t O cr
  exact Ip aI ak (show 0<=w*af/4 by positivity) D.derivS o
   (λ x hx=>dM.Qd hw ad ai hx) ac t O cr
theorem DQ {σ w af aa ae:zP} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:zP) (coeff:S8)
  (hc:‖coeff‖/xG |ae| <=2) {ε:zP} (de:0< ε):
  ∀ᶠ N:UZ in atTop,∀x:zP,
   ‖(xG (N:zP):S8)*
    (∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
     (dO D.S ae ac (aa-af/2) (aa+af/2)),
     dG coeff ae*(dM.inner w af aa (inverse D.S ae ac t):S8)*
      character ((N:zP)*(phase D.S D.Q ae ac t-x*t))) -
    coeff*((dM.inner w af aa x*dM.scaled σ w af aa x:zP):S8)*
     character ((N:zP)*(-x*ac+ae*D.Q x))‖<=ε:=by
 obtain ⟨C,O,o,_⟩:=cQ.g8;obtain ⟨η,bE,ba,J⟩:=Oe D aI al hw ad ai ak ac
 apply wM bE ba aI ak
  (by positivity:0<=2*C/(w*af)) (by positivity:0<=8*C/(w*af))
  D.derivS D.derivQ (dM.Da σ w af aa)
  (dM.k5 aI.le al hw ad af aa)
  (dM.C7 aI.le al hw ai O.le o aa)
  (dM.Fz w af aa) (dM.tZ w af aa)
  (λ x=>abs_le.mpr ⟨by linarith [(dM.z7 hw ad af aa x).1],
   (dM.z7 hw ad af aa x).2⟩)
  (dM.RQ hw ai o aa) J ?_ hc de
 intro x hx;refine ⟨transfer D.S ae ac x,?_,j4 D.S ak ac x⟩
 rw [<-B5 D.S ae ac (show aa-af/2<=aa+af/2 by linarith)]
 exact mem_image_of_mem _ (dM.Eb hw ad ai hx)
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
theorem Oi {σ w af aa ae:zP} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) {N:zP} (hN:0< N)
  (ac k:zP) (coeff:S8):
  xG N*‖∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
   (dO D.S ae ac (aa-af/2) (aa+af/2)),
   dG coeff ae*((1-dM.inner w af aa (inverse D.S ae ac t):zP):S8)*
    character (N*phase D.S D.Q ae ac t-k*t)‖<=24*‖coeff‖*σ:=by
 have O:w*af<=af:=ZL ai.le (by linarith)
 have J:=dM.k5 aI.le al hw ad af aa
 apply DU (e:=aa-af/2+w*af/2) (f:=aa+af/2-w*af/2)
  ak aI hN (by linarith [Yo hw ai]) (by linarith) (by linarith [Yo hw ai])
  D.derivS D.derivQ (λ x=>(aI.trans_le (J x).1).ne')
  (dM.Fz w af aa) (dM.tZ w af aa)
  (dM.z7 hw ad af aa) (λ x o=>dM.Yj hw ai o)
 ·
  intro x o
  exact dM.Lg ai hw ad (by nlinarith [o.2,Yo hw ai])
 ·
  intro x o
  exact dM.JM ai hw ad (by nlinarith [o.1,Yo hw ai])
 ·
  intro x o
  exact (dM.Jv hw ad ai).1 (by linarith [o.2])
 ·
  intro x o
  exact (dM.Jv hw ad ai).2 (by linarith [o.1])
theorem L7 {σ w af aa ae:zP} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:zP) (coeff:S8)
  (hc:‖coeff‖/xG |ae| <=2) {ε:zP} (de:0< ε):
  ∀ᶠ N:UZ in atTop,∀x:zP,
   ‖(xG (N:zP):S8)*
    (∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
     (dO D.S ae ac (aa-af/2) (aa+af/2)),
     dG coeff ae*character ((N:zP)*(phase D.S D.Q ae ac t-x*t))) -
    coeff*((dM.inner w af aa x*dM.scaled σ w af aa x:zP):S8)*
     character ((N:zP)*(-x*ac+ae*D.Q x))‖<=ε+24*‖coeff‖*σ:=by
 have hs:=DQ D aI al hw ad ai ak ac coeff hc de
 have hb:=dM.k5 aI.le al hw ad af aa
 let X:=inverse D.S ae ac
 let o:=phase D.S D.Q ae ac
 let a:=d9 D.S ae ac (aa-af/2) (aa+af/2)
 let b:=dO D.S ae ac (aa-af/2) (aa+af/2)
 have fH:Continuous o:=continuous_iff_continuousAt.mpr (λ t=>
  (lD D.derivS D.derivQ (λ x=>(aI.trans_le (hb x).1).ne') ak ac t).continuousAt)
 have ia:Continuous (λ t=>dM.inner w af aa (X t)):=
  (dM.continuous_inner w af aa).comp (iJ D.S ae ac)
 filter_upwards [hs,eventually_ge_atTop (1:UZ)] with N c2 hN
 intro x
 have ca:0< (N:zP):=by exact_mod_cast (XB XG hN)
 let E:zP->S8:=λ t=>character ((N:zP)*(o t-x*t))
 let U:zP->S8:=λ t=>dG coeff ae*(dM.inner w af aa (X t):S8)*E t
 let V:zP->S8:=λ t=>dG coeff ae*((1-dM.inner w af aa (X t):zP):S8)*E t
 let Z:S8:=coeff*((dM.inner w af aa x*dM.scaled σ w af aa x:zP):S8)*
  character ((N:zP)*(-x*ac+ae*D.Q x))
 have fY:Continuous E:=aP.continuous_phase.comp (continuous_const.mul
  (continuous_const.mul (fH.sub (continuous_const.mul ZI))))
 have ag:Continuous U:=(continuous_const.mul (Complex.continuous_ofReal.comp ia)).mul fY
 have ab:Continuous V:=(continuous_const.mul
  (Complex.continuous_ofReal.comp (continuous_const.sub ia))).mul fY
 have he:(∫ t in a..b,dG coeff ae*E t)=(∫ t in a..b,U t)+(∫ t in a..b,V t):=by
  rw [<-Yy (ag.intervalIntegrable _ _) (ab.intervalIntegrable _ _)];apply Km;intro t _;dsimp [U,V];push_cast;ring
 have O:=Oi D aI al hw ad ai ak ca ac ((N:zP)*x) coeff
 have aL (t:zP):(N:zP)*o t-((N:zP)*x)*t=(N:zP)*(o t-x*t):=by ring
 change xG (N:zP)*‖∫ t in a..b,dG coeff ae*
  ((1-dM.inner w af aa (X t):zP):S8)*character ((N:zP)*o t-((N:zP)*x)*t)‖<=_ at O
 simp_rw [aL] at O;change xG (N:zP)*‖∫ t in a..b,V t‖<=24*‖coeff‖*σ at O
 have hn:‖(xG (N:zP):S8)*(∫ t in a..b,V t)‖<=24*‖coeff‖*σ:=by
  simpa only [Gq,VN,SK,VK (XE _)] using O
 have hi:‖(xG (N:zP):S8)*(∫ t in a..b,U t)-Z‖<=ε:=c2 x
 change ‖(xG (N:zP):S8)*(∫ t in a..b,dG coeff ae*E t)-Z‖<=_;rw [he,abT]
 have J:(xG (N:zP):S8)*(∫ t in a..b,U t)+
   (xG (N:zP):S8)*(∫ t in a..b,V t)-Z=
   ((xG (N:zP):S8)*(∫ t in a..b,U t)-Z)+
    (xG (N:zP):S8)*(∫ t in a..b,V t):=by ring
 rw [J];exact (Yr _ _).trans (JH hi hn)
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
noncomputable def jf {σ w af aa:zP} (D:Cell σ w af aa)
  (ae ac:zP) (coeff:S8) (N k:zP):S8:=
 ∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
  (dO D.S ae ac (aa-af/2) (aa+af/2)),
  dG coeff ae*character (N*phase D.S D.Q ae ac t-k*t)
variable {ι κ E:Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module zP E]
theorem KV {σ w af B:zP} (aa:κ->zP)
  (D:∀h,Cell σ w af (aa h)) (bu:ι->E→ₗ[zP] zP)
  (coeff:ι->S8) (aK:κ->E) (v:E) (ac:κ->ι->zP) (z:κ->ι->Fd)
  (aI:0<=σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (hB:0<=B) (hF:∀y,‖∑ a,coeff a*character (bu a y)‖<=B)
  (bi:∀h a,ac h a= -bu a (aK h)+z h a)
  (bg:∀h j,h ≠ j->VZ (Icc (aa h-af/2) (aa h+af/2))
   (Icc (aa j-af/2) (aa j+af/2))) (k:Fd) (N x:zP):
  ‖∑ h,∑ a,coeff a*((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:zP):S8)*
   character (-(k:zP)*ac h a+N*(bu a v)*(D h).Q x)‖<=B:=by
 classical
 let F (h:κ):S8:=∑ a,coeff a*
  ((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:zP):S8)*
   character (-(k:zP)*ac h a+N*(bu a v)*(D h).Q x)
 have O (h:κ) (t:dM.inner w af (aa h) x=0):F h=0:=by simp [F,t]
 by_cases o:∀h,dM.inner w af (aa h) x=0
 ·
  change ‖∑ h,F h‖<=B
  simp only [λ h=>O h (o h),aaM,norm_zero]
  exact hB
 ·
  push Not at o
  obtain ⟨h,t⟩:=o
  have hx:=dM.Eb hw ad ai t
  have dE (j:κ) (hj:j ≠ h):F j=0:=by
   apply O
   by_contra hn
   exact Set.disjoint_left.mp (bg j h hj) (dM.Eb hw ad ai hn) hx
  change ‖∑ j,F j‖<=B
  rw [Finset.sum_eq_single h (λ j _ hj=>dE j hj) (by simp)]
  have hG:=dM.z7 hw ad af (aa h) x
  have J:=dM.k5 aI al hw ad af (aa h) x
  exact Vw bu coeff (aK h) v (ac h) (z h) (bi h) hB
   (U4 hG.1 (aI.trans J.1))
   ((Zn hG.2 J.2 (aI.trans J.1) (by norm_num)).trans_eq (Zd 1)) hF k N _
theorem IQ {σ w af B:zP} (aa:κ->zP)
  (D:∀h,Cell σ w af (aa h)) (bu:ι->E→ₗ[zP] zP)
  (coeff:ι->S8) (aK:κ->E) (v:E) (ac:κ->ι->zP) (z:κ->ι->Fd)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (ak:∀a,bu a v ≠ 0) (hc:∀a,‖coeff a‖/xG |bu a v| <=2)
  (hB:0<=B) (hF:∀y,‖∑ a,coeff a*character (bu a y)‖<=B)
  (bi:∀h a,ac h a= -bu a (aK h)+z h a)
  (bg:∀h j,h ≠ j->VZ (Icc (aa h-af/2) (aa h+af/2))
   (Icc (aa j-af/2) (aa j+af/2))) {ε:zP} (de:0< ε):
  ∀ᶠ N:UZ in atTop,∀k:Fd,
   ‖(xG (N:zP):S8)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)‖<=
    B+ε+24*σ*(y9 κ:zP)*(∑ a,‖coeff a‖):=by
 classical
 let K:zP:=(y9 κ:zP)*(y9 ι:zP)
 let e:zP:=ε/(K+1)
 have hK:0<=K:=by dsimp [K]; positivity
 have he:0< e:=by dsimp [e]; positivity
 have dn:∀ᶠ N:UZ in atTop,∀h a,∀x:zP,
   ‖(xG (N:zP):S8)*
    (∫ t in (d9 (D h).S (bu a v) (ac h a) (aa h-af/2) (aa h+af/2))..
     (dO (D h).S (bu a v) (ac h a) (aa h-af/2) (aa h+af/2)),
     dG (coeff a) (bu a v)*character ((N:zP)*(phase (D h).S (D h).Q (bu a v) (ac h a) t-x*t))) -
    coeff a*((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:zP):S8)*
     character ((N:zP)*(-x*ac h a+(bu a v)*(D h).Q x))‖<=e+24*‖coeff a‖*σ:=
  eventually_all.mpr λ h=>eventually_all.mpr λ a=>
   L7 (D h) aI al hw ad ai (ak a) (ac h a) (coeff a) (hc a) he
 filter_upwards [dn,eventually_ge_atTop (1:UZ)] with N hN hN₁
 intro k
 have ca:(N:zP)≠ 0:=by exact_mod_cast (Nat.ne_of_gt (XB XG hN₁))
 let x:zP:=(k:zP)/(N:zP)
 let L (h:κ) (a:ι):S8:=coeff a*
  ((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:zP):S8)*
   character (-(k:zP)*ac h a+(N:zP)*(bu a v)*(D h).Q x)
 have aL (ψ t:zP):(N:zP)*(ψ-x*t)=(N:zP)*ψ-(k:zP)*t:=by
  dsimp [x];field_simp [ca]
 have eH (h:κ) (a:ι):(N:zP)*(-x*ac h a+(bu a v)*(D h).Q x)=
   -(k:zP)*ac h a+(N:zP)*(bu a v)*(D h).Q x:=by
  dsimp [x];field_simp [ca]
 have ds (h:κ) (a:ι):
   ‖(xG (N:zP):S8)*jf (D h) (bu a v) (ac h a) (coeff a) N k-L h a‖<=
    e+24*‖coeff a‖*σ:=by
  have J:=hN h a x
  simp_rw [aL] at J;rw [eH] at J;exact J
 have a2:‖(xG (N:zP):S8)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)-
   ∑ h,∑ a,L h a‖<=K*e+24*σ*(y9 κ:zP)*(∑ a,‖coeff a‖):=by
  have bq:(xG (N:zP):S8)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)-
    ∑ h,∑ a,L h a=∑ h,∑ a,
     ((xG (N:zP):S8)*jf (D h) (bu a v) (ac h a) (coeff a) N k-L h a):=by
   simp only [Nk,Ww]
  rw [bq]
  calc
   _<=∑ h,∑ a,‖(xG (N:zP):S8)*jf (D h) (bu a v) (ac h a) (coeff a) N k-L h a‖:=
    (acf _ _).trans (S6 (λ h _=>acf _ _))
   _<=∑ h:κ,∑ a:ι,(e+24*‖coeff a‖*σ):=
    S6 (λ h _=>S6 (λ a _=>ds h a))
   _=_:=by
    simp only [XL,Xg,Xm,Yd]
    simp_rw [show∀a,24*‖coeff a‖*σ=(24*σ)*‖coeff a‖ by intro a; ring]
    rw [<-Nk];dsimp [K];ring
 have o:‖∑ h,∑ a,L h a‖<=B:=
  KV aa D bu coeff aK v ac z aI.le al hw ad ai hB hF bi bg k N x
 have O:K*e<=ε:=by
  dsimp [e];rw [<-Yt]
  apply (k4 (show 0< K+1 by linarith)).mpr
  nlinarith
 have gp:(xG (N:zP):S8)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)=
   ((xG (N:zP):S8)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)-
    ∑ h,∑ a,L h a)+(∑ h,∑ a,L h a):=by ring
 rw [gp]
 exact (Yr _ _).trans ((JH a2 o).trans (by linarith))
end aR.aF
open Set
namespace aR.aF
noncomputable def cP {H:UZ} (h:Fin H):zP:=((h.val:zP)+1/2)/(H:zP)
noncomputable def bZ (H:UZ) (δ:zP):zP:=(1-δ/2)/(H:zP)
lemma mJ {H:UZ} {δ:zP} (hH:0< H) (aw:0< δ) (a7:δ<=1):
  0< bZ H δ/\bZ H δ< 1/(H:zP)/\
   0< δ/16/\δ/16<=1/8/\(1-δ)/(H:zP)<=bZ H δ*(1-4*(δ/16)):=by
 have o:0< (H:zP):=by exact_mod_cast hH
 refine ⟨aaP (by linarith) o,?_,by positivity,by linarith,?_⟩
 ·
  exact (div_lt_div_iff_of_pos_right o).mpr (by linarith)
 ·
  dsimp [bZ];rw [div_mul_eq_mul_div];apply (div_le_div_iff_of_pos_right o).mpr;nlinarith [X7 δ]
lemma WC {H:UZ} (_hH:0< H) (δ:zP) (h:Fin H):
  cP h-bZ H δ/2=((h.val:zP)+δ/4)/(H:zP):=by
 dsimp [cP,bZ];ring
lemma VE {H:UZ} (_hH:0< H) (δ:zP) (h:Fin H):
  cP h+bZ H δ/2=((h.val:zP)+1-δ/4)/(H:zP):=by
 dsimp [cP,bZ];ring
lemma RU {H:UZ} {δ:zP} (hH:0< H) (_hδ:0< δ)
  (h:Fin H):
  δ/(4*(H:zP))<=cP h-bZ H δ/2/\
   cP h+bZ H δ/2<=1-δ/(4*(H:zP)):=by
 have o:0< (H:zP):=by exact_mod_cast hH
 have t:(h.val:zP)+1<=(H:zP):=by exact_mod_cast (aac h.isLt)
 rw [WC hH,VE hH];constructor
 ·
  rw [show δ/(4*(H:zP))=(δ/4)/(H:zP) by ring]
  exact S7 (by linarith [VO (α:=zP) h.val]) o.le
 ·
  apply (k4 o).mpr
  have he:(1-δ/(4*(H:zP)))*(H:zP)=(H:zP)-δ/4:=by field_simp
  rw [he];linarith
lemma N8 {H:UZ} {δ:zP} (hH:0< H) (aw:0< δ):
  ∀h j:Fin H,h ≠ j->
   VZ (Icc (cP h-bZ H δ/2) (cP h+bZ H δ/2))
    (Icc (cP j-bZ H δ/2) (cP j+bZ H δ/2)):=by
 have O:0< (H:zP):=by exact_mod_cast hH
 have o (h j:Fin H) (hj:h< j):
   cP h+bZ H δ/2< cP j-bZ H δ/2:=by
  have hn:(h.val:zP)+1<=(j.val:zP):=by
   exact_mod_cast (aac (show h.val< j.val from hj))
  rw [WC hH,VE hH]
  exact (div_lt_div_iff_of_pos_right O).mpr (by linarith)
 intro h j hj;apply Set.disjoint_left.mpr;intro x J t;rcases W9 hj with hl | hr
 ·
  linarith [o h j hl,J.2,t.1]
 ·
  linarith [o j h hr,J.1,t.2]
theorem QG {ι:Type*} [Fintype ι] {H:UZ} {δ σ:zP}
  (hH:0< H) (aw:0< δ) (a7:δ<=1) (aI:0< σ) (al:σ<=1)
  (D:∀h:Fin H,Cell σ (δ/16) (bZ H δ) (cP h))
  (ae:ι->zP) (ac:Fin H->ι->zP):
  (1-δ)*(∑ a, |ae a|)<=∑ h:Fin H,∑ a,
   (dO (D h).S (ae a) (ac h a) (cP h-bZ H δ/2) (cP h+bZ H δ/2)-
    d9 (D h).S (ae a) (ac h a) (cP h-bZ H δ/2) (cP h+bZ H δ/2)):=by
 obtain ⟨J,_,hw,t,he⟩:=mJ hH aw a7
 have o:0< (H:zP):=by exact_mod_cast hH
 calc
  _=∑ _h:Fin H,∑ a, |ae a| *((1-δ)/(H:zP)):=by
   simp only [Xg,Xm,aaZ,Yd];rw [<-Zu];field_simp [o.ne']
  _<=_:=S6 (λ h _=>S6 (λ a _=>
   (EH he (XC _)).trans
    (Q7 (D h) aI al hw t J (ae a) (ac h a))))
lemma Ky {H:UZ} {δ σ ae:zP} (hH:0< H)
  (aw:0< δ) (a7:δ<=1) (ak:ae ≠ 0) (h:Fin H)
  (D:Cell σ (δ/16) (bZ H δ) (cP h)) (ac:zP) {t:zP}
  (ht:t∈Icc (d9 D.S ae ac (cP h-bZ H δ/2) (cP h+bZ H δ/2))
   (dO D.S ae ac (cP h-bZ H δ/2) (cP h+bZ H δ/2))):
  |t-ac| < |ae|/(2*(H:zP)):=by
 obtain ⟨J,o,_⟩:=mJ hH aw a7
 calc
  _<= |ae| *(bZ H δ/2):=Sh D J ak ac ht
  _< |ae| *((1/(H:zP))/2):=mul_lt_mul_of_pos_left
   (div_lt_div_of_pos_right o (by norm_num)) (abs_pos.mpr ak)
  _=_:=by ring
lemma Ph {δ A:zP} (aw:0< δ) (a7:δ<=1) (hA:0<=A):
  ∃σ:zP,0< σ/\σ<=1/\24*σ*A<=δ:=by
 refine ⟨δ/(48*(A+1)),by positivity,?_,?_⟩
 ·
  apply (ZS (by positivity:0< 48*(A+1))).mpr
  linarith
 ·
  have he:24*(δ/(48*(A+1)))*A=δ*A/(2*(A+1)):=by
   field_simp [show A+1 ≠ 0 by linarith]
   ring
  rw [he]
  apply (k4 (by positivity:0< 2*(A+1))).mpr
  nlinarith [U4 aw.le hA]
end aR.aF
open Set
open scoped ComplexConjugate
namespace aR.aF
open aW
lemma Vv {ae:zP} (ak:ae ≠ 0):correction (-ae)=conj (correction ae):=by
 rcases W9 ak with hl | hl
 ·
  rw [correction,aa7 (neg_pos.mpr hl),correction,abx hl.not_gt]
  have h:=m5 (-(1/8:zP))
  simpa only [aaO] using h
 ·
  rw [correction,abx (neg_neg_of_pos hl).not_gt,correction,aa7 hl];exact m5 _
lemma Wf {ae:zP} (ak:ae ≠ 0) (coeff:S8):
  dG (conj coeff) (-ae)=conj (dG coeff ae):=by
 rw [dG,dG,aas,Vv ak,ZR,map_div₀,YU]
lemma Qw (S:zP ≃o zP) (Q:zP->zP) {ae:zP} (ak:ae ≠ 0)
  (coeff:S8) (ac R N t:zP):
  dG (conj coeff) (-ae)*character (N*phase S Q (-ae) (R-ac) (R-t))=
   conj (dG coeff ae*character (N*phase S Q ae ac t)):=by
 rw [Wf ak,Wg,ZR,<-m5];congr 2;ring
theorem Uw {σ w af aa ae:zP} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:zP):
  ∃M:zP,0<=M/\
   Continuous (third D.S (dM.scaled σ w af aa) (dM.j3 σ w af aa) ae ac)/\
   ∀t∈Icc (d9 D.S ae ac (aa-af/2) (aa+af/2))
    (dO D.S ae ac (aa-af/2) (aa+af/2)),
    UO (phase D.S D.Q ae ac) (inverse D.S ae ac t) t/\
    UO (inverse D.S ae ac) (second D.S (dM.scaled σ w af aa) ae ac t) t/\
    UO (second D.S (dM.scaled σ w af aa) ae ac)
     (third D.S (dM.scaled σ w af aa) (dM.j3 σ w af aa) ae ac t) t/\
    aa-af/2<=inverse D.S ae ac t/\inverse D.S ae ac t<=aa+af/2/\
    |second D.S (dM.scaled σ w af aa) ae ac t| <=M/\
    |third D.S (dM.scaled σ w af aa) (dM.j3 σ w af aa) ae ac t| <=M:=by
 obtain ⟨C,hC,bm,_⟩:=cQ.g8
 let L:zP:=2*C/(w*af)
 let A:zP:=1/(|ae| *σ^2)
 let B:zP:=2*L/(ae^2*σ^5)
 have hL:0<=L:=by dsimp [L]; positivity
 have O:0<=A:=by dsimp [A]; positivity
 have hB:0<=B:=by dsimp [B]; positivity
 have J:=dM.k5 aI.le al hw ad af aa
 have o:∀x,dM.scaled σ w af aa x ≠ 0:=λ x=>(aI.trans_le (J x).1).ne'
 have cc:∀x, |dM.j3 σ w af aa x| <=L:=
  dM.C7 aI.le al hw ai hC.le bm aa
 refine ⟨A+B,aa9 O hB,Sb (dM.sK σ w af aa)
  (dM.IU σ w af aa) o ak ac,?_⟩
 intro t ht
 have hx:=(oI D.S ak ac (show aa-af/2<=aa+af/2 by linarith)).mpr ht
 exact ⟨lD D.derivS D.derivQ o ak ac t,
  jz D.derivS o ak ac t,
  C9 D.derivS (dM.Da σ w af aa) o ak ac t,
  hx.1,hx.2,
  ((lG (S:=D.S) aI ak J ac t).2).trans (Zj hB),
  (SN (S:=D.S) aI ak hL (λ x=>(J x).1) cc ac t).trans
   (ZM O)⟩
end aR.aF
noncomputable section
open Filter
open scoped BigOperators
namespace aR.Boxes
open aF
lemma O9 {D:Type*} [Fintype D] (a:D->Fd) (x:D->zP):
  Rq a (λ k=>(x k:wP))=
   character (∑ k,(a k:zP)*x k):=by
 rw [Oz,character,aP.phase_eq,Y1 Ro]
variable {n:UZ} {δ:zP} (P:ProjectionData n δ) (A:d7 P)
def wc (a:bT P.vectors A.j):
  ((Fin n ⊕ P.representatives)->zP)→ₗ[zP] zP:=
 FiniteField.dotForm (λ k=>(bD P.vectors A.j a k:zP))
lemma Ot (a:bT P.vectors A.j) (x:(Fin n ⊕ P.representatives)->zP):
  wc P A a x=∑ k,(bD P.vectors A.j a k:zP)*x k:=rfl
lemma Mj (a:bT P.vectors A.j):
  wc P A a (P.oM A.j)=dL P A a:=rfl
lemma Oo (x:(Fin n ⊕ P.representatives)->zP):
  ‖∑ a,cD P.vectors A.j A.c a*character (wc P A a x)‖<=1+δ:=by
 have h:=A.norm_bound (λ k=>(x k:wP))
 simpa only [pN,O9,Ot] using h
theorem Oa {H:UZ} (hH:0< H) (aw:0< δ) (a7:δ<=1/100)
  {σ:zP} (aI:0< σ) (al:σ<=1)
  (D:∀h:Fin H,Cell σ (δ/16) (bZ H δ) (cP h))
  (aK:Fin H->(Fin n ⊕ P.representatives)->zP)
  (ac:Fin H->bT P.vectors A.j->zP) (z:Fin H->bT P.vectors A.j->Fd)
  (bi:∀h a,ac h a= -(∑ k,(bD P.vectors A.j a k:zP)*aK h k)+z h a)
  (an:24*σ*(H:zP)*(∑ a,‖cD P.vectors A.j A.c a‖)<=δ):
  ∀ᶠ N:UZ in atTop,∀k:Fd,
   ‖(xG (N:zP):S8)*(∑ h:Fin H,∑ a,
    jf (D h) (dL P A a) (ac h a) (cD P.vectors A.j A.c a) N k)‖<=1+3*δ:=by
 obtain ⟨t,_,hw,o,_⟩:=mJ hH aw (show δ<=1 by linarith)
 have he:=IQ cP D (wc P A)
  (cD P.vectors A.j A.c) aK (P.oM A.j) ac z
  aI al hw o t (λ a=>f7 P A aw.le a)
  (λ a=>(A.nW aw.le a7 a).2.2)
  (by linarith:0<=1+δ) (Oo P A) bi
  (N8 hH aw) aw
 filter_upwards [he] with N hN k
 have h:=hN k
 simp only [Mj,aaZ] at h
 exact h.trans (by linarith only [an])
end aR.Boxes
noncomputable section
open Set
open scoped BigOperators
namespace aR.Partition
lemma N7 {a b:zP} (aj:a< b)
  (h:VZ (Icc a b) (Icc (1-b) (1-a))):b< 1/2\/1/2< a:=by
 rcases oZ aj (by linarith) h with h | h
 ·
  exact Or.inl (by linarith)
 ·
  exact Or.inr (by linarith)
def vT {ι:Type*} (r:ι->ι) (b:ι->zP)
  (x:{i//b i< 1/2}× Bool):ι:=if x.2 then x.1.1 else r x.1.1
theorem w5 {ι:Type*} (r:ι->ι) (a b:ι->zP)
  (hr:V6 r) (ai:∀i,a i< b i)
  (hb:∀i,b (r i)=1-a i)
  (bG:∀i,VZ (Icc (a i) (b i)) (Icc (1-b i) (1-a i))):
  acz (vT r b):=by
 constructor
 ·
  rintro ⟨⟨i,hi⟩,s⟩ ⟨⟨j,hj⟩,t⟩ h
  cases s<;>cases t<;>simp only [vT,XD,Wv,Zr] at h
  ·
   have O:=hr.injective h
   subst j;rfl
  ·
   have o:b j=1-a i:=by rw [<-h,hb]
   exfalso;linarith [ai i]
  ·
   have o:b i=1-a j:=by rw [h,hb]
   exfalso;linarith [ai j]
  ·
   subst j;rfl
 ·
  intro i;rcases N7 (ai i) (bG i) with h | h
  ·
   exact ⟨(⟨i,h⟩,true),rfl⟩
  ·
   have J:b (r i)< 1/2:=by rw [hb]; linarith
   exact ⟨(⟨r i,J⟩,false),hr i⟩
theorem Lc {ι:Type*} [Fintype ι] (r:ι->ι) (a b w:ι->zP)
  (hr:V6 r) (ai:∀i,a i< b i)
  (hb:∀i,b (r i)=1-a i)
  (bG:∀i,VZ (Icc (a i) (b i)) (Icc (1-b i) (1-a i)))
  (hw:∀i,w (r i)=w i):
  (∑ i,w i)=2*∑ i:{i//b i< 1/2},w i.1:=by
 classical
 let e:=adp (vT r b) (w5 r a b hr ai hb bG)
 calc
  (∑ i,w i)=∑ x:{i//b i< 1/2}× Bool,w (vT r b x):=
   (e.sum_comp w).symm
  _=_:=by
   simp [Zo,vT,hw,XL,two_mul]
end aR.Partition
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Interval
namespace aR.Boxes
open aF aW
structure fG {n:UZ} {δ:zP} (P:ProjectionData n δ) (A:d7 P) where
 delta_pos:0< δ
 delta_small:δ<=1/100
 H:UZ
 H_pos:0< H
 cU:zP
 sigma_pos:0< cU
 sigma_le:cU<=1
 sigma_small:24*cU*(H:zP)*(∑ a,‖cD P.vectors A.j A.c a‖)<=δ
 aK:Fin H->(Fin n ⊕ P.representatives)->zP
 aa:Fin H->bT P.vectors A.j->zP
 lift:Fin H->bT P.vectors A.j->Fd
 center_inside:∀h a,0< aa h a-P.bR A.j a/(2*(H:zP))/\
  aa h a+P.bR A.j a/(2*(H:zP))< 1
 disjoint:XO (λ u v:Fin H × bT P.vectors A.j=>VZ
  (Icc (aa u.1 u.2-P.bR A.j u.2/(2*(H:zP)))
   (aa u.1 u.2+P.bR A.j u.2/(2*(H:zP))))
  (Icc (aa v.1 v.2-P.bR A.j v.2/(2*(H:zP)))
   (aa v.1 v.2+P.bR A.j v.2/(2*(H:zP)))))
 center_neg:∀h a,aa h (gX P.vectors A.j a)=1-aa h a
 center_lift:∀h a,aa h a=
  -(∑ k,(bD P.vectors A.j a k:zP)*aK h k)+lift h a
theorem R5 {n:UZ} {δ:zP} (aw:0< δ) (a7:δ<=1/100)
  (P:ProjectionData n δ) (A:d7 P)
  (a2:(∑ a:bT P.vectors A.j,P.bR A.j a)< 1)
  (cj:∃a b:bT P.vectors A.j,
   ¬∃r:zP,∀k,(bD P.vectors A.j a k:zP)=
    r*(bD P.vectors A.j b k:zP)):Nonempty (fG P A):=by
 obtain ⟨H,J,O,aa,z,t,bG,aS,bi⟩:=Pt P A aw.le a2 cj
 obtain ⟨σ,aI,al,o⟩:=Ph aw (show δ<=1 by linarith)
  (show 0<=(H:zP)*(∑ a,‖cD P.vectors A.j A.c a‖) by positivity)
 exact ⟨⟨aw,a7,H,J,σ,aI,al,by simpa only [Wr] using o,
  O,aa,z,t,bG,aS,bi⟩⟩
namespace fG
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} {A:d7 P} (S:fG P A)
def cells (h:Fin S.H):Cell S.cU (δ/16) (bZ S.H δ) (cP h):=
 cell S.sigma_pos S.sigma_le (by linarith [S.delta_pos]) (by linarith [S.delta_small])
  (bZ S.H δ) (cP h)
abbrev Index:=Fin S.H × bT P.vectors A.j
def reflected (u:S.Index):S.Index:=(u.1,gX P.vectors A.j u.2)
lemma wW:V6 S.reflected:=by
 intro u;exact aaK rfl (jP P.vectors A.j u.2)
lemma Rg (u:S.Index):S.reflected u ≠ u:=by
 intro h
 have t:=congrArg acU h
 have o:=jC P A u.2
 rw [show gX P.vectors A.j u.2=u.2 from t] at o
 exact f7 P A S.delta_pos.le u.2 (by linarith only [o])
def left (u:S.Index):zP:=d9 (S.cells u.1).S (dL P A u.2) (S.aa u.1 u.2)
 (cP u.1-bZ S.H δ/2) (cP u.1+bZ S.H δ/2)
def right (u:S.Index):zP:=dO (S.cells u.1).S (dL P A u.2) (S.aa u.1 u.2)
 (cP u.1-bZ S.H δ/2) (cP u.1+bZ S.H δ/2)
def oN (u:S.Index):zP->zP:=
 phase (S.cells u.1).S (S.cells u.1).Q (dL P A u.2) (S.aa u.1 u.2)
def cZ (u:S.Index):zP->zP:=
 inverse (S.cells u.1).S (dL P A u.2) (S.aa u.1 u.2)
def z6 (u:S.Index):zP->zP:=
 second (S.cells u.1).S (dM.scaled S.cU (δ/16) (bZ S.H δ) (cP u.1))
  (dL P A u.2) (S.aa u.1 u.2)
def v8 (u:S.Index):zP->zP:=
 third (S.cells u.1).S (dM.scaled S.cU (δ/16) (bZ S.H δ) (cP u.1))
  (dM.j3 S.cU (δ/16) (bZ S.H δ) (cP u.1))
  (dL P A u.2) (S.aa u.1 u.2)
def amplitude (u:S.Index):S8:=dG (cD P.vectors A.j A.c u.2) (dL P A u.2)
def wave (N:UZ) (u:S.Index) (t:zP):S8:=S.amplitude u*character ((N:zP)*S.oN u t)
lemma mO (u:S.Index):S.left u< S.right u:=by
 have J:=(mJ S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])).1
 have t:=(S.cells u.1).S.strictMono (show
  cP u.1-bZ S.H δ/2< cP u.1+bZ S.H δ/2 by linarith)
 have o:=Yo (abs_pos.mpr (f7 P A S.delta_pos.le u.2)) (sub_pos.mpr t)
 rw [<-Qc _ _ _ (show cP u.1-bZ S.H δ/2<=
  cP u.1+bZ S.H δ/2 by linarith)] at o
 exact sub_pos.mp o
lemma contained (u:S.Index):Icc (S.left u) (S.right u)⊆
  Icc (S.aa u.1 u.2-P.bR A.j u.2/(2*(S.H:zP)))
   (S.aa u.1 u.2+P.bR A.j u.2/(2*(S.H:zP))):=by
 intro t J
 have h:=Ky S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])
  (f7 P A S.delta_pos.le u.2) u.1 (S.cells u.1) (S.aa u.1 u.2) J
 have o:=abs_lt.mp h
 change -(P.bR A.j u.2/(2*(S.H:zP)))< t-S.aa u.1 u.2/\
  t-S.aa u.1 u.2< P.bR A.j u.2/(2*(S.H:zP)) at o
 constructor<;>linarith
lemma inside (u:S.Index):0< S.left u/\S.right u< 1:=by
 have J:=S.contained u ⟨le_rfl,(S.mO u).le⟩
 have t:=S.contained u ⟨(S.mO u).le,le_rfl⟩
 have o:=S.center_inside u.1 u.2
 exact ⟨o.1.trans_le J.1,t.2.trans_lt o.2⟩
lemma qW:XO (λ u v:S.Index=>
  VZ (Icc (S.left u) (S.right u)) (Icc (S.left v) (S.right v))):=by
 intro u v huv;exact (S.disjoint huv).mono (S.contained u) (S.contained v)
lemma s6 (u:S.Index):S.left (S.reflected u)=1-S.right u:=by
 change d9 _ (dL P A (gX P.vectors A.j u.2)) (S.aa u.1 (gX P.vectors A.j u.2)) _ _=_;rw [jC,S.center_neg,d9,oH,oH,min_sub_sub_left];rfl
lemma kL (u:S.Index):S.right (S.reflected u)=1-S.left u:=by
 change dO _ (dL P A (gX P.vectors A.j u.2)) (S.aa u.1 (gX P.vectors A.j u.2)) _ _=_;rw [jC,S.center_neg,dO,oH,oH,max_sub_sub_left];rfl
lemma U7 (N:UZ) (u:S.Index) (t:zP):
  S.wave N (S.reflected u) (1-t)=conj (S.wave N u t):=by
 change dG (cD P.vectors A.j A.c (gX P.vectors A.j u.2))
  (dL P A (gX P.vectors A.j u.2))*character ((N:zP)*
   phase _ _ (dL P A (gX P.vectors A.j u.2)) (S.aa u.1 (gX P.vectors A.j u.2)) (1-t))=_
 rw [uL P.vectors A.j A.c A.coherent,jC,S.center_neg];exact Qw _ _ (f7 P A S.delta_pos.le u.2) _ _ _ _ _
lemma amplitude_bounds (u:S.Index):1<=‖S.amplitude u‖/\‖S.amplitude u‖<=1+4*δ:=by
 rw [amplitude,B6]
 exact ⟨(A.nW S.delta_pos.le S.delta_small u.2).1,
  (A.nW S.delta_pos.le S.delta_small u.2).2.1⟩
lemma wave_bounds (N:UZ) (u:S.Index) (t:zP):
  1<=‖S.wave N u t‖/\‖S.wave N u t‖<=1+4*δ:=by
 simpa only [wave,Gq,norm_character,Yp] using S.amplitude_bounds u
theorem WI (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  1-7*δ<=∑ u:S.Index,(S.right u-S.left u):=by
 have o:=QG S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])
  S.sigma_pos S.sigma_le S.cells (dL P A) S.aa
 have he:(∑ h:Fin S.H,∑ a,(dO (S.cells h).S (dL P A a) (S.aa h a)
   (cP h-bZ S.H δ/2) (cP h+bZ S.H δ/2)-
  d9 (S.cells h).S (dL P A a) (S.aa h a)
   (cP h-bZ S.H δ/2) (cP h+bZ S.H δ/2)))=
   ∑ u:S.Index,(S.right u-S.left u):=by rw [Zo]; rfl
 rw [he] at o
 have hw:=EH bp (show 0<=1-δ by linarith [S.delta_small])
 have t:1-7*δ<=(1-δ)*(1-6*δ):=by nlinarith [X7 δ]
 exact t.trans (hw.trans o)
theorem Xn (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  (1-7*δ)/2<=∑ u:{u:S.Index//S.right u< 1/2},(S.right u.val-S.left u.val):=by
 have t (u:S.Index):VZ (Icc (S.left u) (S.right u)) (Icc (1-S.right u) (1-S.left u)):=by
  have h:=S.qW (Ne.symm (S.Rg u))
  simpa only [S.s6,S.kL] using h
 have o:=Partition.Lc S.reflected S.left S.right
  (λ u=>S.right u-S.left u) S.wW S.mO S.kL t
  (λ u=>by rw [S.s6,S.kL]; ring)
 have h:=S.WI bp
 rw [o] at h;linarith only [h]
theorem Pw:∀ᶠ N:UZ in atTop,∀k:Fd,
  ‖(xG (N:zP):S8)*(∑ h:Fin S.H,∑ a,
   jf (S.cells h) (dL P A a) (S.aa h a)
    (cD P.vectors A.j A.c a) N k)‖<=1+3*δ:=
 Oa P A S.H_pos S.delta_pos S.delta_small S.sigma_pos S.sigma_le
  S.cells S.aK S.aa S.lift S.center_lift S.sigma_small
def lowerBound:zP:=δ/(4*(S.H:zP))
lemma Vf:0< S.lowerBound:=by
 dsimp [lowerBound]
 exact aaP S.delta_pos (Yo (by norm_num) (by exact_mod_cast S.H_pos))
lemma mL:S.lowerBound<=1/8:=by
 have o:(1:zP)<=S.H:=by exact_mod_cast S.H_pos
 dsimp [lowerBound]
 apply (k4 (by positivity:0< 4*(S.H:zP))).mpr
 linarith [S.delta_small]
lemma continuous_derivative (u:S.Index):Continuous (S.cZ u):=
 iJ _ _ _
lemma continuous_phase (u:S.Index):Continuous (S.oN u):=by
 have o:Continuous (S.cells u.1).Q:=continuous_iff_continuousAt.mpr
  (λ t=>((S.cells u.1).derivQ t).continuousAt)
 exact ((continuous_id.sub Y6).mul (S.continuous_derivative u)).add
  (continuous_const.mul (o.comp (S.continuous_derivative u)))
lemma continuous_wave (N:UZ) (u:S.Index):Continuous (S.wave N u):=by
 unfold wave character
 simp_rw [aP.phase_eq]
 exact continuous_const.mul (Complex.continuous_exp.comp
  (continuous_const.mul (Complex.continuous_ofReal.comp
   (continuous_const.mul (continuous_const.mul (S.continuous_phase u))))))
theorem regularity:∃M:zP,0<=M/\∀u:S.Index,
  Continuous (S.v8 u)/\∀t∈Icc (S.left u) (S.right u),
   UO (S.oN u) (S.cZ u t) t/\
   UO (S.cZ u) (S.z6 u t) t/\
   UO (S.z6 u) (S.v8 u t) t/\
   S.lowerBound<=S.cZ u t/\S.cZ u t<=1-S.lowerBound/\
   |S.z6 u t| <=M/\ |S.v8 u t| <=M/\‖S.amplitude u‖<=M:=by
 classical
 obtain ⟨ai,_,hw,ad,_⟩:=mJ S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])
 have hs (u:S.Index):=Uw (S.cells u.1) S.sigma_pos S.sigma_le hw ad ai
  (f7 P A S.delta_pos.le u.2) (S.aa u.1 u.2)
 choose C hC fw aU using hs
 let M:=2+∑ u,C u
 have a2:0<=∑ u,C u:=aaf (λ u _=>hC u)
 refine ⟨M,by dsimp [M]; positivity,?_⟩
 intro u;refine ⟨fw u,?_⟩;intro t ht;obtain ⟨b3,hP,o,cC,dU,az,au⟩:=aU u t ht
 have J:=RU S.H_pos S.delta_pos u.1
 have O:C u<=∑ v,C v:=Yz (λ v _=>hC v) (Kq u)
 refine ⟨b3,hP,o,J.1.trans cC,dU.trans J.2,?_,?_,?_⟩
 ·
  exact az.trans (by dsimp [M]; linarith only [O])
 ·
  exact au.trans (by dsimp [M]; linarith only [O])
 ·
  have h:=(S.amplitude_bounds u).2
  dsimp [M];linarith [S.delta_small]
lemma integral_eq (N:UZ) (k:Fd) (u:S.Index):
  (∫ t in (S.left u)..(S.right u),S.wave N u t*character (-(k:zP)*t))=
   jf (S.cells u.1) (dL P A u.2) (S.aa u.1 u.2)
    (cD P.vectors A.j A.c u.2) N k:=by
 apply Km;intro t _;change (S.amplitude u*character ((N:zP)*S.oN u t))*character (-(k:zP)*t)=_;rw [Wr,<-character_add];congr 2;dsimp [oN];ring
theorem N9:∀ᶠ N:UZ in atTop,∀k:Fd,
  ‖(xG (N:zP):S8)*(∑ u:S.Index,
   ∫ t in (S.left u)..(S.right u),S.wave N u t*character (-(k:zP)*t))‖<=1+3*δ:=by
 filter_upwards [S.Pw] with N hN k
 simpa only [S.integral_eq,Zo] using hN k
end fG
end aR.Boxes
noncomputable section
open Set
open scoped BigOperators
namespace aR.Gaps
def vY {n:UZ} (w:Fin n->zP) (i:Fin n):zP:=
 ∑ j∈Finset.univ.filter (λ j=>j< i),w j
lemma Wd {n:UZ} {w:Fin n->zP} (hw:∀i,0<=w i) (i:Fin n):
  0<=vY w i:=aaf (λ j _=>hw j)
lemma Nw {n:UZ} {w:Fin n->zP} (hw:∀i,0<=w i) (i:Fin n):
  vY w i+w i<=∑ j,w j:=by
 classical
 let A:=Finset.univ.filter (λ j:Fin n=>j< i)
 have hi:i∉A:=by simp [A]
 have h:=aa0 (f:=w)
  (Finset.subset_univ (insert i A)) (λ j _ _=>hw j)
 rw [aaS hi] at h;simpa only [A,vY,qO] using h
lemma Lq {n:UZ} {w:Fin n->zP} (hw:∀i,0<=w i)
  {i j:Fin n} (aM:i< j):vY w i+w i<=vY w j:=by
 classical
 let A:=Finset.univ.filter (λ k:Fin n=>k< i)
 let B:=Finset.univ.filter (λ k:Fin n=>k< j)
 have hi:i∉A:=by simp [A]
 have t:insert i A ⊆ B:=by
  intro k o;rcases Finset.mem_insert.mp o with rfl | o
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,aM⟩
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,(Finset.mem_filter.mp o).2.trans aM⟩
 have h:=aa0 (f:=w) t (λ k _ _=>hw k)
 rw [aaS hi] at h;simpa only [A,B,vY,qO] using h
theorem zU {n:UZ} (hn:0< n) (bu xleft xright:Fin n->zP)
  (gh:∀i,0< bu i):
  ∃P R:Fin n->zP,∃ρ:zP,0< ρ/\
   (∀i,1/4< P i/\R i< 3/4/\
    R i-P i=bu i/(4*(∑ j,bu j))/\P i ≠ xleft i/\R i ≠ xright i)/\
   XO (λ i j=>VZ (Icc (P i-ρ) (R i+ρ)) (Icc (P j-ρ) (R j+ρ))):=by
 classical
 have eT:(0:zP)< n:=by exact_mod_cast hn
 have ak:(1:zP)<=n:=by exact_mod_cast hn
 have hL:0< ∑ j,bu j:=Finset.sum_pos (λ i _=>gh i)
  ⟨⟨0,hn⟩,Kq _⟩
 let w:Fin n->zP:=λ i=>bu i/(4*(∑ j,bu j))
 have hw (i:Fin n):0< w i:=aaP (gh i) (by positivity)
 have a2:∑ i,w i=1/4:=by
  dsimp [w];rw [<-ab5];field_simp
 let s:zP:=1/(8*(n:zP))
 have hs:0< s:=by dsimp [s]; positivity
 have fU:s<=1/8:=by
  dsimp [s]
  apply (k4 (by positivity:0< 8*(n:zP))).mpr
  linarith
 have ad:(n:zP)*s=1/8:=by dsimp [s]; field_simp
 let p:Fin n->zP:=λ i=>1/4+vY w i+((i.val:zP)+1)*s
 let F:Finset zP:=(Finset.univ.image (λ i=>xleft i-p i))∪
  (Finset.univ.image (λ i=>xright i-(p i+w i)))
 obtain ⟨t,ht,O⟩:=((Ioo_infinite (half_pos hs)).sdiff F.finite_toSet).nonempty
 let P:=λ i=>p i+t
 let R:=λ i=>p i+t+w i
 let ρ:=s/4
 have J:0< ρ:=by dsimp [ρ]; positivity
 refine ⟨P,R,ρ,J,?_,?_⟩
 ·
  intro i
  have eG:=Wd (λ j=>(hw j).le) i
  have o:=Nw (λ j=>(hw j).le) i
  rw [a2] at o
  have hi:(i.val:zP)+1<=n:=by exact_mod_cast aac i.isLt
  have be:((i.val:zP)+1)*s<=1/8:=by
   simpa only [ad] using sW hi hs.le
  have aa:0<=((i.val:zP)+1)*s:=by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  ·
   dsimp [P,p];linarith [ht.1]
  ·
   dsimp [R,p];linarith [ht.2]
  ·
   dsimp [P,R,w];ring
  ·
   intro he;apply O;apply Finset.mem_coe.mpr;apply aaN;apply Finset.mem_image.mpr;refine ⟨i,Kq _,?_⟩;dsimp [P] at he;linarith only [he]
  ·
   intro he;apply O;apply Finset.mem_coe.mpr;apply aak;apply Finset.mem_image.mpr;refine ⟨i,Kq _,?_⟩;dsimp [R] at he;linarith only [he]
 ·
  have bg {i j:Fin n} (aM:i< j):R i+ρ< P j-ρ:=by
   have eG:=Lq (λ k=>(hw k).le) aM
   have hi:(i.val:zP)+1<=j.val:=by exact_mod_cast aac aM
   have hm:=sW hi hs.le
   dsimp [P,R,p,ρ];nlinarith only [eG,hm,hs]
  intro i j aM;apply Set.disjoint_left.mpr;intro x hx hy;rcases W9 aM with h | h
  ·
   linarith [bg h,hx.2,hy.1]
  ·
   linarith [bg h,hy.2,hx.1]
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
theorem QV {n:UZ} (hn:0< n) (a b x0 x1:Fin n->zP)
  (aj:∀i,a i< b i) {ε:zP} (de:0< ε):
  ∃(P R:Fin n->zP) (D:∀i,Gap (a i) (b i) (x0 i) (x1 i) (P i) (R i)),
   (∀i,1/4< P i/\P i< R i/\R i< 3/4)/\
   ∀ᶠ N:UZ in atTop,∀z0 z1:Fin n->S8,
    (∀i,‖z0 i‖∈Icc 1 2)->(∀i,‖z1 i‖∈Icc 1 2)->∀k:zP,
    ‖(xG (N:zP):S8)*∑ i,∫ t in (a i)..(b i),(D i).wave N (z0 i) (z1 i) t*
     aF.character (-k*t)‖<=200*xG (∑ i:Fin n,(b i-a i))+2*ε:=by
 classical
 let L:=∑ i:Fin n,(b i-a i)
 have O:0< L:=Finset.sum_pos (λ i _=>sub_pos.mpr (aj i))
  ⟨⟨0,hn⟩,Kq _⟩
 have eT:(0:zP)< n:=by exact_mod_cast hn
 let J:=ε/(200*(n:zP))
 have a8:0< J:=by dsimp [J]; positivity
 obtain ⟨P,R,ρ,cq,o,bg⟩:=zU hn (λ i=>b i-a i) x0 x1
  (λ i=>sub_pos.mpr (aj i))
 choose D di dg aH using λ i=>X4 (aj i) O (o i).2.2.1
  (o i).2.2.2.1 (o i).2.2.2.2 a8
 refine ⟨P,R,D,?_,?_⟩
 ·
  intro i
  have hw:0< R i-P i:=by
   rw [(o i).2.2.1]
   exact aaP (sub_pos.mpr (aj i)) (Yo (by norm_num) O)
  exact ⟨(o i).1,sub_pos.mp hw,(o i).2.1⟩
 ·
  have ht:Tendsto (λ N:UZ=>xG (N:zP)) atTop atTop:=
   Real.tendsto_sqrt_atTop.comp YI
  filter_upwards [ht.eventually_ge_atTop (100*(n:zP)/(ρ*ε)),eventually_ge_atTop (1:UZ)] with N dI hN
  intro z0 z1 gK g0 k
  have gs:(0:zP)< N:=by exact_mod_cast (XB XG hN)
  have hs:0< xG (N:zP):=Real.sqrt_pos.mpr gs
  have fc:100*(n:zP)/(ρ*xG (N:zP))<=ε:=by
   apply (k4 (Yo cq hs)).mpr
   have h:=(k4 (Yo cq de)).mp dI
   nlinarith only [h]
  have hb:200*(n:zP)*J=ε:=by dsimp [J]; field_simp
  have h:=RW a b x0 x1 P R D z0 z1 O cq gs
   (λ i=>(o i).2.2.2.1) (λ i=>(o i).2.2.2.2)
   gK g0 di dg aH bg (k:=k)
  simp only [aaZ,hb] at h
  exact h.trans (by dsimp [L] at O ⊢; linarith only [fc])
end aR.Gaps
noncomputable section
open Set Filter
open scoped BigOperators
namespace aR.Boxes
open aF
namespace fG
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} {A:d7 P} (S:fG P A)
abbrev oP:={u:S.Index//S.right u< 1/2}
structure Layout where
 order:Fin (y9 S.oP)≃ S.oP
 separated:∀i j,i< j->S.right (order i).val< S.left (order j).val
theorem Wj:Nonempty S.Layout:=by
 classical
 obtain ⟨e,_,he⟩:=Partition.EZ
  (λ u:S.oP=>S.left u.val) (λ u:S.oP=>S.right u.val)
  (λ u=>S.mO u.val) (λ _ _ h=>S.qW (Subtype.val_injective.ne h))
 exact ⟨⟨e,he⟩⟩
namespace Layout
variable {S} (T:S.Layout)
abbrev count (_T:S.Layout):=y9 S.oP
def index (i:Fin T.count):S.Index:=(T.order i).val
def left (i:Fin T.count):zP:=S.left (T.index i)
def right (i:Fin T.count):zP:=S.right (T.index i)
lemma positive (i:Fin T.count):T.left i< T.right i:=S.mO _
lemma inside (i:Fin T.count):0< T.left i/\T.right i< 1/2:=
 ⟨(S.inside _).1,(T.order i).property⟩
def gapLeft:Fin (T.count+1)->zP:=Partition.gapLeft 0 T.right
def gapRight:Fin (T.count+1)->zP:=Partition.gapRight (1/2) T.left
lemma gaps_positive (j:Fin (T.count+1)):T.gapLeft j< T.gapRight j:=
 Partition.gaps_positive (by norm_num:(0:zP)< 1/2) T.left T.right
  (λ i=>(T.inside i).1) (λ i=>(T.inside i).2) T.separated j
lemma cover {t:zP} (ht:t∈Icc 0 (1/2)):
  (∃i,t∈Icc (T.left i) (T.right i))\/∃j,t∈Icc (T.gapLeft j) (T.gapRight j):=
 Partition.SY (by norm_num:(0:zP)< 1/2) T.left T.right
  (λ i=>(T.inside i).1) T.positive (λ i=>(T.inside i).2) T.separated ht
lemma Yk (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  ∑ j,(T.gapRight j-T.gapLeft j)<=7*δ/2:=by
 have he:(∑ i:Fin T.count,(T.right i-T.left i))=
   ∑ u:S.oP,(S.right u.val-S.left u.val):=
  T.order.sum_comp (λ u=>S.right u.val-S.left u.val)
 have h:=S.Xn bp
 rw [<-he] at h
 have o:=Partition.Rr (0:zP) (1/2) T.left T.right
 change (∑ j,(T.gapRight j-T.gapLeft j))=_ at o;linarith only [o,h]
def Gh:Fin (T.count+1)->zP:=
 abm (1/8) (λ i=>S.cZ (T.index i) (T.right i))
def q5:Fin (T.count+1)->zP:=
 aap (1/8) (λ i=>S.cZ (T.index i) (T.left i))
def fF (N:UZ):Fin (T.count+1)->S8:=
 abm 1 (λ i=>S.wave N (T.index i) (T.right i))
def dW (N:UZ):Fin (T.count+1)->S8:=
 aap 1 (λ i=>S.wave N (T.index i) (T.left i))
lemma Vi (i:Fin T.count):T.Gh i.succ=
  S.cZ (T.index i) (T.right i):=rfl
lemma yZ (i:Fin T.count):T.q5 i.castSucc=
  S.cZ (T.index i) (T.left i):=by simp only [q5,Fin.lastCases_castSucc]
lemma Vh (N:UZ) (i:Fin T.count):T.fF N i.succ=
  S.wave N (T.index i) (T.right i):=rfl
lemma yW (N:UZ) (i:Fin T.count):T.dW N i.castSucc=
  S.wave N (T.index i) (T.left i):=by simp only [dW,Fin.lastCases_castSucc]
lemma Ra (j:Fin (T.count+1)):
  T.Gh j∈Icc S.lowerBound (1-S.lowerBound)/\
  T.q5 j∈Icc S.lowerBound (1-S.lowerBound):=by
 obtain ⟨M,hM,o⟩:=S.regularity
 have O (i:Fin T.count):S.cZ (T.index i) (T.left i)∈Icc S.lowerBound (1-S.lowerBound):=by
  have h:=(o (T.index i)).2 (T.left i) ⟨le_rfl,(T.positive i).le⟩
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
 have J (i:Fin T.count):S.cZ (T.index i) (T.right i)∈Icc S.lowerBound (1-S.lowerBound):=by
  have h:=(o (T.index i)).2 (T.right i) ⟨(T.positive i).le,le_rfl⟩
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
 have t:(1/8:zP)∈Icc S.lowerBound (1-S.lowerBound):=
  ⟨S.mL,by linarith [S.mL]⟩
 constructor
 ·
  exact abm t J j
 ·
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [q5,Fin.lastCases_last] using t
  ·
   simpa only [T.yZ] using O i
lemma D7 (N:UZ) (j:Fin (T.count+1)):
  ‖T.fF N j‖∈Icc 1 (1+4*δ)/\‖T.dW N j‖∈Icc 1 (1+4*δ):=by
 have o:‖(1:S8)‖∈Icc 1 (1+4*δ):=by
  simp only [norm_one,mem_Icc]
  constructor<;>linarith [S.delta_pos]
 constructor
 ·
  exact abm o (λ i=>S.wave_bounds N (T.index i) (T.right i)) j
 ·
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [dW,Fin.lastCases_last] using o
  ·
   simpa only [T.yW,mem_Icc] using S.wave_bounds N (T.index i) (T.left i)
lemma Jh (N:UZ) (j:Fin (T.count+1)):
  ‖T.fF N j‖∈Icc 1 2/\‖T.dW N j‖∈Icc 1 2:=by
 obtain ⟨t,o⟩:=T.D7 N j
 exact ⟨⟨t.1,t.2.trans (by linarith [S.delta_small])⟩,
  ⟨o.1,o.2.trans (by linarith [S.delta_small])⟩⟩
end Layout
end fG
end aR.Boxes
noncomputable section
open Set
namespace aR.Partition
lemma MU {n:UZ} (H:zP) (a:Fin n->zP) (j:Fin (n+1))
  (hj:j.val< n):gapRight H a j=a ⟨j.val,hj⟩:=by
 have he:(⟨j.val,hj⟩:Fin n).castSucc=j:=abl rfl
 exact (congrArg (gapRight H a) he).symm.trans (eW H a ⟨j.val,hj⟩)
lemma MW {n:UZ} (L:zP) (b:Fin n->zP) (j:Fin (n+1))
  (hj:0< j.val):gapLeft L b j=b ⟨j.val-1,by omega⟩:=by
 have he:(⟨j.val-1,by omega⟩:Fin n).succ=j:=abl (by
  change j.val-1+1=j.val
  omega)
 exact (congrArg (gapLeft L b) he).symm.trans (Je L b ⟨j.val-1,by omega⟩)
lemma B8 {n:UZ} (L H:zP) (a b:Fin n->zP)
  (ai:∀i,a i< b i) (hb:adi b) {i j:Fin (n+1)} (aM:i< j):
  gapRight H a i< gapLeft L b j:=by
 have hi:i.val< n:=by have:=j.isLt; change i.val< j.val at aM; omega
 have hj:0< j.val:=by change i.val< j.val at aM; omega
 rw [MU H a i hi,MW L b j hj];apply (ai _).trans_le (hb ?_);change i.val<=j.val-1;change i.val< j.val at aM;omega
lemma nI {n:UZ} (L H:zP) (a b:Fin n->zP)
  (ha:aah a) (hb:aah b) (i:Fin n) (j:Fin (n+1)) {x:zP}
  (hx:x∈Icc (a i) (b i))
  (hy:x∈Icc (gapLeft L b j) (gapRight H a j)):
  (j=i.castSucc/\x=a i)\/(j=i.succ/\x=b i):=by
 by_cases el:j.val<=i.val
 ·
  have t:j.val< n:=el.trans_lt i.isLt
  rw [MU H a j t] at hy
  have o:a ⟨j.val,t⟩<=a i:=ha.monotone el
  have O:x=a i:=aat (hy.2.trans o) hx.1
  have he:(⟨j.val,t⟩:Fin n)=i:=ha.injective (aat o (hx.1.trans hy.2))
  have iI:j.val=i.val:=congrArg (λ q:Fin n=>q.val) he
  exact Or.inl ⟨abl iI,O⟩
 ·
  have hj:0< j.val:=by omega
  rw [MW L b j hj] at hy
  let k:Fin n:=⟨j.val-1,by omega⟩
  have J:i<=k:=by change i.val<=j.val-1; omega
  have o:b i<=b k:=hb.monotone J
  have O:x=b i:=aat hx.2 (o.trans hy.1)
  have he:k=i:=hb.injective (aat (hy.1.trans hx.2) o)
  right;refine ⟨abl ?_,O⟩
  have fg:=congrArg Fin.val he
  dsimp [k] at fg;change j.val=i.val+1;omega
theorem Ox {n:UZ} {Y:Type*} [TopologicalSpace Y] {L H:zP}
  (d2:L< H) (a b:Fin n->zP)
  (ha:∀i,L< a i) (ai:∀i,a i< b i) (hb:∀i,b i< H)
  (hs:∀i j,i< j->b i< a j)
  (f:Fin n->zP->Y) (g:Fin (n+1)->zP->Y)
  (hf:∀i,NV (f i) (Icc (a i) (b i)))
  (hg:∀j,NV (g j) (Icc (gapLeft L b j) (gapRight H a j)))
  (a1:∀i,g i.castSucc (a i)=f i (a i))
  (aG:∀i,g i.succ (b i)=f i (b i)):
  ∃F:zP->Y,NV F (Icc L H)/\
   (∀i,EqOn F (f i) (Icc (a i) (b i)))/\
   (∀j,EqOn F (g j) (Icc (gapLeft L b j) (gapRight H a j)))/\
   F L=g 0 L/\F H=g (Yq n) H:=by
 have ig:aah a:=λ i j o=>(ai i).trans (hs i j o)
 have fQ:aah b:=λ i j o=>(hs i j o).trans (ai j)
 let A:Fin n ⊕ Fin (n+1)->zP:=ZG a (gapLeft L b)
 let B:Fin n ⊕ Fin (n+1)->zP:=ZG b (gapRight H a)
 let V:(Fin n ⊕ Fin (n+1))->zP->Y:=ZG f g
 have hc:∀i,NV (V i) (Icc (A i) (B i)):=by
  intro i
  cases i with
  | inl i=>exact hf i
  | inr j=>exact hg j
 have O:∀x∈Icc L H,∃i,x∈Icc (A i) (B i):=by
  intro x t;rcases SY d2 a b ha ai hb hs t with h | h
  ·
   obtain ⟨i,hi⟩:=h;exact ⟨Sum.inl i,hi⟩
  ·
   obtain ⟨j,hj⟩:=h;exact ⟨Sum.inr j,hj⟩
 have he:∀i j x,x∈Icc (A i) (B i)->x∈Icc (A j) (B j)->V i x=V j x:=by
  intro i j x t J
  cases i with
  | inl i=>
   cases j with
   | inl j=>
    by_cases o:i=j
    ·
     subst j;rfl
    ·
     rcases W9 o with o | el
     ·
      have h:=hs i j o
      exact aaz ((abu h) (J.1.trans t.2))
     ·
      have h:=hs j i el
      exact aaz ((abu h) (t.1.trans J.2))
   | inr j=>
    rcases nI L H a b ig fQ i j t J with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·
     exact (a1 i).symm
    ·
     exact (aG i).symm
  | inr i=>
   cases j with
   | inl j=>
    rcases nI L H a b ig fQ j i J t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·
     exact a1 j
    ·
     exact aG j
   | inr j=>
    by_cases o:i=j
    ·
     subst j;rfl
    ·
     rcases W9 o with o | el
     ·
      have h:=B8 L H a b ai fQ.monotone o
      exact aaz ((abu h) (J.1.trans t.2))
     ·
      have h:=B8 L H a b ai fQ.monotone el
      exact aaz ((abu h) (t.1.trans J.2))
 obtain ⟨F,hF,gb⟩:=lV d2.le A B V hc O he
 refine ⟨F,hF,(λ i=>gb (Sum.inl i)),(λ j=>gb (Sum.inr j)),?_,?_⟩
 ·
  apply gb (Sum.inr 0)
  have h:=gaps_positive d2 a b ha hb hs 0
  change L∈Icc L (gapRight H a 0)
  exact ⟨le_rfl,by simpa only [z8] using h.le⟩
 ·
  apply gb (Sum.inr (Yq n))
  have h:=gaps_positive d2 a b ha hb hs (Yq n)
  change H∈Icc (gapLeft L b (Yq n)) (gapRight H a (Yq n));rw [i9]
  exact ⟨by simpa only [i9] using h.le,le_rfl⟩
end aR.Partition
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Interval
namespace aR.Boxes.fG.Layout
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} {A:d7 P}
  {S:fG P A} (T:S.Layout)
structure l5 where
 lo:Fin (T.count+1)->zP
 hi:Fin (T.count+1)->zP
 gap:∀j,Gaps.Gap (T.gapLeft j) (T.gapRight j) (T.Gh j) (T.q5 j) (lo j) (hi j)
 range:∀j,1/4< lo j/\lo j< hi j/\hi j< 3/4
 fourier:∀ᶠ N:UZ in atTop,∀k:zP,
  ‖(xG (N:zP):S8)*∑ j,∫ t in (T.gapLeft j)..(T.gapRight j),
   (gap j).wave N (T.fF N j) (T.dW N j) t*aF.character (-k*t)‖<=
   200*xG (∑ j:Fin (T.count+1),(T.gapRight j-T.gapLeft j))+2*δ
theorem Vt:Nonempty T.l5:=by
 obtain ⟨t,hi,D,o,hf⟩:=Gaps.QV (acH T.count)
  T.gapLeft T.gapRight T.Gh T.q5 T.gaps_positive S.delta_pos
 refine ⟨⟨t,hi,D,o,?_⟩⟩
 filter_upwards [hf] with N hN k
 exact hN (T.fF N) (T.dW N) (λ j=>(T.Jh N j).1)
  (λ j=>(T.Jh N j).2) k
namespace l5
variable {T} (G:T.l5)
abbrev Index (_G:T.l5):=Fin T.count ⊕ (Fin (T.count+1)× Fin 3)
def left:G.Index->zP:=ZG T.left (λ u=>(G.gap u.1).left u.2)
def right:G.Index->zP:=ZG T.right (λ u=>(G.gap u.1).right u.2)
def phase:G.Index->zP->zP:=ZG (λ i=>S.oN (T.index i)) (λ u=>(G.gap u.1).phase u.2)
def derivative:G.Index->zP->zP:=ZG (λ i=>S.cZ (T.index i)) (λ u=>(G.gap u.1).dV)
def first:G.Index->zP->zP:=ZG (λ i=>S.z6 (T.index i)) (λ u _=>(G.gap u.1).curvature u.2)
def second:G.Index->zP->zP:=ZG (λ i=>S.v8 (T.index i)) (λ _ _=>0)
def amp (N:UZ):G.Index->zP->S8:=ZG (λ i _=>S.amplitude (T.index i))
 (λ u=>(G.gap u.1).amp N (T.fF N u.1) (T.dW N u.1))
def ampFirst (N:UZ):G.Index->zP->S8:=ZG (λ _ _=>0)
 (λ u=>(G.gap u.1).ampFirst N (T.fF N u.1) (T.dW N u.1))
def ampSecond (N:UZ):G.Index->zP->S8:=ZG (λ _ _=>0)
 (λ u=>(G.gap u.1).ampSecond N (T.fF N u.1) (T.dW N u.1))
lemma positive (i:G.Index):G.left i< G.right i:=by
 cases i with
 | inl i=>exact T.positive i
 | inr u=>exact (G.gap u.1).positive u.2
lemma Yb (j:Fin (T.count+1)):0<=T.gapLeft j/\T.gapRight j<=1/2:=by
 constructor
 ·
  exact abm le_rfl (λ i=>((T.inside i).1.trans (T.positive i)).le) j
 ·
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [gapRight,Partition.i9] using (le_rfl:(1/2:zP)<=1/2)
  ·
   simpa only [gapRight,Partition.eW] using ((T.positive i).trans (T.inside i).2).le
lemma inside (i:G.Index):0<=G.left i/\G.right i<=1/2:=by
 cases i with
 | inl i=>exact ⟨(T.inside i).1.le,(T.inside i).2.le⟩
 | inr u=>
  have o:=(G.gap u.1).subset u.2 ⟨le_rfl,((G.gap u.1).positive u.2).le⟩
  have t:=(G.gap u.1).subset u.2 ⟨((G.gap u.1).positive u.2).le,le_rfl⟩
  exact ⟨(Yb (T:=T) u.1).1.trans o.1,t.2.trans (Yb (T:=T) u.1).2⟩
lemma cover {t:zP} (ht:t∈Icc 0 (1/2)):∃i,t∈Icc (G.left i) (G.right i):=by
 rcases T.cover ht with ⟨i,hi⟩ | ⟨j,hj⟩
 ·
  exact ⟨Sum.inl i,hi⟩
 ·
  obtain ⟨i,hi⟩:=(G.gap j).cover hj;exact ⟨Sum.inr (j,i),hi⟩
private lemma Ly {a b c d:zP} (aj:a< b) (gZ:c< d)
  (h:∀t,t∈Ioo a b->t∈Ioo c d->False):b<=c\/d<=a:=by
 have o:min b d<=max a c:=Set.Ioo_disjoint_Ioo.mp (Set.disjoint_left.mpr h)
 rcases aa6 a c with hac | hca
 ·
  rw [max_eq_right hac,min_le_iff] at o
  exact o.elim Or.inl (λ J=>aaz ((abu gZ) J))
 ·
  rw [max_eq_left hca,min_le_iff] at o
  exact o.elim (λ O=>aaz ((abu aj) O)) Or.inr
lemma separated:XO λ i j:G.Index=>G.right i<=G.left j\/G.right j<=G.left i:=by
 have ig:aah T.left:=λ i j o=>(T.positive i).trans (T.separated i j o)
 have fQ:aah T.right:=λ i j o=>(T.separated i j o).trans (T.positive j)
 have jp (i:Fin T.count) (u:Fin (T.count+1)× Fin 3):
   G.right (Sum.inl i)<=G.left (Sum.inr u)\/G.right (Sum.inr u)<=G.left (Sum.inl i):=by
  apply Ly (G.positive _) (G.positive _);intro t ht hu
  have hg:=(G.gap u.1).subset u.2 (Ioo_subset_Icc_self hu)
  rcases Partition.nI 0 (1/2) T.left T.right ig fQ i u.1
   (Ioo_subset_Icc_self ht) hg with ⟨_,he⟩ | ⟨_,he⟩
  ·
   exact (ne_of_gt ht.1) he
  ·
   exact (ne_of_lt ht.2) he
 intro i j o
 cases i with
 | inl i=>
  cases j with
  | inl j=>
   have hn:i ≠ j:=λ h=>o (congrArg Sum.inl h)
   rcases W9 hn with h | h
   ·
    exact Or.inl (T.separated i j h).le
   ·
    exact Or.inr (T.separated j i h).le
  | inr u=>exact jp i u
 | inr u=>
  cases j with
  | inl i=>exact (jp i u).symm
  | inr v=>
   by_cases hj:u.1=v.1
   ·
    rcases u with ⟨j,i⟩;rcases v with ⟨j',J⟩;dsimp at hj;subst j'
    have O:i ≠ J:=λ h=>o (by simp only [h])
    change (G.gap j).right i<=(G.gap j).left J\/(G.gap j).right J<=(G.gap j).left i
    fin_cases i<;>fin_cases J
    all_goals first
     | exact aaz (O rfl)
     | exact Or.inl le_rfl
     | exact Or.inr le_rfl
     | exact Or.inl (G.gap j).huv.le
     | exact Or.inr (G.gap j).huv.le
   ·
    have ja {u v:Fin (T.count+1)× Fin 3} (h:u.1< v.1):
      (G.gap u.1).right u.2<=(G.gap v.1).left v.2:=by
     have h1:=((G.gap u.1).subset u.2 ⟨((G.gap u.1).positive u.2).le,le_rfl⟩).2
     have h2:=((G.gap v.1).subset v.2 ⟨le_rfl,((G.gap v.1).positive v.2).le⟩).1
     exact h1.trans ((Partition.B8 0 (1/2) T.left T.right T.positive fQ.monotone h).le.trans h2)
    rcases W9 hj with h | h
    ·
     exact Or.inl (ja h)
    ·
     exact Or.inr (ja h)
lemma WQ (N:UZ) (k:Fd):
  (∑ i:G.Index,∫ t in (G.left i)..(G.right i),
   G.amp N i t*aF.character ((N:zP)*G.phase i t-(k:zP)*t))=
  (∑ i:Fin T.count,∫ t in (T.left i)..(T.right i),
   S.wave N (T.index i) t*aF.character (-(k:zP)*t))+
  ∑ j:Fin (T.count+1),∫ t in (T.gapLeft j)..(T.gapRight j),
   (G.gap j).wave N (T.fF N j) (T.dW N j) t*aF.character (-(k:zP)*t):=by
 rw [acW,Zo];congr 1
 ·
  apply UG rfl;intro i _;exact (S.integral_eq N k (T.index i)).symm
 ·
  apply UG rfl;intro j _;exact ((G.gap j).MQ N k (T.fF N j) (T.dW N j)).symm
end l5
end aR.Boxes.fG.Layout
noncomputable section
open Set
namespace aR.Boxes.fG.Layout.l5
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} {A:d7 P}
  {S:fG P A} {T:S.Layout} (G:T.l5)
theorem mK:∃p:zP->zP,
  NV p (Icc 0 (1/2))/\
   (∀i,EqOn p (S.cZ (T.index i)) (Icc (T.left i) (T.right i)))/\
   (∀j,EqOn p (G.gap j).dV (Icc (T.gapLeft j) (T.gapRight j)))/\
   p 0=1/8/\p (1/2)=1/8:=by
 have hl (i:Fin T.count):(G.gap i.castSucc).dV (T.left i)=
   S.cZ (T.index i) (T.left i):=by
  simpa only [gapRight,Partition.eW,T.yZ] using
   (G.gap i.castSucc).kP.2
 have o (i:Fin T.count):(G.gap i.succ).dV (T.right i)=
   S.cZ (T.index i) (T.right i):=by
  simpa only [gapLeft,Partition.Je,T.Vi] using
   (G.gap i.succ).kP.1
 obtain ⟨p,hp,hm,t,J,O⟩:=Partition.Ox (by norm_num:(0:zP)< 1/2)
  T.left T.right (λ i=>(T.inside i).1) T.positive (λ i=>(T.inside i).2) T.separated
  (λ i=>S.cZ (T.index i)) (λ j=>(G.gap j).dV)
  (λ i=>(S.continuous_derivative (T.index i)).continuousOn)
  (λ j=>(G.gap j).continuous_derivative.continuousOn) hl o
 refine ⟨p,hp,hm,t,J.trans ?_,O.trans ?_⟩
 ·
  simpa only [gapLeft,Partition.z8,Gh,Fin.cases_zero] using (G.gap 0).kP.1
 ·
  simpa only [gapRight,Partition.i9,q5,Fin.lastCases_last] using
   (G.gap (Yq T.count)).kP.2
def oB:zP->zP:=abS G.mK
lemma QE (i:G.Index):EqOn G.oB (G.derivative i) (Icc (G.left i) (G.right i)):=by
 cases i with
 | inl i=>exact (Y4 G.mK).2.1 i
 | inr u=>exact ((Y4 G.mK).2.2.1 u.1).mono ((G.gap u.1).subset u.2)
theorem Gd (N:UZ):∃W:zP->S8,
  NV W (Icc 0 (1/2))/\
   (∀i,EqOn W (S.wave N (T.index i)) (Icc (T.left i) (T.right i)))/\
   (∀j,EqOn W ((G.gap j).wave N (T.fF N j) (T.dW N j))
    (Icc (T.gapLeft j) (T.gapRight j)))/\W 0=1/\W (1/2)=1:=by
 have hl (i:Fin T.count):(G.gap i.castSucc).wave N (T.fF N i.castSucc)
   (T.dW N i.castSucc) (T.left i)=S.wave N (T.index i) (T.left i):=by
  simpa only [gapRight,Partition.eW,T.yW] using
   ((G.gap i.castSucc).sP N (T.fF N i.castSucc) (T.dW N i.castSucc)).2
 have t (i:Fin T.count):(G.gap i.succ).wave N (T.fF N i.succ)
   (T.dW N i.succ) (T.right i)=S.wave N (T.index i) (T.right i):=by
  simpa only [gapLeft,Partition.Je,T.Vh] using
   ((G.gap i.succ).sP N (T.fF N i.succ) (T.dW N i.succ)).1
 obtain ⟨W,o,hm,J,O,h1⟩:=Partition.Ox (by norm_num:(0:zP)< 1/2)
  T.left T.right (λ i=>(T.inside i).1) T.positive (λ i=>(T.inside i).2) T.separated
  (λ i=>S.wave N (T.index i)) (λ j=>(G.gap j).wave N (T.fF N j) (T.dW N j))
  (λ i=>(S.continuous_wave N (T.index i)).continuousOn)
  (λ j=>((G.gap j).continuous_wave N (T.fF N j) (T.dW N j)).continuousOn) hl t
 refine ⟨W,o,hm,J,O.trans ?_,h1.trans ?_⟩
 ·
  simpa only [gapLeft,Partition.z8,fF,Fin.cases_zero] using
   ((G.gap 0).sP N (T.fF N 0) (T.dW N 0)).1
 ·
  simpa only [gapRight,Partition.i9,dW,Fin.lastCases_last] using
   ((G.gap (Yq T.count)).sP N (T.fF N (Yq T.count)) (T.dW N (Yq T.count))).2
def Cj (N:UZ):zP->S8:=abS (G.Gd N)
lemma BH (N:UZ):G.Cj N 0=1/\G.Cj N (1/2)=1:=
 (Y4 (G.Gd N)).2.2.2
lemma SZ (N:UZ) (i:G.Index):EqOn (G.Cj N)
  (jY.wave N (G.phase i) (G.amp N i)) (Icc (G.left i) (G.right i)):=by
 cases i with
 | inl i=>exact (Y4 (G.Gd N)).2.1 i
 | inr u=>
  intro t o
  exact ((Y4 (G.Gd N)).2.2.1 u.1 ((G.gap u.1).subset u.2 o)).trans
   ((G.gap u.1).wave_eq N (T.fF N u.1) (T.dW N u.1) u.2 o)
end aR.Boxes.fG.Layout.l5
open Set
open scoped BigOperators
namespace aR.Boxes.fG.Layout.l5
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} {A:d7 P}
  {S:fG P A} {T:S.Layout} (G:T.l5)
lemma X5 (N:UZ) (i:G.Index) {t:zP} (ht:t∈Icc (G.left i) (G.right i)):
  1<=‖G.amp N i t‖/\‖G.amp N i t‖<=1+4*δ:=by
 cases i with
 | inl i=>exact S.amplitude_bounds (T.index i)
 | inr u=>
  have h:=(G.gap u.1).wave_bounds (N:=(N:zP)) (T.D7 N u.1).1
   (T.D7 N u.1).2 ((G.gap u.1).subset u.2 ht)
  simpa only [amp,abj,Gaps.Gap.wave,Gq,aF.norm_character,Yp,mem_Icc] using h
theorem packets:∃M:zP,0<=M/\∀(N:UZ) (i:G.Index),
  jY.oD (G.left i) (G.right i) S.lowerBound M
   (G.phase i) (G.derivative i) (G.first i) (G.second i)/\
  jY.jU (G.left i) (G.right i) M
   (G.amp N i) (G.ampFirst N i) (G.ampSecond N i):=by
 classical
 obtain ⟨dx,eK,hm⟩:=S.regularity
 choose C hC hc using λ j=>(G.gap j).regularity
 let M:=dx+∑ j,C j
 have a2:0<=∑ j,C j:=aaf (λ j _=>hC j)
 have O:dx<=M:=Zj a2
 have J (j:Fin (T.count+1)):C j<=M:=
  (Yz (λ k _=>hC k) (Kq j)).trans (ZM eK)
 have hM:0<=M:=aa9 eK a2
 refine ⟨M,hM,?_⟩;intro N i
 cases i with
 | inl i=>
  have hp:=(hm (T.index i)).2
  refine ⟨⟨(hm (T.index i)).1.continuousOn,
   (λ t o=>(hp t o).1.hasDerivWithinAt),
   (λ t o=>(hp t o).2.1.hasDerivWithinAt),
   (λ t o=>(hp t o).2.2.1.hasDerivWithinAt),
   (λ t o=>⟨(hp t o).2.2.2.1,(hp t o).2.2.2.2.1⟩),?_⟩,
   ⟨aa8,(λ t _=>(Y5 t _).hasDerivWithinAt),
   (λ t _=>(Y5 t _).hasDerivWithinAt),?_⟩⟩
  ·
   intro t o;obtain ⟨_,_,_,_,_,h1,h2,_⟩:=hp t o;exact ⟨h1.trans O,h2.trans O⟩
  ·
   intro t o
   have h:=(hp t o).2.2.2.2.2.2.2
   exact ⟨h.trans O,by simpa only [ampFirst,abk,norm_zero] using hM,
    by simpa only [ampSecond,abk,norm_zero] using hM⟩
 | inr u=>
  have hr:=hc u.1 (N:zP) (T.fF N u.1) (T.dW N u.1)
   (T.Jh N u.1).1 (T.Jh N u.1).2
  have hp:=hr.2 u.2
  have cC:G.lo u.1∈Icc S.lowerBound (1-S.lowerBound):=by
   have hh:=G.range u.1
   exact ⟨by linarith [S.mL],by linarith [S.mL]⟩
  have dU:G.hi u.1∈Icc S.lowerBound (1-S.lowerBound):=by
   have hh:=G.range u.1
   exact ⟨by linarith [S.mL],by linarith [S.mL]⟩
  refine ⟨⟨aa8,(λ t o=>(hp t o).1),(λ t o=>(hp t o).2.1),
   (λ t o=>(hp t o).2.2.1.hasDerivWithinAt),?_,?_⟩,
   ⟨hr.1.continuousOn,(λ t o=>(hp t o).2.2.2.1.hasDerivWithinAt),
   (λ t o=>(hp t o).2.2.2.2.1.hasDerivWithinAt),?_⟩⟩
  ·
   intro t o
   exact (G.gap u.1).R8 (T.Ra u.1).1 (T.Ra u.1).2 cC dU
    ((G.gap u.1).subset u.2 o)
  ·
   intro t o;obtain ⟨_,_,_,_,_,aH,_,_,_⟩:=hp t o
   exact ⟨aH.trans (J u.1),by simpa only [second,abj,abs_zero] using hM⟩
  ·
   intro t o;obtain ⟨_,_,_,_,_,_,hf,cX,ie⟩:=hp t o;exact ⟨hf.trans (J u.1),cX.trans (J u.1),ie.trans (J u.1)⟩
lemma Ue (N:UZ) {t:zP} (ht:t∈Icc 0 (1/2)):
  1<=‖G.Cj N t‖/\‖G.Cj N t‖<=1+4*δ:=by
 obtain ⟨i,hi⟩:=G.cover ht;rw [G.SZ N i hi,jY.norm_wave];exact G.X5 N i hi
end aR.Boxes.fG.Layout.l5
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.Boxes.fG
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} {A:d7 P} (S:fG P A)
def jg (N:UZ) (k:Fd) (u:S.Index):S8:=
 ∫ t in (S.left u)..(S.right u),S.wave N u t*aF.character (-(k:zP)*t)
lemma Iz (N:UZ) (k:Fd) (u:S.Index):
  S.jg N k (S.reflected u)=conj (S.jg N k u):=by
 have hw (t:zP):S.wave N (S.reflected u) t=conj (S.wave N u (1-t)):=by
  simpa only [show (1-(1-t):zP)=t by ring] using S.U7 N u (1-t)
 simp only [jg,S.s6,S.kL,hw];exact Gaps.qU _ _ _ _
lemma Qm (N:UZ) (k:Fd):
  (∑ u:S.Index,S.jg N k u)=
   (∑ u:S.oP,S.jg N k u.val)+
   conj (∑ u:S.oP,S.jg N k u.val):=by
 have t (u:S.Index):VZ (Icc (S.left u) (S.right u))
   (Icc (1-S.right u) (1-S.left u)):=by
  simpa only [S.s6,S.kL] using
   S.qW (Ne.symm (S.Rg u))
 have o:=Partition.w5 S.reflected S.left S.right
  S.wW S.mO S.kL t
 have he:=o.sum_comp (S.jg N k)
 rw [Zo] at he
 simp only [abZ,Partition.vT,XD,Wv,Zr,
  S.Iz] at he
 rw [XL,<-ac7] at he;rw [<-he]
namespace Layout
variable {S} (T:S.Layout)
def mainSum (N:UZ) (k:Fd):S8:=∑ i:Fin T.count,S.jg N k (T.index i)
lemma TV (N:UZ) (k:Fd):
  T.mainSum N k=∑ u:S.oP,S.jg N k u.val:=
 T.order.sum_comp (λ u=>S.jg N k u.val)
lemma WM (N:UZ) (k:Fd):
  T.mainSum N k+conj (T.mainSum N k)=∑ u:S.Index,S.jg N k u:=by
 rw [T.TV,S.Qm]
theorem Pv:∀ᶠ N:UZ in atTop,∀k:Fd,
  ‖(xG (N:zP):S8)*(T.mainSum N k+conj (T.mainSum N k))‖<=1+3*δ:=by
 filter_upwards [S.N9] with N hN k
 rw [T.WM];exact hN k
end Layout
end aR.Boxes.fG
namespace aR.jY
lemma Qr {z g:S8} {r B E:zP}
  (hz:‖(r:S8)*(z+conj z)‖<=B) (hg:‖(r:S8)*g‖<=E):
  ‖(r:S8)*((z+g)+conj (z+g))‖<=B+2*E:=by
 have o:‖(r:S8)*conj g‖=‖(r:S8)*g‖:=by
  simp only [Gq,aag]
 rw [ac9,show (r:S8)*((z+g)+(conj z+conj g))=
  (r:S8)*(z+conj z)+(r:S8)*g+(r:S8)*conj g by ring]
 calc
  _<=(‖(r:S8)*(z+conj z)‖+‖(r:S8)*g‖)+‖(r:S8)*conj g‖:=
   (Yr _ _).trans (JH (Yr _ _) le_rfl)
  _<=(B+E)+E:=JH (JH hz hg) (o ▸ hg)
  _=_:=by ring
lemma XT {δ L:zP} (aw:0< δ) (a7:δ<=1) (hL:L<=7*δ/2):
  1+3*δ+2*(200*xG L+2*δ)<=1+1000*xG δ:=by
 have o:L<=4*δ:=hL.trans (by linarith)
 have t:xG L<=2*xG δ:=by
  have h:=abz o
  rw [aam (by norm_num:(0:zP)<=4),show xG (4:zP)=2 by norm_num] at h
  exact h
 have J:δ<=xG δ:=by
  nlinarith [YO aw.le,XE δ,U4 aw.le (sub_nonneg.mpr a7)]
 nlinarith [XE δ]
end aR.jY
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.Boxes.fG.Layout.l5
variable {n:UZ} {δ:zP} {P:ProjectionData n δ} {A:d7 P}
 {S:fG P A} {T:S.Layout} (G:T.l5)
def U5 (N:UZ) (k:Fd):S8:=∑ i:G.Index,∫ t in (G.left i)..(G.right i),
 G.amp N i t*aF.character ((N:zP)*G.phase i t-(k:zP)*t)
theorem QW
  (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  ∀ᶠ N:UZ in atTop,∀k:Fd,
   xG (N:zP)*‖G.U5 N k+conj (G.U5 N k)‖<=1+1000*xG δ:=by
 filter_upwards [T.Pv,G.fourier] with N c2 bJ
 intro k
 let Z:S8:=∑ j:Fin (T.count+1),∫ t in (T.gapLeft j)..(T.gapRight j),
  (G.gap j).wave N (T.fF N j) (T.dW N j) t*aF.character (-(k:zP)*t)
 have he:G.U5 N k=T.mainSum N k+Z:=G.WQ N k
 have h:=jY.Qr (c2 k) (bJ (k:zP))
 have o:1+3*δ+2*(200*xG (∑ j:Fin (T.count+1),(T.gapRight j-T.gapLeft j))+2*δ)<=
   1+1000*xG δ:=
  jY.XT S.delta_pos (by linarith [S.delta_small]) (T.Yk bp)
 rw [he]
 have hf:=h.trans o
 simpa only [Gq,VN,SK,VK (XE (N:zP))] using hf
end aR.Boxes.fG.Layout.l5
noncomputable section
open Set Filter
open scoped BigOperators ComplexConjugate
theorem OMA.solution:OMA.R_Green84_green_84_variants_littlewood_R2.H2:=by
 classical
 refine ⟨1000,1/100,by norm_num,by norm_num,?_⟩
 intro δ J;obtain ⟨n,_,P,A,_,bp,_,cj⟩:=aR.Boxes.KI J.1 J.2.le;obtain ⟨S⟩:=aR.Boxes.R5 J.1 J.2.le P A bp.2 cj;obtain ⟨T⟩:=S.Wj;obtain ⟨G⟩:=T.Vt;obtain ⟨M,hM,o⟩:=G.packets;refine ⟨y9 (G.Index × Bool),S.lowerBound,M,S.Vf,hM,?_⟩
 filter_upwards [G.QW bp.1] with N b2
 apply aR.jY.Pe G.left G.right G.positive G.inside G.separated
  (λ t O=>G.cover O) N S.lowerBound M (1+1000*δ) (1+1000*xG δ)
  G.phase G.derivative G.first G.second (G.amp N) (G.ampFirst N) (G.ampSecond N)
  (λ i=>(o N i).1) (λ i=>(o N i).2)
  G.oB (G.Cj N) G.QE (G.SZ N)
  (G.BH N).1 (G.BH N).2
 ·
  intro t O
  have h:=G.Ue N O
  exact ⟨h.1,h.2.trans (by linarith [J.1])⟩
 ·
  intro k _;simpa only [aR.Boxes.fG.Layout.l5.U5,Y8] using b2 (k:Fd)
