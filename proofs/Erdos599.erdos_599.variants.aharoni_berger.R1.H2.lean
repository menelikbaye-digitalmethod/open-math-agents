import OMAReductions.R_Erdos599_erdos_599_variants_aharoni_berger_R1
import Mathlib
open _root_ renaming LinearOrder→ LinOrd,WellFoundedLT→ WfLT,IsRegularCardinalOrder→ RegOrder,le_max_left→ leMaxL,le_max_right→ leMaxR,congrArg→ cArg,Disjoint→ Dj,Pairwise→ Pw,IsStationary→ Stat,DecidableEq→ DecEq,Nonempty→ NE,wellFounded_lt→ wfLt,le_of_not_gt→ leNotGt,lt_of_le_of_ne→ ltOfNe,lt_of_not_ge→ ltNotGe,monotone_nat_of_le_succ→ monoSucc,Set→ sT,Finset→ fT,le_rfl→ lR,Monotone→ mT,le_antisymm→ lA,dif_pos→ dP,dif_neg→ dN,le_total→ lT,lt_of_le_of_lt→ lL,NoMaxOrder→ nM,exists_gt→ eG,WellFounded→ wF
open Set renaming range→ ran,disjoint_left→ sDj,mem_singleton_iff→ sSg,mem_iUnion→ sUn,mem_biUnion→ jbs,singleton_subset_iff→ jbt,preimage→ preV,subset_union_right→ sR,subset_union_left→ sL,union_subset_union_right→ uR,union_subset→ uS,iUnion_subset→ iU,range_nonempty→ rN,finite_empty→ fE,subset_iUnion→ sI,subset_sUnion_of_mem→ sM,countable_singleton→ cS,empty_subset→ eS,inter_subset_left→ iL,mem_insert→ mI,insert_subset→ iX
open SimpleGraph.Walk renaming support→ wS,support_map→ wMap,support_copy→ wCopy,support_reverse→ wRev,mem_support_append_iff→ wApp,support_append→ wAppend,length_support→ wLen
open Cardinal renaming le_aleph0_iff_set_countable→ cardCount,mk_le_of_injective→ cardInj,mk_le_mk_of_subset→ cardSub
open Order renaming cof_eq_cardinalMk→ cardCof
open List renaming mem_of_mem_tail→ ofTail,mem_iff_getElem→ atElem,mem_map→ lMp,mem_singleton→ lSg,mem_cons→ lCs,mem_cons_of_mem→ lCm,IsInfix→ lIf,mem_toFinset→ lFs,mem_append→ lAp,append_assoc→ jas,disjoint_of_nodup_append→ jat,getElem?_eq_getElem→ jau,getElem?_eq_some_iff→ jav,getLast?_eq_some_getLast→ jaw,infix_iff_getElem?→ jax,inj_on_of_nodup_map→ jay,map_dropLast→ jaz,map_tail→ jba,mem_append_left→ jbb,mem_cons_self→ jbc,mem_of_getElem?→ jbd,mem_reverse→ jbf,nodup_append→ jbg,nodup_cons→ jbh,ofFn→ jbi
open Finset renaming disjoint_left→ fDj,mem_biUnion→ jae,mem_erase→ jaf,mem_filter→ jag,mem_image→ jah,mem_insert_of_mem→ jai,mem_insert_self→ jaj,mem_map→ jak,mem_range→ jal,mem_toLeft→ jam,not_disjoint_iff→ jan,not_nonempty_iff_eq_empty→ jao
open Subtype renaming ext→ sEx
open Or renaming inl→ oIl,inr→ oIr
open Classical renaming arbitrary→ jaa,byContradiction→ jab,choice→ jac
open Function renaming update_of_ne→ jaq,update_self→ jar,Injective→ iJ
open Nat renaming add_assoc→ jbj,add_comm→ jbk,add_sub_of_le→ jbl,eq_zero_of_le_zero→ jbm,le_induction→ jbn,lt_succ_self→ jbo,not_lt_zero→ jbp,pos_of_ne_zero→ jbq,zero_le→ jbr
open Relation renaming ReflTransGen → Steps

alias SimpleGraph.Walk.ps:=SimpleGraph.Walk.support_toPath_subset_support
alias SimpleGraph.Walk.sm:=SimpleGraph.Walk.start_mem_support
alias SimpleGraph.Walk.em:=SimpleGraph.Walk.end_mem_support
alias SimpleGraph.Walk.ts:=SimpleGraph.Walk.support_takeUntil_subset_support
alias SimpleGraph.Walk.ds:=SimpleGraph.Walk.support_dropUntil_subset_support
alias SimpleGraph.Walk.fm:=SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts
alias SimpleGraph.Walk.sn:=SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts
alias SimpleGraph.Walk.endOff:=SimpleGraph.Walk.endpoint_notMem_support_takeUntil
alias SimpleGraph.Walk.mapInd:=SimpleGraph.Walk.map_induce
abbrev UG (V:Type):=SimpleGraph V
open Function (Injective Surjective)
open Subtype (val val_injective)
alias SimpleGraph.Walk.IsPath.nd := SimpleGraph.Walk.IsPath.support_nodup
alias SimpleGraph.Walk.gp := SimpleGraph.Walk.getVert_eq_support_getElem?
alias SimpleGraph.Walk.td := SimpleGraph.Walk.darts_takeUntil_subset_darts
alias SimpleGraph.Walk.mf := SimpleGraph.Walk.mem_darts_iff_fst_snd_infix_support
alias SimpleGraph.Walk.ct := SimpleGraph.Walk.cons_tail_support
alias ⟨dm,dr⟩ := Set.disjoint_left
alias ⟨lm,lr⟩ := List.mem_map
-- Compactness reduction adapted from Erdos599.erdos_599.R2 by @yuka30240.
-- Finite Menger proof and integration for @aliuyar1234.
variable {V:Type}{G:UG V}{A B:Set V}
open SimpleGraph renaming Walk → wk
abbrev Br {I:Type} {a b:I->V} (p:∀i,G.Walk (a i) (b i)):=Pw λi j=>Dj {z|z∈wS (p i)} {z|z∈wS (p j)}
abbrev Bl:=Cardinal.{0}
abbrev Bo (V:Type):=V->V->Prop
noncomputable section
open scoped Classical
open Cardinal renaming aleph0→ az0
open SimpleGraph.Embedding renaming induce→ indEmb
open Option.some renaming inj→ soInj,injEq→ soEq
open Sum.inl renaming inj→ ilInj
open Sum.inr renaming inj→ irInj
open Prod renaming fst→ fst
open Nat renaming sub_add_cancel→ subAdd
open Eq renaming subst→ eqSub
open SimpleGraph.Walk renaming exists_length_eq_zero_iff→ walkZero,isPath_map_iff_of_injective→ mapPath,darts_append→ dApp
abbrev SimpleGraph.Walk.ind := @SimpleGraph.Walk.induce
abbrev SimpleGraph.ind := @SimpleGraph.induce
alias Exists.cs := Exists.choose_spec
alias Or.rl := Or.resolve_left
alias Or.rr := Or.resolve_right
alias List.fs := List.finite_toSet
alias Finset.fs := Finset.finite_toSet
open Set renaming mem_ofPred_eq→ mOE,sdiff_subset→ sS,countable_coe_iff→ cCI,finite_singleton→ fS',ext_iff→ eI,mem_insert_iff→ mII,mem_union→ mU
open Finset renaming surj_on_of_inj_on_of_card_le→ sOOIOOCL,card_le_card→ cLC,mem_toRight→ mT',range→ ran''
open Function renaming iterate_succ_apply'→ iSA
open Nat renaming find_spec→ fS,find_min'→ fM,rec→ rec',le_succ_of_le→ lSOL,add_left_cancel→ aLC,lt_succ_of_le→ lSOL',find_min→ fM',min_eq_right→ mER,sub_pos_of_lt→ sPOL,le_succ→ lS
open SimpleGraph.Walk renaming nil→ nil',isPath_copy→ iC,isPath_def→ iD,cons_isPath_iff→ cII,darts_copy→ dC,support_reverse→ sR'',take_length→ tL,drop_length→ dL,take_getVert→ tG,drop_getVert→ dG,getVert_length→ gL,support_take→ sT',adj_of_infix_support→ aOIS
open _root_ renaming subset_rfl→ sR',max_lt→ mL,lt_or_gt_of_ne→ lOGON,lt_trichotomy→ lT',decide_eq_false→ dEF
open List renaming append_nil→ aN,Subset→ Sub,dropLast_subset→ dS,singleton_append→ sA,mem_append_right→ mAR,reverse→ rev',take_prefix→ tP,map_map→ mM,map_id→ mI'
open Classical renaming choose→ cho
open Order renaming cof_le→ cL
open Set.Finite renaming induction_on→ iO
open Cardinal renaming mk_union_le→ mUL,mk_set_le→ mSL,mk_image_le→ mIL,exists_ord_eq_type_lt→ eOETL,mk→ mk'',mk_le_aleph0→ mLA,le_mk_iff_exists_subset→ lMIES,le_def→ lD,add_lt_of_lt→ aLOL,mk_range_le→ mRL,aleph0_pos→ aP
open And renaming left→ lef,intro→ int
open Relation.ReflTransGen renaming head_induction_on→ hIO,refl→ ref'
open IsWellFounded renaming rank→ ran',rank_lt_of_rel→ rLOR
open Fin renaming last→ las,le_last→ lL',exists_succ_eq_of_ne_zero→ eSEONZ
namespace OMA.DJ
def H2:Prop:=
 ∀(V:Type) [Fintype V] [DecEq V] (G:UG V) (A B:sT V),
  let paths:sT (fT V):={s | ∃a∈A,∃b∈B,∃p:wk G a b,
   p.IsPath/\(wS p).toFinset=s}
  ∃(F:fT (fT V)) (C:fT V),↑F⊆paths/\(F:sT (fT V)).Pairwise Dj/\C.card<=F.card/\∀s∈paths,∃v∈C,v∈s
lemma HS (i:H2) [DecEq V]
  (G:UG V) (A B:sT V) (U:fT V):
  let P:sT (fT V):={s | ∃a∈A,∃b∈B,∃p:wk G a b,
   p.IsPath/\(wS p).toFinset=s}
  ∃(F:fT (fT V)) (C:fT V),
   (∀s∈F,s∈P/\s⊆U)/\(F:sT (fT V)).Pairwise Dj/\C⊆U/\C.card<=F.card/\∀s∈P,s⊆U->∃v∈C,v∈s:=by
 intro P;let f:G.ind (U:sT V) ↪g G:=indEmb _;let e:U ↪ V:=⟨val,val_injective⟩;let d:fT U ↪ fT V:=⟨_,Finset.map_injective e⟩;have c {a b:U} (p:(G.ind (U:sT V)).Walk a b):
   (wS (p.map f.toHom)).toFinset=(wS p).toFinset.map e:=by
  ext v;simp only[wMap,lFs,lMp,jak];rfl
 have j (s:fT U):s.map e⊆U:=by
  intro v y;obtain⟨u,_,rfl⟩:=jak.1 y;exact u.2
 have⟨F,C,L,K,r,k⟩:=
  i U (G.ind U) (preV val A) (preV val B)
 refine⟨F.map d,C.map e,?_,?_,j C,by simpa using r,?_⟩
 ·intro s D;obtain⟨t,z,rfl⟩:=jak.1 D;obtain⟨a,ha,b,hb,p,E,rfl⟩:=L z;exact⟨⟨a.1,ha,b.1,hb,_,E.map f.injective,c p⟩,j _⟩
 ·intro s D t z H;obtain⟨N,n,rfl⟩:=jak.1 D;obtain⟨M,m,rfl⟩:=jak.1 z;exact(Finset.disjoint_map e).2 (K n m (λh=>H (cArg d h)))
 ·rintro s ⟨a,ha,b,hb,p,E,rfl⟩ hsU;have I (v) (y:v∈wS p):=hsU (lFs.2 y);let q:=p.ind U I;have J:=p.mapInd I;have⟨v,l,y⟩:=k _ ⟨_,ha,_,hb,q,(wk.isPath_map_iff_of_injective f.injective).1 (J.symm▸E),rfl⟩;refine⟨v.1,jak.2 ⟨v,l,rfl⟩,?_⟩;exact ((cArg (λw:wk G a b=>(wS w).toFinset) J.symm).trans (c q)).symm▸ jak.2 ⟨v,y,rfl⟩
lemma CV  (M:sT (fT V)) (g:M.Pairwise Dj)
 (U:fT V):
 ∃D:fT (fT V),∀d,d∈D↔d∈M/\¬Dj d U:=by
 let a (v:V):sT (fT V):={d|d∈M/\v∈d};have b (v:V):(a v).Finite:=by
  apply Set.Subsingleton.finite;intro d h e f
  by_contra c
  exact fDj.1 (g h.1 f.1 c) h.2 f.2
 refine⟨(U.fs.biUnion (λv _=>b v)).toFinset,λd=>?_⟩
 simp only[Set.Finite.mem_toFinset,sUn,SetLike.mem_coe,exists_prop,
  a,mOE,jan]
 grind
lemma HR  (P M:sT (fT V)) (J:M⊆P)
 (G:∀d∈M,d.Nonempty) (E:M.Pairwise Dj)
 (m:∀D F:fT (fT V),↑D⊆M->↑F⊆P->(F:sT (fT V)).Pairwise Dj->(∀d∈M,d∉D->∀s∈F,Dj d s)->F.card<=D.card)
 (g:∀U:fT V,∃(F:fT (fT V)) (C:fT V),
  (∀s∈F,s∈P/\s⊆U)/\(F:sT (fT V)).Pairwise Dj/\C⊆U/\C.card<=F.card/\∀s∈P,s⊆U->∃v∈C,v∈s)
 (T:fT P):
 ∃f:∀i:M,↥i.1,∀s∈T,∃i:M,(f i).1∈s.1:=by
 let W:=T.biUnion (λs=>s.1)
 have⟨D,I⟩:=CV M E W;have a:(D:sT (fT V))⊆M:=λd h=>((I d).1 h).1
 have⟨F,C,H,r,_,t,c⟩:=g (W∪D.biUnion id);have k (d) (y:d∈D):=c d (J (a y)) ((λv w=>
  Finset.mem_union_right _ (jae.2 ⟨d,y,w⟩)))
 choose f hfC hfd using k
 let b (i:M):↥i.1:=if h:_ then ⟨_,hfd i.1 h⟩
  else ⟨_,(G i.1 i.2).cs⟩
 refine⟨b,?_⟩;intro s z;have⟨v,o,w⟩:=c s.1 s.2 (λv w=>
  Finset.mem_union_left _ (jae.2 ⟨s,z,w⟩));obtain⟨d,y,rfl⟩:=(sOOIOOCL f hfC (λd e h₁ h₂ h=>by
  by_contra q
  exact fDj.1 (E (a h₁) (a h₂) q)
   (hfd d h₁) (h▸hfd e h₂)) (by
    apply t.trans (m D F a (λs z=>(H s z).1) r ?_)
    intro d A x s z;refine fDj.2 (λ{v} w hvs=>?_)
    rcases Finset.mem_union.1 ((H s z).2 hvs) with hw|hpacked
    ·exact x ((I d).2 ⟨A,jan.2 ⟨v,w,hw⟩⟩)
    ·have⟨e,y,n⟩:=jae.1 hpacked;exact fDj.1 (E A (a y) (λh=>x (h▸y))) w n)) v o;exact⟨⟨d,a y⟩,by simpa[b,y] using w⟩
lemma HT  (P M:sT (fT V)) (o:M.Pairwise Dj)
 (b:∀T:fT P,∃f:∀i:M,↥i.1,
  ∀s∈T,∃i:M,(f i).1∈s.1):
 ∃f:∀i:M,↥i.1,∀s:P,∃i:M,(f i).1∈s.1:=by
 let:TopologicalSpace V:=⊥;let:DiscreteTopology V:=⟨rfl⟩;let X:=(i:M)->↥i.1;let a (s:P):sT X:={f | ∃i:M,(f i).1∈s.1};have e:(⋂ s,a s).Nonempty:=by
  apply CompactSpace.iInter_nonempty (λ(s:P)=>by
   have⟨D,l⟩:=CV M o s.1;let c (d:D):M:=⟨d.1,((l _).1 d.2).1⟩;have j:a s=⋃ d:D,{f:X | (f (c d)).1∈s.1}:=by
    ext f;constructor
    ·rintro⟨i,hi⟩;exact sUn.2 ⟨⟨i.1,((l i.1).2 ⟨i.2,jan.2
      ⟨_,(f i).2,hi⟩⟩)⟩,hi⟩
    ·intro h;have⟨d,m⟩:=sUn.1 h;exact⟨c d,m⟩
   rw[j];apply isClosed_iUnion_of_finite;intro d;exact s.1.fs.isClosed.preimage
    (continuous_subtype_val.comp (continuous_apply _)));intro T;have⟨f,k⟩:=b T;exact⟨f,Set.mem_iInter₂.2 k⟩
 have⟨f,k⟩:=e;exact⟨f,Set.mem_iInter.1 k⟩
def BH (G:UG V) (A B:sT V):Prop:=
 ∃(ι:Type) (a b:ι->V) (p:∀i,wk G (a i) (b i)) (S:sT V),
    (∀i,a i∈A)/\(∀i,b i∈B)/\(∀i,(p i).IsPath)/\(Br p)/\S⊆{v | ∃i,v∈wS (p i)}/\(∀i,∃! v,v∈S/\v∈wS (p i))/\
    ∀a'∈A,∀b'∈B,∀q:wk G a' b',q.IsPath->∃v∈wS q,v∈S
def Supports  [DecEq V] (G:UG V) (A B:sT V):sT (fT V):=
 {s | ∃a∈A,∃b∈B,∃p:wk G a b,p.IsPath/\(wS p).toFinset=s}
end OMA.DJ
namespace OMA.ES
open SimpleGraph
variable {I:Type} (G:UG V) (A B:sT V)
private def Step:V ⊕ I->V ⊕ I->Prop
 | .inl x,.inl y=>x=y\/G.Adj x y
 | .inr _,.inl y=>y∈A
 | .inl x,.inr _=>x∈B
 | .inr _,.inr _=>False
def ER (C:fT V):Prop:=
 ∀a∈A,∀b∈B,∀w:wk G a b,∃v∈wS w,v∈C
lemma DI [DecEq V] (X Y:fT V)
 (ha:∀x∈A,x∈Y) (hb:∀x∈B,x∉X)
 (k:∀x∈X,∀y,G.Adj x y->y∈Y):ER G A B (Y \X):=by
 intro a f b d w;have c {u v:V} (w:wk G u v) (i:u∈Y) (h:v∉X):
   ∃z∈wS w,z∈Y \X:=by
  induction w with
  | nil=>exact⟨_,Walk.sm _,Finset.mem_sdiff.2 ⟨i,h⟩⟩
  | @cons u t v e w ih=>
   by_cases g:u∈X
   ·grind
   ·exact⟨u,Walk.sm _,Finset.mem_sdiff.2 ⟨i,g⟩⟩
 exact c w (ha a f) (hb b d)
lemma assignment [Fintype V] (k:ℕ)
 (d:∀C,ER G A B C->k<=C.card):
 ∃f:V ⊕ Fin k->V ⊕ Fin k,iJ f/\∀x,Step G A B x (f x):=by
 let t (x:V ⊕ Fin k):=Finset.univ.filter (Step G A B x);have e (s:fT (V ⊕ Fin k)):s.card≤(s.biUnion t).card:=by
  let N:=s.biUnion t;have a {x y} (l:x∈s) (h):y∈N:=
   jae.2 ⟨x,l,jag.2 ⟨Finset.mem_univ _,h⟩⟩
  have c:s.toLeft⊆N.toLeft:=λx l=>
   jam.2 (a (jam.1 l) (oIl rfl))
  have m:=cLC c;have o:=s.card_toLeft_add_card_toRight;have n:=N.card_toLeft_add_card_toRight;change s.card<=N.card;rcases s.toRight.eq_empty_or_nonempty with h|⟨i,hi⟩
  ·grind
  have v:s.toRight.card<=k:=by simpa using s.toRight.card_le_univ
  by_cases hb:∃x∈B,x∈s.toLeft
  ·have⟨x,l,b⟩:=hb;simp[(Finset.eq_univ_of_forall λj=>
    mT'.2 (a (jam.1 b) l))] at n;omega
  ·have h:=d _ (DI G A B _ _
    (λy hy=>jam.2 (a (mT'.1 hi) hy))
    (λx l b=>hb ⟨x,l,b⟩)
    (λx l y he=>jam.2 (a (jam.1 l) (oIr he))));have q:=Finset.card_sdiff_add_card_eq_card c;omega
 have⟨f,r,p⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 e;exact⟨f,r,λx=>(jag.1 (p x)).2⟩
private inductive Trace (f:V ⊕ I->V ⊕ I) (i:I):V->Prop where
 | start {v}:f (.inr i)=.inl v->Trace f i v
 | step {u v}:Trace f i u->f (.inl u)=.inl v->Trace f i v
lemma Trace.unique {f:V ⊕ I->V ⊕ I} (a:iJ f)
 {i j:I} {v:V} (hi:Trace f i v) (b:Trace f j v):i=j:=by
 induction hi with
 | start h=>
  cases b with
  | start h'=>exact irInj (a (h.trans h'.symm))
  | step _ h'=>cases a (h.trans h'.symm)
 | step hp h ih=>
  cases b with
  | start h'=>cases a (h.trans h'.symm)
  | step hq h'=>
   cases ilInj (a (h.trans h'.symm));exact ih hq
lemma Do {f:V ⊕ I->V ⊕ I} (h:∀x,Step G A B x (f x))
 {i:I} {v:V} (d:Trace f i v):
 ∃a∈A,∃w:wk G a v,∀z∈wS w,Trace f i z:=by
 have b {x y} (e:f x=y):=e▸h x
 induction d with
 | start he=>
  refine⟨_,b he,.nil,?_⟩;simpa using Trace.start he
 | @step u v hp he ih=>
  have⟨a,ha,w,c⟩:=ih;rcases b he with rfl|hadj
  ·exact⟨a,ha,w,c⟩
  ·refine⟨a,ha,w.append hadj.toWalk,λz hz=>?_⟩
   rcases(wApp ..).1 hz with hz|hz
   ·exact c z hz
   ·have:z=u\/z=v:=by simpa using hz
    rcases this with rfl|rfl
    ·exact hp
    ·exact hp.step he
end OMA.ES
namespace OMA.ES
lemma Jh:DJ.H2:=by
 intro V _ _ G A B P;let g (k:ℕ):=∃C:fT V,ER G A B C/\C.card=k;have n:∃k,g k:=⟨_,Finset.univ,
  λa _ _ _ w=>⟨a,w.sm,Finset.mem_univ _⟩,rfl⟩
 let k:=Nat.find n;obtain⟨C,hc,hcsize⟩:g k:=fS n;have⟨f,y,m⟩:=assignment G A B k
  (λC h=>fM n ⟨C,h,rfl⟩)
 have l (i):∃s∈P,s.Nonempty/\∀v∈s,Trace f i v:=by
  have⟨v,r,E⟩:=(show ∃v∈B,Trace f i v from by
    have b {x y} (e:f x=y):=e▸m x
    by_contra o
    have a (n:ℕ):∃v,f^[n+1] (.inr i)=.inl v/\Trace f i v:=by
     induction n with
     | zero=>
      cases he:f (.inr i) with
      | inl v=>exact⟨v,he,.start he⟩
      | inr j=>exact False.elim (b he)
     | succ n ih=>
      have⟨u,k,d⟩:=ih;rw[iSA,k];cases he:f (.inl u) with
      | inl v=>exact⟨v,rfl,d.step he⟩
      | inr j=>exact(o ⟨u,b he,d⟩).elim
    have⟨n,c,l⟩:=Function.mem_periodicPts.1 (y.mem_periodicPts (.inr i));obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero c.ne';have⟨v,g,_⟩:=a m;cases g.symm.trans l);have⟨a,ha,w,D⟩:=Do G A B m E;let p:=w.toPath;exact⟨_,⟨a,ha,v,r,p.1,p.2,rfl⟩,
   ⟨a,lFs.2 p.1.sm⟩,
   λz hz=>D z (w.ps (lFs.1 hz))⟩
 choose s hs hn htrace using l
 have c {i j:Fin k} {v:V} (h:v∈s i) (F:v∈s j):i=j:=
  Trace.unique y (htrace i v h) (htrace j v F)
 have o:iJ s:=by
  intro i j u;have⟨v,r⟩:=hn i;exact c r (u▸r)
 refine⟨Finset.univ.image s,C,?_,?_,?_,?_⟩
 ·grind
 ·intro d x e u t;obtain⟨i,_,rfl⟩:=jah.1 x;obtain⟨j,_,rfl⟩:=jah.1 u;exact fDj.2 (λ{v} r hv'=>t (cArg s (c r hv')))
 ·simp[Finset.card_image_of_injective _ o,hcsize]
 ·rintro d ⟨a,ha,b,hb,w,_,rfl⟩;have⟨v,r,q⟩:=hc a ha b hb w;exact⟨v,q,lFs.2 r⟩
end OMA.ES
namespace OMA.Web
open SimpleGraph DJ
def FW (G:UG V) (A B:sT V):Prop:=
 ∀(T:sT V) (b:T->V) (q:∀t:T,wk G (b t) t.1),
   (∀t,b t∈A)->(∀t,(q t).IsPath)->(∀t,(∀x∈(wS (q t)).tail,x∉A)/\∀x∈(wS (q t)).dropLast,x∉B)->(Br q)->(∀u∈A,∀v∈B,∀w:wk G u v,w.IsPath->
    ∃x∈wS w,x∈T)->∀x∈A,∃t,b t=x
def Lk (G:UG V) (A B:sT V):Prop:=
 ∃(b:A->V) (p:∀a:A,wk G a.1 (b a)),
   (∀a,b a∈B)/\(Br p)
-- Wave data and concatenation adapted from @dk8827.
end OMA.Web
open SimpleGraph
namespace OMA.Web
section
open DJ
-- Source trimming adapted from the R1.H2.R1.H2 proof by AttaQ.
lemma Cq {u t:V}
 (w:wk G u t) (m:u∈A) (l:w.IsPath):
 ∃x∈A,∃q:wk G x t,q.IsPath/\wS q ⊆ wS w/\∀y∈(wS q).tail,y∉A:=by
 have h:∃n,(∃x∈A,∃q:wk G x t,
  q.IsPath/\wS q ⊆ wS w/\q.length=n):=⟨_,u,m,w,l,Sub.refl _,rfl⟩;have⟨x,k,q,e,c,i⟩:=fS h;refine⟨x,k,q,e,c,?_⟩;intro y f p;have b:=ofTail f;have d:y≠x:=by
  rintro rfl;exact(jbh.1 (by simpa using e.nd)).1 f
 have j:=q.length_dropUntil_lt_length b d;have g:=fM h (
  ⟨y,p,_,e.dropUntil b,
   λ_ hm=>c (q.ds b hm),rfl⟩)
 omega
lemma FW.cover {I:Type}
 (k:FW G A B) (a b:I->V) (p:∀i,wk G (a i) (b i))
 (ha:∀i,a i∈A) (n:∀i,(p i).IsPath)
 (r:∀i,(∀x∈(wS (p i)).tail,x∉A)/\∀x∈(wS (p i)).dropLast,x∉B)
 (o:(Br p))
 (m:∀x∈A,∀y∈B,∀w:wk G x y,w.IsPath->∃v∈wS w,v∈ran b):∀x∈A,∃i,a i=x:=by
 let c (t:ran b):=t.2.choose;let q (t:ran b):=(p (c t)).copy rfl t.2.cs;have d (t):wS (q t)=wS (p _):=wCopy ..;intro x j;have⟨t,l⟩:=(k _ _ q (λt=>ha _) (λ t=>by simpa[q] using n (c t)) (λt=>d t▸r _)
  (λ{s t} hst=>by
   change Dj {v|v∈wS (q s)} {v|v∈wS (q t)};rw[d,d];exact o (λh=>hst (sEx (s.2.cs.symm.trans ((cArg b h).trans t.2.cs)))))
  m) x j;exact⟨c t,l⟩
lemma FW.rawCover {I:Type} (H:FW G A B) {a t:I->V} (p:∀i,wk G (a i) (t i))
 (ha:∀i,a i∈A) (dis:Br p)
 (cut:∀u∈A,∀v∈B,∀w:wk G u v,w.IsPath->∃z∈wS w,z∈ran t)
 {x:V} (hx:x∈A):∃i,x∈wS (p i):=by
 choose y src q simple sub first using λi=>Cq _ (ha i) (p i).toPath.2
 have within (i:I) {z} (m:z∈wS (q i)):= (p i).ps (sub i m)
 have last (i:I) (z) (m:z∈(wS (q i)).dropLast):z∉B:=by
  intro hb
  have nd:((wS (q i)).dropLast ++ [t i]).Nodup:=by simpa using (simple i).nd
  have g:=dS _ m
  obtain⟨_,hit,j,rfl⟩:=cut _ (src i) _ hb _ ((simple i).takeUntil g)
  by_cases eq:i=j
  ·subst j;exact Walk.endOff (simple i) g (λe=>jat nd m (by simp[e])) hit
  ·exact dm (dis eq) (within i ((q i).ts g hit)) (p j).em
 have⟨i,eq⟩:=H.cover y t q src simple (λi=>⟨first i,last i⟩)
  (λ{i j} ne=>dr λ_ h k=>dm (dis ne) (within i h) (within j k)) cut x hx
 exact⟨i,eq▸within i (q i).sm⟩
lemma FW.EW
 (Z:FW G A B) (D:sT V) (hD:D⊆A):
 FW (G.ind Dᶜ) (preV val A) (preV val B):=by
 intro T b q hb hp W hd hs x X;let R:=Dᶜ;let a:G.ind R ↪g G:=indEmb _;let N:D ⊕ T->V:=Sum.elim val (λt=>(b t).1)
 let M:D ⊕ T->V:=Sum.elim val (λt=>t.1.1)
 let K:∀i,wk G (N i) (M i)
  | .inl _=>.nil
  | .inr t=>(q t).map a.toHom
 have f (t:T):wS (K (.inr t))=(wS (q t)).map val:=
  wMap ..
 have sub (t:T) {v} (h:v∈wS (K (.inr t))):v∉D:=by
  obtain⟨y,_,rfl⟩:=lm (f t ▸h);exact y.2
 have n:=Z.cover N M K (λi=>by
  cases i with
  | inl d=>exact hD d.2
  | inr t=>exact hb t) (λi=>by
  cases i with
  | inl d=>exact Walk.IsPath.nil
  | inr t=>exact(hp t).map a.injective) (λi=>by
  cases i with
  | inl d=>
   change (∀x∈([d.1]).tail,x∉A)/\∀x∈([d.1]).dropLast,x∉B;simp
  | inr t=>
   rw[f,←jba,←jaz];constructor
   ·grind
   ·intro y Q;obtain⟨u,J,rfl⟩:=lm Q;exact(W t).2 u J) (by
  intro i j L;apply dr;intro v hi O;cases i with
  | inl d=>
   have I:v=d.1:=by simpa[K,N,M] using hi
   subst v;cases j with
   | inl e=>
    exact L (cArg Sum.inl (sEx (by simpa[K,N,M] using O)))
   | inr t=>exact sub t O d.2
  | inr s=>
   cases j with
   | inl d=>
    exact sub s hi ((by simpa[K,N,M] using O)▸d.2)
   | inr t=>
    have⟨u,E,C⟩:=lm (f s ▸hi);have⟨w,p,o⟩:=lm (f t ▸O);have I:=sEx (C.trans o.symm);exact dm (hd (λI=>L (cArg Sum.inr I))) E (I▸p))
  (by
   intro u U v S w Y;by_cases c:∃z∈wS w,z∈D
   ·have⟨z,P,J⟩:=c;exact⟨z,P,.inl ⟨z,J⟩,rfl⟩
   ·have m (z) (P:z∈wS w):z∈R:=λJ=>c ⟨z,P,J⟩
    have k:=w.mapInd m;have⟨r,hr,F⟩:=hs _ U _ S (w.ind R m) ((mapPath a.injective).1 (k.symm▸Y));refine⟨r.1,?_,.inr ⟨r,F⟩,rfl⟩;exact ((cArg (λy:wk G u v=>wS y) k.symm).trans (wMap ..)).symm▸lr ⟨r,hr,rfl⟩)
 first | omega | grind (splits := 2)
def Options [DecEq V] (G:UG V) (A B:sT V) (a:A):
  sT (fT V):=
 {s | ∃b∈B,∃p:wk G a.1 b,
  p.IsPath/\(wS p).toFinset=s/\∀x∈s,x∈A->x=a.1}
def Bv (G:UG V) (A B:sT V) (a:A):Prop:=
 ∃b∈B,∃p:wk G a.1 b,p.IsPath/\(∀x∈wS p,x∈A->x=a.1)/\FW (G.ind {x|x∉ wS p}) (preV val A) (preV val B)
open Set
def FO (G:UG V) (A B D:sT V):Prop:=
 FW (G.ind Dᶜ) (preV val A) (preV val B)
structure SR (G:UG V) (A B:sT V) (a:A) (T:sT V):Prop where
 root:a.1∈T
 only:∀x∈T,x∈A->x=a.1
 AH:∀x∈T,∃p:wk G a.1 x,∀z∈wS p,z∈T
 free:∀D⊆T,a.1∈D->D.Finite->FO G A B D
lemma SR.singleton (a:A)
  (b:FW G A B):SR G A B a {a.1} where
 root:=rfl
 only:=λ_ hx _=>hx
 AH:=by
  rintro x (rfl:x=a.1);exact⟨.nil,by simp⟩
 free:=λD hD _ _=>b.EW D (hD.trans (jbt.2 a.2))
lemma FW.If
 (h:FW G A B) (a:A):∃T,Maximal (SR G A B a) T:=by
 have⟨T,_,j⟩:=zorn_subset_nonempty ({T|SR G A B a T}) (λc hc chain hne=>by
  have⟨s,g⟩:=hne;refine⟨_,?_,λ_ e=>sM e⟩
  refine⟨sM g (hc g).root,?_,?_,?_⟩
  ·rintro x ⟨t,e,hx⟩;exact(hc e).only _ hx
  ·rintro x ⟨t,e,hx⟩;have⟨p,i⟩:=(hc e).AH x hx;exact⟨p,λz hz=>sM e (i z hz)⟩
  ·intro D k ha f;have⟨t,e,d⟩:=chain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion
    ⟨s,g⟩ f k
   exact(hc e).free D d ha f) _ (SR.singleton a h)
 exact⟨T,j⟩
lemma SR.Gb {T:sT V}
 {a:A} (c:Maximal (SR G A B a) T) {u x:V}
 (m:u∈T) (d:G.Adj u x) (j:x∉T) (q:x∉A):
 ∃F⊆T,F.Finite/\a.1∈F/\¬FO G A B (insert x F):=by
 have⟨g,o⟩:=c
 by_contra! n
 apply j;apply o (y:=insert x T) _ (subset_insert _ _) (mI _ _);refine⟨mem_insert_of_mem _ g.root,?_,?_,?_⟩
 ·rintro z (rfl|hz) hzA
  ·exact(q hzA).elim
  ·exact g.only z hz hzA
 ·rintro z (rfl|hz)
  ·have⟨p,i⟩:=g.AH u m;refine⟨p.concat d,?_⟩;intro y f;rw[Walk.support_concat] at f;grind (splits := 3)
  ·have⟨p,i⟩:=g.AH z hz;exact⟨p,λy f=>mem_insert_of_mem _ (i y f)⟩
 ·intro D l ha k;by_cases b:x∈D
  ·have e:a.1∈D \{x}:=⟨ha,λhe=>j (he▸g.root)⟩
   have h:=n _ (by
    intro y f;exact(l f.1).rl f.2) k.sdiff e;rwa [insert_sdiff_singleton,insert_eq_of_mem b] at h
  ·apply g.free D _ ha k;intro y f;exact(l f).rl (λhe=>b (he▸f))
lemma IA {Q T:sT V}
 (hb:Dj Q B)
 (d:∀x∈Q,∀y∉Q,G.Adj x y->∀b∈B,∀w:wk G y b,
  (∀z∈wS w,z∉Q)->∃z∈wS w,z∈T)
 {a b:V} (w:wk G a b) (i:b∈B) (k:∀z∈wS w,z∉T):
 ∀z∈wS w,z∉Q:=by
 induction w with
 | nil=>
  simpa using(λh=>dm hb h i)
 | @cons x y b hxy w ih=>
  have e:=ih i (λz f=>k z (lCm _ f));have g:x∉Q:=by
   intro g;have⟨z,f,j⟩:=d x g y (e y w.sm) hxy b i w e;exact (λz f=>k z (lCm _ f)) z f j
  first | omega | grind (splits := 2)
lemma JJ {Q T:sT V}
 (hb:Dj Q B)
 (c:∀x∈Q,∀y∉Q,G.Adj x y->∀b∈B,∀w:wk G y b,
  (∀z∈wS w,z∉Q)->∃z∈wS w,z∈T)
 (e:∀a∈A \Q,∀b∈B,∀w:wk G a b,
  (∀z∈wS w,z∉Q)->∃z∈wS w,z∈T):
 ∀a∈A,∀b∈B,∀w:wk G a b,∃z∈wS w,z∈T:=by
 intro a ha b f w
 by_contra! h
 have d:=IA hb c w f h;have⟨z,g,i⟩:=e a ⟨ha,d a w.sm⟩ b f w d;exact h z g i
lemma FW.augment [DecEq V]
 (W:FW G A B) (M:sT (fT V))
 (S:M⊆Supports G A B) (Q:M.Pairwise Dj)
 {x:V} (T:x∈A) (r:∀s∈M,x∉s):
 ∃D F:fT (fT V),↑D⊆M/\↑F⊆Supports G A B/\(F:sT (fT V)).Pairwise Dj/\(∀d∈M,d∉D->∀s∈F,Dj d s)/\D.card< F.card:=by
 by_contra! e
 choose a ha b hb p hp he using (λ(i:M)=>S i.2)
 have mem (i:M) (z:V):z∈wS (p i)↔z∈i.1:=by
  rw[←he,lFs]
 have P (s) (I:s∈M):s.Nonempty:=by
  let i:M:=⟨s,I⟩;exact⟨a i,(mem i _).1 (p i).sm⟩
 have⟨f,Y⟩:=HT _ M Q (HR _ M S P Q e
  (HS OMA.ES.Jh G A B))
 let t (i:M):=(f i).1;let q (i:M):=(p i).takeUntil _ ((mem i _).2 (f i).2)
 have⟨i,hit⟩:=W.rawCover q ha (λ{i j} ne=>dr λ_ h k=>fDj.1 (Q i.2 j.2 (λe=>ne (sEx e)))
  ((mem i _).1 ((p i).ts _ h)) ((mem j _).1 ((p j).ts _ k))) (by
  intro u N v U w L;have⟨i,hi⟩:=Y ⟨_,u,N,v,U,w,L,rfl⟩;exact⟨t i,lFs.1 hi,i,rfl⟩) T
 exact r i i.2 ((mem i _).1 ((p i).ts _ hit))
open Cardinal Order Set
section
variable {α:Type}[LinOrd α][WfLT α][RegOrder α]
lemma Gg (j:az0< cof α) (C:α->sT α) (e:∀i,IsClub (C i)):
 IsClub {x | ∀i< x,x∈C i}:=by
 constructor
 ·have m:{x | ∀i< x,x∈C i}=⋂ i,(Iic i∪C i):=by
   ext x;simp only[mem_ofPred_eq,mem_iInter,mem_union,mem_Iic];grind (splits := 3)
  rw[m];exact .iInter λi=>(dirSupClosed_Iic i).union (e i).dirSupClosed
 ·intro a;have:NE α:=⟨a⟩;let:=WfLT.toOrderBot α;let:=WfLT.conditionallyCompleteLinearOrderBot α;have d (x:α):IsClub (⋂ i:Iio x,C i):=by
   apply IsClub.iInter (ι:=↥(Iio x)) j.ne' _ (λi=>e i.1)
   simpa using mk_Iio_lt x (ord_cardinalMk (α:=α))
  choose f hf hge using λx=>(d x).isCofinal x
  let g:ℕ->α:=rec' a (λ_ x=>f x)
  have mono:=monoSucc (λn=>hge (g n))
  have b:BddAbove (ran g):=by
   refine .of_not_isCofinal λhg=>(cL hg).not_gt (j.trans_le' ?_)
   simpa using mk_range_le_lift (f:=g)
  refine⟨_,?_,le_csSup b ⟨0,rfl⟩⟩;intro i hi;obtain⟨_,⟨k,rfl⟩,l⟩:=exists_lt_of_lt_csSup (rN g) hi;apply(e i).isLUB_mem (t:=ran (λn=>g (k+n+1))) _ (rN _)
  ·apply(isLUB_csSup (rN g) b).of_isCofinalFor
   ·rintro _ ⟨n,rfl⟩;exact⟨k+n+1,rfl⟩
   ·rintro _ ⟨n,rfl⟩;exact⟨_,⟨n,rfl⟩,mono (show n<=k+n+1 by omega)⟩
  ·rintro _ ⟨n,rfl⟩;exact mem_iInter.1 (hf _) ⟨i,l.trans_le (mono (by omega))⟩
lemma FA (b:az0< cof α) {S:sT α} (e:Stat S)
 (f:S->α) (d:∀s,f s< s.1):∃i,Stat {x | ∃s:S,s.1=x/\f s=i}:=by
 by_contra! h
 choose C hc hd using λi=>not_isStationary_iff.1 (h i)
 have⟨x,c,a⟩:=e (Gg b C hc);let s:S:=⟨x,c⟩;exact dm (hd _) ⟨s,rfl,rfl⟩ (a _ (d s))
end
end
section
open DJ
lemma FW.GH
 (hu:FW G A B) {v:V}
 (a:(B \{v}:sT V)->V) (p:∀i,wk G (a i) i.1)
 (ha:∀i,a i∈A) (hp:∀i,(p i).IsPath)
 (hd:(Br p))
 {x:V} (hx:x∈A) (P:∀i,x∉ wS (p i)):Lk G B A:=by
 let Y:=(B \{v}:sT V);let s (i:Y):=(wS (p i)).toFinset;have E {i j:Y} (h:i≠j):Dj (s i) (s j):=
  fDj.2 λ_ h₁ h₂=>dm (hd h)
   (lFs.1 h₁) (lFs.1 h₂)
 have L (i:Y):i.1∈s i:=lFs.2 (p i).em;have R:iJ s:=by
  intro i j h
  by_contra M
  exact fDj.1 (E M) (L i) (h▸L i)
 have⟨D,F,hD,hF,S,m,r⟩:=hu.augment (ran s)
  (by rintro _ ⟨i,rfl⟩;exact⟨_,ha i,i.1,i.2.1,p i,hp i,rfl⟩)
  (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h;exact E (λe=>h (cArg s e)))
  hx (by rintro _ ⟨i,rfl⟩;exact λh=>P i (lFs.1 h))
 choose g hold using λd:D=>hD d.2
 have J (j:F):=hF j.2
 choose w hw z hz q _ hq using J
 have b (j:F):=hq j▸lFs.2 (q j).em;let K:=insert v (D.attach.image λd=>(g d).1)
 have Q (j:F):z j∈K:=by
  by_cases he:z j=v
  ·exact he▸jaj _ _
  let i:Y:=⟨z j,hz j,he⟩;let d:D:=⟨s i,(by
   by_contra h
   exact fDj.1 (m _ ⟨i,rfl⟩ h _ j.2) (L i) (b j))⟩;exact jai (jah.2 ⟨d,Finset.mem_attach _ _,cArg val (R (hold d))⟩)
 have O:∀y∈K,∃k,∃Z:k∈F,y=z ⟨k,Z⟩:=by
  apply sOOIOOCL _ (λ_ Z=>Q _)
  ·intro i j hi W he
   by_contra M
   exact fDj.1 (S hi W M) (b _)
    (he▸b ⟨j,W⟩)
  ·grind
 let I:={i:Y // s i∉D} ⊕ ↥F;let H:I->V:=Sum.elim (λi=>a i.1) w
 let N:I->V:=Sum.elim (λi=>i.1.1) z
 let path:∀i,wk G (H i) (N i)
  | .inl i=>p i.1
  | .inr j=>q j
 have o (i:I):H i∈A:=by cases i with
  | inl i=>exact ha i.1
  | inr j=>exact hw j
 have C (y:B):∃i,N i=y.1:=by
  by_cases hy:y.1∈K
  ·have⟨k,Z,he⟩:=O y.1 hy;exact⟨.inr ⟨k,Z⟩,he.symm⟩
  let i:Y:=⟨y.1,y.2,λh=>hy (h▸jaj _ _)⟩;refine⟨.inl ⟨i,?_⟩,rfl⟩;intro h;let d:D:=⟨s i,h⟩;exact hy (jai (jah.2
   ⟨d,Finset.mem_attach _ _,cArg val (R (hold d))⟩))
 have c:Pw λi j=>Dj {u|u∈wS (path i)}
   {u|u∈wS (path j)}:=by
  have l (j:F) {u} (h:u∈wS (q j)):=hq j▸lFs.2 h;have n (i:{i:Y // s i∉D}) (j:F) {u} (h:u∈wS (p i.1)) (k:u∈wS (q j)):=
   fDj.1 (m _ ⟨i.1,rfl⟩ i.2 _ j.2) (lFs.2 h) (l j k)
  intro i j h;apply dr;intro u hi W;cases i with
  | inl i=>
   cases j with
   | inl j=>exact dm (hd (λe=>h (cArg Sum.inl (sEx e)))) hi W
   | inr j=>exact n i j hi W
  | inr i=>
   cases j with
   | inl j=>exact n j i W hi
   | inr j=>
    exact fDj.1 (S i.2 j.2 (λe=>h (cArg Sum.inr (sEx e))))
     (l i hi) (l j W)
 choose idx eqn using C
 have t:iJ idx:=λi j h=>
  sEx ((eqn i).symm.trans ((cArg N h).trans (eqn j)))
 let X (y:B):=(path (idx y)).reverse.copy (eqn y) rfl;refine⟨_,X,λy=>o _,?_⟩
 intro i j hij;apply dr;intro u hi W;exact dm (c (t.ne hij))
  (by simpa[X] using hi)
  (by simpa[X] using W)
open Set
lemma GD {S:sT V}{a b:V}
 (p:wk G a b) (hb:b∈S):
 ∃c∈S,∃q:wk G a c,wS q ⊆ wS p/\q.darts⊆p.darts/\∀z∈wS q,z∈S->z=c:=by
 induction p with
 | nil=>exact⟨_,hb,.nil,Sub.refl _,Sub.refl _,by simp⟩
 | @cons u v b h w ih=>
  by_cases f:u∈S
  ·exact⟨u,f,.nil,by simp,by simp,by simp⟩
  have⟨c,k,q,i,d,j⟩:=ih hb;exact⟨c,k,q.cons h,List.cons_subset_cons _ i,List.cons_subset_cons _ d,by
   first | omega | grind (splits := 2)⟩
lemma AT {S:sT V}{a b:V}
 (p:wk G a b) (hb:b∈S):
 ∃c∈S,∃q:wk G a c,wS q ⊆ wS p/\∀z∈wS q,z∈S->z=c:=by
 have⟨c,e,q,d,_,only⟩:=GD p hb;exact⟨c,e,q,d,only⟩
lemma FW.Gt {K:sT V}
  (M:FW G A B)
  (X:∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈K):
  let R:=(B \K)ᶜ
  FW (G.ind R) (preV val A) (preV val K):=by
 let R:=(B \K)ᶜ;let e:G.ind R ↪g G:=indEmb _;change FW (G.ind R) (preV val A) (preV val K);intro T s q O Q H W C x L;let a (i:T):=(s i).1;let t (i:T):=i.1.1;let p (i:T):wk G (a i) (t i):=(q i).map e.toHom;have d (i):wS (p i)=(wS (q i)).map val:=wMap ..;apply Exists.imp (λi h=>sEx h)
 apply M.cover a t p O (λi=>(Q i).map e.injective) _ _ _ x.1 L
 ·intro i;rw[d,←jba,←jaz];constructor
  ·intro y h;obtain⟨z,n,rfl⟩:=lm h;exact(H i).1 z n
  ·intro y h;obtain⟨z,n,rfl⟩:=lm h;exact λE=>z.2 ⟨E,(H i).2 z n⟩
 ·intro i j D;apply dr;intro z hi U;obtain⟨y,J,rfl⟩:=lm (d i ▸hi);have⟨v,o,h⟩:=lm (d j ▸U);exact dm (W D) J (sEx h▸o)
 ·intro u I b E w _;have⟨v,o,r,P,only⟩:=AT (S:=K∪B) w (.inr E);have F:v∈K:=by
   rcases o with o|o
   ·exact o
   have⟨z,n,l⟩:=X u I v o _ r.toPath.2;exact only z (r.ps n) (.inl l)▸l
  have f (z) (n:z∈wS r):z∈R:=by
   grind (splits := 4)
  let c:=r.ind R f;have⟨z,n,N⟩:=C _ I _ F _ c.toPath.2;exact⟨z.1,P ((cArg (λk:wk G u v=>wS k) (r.mapInd f).symm).trans (wMap ..)▸lr ⟨z,c.ps n,rfl⟩),
   ⟨z,N⟩,rfl⟩
def WE (G:UG V) (A B K:sT V):Prop:=
 ∃(s:K->V) (q:∀k,wk G (s k) k.1),
  (∀k,s k∈A)/\(∀k,(q k).IsPath)/\(∀k,(∀z∈(wS (q k)).tail,z∉A)/\∀z∈(wS (q k)).dropLast,z∉B)/\(Br q)/\∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈K
lemma Hc {K:sT V}
  (o:∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈K)
  (m:let R:=(B \K)ᶜ;
      Lk (G.ind R) (preV val K) (preV val A)):WE G A B K:=by
 let R:=(B \K)ᶜ;let e (k:K):(val ⁻¹' K:sT R):=⟨⟨k.1,λh=>h.2 k.2⟩,k.2⟩
 have⟨b,p,hb,M⟩:=m;have r:iJ e:=λ_ _ h=>sEx (cArg (λz=>z.1.1) h)
 let w (k:K):=((p (e k)).reverse.map (indEmb _).toHom).toPath;have n (k:K) {z} (u:z∈wS (w k).1):
   ∃y∈wS (p (e k)),y.1=z:=by
  have D:=((p (e k)).reverse.map (indEmb _).toHom).ps u;rw[wMap,wRev] at D;obtain⟨y,C,rfl⟩:=lm D;exact⟨y,jbf.1 C,rfl⟩
 have l (k:K):∃x∈A,∃q:wk G x k.1,q.IsPath/\wS q ⊆ wS (w k).1/\∀z∈(wS q).tail,z∉A:=
  Cq _ (hb _) (w k).2
 choose x hx q hq hs ht using l
 have c (k:K) {z} (u:z∈wS (q k)):=n k (hs k u);have d:Br q:=by
  intro i j E;apply dr;intro z hi L;obtain⟨y,C,rfl⟩:=c i hi;have⟨v,I,F⟩:=c j L;exact dm (M (r.ne E)) C (sEx F▸I)
 refine⟨x,q,hx,hq,λk=>⟨ht k,?_⟩,d,o⟩
 intro z u N;have D:=dS _ u;have⟨y,_,C⟩:=c k D;have H:z∈K:=by by_contra J;exact y.2 (C▸⟨N,J⟩)
 have F:k=⟨z,H⟩:=by
  by_contra s
  exact dm (d s) D (q ⟨z,H⟩).em
 have t:((wS (q k)).dropLast ++ [k.1]).Nodup:=by simpa using(hq k).nd
 exact jat t u (lSg.2 (cArg val F).symm)
lemma FW.Fx
 (hu:FW G A B) (v:V)
 (m:¬FO G A B {v}):∃K,v∈K/\WE G A B K:=by
 let U:=({v}:sT V)ᶜ;change ¬FW (G.ind U) (preV val A) (preV val B) at m;unfold FW at m
 push Not at m
 have⟨T,l,q,ha,hp,g,hd,D,x,P,t⟩:=m;let e (i:T):=i.1.1;let K:=insert v (ran e);let R:=(B \K)ᶜ;let Y:=(val ⁻¹' K:sT R);have C (z:V) (L:z∈K):z∈R:=λh=>h.2 L
 let X:R:=⟨v,C v (mI _ _)⟩;have u:∀a∈A,∀y∈B,∀w:wk G a y,w.IsPath->∃z∈wS w,z∈K:=by
  intro a hA y W w _;by_cases h:v∈wS w
  ·exact⟨v,h,mI _ _⟩
  have ins (z) (L:z∈wS w):z∈U:=λM=>h ((show z=v from M)▸L)
  let r:=w.ind U ins;have⟨z,L,ht⟩:=D _ hA _ W _ r.toPath.2;have hs:wS w=(wS r).map val:=
   (cArg (λk:wk G a y=>wS k) (w.mapInd ins).symm).trans (wMap ..)
  exact⟨z.1,hs▸lr ⟨z,r.ps L,rfl⟩,
   oIr ⟨⟨z,ht⟩,rfl⟩⟩
 have o:A⊆R:=by
  intro z L Z;have⟨w,N,hk⟩:=u z L z Z.1 .nil Walk.IsPath.nil;exact Z.2 (lSg.1 N ▸hk)
 let b (i:T):=(q i).map (indEmb (G:=G) U).toHom;have n (i):wS (b i)=(wS (q i)).map val:=wMap ..;have ins (i:T) (z) (L:z∈wS (b i)):z∈R:=by
  obtain⟨w,N,rfl⟩:=lm (n i ▸L);rw[←(q i).dropLast_support_concat,lAp] at N;rcases N with h|h
  ·exact λW=>(g i).2 w h W.1
  ·obtain rfl:=lSg.1 h;exact C _ (oIr ⟨i,rfl⟩)
 let I:=(Y \{X});have E (j:I):∃i:T,e i=j.1.1:=by
  rcases j.2.1 with h|h
  ·exact(j.2.2 (sEx h)).elim
  ·exact h
 choose c eqn using E
 have inj:iJ c:=λi j h=>sEx (sEx
  ((eqn i).symm.trans ((cArg e h).trans (eqn j))))
 let s (j:I):R:=⟨(l (c j)).1,o (ha _)⟩;let p (j:I):=
  ((b (c j)).ind R (ins _)).copy rfl (sEx (eqn j))
 have d (j:I) {z:R} (L:z∈wS (p j)):
   ∃y∈wS (q (c j)),y.1=z.1:=by
  exact lm (n _ ▸((cArg (λk:wk G (l (c j)).1 (e (c j))=>wS k)
   ((b (c j)).mapInd (ins _)).symm).trans (wMap ..))▸lr ⟨z,wCopy ..▸L,rfl⟩)
 refine⟨K,mI _ _,Hc u ?_⟩;apply(hu.Gt u).GH (v:=X) s p (λj=>ha _)
 ·intro j;have H:((b (c j)).ind R (ins _)).IsPath:=
   (mapPath (f:=(indEmb (G:=G) R).toHom) (indEmb (G:=G) R).injective).1
   (((b (c j)).mapInd (ins _)).symm▸(hp (c j)).map (indEmb (G:=G) U).injective)
  exact(iC _ _ _).2 H
 ·intro i j S;apply dr;intro z hi Q;obtain⟨y,O,M⟩:=d i hi;obtain⟨w,N,J⟩:=d j Q;exact dm (hd (inj.ne S)) O (sEx (J.trans M.symm)▸N)
 ·exact show(⟨x.1,o P⟩:R).1∈A from P
 ·intro j Q;obtain⟨y,O,M⟩:=d j Q;have hyx:y=x:=sEx M;subst y;rw[←(q (c j)).ct,lCs] at O;exact O.elim (λh=>t _ h.symm) (λh=>(g _).1 _ h P)
lemma FW.Av {W:Type}{H:UG W}
 {A B:sT W} (I:FW H A B) (e:G ≃g H):
 FW G (e ⁻¹' A) (e ⁻¹' B):=by
 intro T s q K L t N n x D;let a (i:T):=e (s i);let b (i:T):=e i.1;let p (i:T):wk H (a i) (b i):=(q i).map e.toHom;have c (i):wS (p i)=(wS (q i)).map e:=wMap ..;apply Exists.imp (λi h=>e.injective h)
 apply I.cover a b p K (λi=>(L i).map e.injective) _ _ _ _ D
 ·intro i;rw[c,←jba,←jaz];constructor
  ·grind
  ·grind
 ·intro i j o;apply dr;intro y hi M;obtain⟨z,l,rfl⟩:=lm (c i ▸hi);have⟨v,F,r⟩:=lm (c j ▸M);exact dm (N o) l (e.injective r▸F)
 ·intro u P v O w E;let z:=w.map e.symm.toHom;have d:wS z=(wS w).map e.symm:=wMap ..;have⟨y,m,J⟩:=n _ (by simpa using P) _ (by simpa using O)
   z (E.map e.symm.injective)
  have⟨C,f,r⟩:=lm (d▸m);have k:e y=C:=by rw[←r];exact e.apply_symm_apply _
  exact⟨e y,k▸f,⟨y,J⟩,rfl⟩
lemma EE {D:sT V}{x:V}
 (c:x∉D):
 FO (G.ind Dᶜ) (preV val A) (preV val B) {⟨x,c⟩}↔
 FO G A B (insert x D):=by
 let a:G.ind ((insert x D)ᶜ) ≃g (G.ind Dᶜ).ind (({⟨x,c⟩}:sT ↥(Dᶜ))ᶜ):=⟨({
  toFun:=λv=>⟨⟨v.1,λhv=>v.2 (oIr hv)⟩,
   λhe=>v.2 (oIl (cArg val (he)))⟩
  invFun:=λv=>⟨v.1.1,λh=>h.elim
   (λe=>v.2 (sEx e)) (λhv=>v.1.2 hv)⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }),Iff.rfl⟩;exact⟨λh=>FW.Av h a,λh=>FW.Av h a.symm⟩
lemma FW.JH
 (m:FW G A B) (a:A):
 Bv G A B a\/∃T,Maximal (SR G A B a) T/\Dj T B/\∀u∈T,∀x∉T,x∉A->G.Adj u x->∃F⊆T,F.Finite/\a.1∈F/\∃(f:x∉F) (K:sT ↥(Fᶜ)),
    ⟨x,f⟩∈K/\WE (G.ind Fᶜ) (preV val A) (preV val B) K:=by
 have⟨T,g⟩:=m.If a;by_cases h:(T∩B).Nonempty
 ·exact oIl ((by
   have⟨b,e,h⟩:=h;have⟨p,f⟩:=g.left.AH b e;let q:=p.toPath;have c:∀z∈wS q.1,z∈T:=
    λz hz=>f z (p.ps hz)
   exact⟨b,h,q.1,q.2,λz hz=>g.left.only z (c z hz),
    g.left.free _ c q.1.sm (wS q.1).fs⟩))
 refine oIr ⟨T,g,dr (λ_ ht hb=>h ⟨_,ht,hb⟩),?_⟩
 intro u k x e i j;have⟨F,l,b,ha,d⟩:=SR.Gb g k j e i;have f:x∉F:=λh=>e (l h)
 exact⟨F,l,b,ha,f,FW.Fx (g.1.free F l ha b) _
  (λh=>d ((EE f).1 h))⟩
lemma FW.HO {T F:sT V}
 (Y:FW G A B) (hB:Dj T B) (hF:F⊆T)
 {a:V} (ha:a∈A) (E:a∈F) {K:sT ↥(Fᶜ)}
 (n:WE (G.ind Fᶜ) (preV val A) (preV val B) K):
 ∃u∈T,∃x∉T,x∉A/\G.Adj u x/\∃b∈B,∃w:wk G x b,∀z∈wS w,z∉T/\z∉val '' K:=by
 let R:=Fᶜ;let l:G.ind R ↪g G:=indEmb _;have⟨s,q,hs,hp,U,hd,C⟩:=n;let m (i:K):=(s i).1;let e (i:K):=i.1.1;let p (i:K):wk G (m i) (e i):=(q i).map l.toHom;have d (i):wS (p i)=(wS (q i)).map val:=wMap ..;have c:∀x∈A,∀b∈B,∀w:wk G x b,(∀z∈wS w,z∉T)->
   ∃z∈wS w,z∈ran e:=by
  intro x L b hb w W;have o (z) (I:z∈wS w):z∈R:=λh=>W z I (hF h)
  let r:=w.ind R o;have⟨z,I,Z⟩:=C _ L _ hb _ r.toPath.2;exact⟨z.1,(cArg (λk:wk G x b=>wS k) (w.mapInd o).symm).trans (wMap ..)▸lr ⟨z,r.ps I,rfl⟩,⟨z,Z⟩,rfl⟩
 by_contra hn
 have H:=JJ (G:=G) hB (T:=ran e) (A:=A) (by
  intro u P x N O b hb w M;by_cases t:x∈A
  ·exact c x t b hb w M
  by_contra! f
  apply hn;refine⟨u,P,x,N,t,O,b,hb,w,λz I=>⟨M z I,?_⟩⟩
  rintro⟨y,J,rfl⟩;exact f y.1 I ⟨⟨y,J⟩,rfl⟩) (λx L=>c x L.1)
 have⟨i,hi⟩:=(Y.cover m e p hs (λi=>(hp i).map l.injective) (by
  intro i;rw[d,←jba,←jaz];constructor
  ·grind
  ·intro z I;obtain⟨y,J,rfl⟩:=lm I;exact(U i).2 y J) (by
  intro i j Q;apply dr;intro z hi hj;obtain⟨y,J,rfl⟩:=lm (d i ▸hi);have⟨v,X,S⟩:=lm (d j ▸hj);exact dm (hd Q) J (sEx S▸X))
  (λx L b hb w _=>H x L b hb w)) a ha;exact(s i).2 (show m i∈F from hi▸E)
lemma CJ {T:sT V}{a b:V}
 (w:wk G a b) (ha:a∈T) (hb:b∉T):
 ∃u∈T,∃x∉T,G.Adj u x/\x∈wS w:=by
 induction w with
 | nil=>exact(hb ha).elim
 | @cons u v b h w ih=>
  by_cases c:v∈T
  ·grind
  ·exact⟨u,ha,v,c,h,lCm _ w.sm⟩
open Set
lemma FW.Fp
 (H:FW G A B) (a:B->V) (p:∀i:B,wk G i.1 (a i))
 (ha:∀i,a i∈A)
 (I:(Br p))
 (x:A):∃i,x.1∈wS (p i):=by
 have⟨i,m⟩:=H.rawCover (λi=>(p i).reverse) ha (λ{i j} ne=>dr λ_ h k=>dm (I ne) (by simpa using h) (by simpa using k)) (λ_ _ b hb q _=>⟨b,q.em,⟨b,hb⟩,rfl⟩) x.2
 exact⟨i,by simpa using m⟩
lemma FW.Ig
 (P:FW G A B) (v:V)
 (a:(B \{v}:sT V)->V) (p:∀i,wk G (a i) i.1)
 (ha:∀i,a i∈A) (W:∀i,(p i).IsPath)
 (Z:(Br p))
 {x y:V} (O:x∈A) (T:y∈A) (C:x≠y) (D:x≠v) (E:x∉B)
 (S:∀i,x∉ wS (p i)) (Q:∀i,y∉ wS (p i)):False:=by
 let R:=({x}:sT V)ᶜ;let Y:sT R:=preV val B;let N:R:=⟨v,D.symm⟩;let I:=(Y \{N}:sT R);let d (j:I):(B \{v}:sT V):=⟨j.1.1,j.2.1,λK=>j.2.2 (sEx K)⟩
 have inj:iJ d:=λ_ _ h=>sEx (sEx
  (cArg (λz:(B \{v}:sT V)=>z.1) h))
 have n (j:I) (z) (M:z∈wS (p (d j))):z∈R:=
  λK=>S (d j) ((show z=x from K)▸M)
 let q (j:I):=(p (d j)).ind R (n j);have m (j:I) {z} (M:z∈wS (q j)):z.1∈wS (p (d j)):=by
  exact ((cArg (λw:wk G (a (d j)) (d j).1=>wS w)
   ((p (d j)).mapInd (n j)).symm).trans (wMap ..))▸lr ⟨z,M,rfl⟩
 have⟨c,r,hc,U⟩:=((P.EW {x} (jbt.2 O)).GH (v:=N)
  (λj=>⟨_,n j _ (p (d j)).sm⟩) q (λj=>ha _) (by
   intro j;apply(mapPath (f:=(indEmb (G:=G) R).toHom)
    (indEmb (G:=G) R).injective).1
   exact((p (d j)).mapInd (n j)).symm▸W _) (by
   intro i j L;exact dr λ_ h₁ h₂=>dm (Z (inj.ne L)) (m i h₁) (m j h₂))
  (x:=⟨y,C.symm⟩) T (λj h=>Q _ (m j h)));let w (b:B):=(r ⟨⟨b.1,λK=>E ((show b.1=x from K)▸b.2)⟩,b.2⟩).map (indEmb _).toHom;have l (b:B) {z} (M:z∈wS (w b)):=
  lm (wMap ..▸M)
 have⟨b,hb⟩:=P.Fp _ w (λb=>hc _) (by
  intro i j L;apply dr;intro z hi X;obtain⟨u,H,rfl⟩:=l i hi;have⟨v',F,K⟩:=l j X;exact dm (U (λe=>L (sEx (cArg (λz:Y=>z.1.1) e)))) H (sEx K▸F)) ⟨x,O⟩
 have⟨i,_,hi⟩:=l b hb;exact i.2 hi
open Set
lemma AN {u v:V}{R:sT V}
  {p:wk G u v} (a:p.IsPath) (h:∀z∈wS p,z∈R):(p.ind R h).IsPath:=
 (mapPath (f:=(indEmb (G:=G) R).toHom)
  (indEmb (G:=G) R).injective).1 ((p.mapInd h).symm▸a)
lemma Ah {u v:V}{R:sT V}
 {p:wk G u v} {h:∀z∈wS p,z∈R} {z:R} (a:z∈wS (p.ind R h)):
 z.1∈wS p:=by
 exact (cArg (λw:wk G u v=>wS w) (p.mapInd h).symm).trans (wMap ..)▸lr ⟨z,a,rfl⟩
lemma Jm
 (E:¬FW G A B) {v:V} (M:v∉A):¬FO G A B {v}:=by
 intro t;unfold FW at E
 push Not at E
 obtain⟨T,s,q,hs,hp,hc,hd,r,x,S,n⟩:=E;let U:=({v}:sT V)ᶜ;let K:sT U:=preV val T;let X:sT U:=preV val A;let Y:sT U:=preV val B;let H:=G.ind U;change FW H X Y at t;let R:=(Y \K)ᶜ;let Z:sT R:=preV val K;have F:FW (H.ind R) (preV val X) Z:=t.Gt (by
  intro u hA b hB w hw;let e:H ↪g G:=indEmb _;obtain⟨z,Q,ht⟩:=r u.1 hA b.1 hB (w.map e.toHom) (hw.map e.injective);obtain⟨y,hy,rfl⟩:=lm (wMap ..▸Q);exact⟨y,hy,ht⟩);have L (a:V) (ha:a∈A):∃z:R,z.1.1=a:=by
  refine⟨⟨⟨a,λh=>M (h ▸ha)⟩,?_⟩,rfl⟩;rintro⟨hb,hn⟩;have⟨z,Q,ht⟩:=r a ha a hb .nil Walk.IsPath.nil;exact hn (lSg.1 Q ▸ht)
 choose pt eqpt using L
 have m (i:T):x∉ wS (q i):=by
  rw[←(q i).ct,lCs];exact λh=>h.elim (λe=>n _ e.symm) (λh=>(hc i).1 _ h S)
 have J:x∉T:=λh=>m _ (q ⟨x,h⟩).em
 by_cases ne:NE T
 ·obtain⟨i₀,avoid⟩:∃i₀:T,∀i≠i₀,v∉ wS (q i):=by
   by_cases h:∃i,v∈wS (q i)
   ·have⟨i,hi⟩:=h;exact⟨i,λj hj hv=>dm (hd hj) hv hi⟩
   ·exact⟨ne.some,λi _ hi=>h ⟨i,hi⟩⟩
  let l:=pt x S;let f:=pt (s i₀) (hs i₀);let c:R:=if h:∃z:R,z.1.1=i₀.val then h.choose else f;have P:l≠f:=λhe=>n i₀ ((eqpt _ _).symm.trans
   ((cArg (λz:R=>z.1.1) he).symm.trans (eqpt _ _)))
  have D:l≠c:=by
   dsimp only[c]
   split_ifs with h
   ·grind
   ·exact P
  let I:=(Z \{c});let k (j:I):T:=⟨_,j.2.1⟩;have ii:iJ k:=λ_ _ he=>sEx (sEx (sEx
   (cArg (λz:T=>z.1) he)))
  have o (j:I):k j≠i₀:=by
   intro he;have e:j.1.1.1=i₀.val:=cArg val he;have C:∃z:R,z.1.1=i₀.val:=⟨j.1,e⟩;apply j.2.2;change j.1=c;rw[show c=C.choose from dP C];exact sEx (sEx (e.trans C.cs.symm))
  have ins (j:I) (z) (Q:z∈wS (q _)):z∈U:=
   λe=>avoid _ (o j) (e ▸Q)
  let w (j:I):=(q (k j)).ind U (ins j);have d (j:I) (z) (Q:z∈wS (w j)):z∈R:=by
   have h:=Ah Q;rw[←(q (k j)).dropLast_support_concat,lAp] at h;rcases h with h|h
   ·exact λhn=>(hc _).2 _ h hn.1
   ·exact λhn=>hn.2 (show z.1∈T from lSg.1 h ▸(k j).2)
  let p (j:I):=(w j).ind R (d j);have mem (j:I) {z} (h:z∈wS (p j)):=
   Ah (Ah h)
  apply F.Ig c (λj=>⟨_,
   d j _ (w _).sm⟩) p (λj=>hs _) (λj=>AN
    (AN (hp _) _) _) (by
   intro i j hij;exact dr λ_ h₁ h₂=>dm (hd (ii.ne hij)) (mem i h₁) (mem j h₂))
   (x:=l) (y:=f) (show l.1.1∈A from eqpt _ _▸S)
   (show f.1.1∈A from eqpt _ _▸hs _) P D
   (show l.1.1∉T from eqpt _ _▸J)
  ·exact λj h=>m _ (eqpt _ _▸mem j h)
  ·exact λj h=>dm (hd (o j))
    (eqpt _ (hs i₀)▸mem j h) (q i₀).sm
 ·have hZ (i:Z):=ne ⟨⟨_,i.2⟩⟩;let a (i:Z):R:=i.1;let p (i:Z):(H.ind R).Walk i.1 (a i):=.nil;have⟨i,_⟩:=F.Fp a p (λi=>(hZ i).elim) (λ{i}=>(hZ i).elim)
   ⟨_,show(pt x S).1.1∈A from eqpt _ _▸S⟩
  exact hZ i
lemma Jw {F:sT V}
 (a:¬FO G A B F) (D:sT V) (d:D.Finite) (c:Dj D A):
 ¬FO G A B (F∪D):=by
 induction D,d using iO with
 | empty=>simpa using a
 | @insert v D _ _ ih=>
  rw[union_insert];have h:=ih (c.mono_left (subset_insert _ _));by_cases b:v∈F∪D
  ·simpa[insert_eq_of_mem b] using h
  ·exact λhu=>Jm h (λha=>dm c (mI _ _) ha) ((EE b).2 hu)
def Rf (G:UG V) (B S:sT V):sT V:=
 {u | ∀b∈B,∀w:wk G u b,∃z∈wS w,z∈S}
def Es (G:UG V) (B S:sT V):sT V:=
 {u|u∈S/\∃b∈B,∃w:wk G u b,∀z∈wS w,z∈S->z=u}
lemma Ac {S:sT V}:
  S⊆Rf G B S:=λz hz _ _ w=>⟨z,w.sm,hz⟩
lemma Dd {S:sT V}:
 Rf G B S⊆Rf G B (Es G B S):=by
 intro u e b hb w;have⟨z,d,i⟩:=e b hb w;let r:=w.dropUntil z d;have⟨c,h,p,f,only⟩:=AT r.reverse i;exact⟨c,w.ds d (by simpa[r] using f p.em),h,b,hb,p.reverse,λv hv=>only v (by simpa using hv)⟩
lemma AQ {T:sT V}
 {s:T->V} {q:∀i:T,wk G (s i) i.1} (j:∀i,s i∈A)
 (k:∀i,(q i).IsPath)
 (m:(Br q))
 (c:∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈T)
 (i:T) {z} (d:z∈wS (q i)):z∈Rf G B T:=by
 intro b hb w;by_cases f:i.1=z
 ·exact⟨z,w.sm,f▸i.2⟩
 let p:=(q i).takeUntil z d;let r:=p.append w;have⟨x,g,e⟩:=c _ (j i) b hb _ r.toPath.2;have h:=r.ps g;rw[wAppend ..,lAp] at h;rcases h with h|h
 ·exact(Walk.endOff (k i) d f
   (eqSub (motive:=λy=>y∈wS p) (cArg val (by
    by_contra l
    exact dm (m l) ((q i).ts d h) (q ⟨x,e⟩).em)).symm h)).elim
 ·exact⟨x,ofTail h,e⟩
lemma DZ {K:sT V}
 (g:∀a∈A,∀b∈B,∀w:wk G a b,w.IsPath->∃z∈wS w,z∈K)
 (k:Lk G K A):WE G A B K:=by
 have⟨s,p,o,t⟩:=k;let q (i:K):=(p i).reverse.toPath;have sub (i:K) {v} (m:v∈wS (q i).1):v∈wS (p i):=by
  simpa using(p i).reverse.ps m
 let R:=(B \K)ᶜ;have d (i:K) (z) (l:z∈wS (q i).1):z∈R:=by
  rintro⟨hb,hn⟩;have⟨v,m,r⟩:=g _ (o i) _ hb _ ((q i).2.takeUntil l);have f:i.1≠z:=λe=>hn (e▸i.2)
  exact Walk.endOff (q i).2 l f
   (eqSub (motive:=λy=>y∈wS ((q i).1.takeUntil z l)) (cArg val (by
    by_contra h
    exact dm (t h) (sub i ((q i).1.ts l m))
     (p ⟨v,r⟩).sm)).symm m)
 let c (i:(val ⁻¹' K:sT R)):K:=⟨_,i.2⟩;let w (i):=((q (c i)).1.ind R (d _)).reverse;apply Hc g;refine⟨_,w,λ_=>o _,?_⟩
 intro i j n;apply dr;intro v hi u;exact dm (t (λe=>n (sEx (sEx (cArg (λz:K=>z.1) e)))))
  (sub _ (Ah (show v∈wS ((q (c i)).1.ind R (d _)) by simpa[w] using hi)))
  (sub _ (Ah (show v∈wS ((q (c j)).1.ind R (d _)) by simpa[w] using u)))
lemma WE.AC {T:sT V}
 (d:WE G A B T):A⊆Rf G B T:=by
 have⟨_,_,_,_,_,_,a⟩:=d;intro u f v c w;have⟨z,b,e⟩:=a u f v c _ w.toPath.2;exact⟨z,w.ps b,e⟩
lemma BK {T X:sT V}
  (p:A⊆Rf G B T) (R:WE G A B X):
  let J:=Es G B (T∪X)
  ∃(t:J->T) (w:∀j:J,wk G (t j).1 j.1),iJ t/\(∀j z,z∈wS (w j)->z∈Rf G B T->z=(t j).1)/\Br w:=by
 have⟨b,q,hb,W,_,n,s⟩:=R;let J:=Es G B (T∪X);have a {z} (E:z∈J) {S:sT V} (sub:S⊆T∪X) (roof:z∈Rf G B S):z∈S:=by
  have⟨_,v,M,w,only⟩:=E;have⟨y,Q,N⟩:=roof v M w;exact only y Q (sub N)▸N
 have g (j:J):∃(t:T) (w:wk G t.1 j.1),
   (∀z∈wS w,z∈Rf G B T->z=t.1)/\((∀z∈wS w,z=j.1)\/∃i:X,i.1=j.1/\wS w ⊆ wS (q i)):=by
  by_cases L:j.1∈T
  ·exact⟨⟨j.1,L⟩,.nil,by simp,oIl (by simp)⟩
  let i:X:=⟨j.1,j.2.1.rl L ⟩;have⟨v,M,r,sub,only⟩:=AT (q i).reverse (p (hb i));have d:j.1∉Rf G B T:=λhr=>L (a j.2 sL hr)
  change ¬(∀b∈B,∀w:wk G j.1 b,∃z∈wS w,z∈T) at d
  push Not at d
  exact⟨⟨v,(by
   by_contra I
   have⟨z,E,w,U⟩:=(show ∃z∈B,∃w:wk G j.1 z,∀k∈wS w,k∉T from by
    simpa[Rf] using d)
   let k:=r.reverse.append w;have⟨c,H,o⟩:=M z E k;rw[show wS k=wS r.reverse ++ (wS w).tail from wAppend ..,lAp] at H;rcases H with H|H
   ·exact I (only c (by simpa using H) (Ac o)▸o)
   ·exact U c (ofTail H) o)⟩,r.reverse,λz E=>only z (by simpa using E),
   oIr ⟨i,rfl,λz E=>by simpa using sub (by simpa using E)⟩⟩
 choose t w clean Ak using g
 have f (i:J) {z} (E:z∈wS (w i)) (F:z∈J):z=i.1:=by
  rcases Ak i with h|⟨j,K,sub⟩
  ·exact h _ E
  have u:=sub E;exact(cArg val (by
   by_contra I
   exact dm (n I) u (q ⟨z,a F sR (AQ hb W n s j u)⟩).em)).symm.trans K
 have m {i j:J} (D:i≠j) {z} (hi:z∈wS (w i)) (K:z∈wS (w j)):False:=by
  rcases Ak i with hs|⟨k,hk,sub⟩
  ·have F:=hs _ hi;exact D (sEx (F.symm.trans (f j K (F▸i.2))))
  rcases Ak j with hs|⟨l,hl,sub'⟩
  ·have F:=hs _ K;exact D (sEx ((f i hi (F▸j.2)).symm.trans F))
  exact dm (n (λe=>D (sEx (hk.symm.trans ((cArg val e).trans hl)))))
   (sub hi) (sub' K)
 exact⟨t,w,(by
  intro i j h
  by_contra I
  exact m I (w i).sm (eqSub (motive:=λz=>z∈wS (w j))
   (cArg val h).symm (w j).sm)),clean,λ{_ _} D=>dr λ_=>m D⟩
lemma WE.Cd {T X S:sT V}
 (q:WE G A B T) (roof:S⊆Rf G B T) (y:WE G S B X):
 WE G A B (Es G B (T∪X)):=by
 let J:=Es G B (T∪X);have⟨t,w,g,e,h⟩:=BK roof y;have⟨s,p,x,C,_,n,f⟩:=q;have c {i j:J} (d:i≠j) {z} (hi:z∈wS (p (t i))) (k:z∈wS (w j)):False:=by
  exact dm (n (g.ne d)) hi (e j z k (AQ x C n f _ hi)▸(p (t j)).em)
 let r (j:J):=(p (t j)).append (w j);have a {j:J} {z} (m:z∈wS (r j).reverse):
   z∈wS (p (t j))\/z∈wS (w j):=by
  simpa[r,or_comm] using m
 apply DZ
 ·intro u F v o walk _;apply Dd (S:=T∪X) _ v o walk;intro b o w;have⟨z,m,E⟩:=q.AC F b o w;exact⟨z,m,oIl E⟩
 ·refine⟨λi=>s (t i),λi=>(r i).reverse,λi=>x _,?_⟩
  intro i j d;apply dr;intro z hi k;rcases a hi with hi|hi<;>rcases a k with k|k
  ·exact dm (n (g.ne d)) hi k
  ·exact c d hi k
  ·exact c d.symm k hi
  ·exact dm (h d) hi k
lemma WE.join {T X:sT V} (a:WE G A B T) (b:WE G A B X):
 WE G A B (Es G B (T∪X)):=a.Cd a.AC b
lemma JE [DecEq V]{F T:sT V}
 {a:A} (O:FW G A B) (P:Dj T B) (I:F⊆T) (x:a.1∈F)
 (f:∀u∈T,∃r:wk G a.1 u,∀z∈wS r,z∈T)
 (only:∀z∈T,z∈A->z=a.1) {K:sT ↥(Fᶜ)}
 (e:WE (G.ind Fᶜ) (preV val A) (preV val B) K):
 ∃s∈Options G A B a,∀z∈s,z∈T\/∃h:z∉F,
  ⟨z,h⟩∉Rf (G.ind Fᶜ) (preV val B) K:=by
 let R:=Fᶜ;have⟨u,t,y,_,_,l,b,hb,w,H⟩:=O.HO P I a.2 x e;have c (z) (C:z∈wS w) (D:z∈R):
   (⟨z,D⟩:R)∉Rf (G.ind R) (preV val B) K:=by
  intro k;let q:=w.dropUntil z C;have j:=w.ds C;have⟨v,E,L⟩:=k _ hb (q.ind R (λ v (E:v∈wS q)=>λh=>(H v (j E)).1 (I h)));exact(H v.1 (j (Ah E))).2 ⟨v,L,rfl⟩
 have g (z) (C:z∈wS w):z∉A:=by
  intro o;apply c z C (λh=>(H z C).1 (I h));have⟨_,_,_,_,_,_,m⟩:=e;intro Q J walk;have⟨i,hi,L⟩:=m _ o _ J _ walk.toPath.2;exact⟨i,walk.ps hi,L⟩
 have⟨r,M⟩:=f u t;let p:=(r.append (w.cons l)).toPath;have d {z} (C:z∈(wS p.1).toFinset):z∈wS r\/z∈wS w:=by
  simpa only[wAppend,Walk.support_cons,List.tail_cons,lAp] using (r.append (w.cons l)).ps (lFs.1 C)
 refine⟨_,⟨b,hb,p.1,p.2,rfl,?_⟩,?_⟩
 ·grind
 ·intro z C;rcases d C with h|h
  ·exact oIl (M _ h)
  ·have D:z∉F:=λE=>(H z h).1 (I E)
   exact oIr ⟨D,c z h D⟩
open Set
private structure Fm (G:UG V) (A:sT V) where
 K:sT V
 s:K->V
 p:∀k,wk G (s k) k.1
 src:∀k,s k∈A
 path:∀k,(p k).IsPath
 Aj:(Br p)
def Fm.Ai {S T:sT V}
  (P:Fm G S) (W:Fm G T) (B:sT V):=
 ∀j,(∀v∈wS (W.p j),v∉Rf G B P.K)\/∃i l,wS (W.p j)=wS (P.p i) ++ l/\∀v∈l,v∉Rf G B P.K
lemma Fm.wave {S:sT V}
 (W:Fm G S) (a:S⊆Rf G B W.K):WE G S B W.K:=by
 apply DZ (λu hu b hb p _=>a hu b hb p)
 refine⟨W.s,λi=>(W.p i).reverse,W.src,?_⟩
 intro i j h;simpa using W.Aj h
lemma Eg {U L:sT V}
 (a:Rf G B L⊆Rf G B (Es G B U)):
 Rf G B L \L⊆Rf G B (Es G B U) \Es G B U:=by
 intro z i;refine⟨a i.1,?_⟩;rintro⟨_,b,hb,p,only⟩;let r:=p.toPath;have⟨c,n,k⟩:=i.1 b hb r.1;have j:c∈wS r.1.reverse:=by simpa using n
 let q:=r.1.reverse.takeUntil c j;have⟨d,m,l⟩:=a (Ac k) b hb q.reverse;have f:d∈wS q:=by simpa using m
 have g:=only d (p.ps (by simpa using r.1.reverse.ts j f)) l.1 ▸f;exact Walk.endOff r.2.reverse j (λe=>i.2 (e▸k)) g
lemma Fm.Dc {S U L:sT V}
 (P:Fm G S) (k:S⊆Rf G B P.K) (v:WE G U B L)
 (f:U⊆Rf G B P.K):
 ∃N:Fm G S,N.K=Es G B (P.K∪L)/\(∀z (h:z∈P.K) (n:z∈N.K),wS (P.p ⟨z,h⟩)=wS (N.p ⟨z,n⟩))/\P.Ai N B:=by
 let J:=Es G B (P.K∪L);have⟨t,w,x,g,u⟩:=BK f v;let q (j:J):=(w j).toPath;let a (j:J):=(wS (q j).1).tail;have d (j:J) {z} (m:z∈a j):z∉Rf G B P.K:=by
  intro A;exact(jbh.1 (by
   rw[show(t j).1::a j=wS (q j).1 from(q j).1.ct];exact(q j).2.nd)).1 (g j z ((w j).ps (ofTail m)) A ▸m)
 let r (j:J):=(P.p (t j)).append (q j).1;have o (j:J):wS (r j)=wS (P.p (t j)) ++ a j:=wAppend ..;have b (i j:J) {z} (h:z∈wS (P.p (t i))) (n:z∈a j):=
  d j n (AQ P.src P.path P.Aj (λ_ h _ hb p _=>k h _ hb p) _ h)
 refine⟨({
  K:=J,s:=λj=>P.s (t j),p:=r,src:=λ_=>P.src _
  path:=λj=>Walk.IsPath.mk' (by
   rw[o,jbg];exact⟨(P.path _).nd,(q j).2.nd.tail,
    λ_ h _ n e=>b j j h (e▸n)⟩)
  Aj:=by
   intro i j ne;apply dr;intro z hi l;change z∈wS (r i) at hi;change z∈wS (r j) at l;rw[o,lAp] at hi l;rcases hi with hi|hi<;>rcases l with l|l
   ·exact dm (P.Aj (x.ne ne)) hi l
   ·exact b i j hi l
   ·exact b j i l hi
   ·exact dm (u ne) ((w i).ps (ofTail hi))
     ((w j).ps (ofTail l)) }),rfl,λz m hJ=>?_,λj=>oIr ⟨t j,a j,o j,λ_ h=>d j h⟩⟩
 let j:J:=⟨z,hJ⟩;have eq:=g j z (w j).em (Ac m);have c:=(q j).2.nil_iff_eq.2 eq.symm;have y:t j=⟨z,m⟩:=sEx eq.symm;change wS (P.p _)=wS (r j);rw[o,show a j=[] from by simp[a,Walk.nil_iff_support_eq.1 c],aN,y]
def Fm.Bd {C:sT V}
  (P:Fm G A) (W:Fm G C):Prop:=
 ∀z (b:z∈P.K) (a:z∈W.K),
  wS (P.p ⟨z,b⟩)=wS (W.p ⟨z,a⟩)
lemma Fm.limitFamily {I:Type}
 {S:I->sT V}  (P:∀i,Fm G (S i))
 (r:I->I->Prop) (total:∀i j,r i j∨r j i) (upper:∀i j,∃k,r i k ∧ r j k)
 (n:∀i,S i⊆Rf G B (P i).K) (l:∀i j,r i j->Rf G B (P i).K⊆Rf G B (P j).K)
 (f:∀i j,r i j->∀z,z∈Es G B (⋃ i,(P i).K)->∀(h:z∈(P i).K) (k:z∈(P j).K),wS ((P i).p ⟨z,h⟩)=wS ((P j).p ⟨z,k⟩)):
 ∃W:Fm G (⋃ i,S i),(⋃ i,S i)⊆Rf G B W.K/\(∀i,Rf G B (P i).K⊆Rf G B W.K)/\(∀i,(P i).Bd W)/\((∀i j,r i j->(P i).Ai (P j) B)->∀i,(P i).Ai W B)/\W.K=Es G B (⋃ i,(P i).K):=by
 let K:=Es G B (⋃ i,(P i).K)
 choose c hit using λj:K=>sUn.1 j.2.1
 have a (j:K) (m) (t:r (c j) m):j.1∈(P m).K:=by
  have⟨_,b,hb,p,only⟩:=j.2;have⟨v,r,o⟩:=l _ _ t (Ac (hit j)) b hb p;exact only v r (sUn.2 ⟨m,o⟩)▸o
 let g (j:K):=(P (c j)).p ⟨j.1,hit j⟩;have eq (j:K) (i) (hi:j.1∈(P i).K):wS (g j)=wS ((P i).p ⟨j.1,hi⟩):=by
  rcases total (c j) i with h|h
  ·exact f _ _ h _ j.2 _ _
  ·exact(f _ _ h _ j.2 _ _).symm
 let W:Fm G (⋃ i,S i):={
  K:=K,s:=λj=>(P (c j)).s ⟨j.1,hit j⟩,p:=g
  src:=λj=>sUn.2 ⟨_,(P _).src _⟩,path:=λj=>(P _).path _
  Aj:=by
   intro i j ne;have⟨m,mi,mj⟩:=upper (c i) (c j);rw[eq i m (a i m mi),eq j m (a j m mj)];exact(P m).Aj (λe=>ne (sEx (cArg (λz:(P m).K=>z.1) e))) }
 have d (i):Rf G B (P i).K⊆Rf G B W.K:=by
  intro z q;apply Dd;intro b hb p;have⟨v,r,o⟩:=q b hb p;exact⟨v,r,sUn.2 ⟨i,o⟩⟩
 refine⟨W,iU (λi=>(n i).trans (d i)),d,
  λi z q h=>(eq ⟨z,h⟩ i q).symm,?_,rfl⟩
 intro k i j;rcases total i (c j) with le|le
 ·exact k i _ le _
 ·exact oIr ⟨_,[],by simpa using eq j i (a j i le),by simp⟩
lemma Fq (G:UG V) (A B:sT V):
 ∃T,WE G A B T/\∀X,WE G A B X->Rf G B X⊆Rf G B T:=by
 let F:={P:Fm G A // A⊆Rf G B P.K}
 let roof (P:F):=Rf G B P.1.K
 let R (P Q:F):=roof P⊆roof Q ∧ (roof P \ P.1.K)⊆(roof Q \ Q.1.K) ∧ P.1.Bd Q.1
 have trans {P Q U:F} (h:R P Q) (k:R Q U):R P U:=by
  refine⟨h.1.trans k.1,h.2.1.trans k.2.1,λz a b=>?_⟩
  have m:=jab λn=>(k.2.1 ⟨h.1 (Ac a),n⟩).2 b
  exact(h.2.2 z a m).trans (k.2.2 z m b)
 have bound (c:Set F) (hc:IsChain R c):∃P:F,∀Q∈c,R Q P:=by
  by_cases h:c.Nonempty
  swap
  ·exact⟨⟨ ⟨A,val,λ_=>.nil,λj=>j.2,λ_=>by simp,λ{i j} ne=>dr λx a b=>ne (sEx ((lSg.1 a).symm.trans (lSg.1 b)))⟩,Ac⟩,λQ q=>(h ⟨Q,q⟩).elim⟩
  let r (i j:c):=R i.1 j.1
  have total (i j:c):r i j ∨ r j i:=by
   by_cases e:i=j
   ·subst j;exact oIl ⟨sR',sR',λ_ _ _=>rfl⟩
   ·exact hc i.2 j.2 (λn=>e (sEx n))
  have⟨W,cut,rf,agree,_,eq⟩:=Fm.limitFamily (B:=B) (λi:c=>i.1.1) r total (λ(i j:c)=>by
   exact(total i j).elim (λe=>⟨j,e,⟨sR',sR',λ_ _ _=>rfl⟩ ⟩) (λe=>⟨i,⟨sR',sR',λ_ _ _=>rfl⟩,e⟩))
   (λi=>i.1.2) (λ_ _ e=>e.1) (λ_ _ e z _=>e.2.2 z)
  refine⟨⟨ ⟨W.K,W.s,W.p,λj=>iU (λ_=>sR') (W.src j),W.path,W.Aj⟩,(sI (λ_:c=>A) (⟨_,h.some_mem⟩:c)).trans cut ⟩,?_⟩
  ·intro Q q;let i:c:=⟨Q,q⟩;refine⟨rf i,?_,agree i⟩
   change Rf G B Q.1.K \ Q.1.K⊆Rf G B W.K \ W.K
   rw[eq];exact Eg (eq▸rf i)
 have⟨P,maxi⟩:=exists_maximal_of_chains_bounded (r:=R) bound (fun h k=>trans h k)
 refine⟨P.1.K,P.1.wave P.2,λX w=>?_⟩
 have⟨N,eq,bd,_⟩:=P.1.Dc P.2 w P.2
 have incl {K:sT V} (sub:K⊆P.1.K∪X):Rf G B K⊆Rf G B N.K:=by
  rw[eq];intro z q;apply Dd;intro b hb p;have⟨x,m,k⟩:=q b hb p;exact⟨x,m,sub k⟩
 exact(incl sR).trans (maxi ⟨N,P.2.trans (incl sL)⟩ ⟨incl sL,by change Rf G B P.1.K \ P.1.K⊆Rf G B N.K \ N.K;rw[eq];exact Eg (eq▸incl sL),bd⟩).1
def Fm.carrier  (W:Fm G A):
  sT V:={z | ∃k,z∈wS (W.p k)}
def Fm.valid  (W:Fm G A)
  (B D:sT V):Prop:=
 Dj W.carrier D/\∀a∈A,∀b∈B,∀w:wk G a b,
  (∀z∈wS w,z∉D)->∃z∈wS w,z∈W.K
lemma Fm.enlarge {D F:sT V}{W:Fm G A}
  (h:W.valid B D) (c:D⊆F) (d:Dj W.carrier F):W.valid B F:=
 ⟨d,λa ha b hb w avoid=>h.2 a ha b hb w (λz hz hn=>avoid z hz (c hn))⟩
lemma Fm.project {D:sT V}{W:Fm G A}
  (c:W.valid B D):
  let R:=Dᶜ;let X:sT R:=val ⁻¹' W.K
  WE (G.ind R) (preV val A) (preV val B) X/\∀z:R,z.1∈W.carrier->z∈Rf (G.ind R) (preV val B) X:=by
 let R:=Dᶜ;let X:sT R:=val ⁻¹' W.K;let b:G.ind R ↪g G:=indEmb _;have a (k:W.K) (z) (h:z∈wS (W.p k)):z∈R:=dm c.1 ⟨k,h⟩;let p (k:X):=(W.p ⟨_,k.2⟩).ind R (a _);have path (k:X):(p k).IsPath:=AN (W.path _) _;have q:Br p:=by
  intro i j m;exact dr λ_ h₁ h₂=>dm (W.Aj (λe=>
   m (sEx (sEx (cArg (λk:W.K=>k.1) e))))) (Ah h₁) (Ah h₂)
 have f:∀u∈(val ⁻¹' A),∀v∈(val ⁻¹' B),
   ∀w:(G.ind R).Walk u v,w.IsPath->∃z∈wS w,z∈X:=by
  intro u x v t w _;have⟨z,h,r⟩:=c.2 u.1 x v.1 t (w.map b.toHom) (by
   intro z h;obtain⟨y,_,rfl⟩:=lm (wMap ..▸h);exact y.2)
  obtain⟨y,o,rfl⟩:=lm (wMap ..▸h);exact⟨y,o,r⟩
 constructor
 ·apply DZ f;refine⟨_,λk=>(p k).reverse,
   λ_=>W.src _,?_⟩
  intro i j m;exact dr λz h₁ h₂=>dm (q m)
   (by simpa using h₁) (by simpa using h₂)
 ·rintro z ⟨k,h⟩;let j:X:=⟨⟨k.1,a k _ (W.p k).em⟩,k.2⟩;have⟨y,o,l⟩:=lm (((cArg (λw:wk G (W.s k) k.1=>wS w)
   ((W.p k).mapInd (a k)).symm).trans (wMap ..))▸h);exact AQ (s:=λi:X=>⟨_,a _ _ (W.p _).sm⟩)
   (λi=>W.src _) path q f j (sEx l▸o)
end
namespace CardRed
open Cardinal Set DJ
lemma Ce {κ:Bl} (a:az0<=κ) {I:Type}
  (b:#I<=κ) (D:I->sT V) (c:∀i,#(D i)<=κ):#(⋃ i,D i)<=κ:=
 (mk_iUnion_le D).trans ((mul_le_mul' b (ciSup_le' c)).trans_eq (mul_eq_self a))
lemma CF {κ:Bl} (a:az0<=κ) 
  {S T:sT V} (c:#S<=κ) (b:#T<=κ):#(S∪T:sT V)<=κ:=
 (mUL S T).trans ((add_le_add c b).trans_eq (add_eq_self a))
lemma Gi {κ:Bl} (c:az0< κ) {I:Type}
 (a:#I< κ) (s:I->fT V):#(⋃ i,(↑(s i):sT V))< κ:=by
 apply lL (b:=max az0 (#I)) _ (mL c a);apply Ce (leMaxL _ _) (leMaxR _ _);intro i;exact(cardCount.2 (s i).fs.countable).trans (leMaxL _ _)
end CardRed
section
open Set
lemma ET {D:sT V}
 {K:sT ↥(Dᶜ)}
 (l:WE (G.ind Dᶜ) (preV val A) (preV val B) K):
 WE G (A∪D) B (D∪val '' K):=by
 have⟨b,q,hb,_,_,O,o⟩:=l;let R:=Dᶜ;let L:=D∪val '' K;let d:G.ind R ↪g G:=indEmb _;let c (i:L) (h:i.1∉D):K:=⟨⟨i.1,h⟩,(by
  grind (splits := 4))⟩;let C (i:L):=if h:_ then i.1 else (b (c i h)).1;let p (i:L):wk G i.1 (C i):=
  if h:_ then nil'.copy rfl (by simp[C,h])
  else ((q (c i h)).map d.toHom).reverse.copy rfl (by simp[C,h];rfl)
 have e (i:L) {z} (u:z∈wS (p i)):
   (z=i.1/\i.1∈D)\/∃h:i.1∉D,∃v∈wS (q (c i h)),v.1=z:=by
  by_cases h:i.1∈D
  ·left
   exact⟨by simpa[p,h,wCopy] using u,h⟩
  ·right
   refine⟨h,?_⟩;have eq:wS (p i)=wS ((q (c i h)).map d.toHom).reverse:=by
    dsimp only[p];rw[dN h];exact wCopy _ _ _
   have I:=eq▸u;exact lm ((show wS ((q (c i h)).map d.toHom)=
    (wS (q _)).map val from wMap ..)▸(by simpa using I))
 apply DZ
 ·intro a ha v H w _;by_cases n:∃z∈wS w,z∈D
  ·grind
  have m (z) (u:z∈wS w):z∈R:=λh=>n ⟨z,u,h⟩
  let r:=w.ind R m;have⟨x,F,J⟩:=o _ (ha.rr (m a w.sm)) _ H _ r.toPath.2;exact⟨x.1,Ah (r.ps F),oIr ⟨x,J,rfl⟩⟩
 ·refine⟨C,p,λi=>?_,?_⟩
  ·by_cases h:i.1∈D
   ·exact oIr (by simp[C,h])
   ·grind
  ·intro i j E;apply dr;intro z hi M;rcases e i hi with⟨ei,di⟩|⟨ni,x,F,ex⟩ <;>
    rcases e j M with⟨ej,dj⟩|⟨nj,y,hy,ey⟩
   ·grind
   ·grind
   ·grind
   ·exact dm (O (λeq=>E (sEx
     (cArg (λk:K=>k.1.1) eq)))) F (sEx (ey.trans ex.symm)▸hy)
lemma WE.GG
 {T E L:sT V} (a:WE G A B T) (c:E⊆Rf G B T)
 (b:WE G (A∪E) B L):
 WE G A B (Es G B (T∪L)):=
 a.Cd (uS a.AC c) b
lemma WE.ground {D:sT V}
  {T L:sT ↥(Dᶜ)}
  (ht:WE (G.ind Dᶜ) (preV val A) (preV val B) T)
  (C:∀a∈A∪D,∀b∈B,∀p:wk G a b,p.IsPath->∃z∈wS p,z∈val '' L)
  (I:Lk (G.ind Dᶜ) L
   (Rf (G.ind Dᶜ) (preV val B) T∩Rf (G.ind Dᶜ) (preV val B) L)):
  let J:=Es (G.ind Dᶜ) (preV val B) (T∪L)
  WE G A B (val '' J):=by
 let R:=Dᶜ;let H:=G.ind R;let Y:sT R:=preV val B;let E:=Rf H Y T∩Rf H Y L;let m:H ↪g G:=indEmb _;let J:=Es H Y (T∪L);obtain⟨s,q,hs,_,_,hd,_⟩:=ht.GG (E:=E) iL (by
  apply DZ
  ·intro x hx b hb p hp;rcases hx with hx|he
   ·obtain⟨z,hz,v,Z,rfl⟩:=C _ (oIl hx) _ hb (p.map m.toHom) (hp.map m.injective);have⟨u,hu,eq⟩:=lm ((show wS (p.map m.toHom)=(wS p).map val from wMap ..)▸hz);exact⟨v,sEx eq▸hu,Z⟩
   ·exact he.2 _ hb p
  ·obtain⟨s,p,hs,hd⟩:=I;exact⟨s,p,λi=>oIr (hs i),hd⟩);have t {v:R} (Z:v∈L):v∈Rf H Y J:=
  Dd (Ac (oIr Z:v∈T∪L))
 let K:sT V:=val '' J;have y (k:K):∃j:J,j.1.1=k.1:=by
  have⟨v,Z,e⟩:=k.2;exact⟨⟨v,Z⟩,e⟩
 choose d eq using y
 let w (k:K):=((q (d k)).map m.toHom).copy rfl (eq k);have n (k:K):wS (w k)=(wS (q _)).map val:=
  (wCopy ..).trans (wMap ..)
 apply DZ
 ·intro a ha b hb p hp;have⟨l,hl,O⟩:=C a (oIl ha) b hb p hp;let W:=p.reverse;have o:l∈wS W:=by simpa[W] using hl
  let F:=W.takeUntil l o;have⟨c,hc,r,M,only⟩:=AT (S:=D∪val '' L) F (oIr O);have Q:c∈val '' L:=by
   rcases hc with hc|hc
   ·have⟨v,Z,hL⟩:=C c (oIr hc) b hb _ r.reverse.toPath.2;exact only v (by simpa using r.reverse.ps Z) (oIr hL)▸hL
   ·exact hc
  obtain⟨c',U,rfl⟩:=Q;have⟨z,hz,hJ⟩:=t U _ hb (r.reverse.ind R (λ v (Z:v∈wS r.reverse)=>by
   intro hD;exact c'.2 (only v (by simpa using Z) (oIl hD)▸hD)));exact⟨z.1,by simpa[W] using W.ts o (M (by simpa using Ah hz)),z,hJ,rfl⟩
 ·refine⟨λk=>(s (d k)).1,λk=>(w k).reverse,λk=>hs _,?_⟩
  intro i j hij;apply dr;intro z hi hj;change z∈wS (w i).reverse at hi;change z∈wS (w j).reverse at hj;obtain⟨u,hu,rfl⟩:=lm (n i ▸(show z∈wS (w i) by simpa using hi))
  obtain⟨v,Z,e⟩:=lm (n j ▸(show u.1∈wS (w j) by simpa using hj))
  exact dm (hd (λh=>hij (sEx ((eq i).symm.trans
   ((cArg (λk:J=>k.1.1) h).trans (eq j)))))) hu (sEx e▸Z)
open Cardinal Order
lemma Iz {α I:Type}[LinOrd α][WfLT α][RegOrder α]
 (p:az0< cof α) (F:I->sT α) (ne:∀i,(F i).Nonempty)
 (l:∀i,¬Stat (F i)) (m:Stat (⋃ i,F i)):
 ∃g:I->α,(∀i,g i∈F i)/\Stat (ran g):=by
 let S:=⋃ i,F i;choose a belongs using (λ(x:S)=>sUn.1 x.2)
 let b (i:I):sT α:={x | ∃h:x∈S,a ⟨x,h⟩=i};have o (i):∃z∈F i,∀x∈b i,z∈b i/\z<=x:=by
  by_cases h:(b i).Nonempty
  ·let z:=wfLt.min (b i) h;have s:z∈b i:=wfLt.min_mem _ _;have⟨u,eq⟩:=s;exact⟨z,eq▸belongs _,λx r=>⟨⟨u,eq⟩,leNotGt (wfLt.not_lt_min _ r)⟩⟩
  ·have⟨z,s⟩:=ne i;exact⟨z,s,λx r=>(h ⟨x,r⟩).elim⟩
 choose g hg spec using o
 refine⟨g,hg,?_⟩;intro C G
 by_contra k
 let c (x:↥(S∩C)):S:=⟨x.1,x.2.1⟩;let f (x:↥(S∩C)):=g (a (c x));have j (x:↥(S∩C)):=spec (a (c x)) x.1 ⟨x.2.1,rfl⟩;have⟨β,t⟩:=FA p (by
  intro D E;have⟨x,r,B,A⟩:=m (G.inter p.ne' E);exact⟨x,⟨r,B⟩,A⟩) f (λ(x:↥(S∩C))=>ltOfNe (j x).2 (λe=>k ⟨x.1,⟨_,e⟩,x.2.2⟩));have⟨_,x,_,H⟩:=t.nonempty;have⟨K,w⟩:=(j x).1;apply l (a (c x)) (t.mono ?_);rintro _ ⟨y,rfl,ey⟩;have⟨J,v⟩:=(j y).1;grind (splits := 3)
end
namespace CardRed
open Cardinal Set Order
lemma BW {α:Type} [LinOrd α] (i:α):IsClub (Ici i):=
 ⟨λ_ hs hn _ _ lub=>by
  have⟨x,b⟩:=hn;exact(hs b).trans (lub.1 b),λa=>⟨_,leMaxL _ _,leMaxR _ _⟩⟩
lemma Ie {I A:Type}[LinOrd I][WfLT I]
 (D:I->ℕ->sT A) (s:∀i,mT (D i))
 (c:∀i n,D i n->fT V)
 (u:∀i n,Pw λa b=>Dj (c i n a) (c i n b))
 (f:∀i n m (h:n<=m) (a:D i n),
  c i n a⊆c i m ⟨a.1,s i h a.2⟩)
 (g:∀i j n (a:D i n) (b:D j n),
  ¬Dj (c i n a) (c j n b)->b.1∈D i (n+1)):
 ∃w:{a:A // ∃i n,a∈D i n}->fT V,
  (∀a:{a:A // ∃i n,a∈D i n},∃i n,∃h:a.1∈D i n,w a=c i n ⟨a.1,h⟩)/\Pw λa b=>Dj (w a) (w b):=by
 let k (a:A):={i | ∃n,a∈D i n};let C:={a:A | (k a).Nonempty};let v (a:C):=wfLt.min _ a.2;choose d atStage using (λ(a:C)=>wfLt.min_mem _ a.2)
 let w (a:C):=c _ _ ⟨a.1,atStage a⟩;have l (a b:C) (B:v a<=v b) (ne:a≠b):
   Dj (w a) (w b):=by
  let n:=max (d a) (d b);let x:D (v a) n:=⟨a.1,s _ (leMaxL _ _) (atStage a)⟩;let y:D (v b) n:=⟨b.1,s _ (leMaxR _ _) (atStage b)⟩;apply Disjoint.mono (f _ _ _ (leMaxL _ _) _) (f _ _ _ (leMaxR _ _) _);change Dj (c _ n x) (c _ n y)
  by_contra p
  have eq:=lA B ((λ(a:C) {i} (hi:i∈k a.1)=>leNotGt (wfLt.not_lt_min _ hi)) b ⟨n+1,g _ _ n x y p⟩);have o (i j:I) (e:i=j) (x) (y) (z:x.1≠y.1):
    Dj (c i n x) (c j n y):=by
   subst j;exact u _ _ (λh=>z (cArg val h))
  exact p (o _ _ eq x y (λe=>ne (sEx e)))
 refine⟨w,λa=>⟨v a,d a,_,rfl⟩,λ{a b} ne=>?_⟩
 exact(lT (v a) (v b)).elim (λh=>l a b h ne)
  (λh=>(l b a h ne.symm).symm)
lemma GI [DecEq V]
  {C:sT A} (f:C->fT V)
 (l:∀a:C,∃b∈B,∃p:wk G a.1.1 b,(wS p).toFinset=f a)
 (o:Pw λa b=>Dj (f a) (f b))
 {X:sT V} (m:∀a:A,a∉C->a.1∈X)
 (b:X->V) (p:∀x:X,wk G x.1 (b x)) (hb:∀x,b x∈B)
 (s:(Br p))
 (k:∀(a:C) (x:X),(∃v∈f a,v∈wS (p x))->∀y:A,y.1=x.1->y∈C):Lk G A B:=by
 choose r hd w hw using l
 let x (a:A) (ha:a∉C):X:=⟨a.1,m a ha⟩;let d (a:A):=if h:a∈C then r ⟨a,h⟩ else b (x a h);let q (a:A):wk G a.1 (d a):=if h:a∈C then
  (w ⟨a,h⟩).copy rfl (by simp[d,h]) else (p (x a h)).copy rfl (by simp[d,h])
 have g (a:A) (ha:a∈C) {v} (j:v∈wS (q a)):v∈f ⟨a,ha⟩:=by
  rw[←hw];exact lFs.2 (by simpa[q,ha,wCopy] using j)
 have n (a:A) (ha:a∉C) {v} (j:v∈wS (q a)):v∈wS (p (x a ha)):=by
  simpa[q,ha,wCopy] using j
 refine⟨d,q,λa=>?_,λ{a c} ne=>dr λv va vc=>?_⟩
 ·by_cases h:a∈C
  ·grind
  ·simpa[d,h] using hb (x a h)
 by_cases ha:a∈C<;>by_cases i:c∈C
 ·exact fDj.1 (o (
   λe=>ne (cArg val e))) (g a ha va) (g c i vc)
 ·exact i (k _ _ ⟨v,g a ha va,n c i vc⟩ c rfl)
 ·exact ha (k _ _ ⟨v,g c i vc,n a ha va⟩ a rfl)
 ·exact dm (s (
   λe=>ne (sEx (cArg (λz:X=>z.1) e)))) (n a ha va) (n c i vc)
lemma GM (A:sT V)
 {X:sT V} {b:X->V} {p:∀x:X,wk G x.1 (b x)}
 (d:(Br p)) (v:V):
 {a:A | ∃h:a.1∈X,v∈wS (p ⟨a.1,h⟩)}.Subsingleton:=by
 rintro a ⟨ha,va⟩ c ⟨hc,vc⟩
 by_contra ne
 exact dm (d (
  λe=>ne (sEx (cArg (λz:X=>z.1) e)))) va vc
lemma Jr (G:UG V) (A B:sT V):
 Lk G (A \(val '' (univ:sT A))) B:=by
 have b:A \(val '' (univ:sT A))=∅:=by ext v;simp
 rw[b];exact⟨λa=>a.1,λ_=>.nil,λa=>a.2.elim,λ{a}=>a.2.elim⟩
lemma Ia {I:Type}[DecEq V]
 [LinOrd I] [WfLT I]  
 (μ:I->Bl) (d:∀i,az0<=μ i) (M:∀i,#I<=μ i)
 (L:I->sT A) (S:sT A) (J:∀a∈S,∃i,a∈L i)
 (W:Lk G (A \(val '' S)) B)
 {Q:Type*} (c:Q->sT A) (f:∀q (a:c q),Options G A B a.1)
 (E:∀q,Pw λa b=>Dj (f q a).1 (f q b).1)
 (N:∀i,∃q,L i⊆c q/\#(c q)<=μ i)
 (H:∀i q (T:sT A),c q⊆T->#T<=μ i->∃r,T⊆c r/\#(c r)<=μ i/\∀a:c q,∃h:a.1∈c r,(f q a).1⊆(f r ⟨a.1,h⟩).1):
 Lk G A B:=by
 let K:=(i:I)->{q:Q // #(c q)<=μ i};let l (q:Q):=⋃ a:c q,((f q a).1:sT V);let u (q:Q) (v:V):={a:A | ∃h:a∈c q,v∈(f q ⟨a,h⟩).1};have F (q:Q) (v:V):(u q v).Subsingleton:=by
  rintro a ⟨ha,va⟩ b ⟨hb,vb⟩
  by_contra ne
  exact fDj.1 (E q (λe=>ne (cArg val e))) va vb
 have⟨b,p,hb,hp⟩:=W;let X:=A \(val '' S);let g (v:V):={a:A | ∃h:a.1∈X,v∈wS (p ⟨a.1,h⟩)};have t (v:V):(g v).Subsingleton:=GM A hp v;let C (R:K) (i:I):=c (R i).1∪
  ⋃ v:l (R i).1,(⋃ j,u (R j).1 v.1)∪g v.1
 choose initial contains initialSize using N
 choose next takes nextSize keeps using λ(R:K) i=>
  H i (R i).1 _ sL ((by
   exact CF (d i) (R i).2 (Ce (d i) (Ce (d i) (R i).2 _
    (λa=>(cardCount.2 (f _ a).1.fs.countable).trans (d i))) _
    (λv=>CF (d i) (Ce (d i) (M i) _ (λj=>
     (cardCount.2 (F (R j).1 v.1).countable).trans (d i)))
     ((cardCount.2 (t v.1).countable).trans (d i))))))
 let k:ℕ->K:=rec' (λi=>⟨_,initialSize i⟩)
  (λ_ R i=>⟨_,nextSize R i⟩)
 let q (i:I) (n:ℕ):=(k n i).1;let D (i:I) (n:ℕ):=c (q i n);have Z (i:I) (n:ℕ):D i n⊆D i (n+1):=λ_ ha=>takes (k n) i (oIl ha)
 have O (i:I):=monoSucc (Z i);have s (i:I) (n m:ℕ) (h:n<=m) (a):
   (f _ a).1⊆(f _ ⟨a.1,O i h a.2⟩).1:=by
  induction m,h using jbn with
  | base=>exact Finset.Subset.refl _
  | succ m h ih=>
   have⟨_,sub⟩:=keeps (k m) i ⟨a.1,O i h a.2⟩;exact ih.trans sub
 have o (i j:I) (n:ℕ) (a) (b)
   (clash:¬Dj (f (q i n) a).1 (f (q j n) b).1):b.1∈D i (n+1):=by
  have⟨v,va,vb⟩:=jan.1 clash;exact takes (k n) i (oIr (sUn.2 ⟨⟨v,sUn.2 ⟨a,va⟩ ⟩,oIl (sUn.2 ⟨j,b.2,vb⟩)⟩))
 have⟨Y,mem,dis⟩:=Ie D O _
  (λi n=>E _) s o
 refine GI Y ?_ dis ?_ b p hb hp ?_
 ·intro a;have⟨i,n,h,e⟩:=mem a;have⟨z,hz,w,_,hw,_⟩:=(f _ ⟨a.1,h⟩).2;exact⟨z,hz,w,hw.trans e.symm⟩
 ·intro a ha;refine⟨a.2,?_⟩;rintro⟨z,hz,eq⟩;have⟨i,hi⟩:=J a (sEx eq▸hz);exact ha ⟨i,0,contains i hi⟩
 ·rintro a x ⟨v,hv,hw⟩ y e;have⟨i,n,h,eq⟩:=mem a;exact⟨i,n+1,takes (k n) i (oIr (sUn.2 ⟨⟨v,sUn.2 ⟨_,eq▸hv⟩ ⟩,oIr (⟨_,by
   have eqx:(⟨y.1,e▸x.2⟩:X)=x:=sEx e;rw[eqx];exact hw⟩)⟩))⟩
structure Stp (G:UG V) (A B:sT V) where
 region:sT V
 Aa:A->region
 Bc:∀a:A,wk G a.1 (Aa a).1
 Ae:(Br Bc)
 last:∀a:A,∀v∈wS (Bc a),v∈region->v=(Aa a).1
 free:FW (G.ind region) (ran Aa) (preV val B)
namespace Stp

private def front (s:Stp G A B) (a:A):ran s.Aa:=⟨_,a,rfl⟩
lemma IE (s:Stp G A B):iJ s.Aa:=by
 intro a b d
 by_contra c
 exact dm (s.Ae c) (s.Bc a).em
  (by rw[d];exact(s.Bc b).em)
lemma Fr (s:Stp G A B):iJ s.front:=
 λ_ _ e=>s.IE (cArg val e)
lemma GF (s:Stp G A B):Surjective s.front:=by
 rintro⟨_,a,rfl⟩;exact⟨a,rfl⟩
variable (s:Stp G A B)
 (t:Stp (G.ind s.region) (ran s.Aa) (preV val B))
def Cm (a:A):wk G a.1 (t.Aa (s.front a)).1.1:=
 (s.Bc a).append ((t.Bc (s.front a)).map (indEmb s.region).toHom)
lemma Be (a:A) (v:V):
 v∈wS (s.Cm t a)↔v∈wS (s.Bc a)\/∃z∈wS (t.Bc (s.front a)),z.1=v:=by
 exact(wApp (s.Bc a) ((t.Bc (s.front a)).map (indEmb s.region).toHom)).trans
  (or_congr Iff.rfl (wMap ..▸lMp))
private def join:Stp G A B:=by
 let R:=val '' t.region;let f (a:A):R:=⟨(t.Aa (s.front a)).1.1,_,(t.Aa (s.front a)).2,rfl⟩;let l:G.ind R ≃g (G.ind s.region).ind t.region:=⟨({
  toFun:=λz=>⟨⟨z.1,by have⟨v,_,eq⟩:=z.2;exact eq▸v.2⟩,by
   have⟨v,o,eq⟩:=z.2;exact(show v=⟨z.1,_⟩ from sEx eq)▸o⟩
  invFun:=λz=>⟨_,_,z.2,rfl⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }),Iff.rfl⟩;have q:l ⁻¹' ran t.Aa=ran f:=by
  ext z;constructor
  ·rintro⟨w,m⟩;obtain⟨a,rfl⟩:=s.GF w;exact⟨a,sEx (cArg (λu:t.region=>u.1.1) m)⟩
  ·rintro⟨a,rfl⟩;exact⟨_,rfl⟩
 have d:=FW.Av t.free l;rw[q] at d;refine⟨R,f,s.Cm t,?_,?_,d⟩
 ·intro a b p;apply dr;intro v ha hb;have c (i j:A) (ne:i≠j) (o:v∈wS (s.Bc i))
    (w) (m:w∈wS (t.Bc (s.front j))) (n:w.1=v):False:=by
   exact dm (t.Ae (s.Fr.ne ne))
    (t.Bc (s.front i)).sm (show s.Aa i∈wS (t.Bc _) from sEx (n.trans (s.last i v o (n▸w.2)))▸m)
  rcases(s.Be t a v).1 ha with h|⟨w,m,n⟩
  ·rcases(s.Be t b v).1 hb with h'|⟨w,m,n⟩
   ·exact dm (s.Ae p) h h'
   ·exact c a b p h w m n
  ·rcases(s.Be t b v).1 hb with h'|⟨z,hz,hzv⟩
   ·exact c b a p.symm h' w m n
   ·exact dm (t.Ae (s.Fr.ne p)) m
     (sEx (hzv.trans n.symm)▸hz)
 ·rintro a _ o ⟨w,m,rfl⟩;exact cArg val (t.last _ _ (by
   rcases(s.Be t a w.1).1 o with old|⟨z,hz,n⟩
   ·exact sEx (s.last a _ old w.2)▸(t.Bc (s.front a)).sm
   ·exact sEx n▸hz) m)
lemma option [DecEq V] (a:A) (hb:(s.Aa a).1∈B):
 ∃o:Options G A B a,∀v∈o.1,v∈wS (s.Bc a):=by
 let p:=(s.Bc a).toPath;have b (v) (f:v∈(wS p.1).toFinset):=
  (s.Bc a).ps (lFs.1 f)
 refine⟨⟨_,_,hb,p.1,p.2,rfl,?_⟩,b⟩;intro x d c
 by_contra g
 exact dm (s.Ae (
  λe=>g (cArg val e).symm)) (b _ d) (s.Bc ⟨x,c⟩).sm
end Stp
def Gv (b κ c:Bl):Prop:=
 ∀(V) (G) (A B:sT V),#V<=c->#A=κ->FW G A B->∀D:sT A,#D< b->∃s:Stp G A B,∀a∈D,(s.Aa a).1∈B
private structure EU  [DecEq V]
  (G:UG V) (A B:sT V) extends Stp G A B where
 domain:sT A
 path:∀a:domain,Options G A B a.1
 ins:∀a:domain,∀v∈(path a).1,v∈wS (Bc a.1)
lemma EU.extend [DecEq V]
  {i κ n:Bl} (l:#V<=n) (m:#A=κ) (c:Gv i κ n)
 (q:EU G A B) (T:sT A) (b:q.domain⊆T) (d:#T< i):
 ∃r:EU G A B,r.domain=T/\∀a:q.domain,∃h:a.1∈r.domain,(r.path ⟨a.1,h⟩).1=(q.path a).1:=by
 let s:=q.toStp;have f:=
  (mk_congr (Equiv.ofBijective _ ⟨s.Fr,s.GF⟩)).symm.trans m
 have⟨t,e⟩:=c _ _ _ _ ((mSL _).trans l) f s.free (s.front '' T)
  (mIL.trans_lt d)
 let u:=s.join t;choose g ins using λa:T=>u.option a.1 (e (s.front a.1) ⟨a.1,a.2,rfl⟩)
 let p (a:T):=if h:a.1∈q.domain then q.path ⟨a.1,h⟩ else g a;exact⟨⟨u,T,p,(λ(a:T) (v:V) (j:v∈(p a).1)=>by
  by_cases h:a.1∈q.domain
  ·exact(s.Be t _ _).2 (oIl (q.ins _ v (by simpa[p,h] using j)))
  ·grind)⟩,rfl,λa=>⟨b a.2,by simp[p,a.2]⟩⟩
lemma Ib [DecEq V]
  (z:FW G A B) (S:sT A) (d:(#S).IsSingular)
 (m:Lk G (A \(val '' S)) B)
 (c:Gv (#S) (#A) (#V)):Lk G A B:=by
 let κ:=#S;have l:=d.aleph0_le.lt_of_ne (λh=>not_isSingular_aleph0 (h▸d))
 have⟨n,u,g⟩:=eOETL S;let:=n;let:=u;have⟨I,j,E⟩:=Order.exists_cof_eq S;let F (i:I):=max (max az0 (#I)) (#(Iic i.1));let f (i:I):sT A:=val '' Iic i.1;apply Ia F (λi=>(leMaxL ..).trans (leMaxL ..))
  (λi=>(leMaxR ..).trans (leMaxL ..)) f S
  (λa ha=>by have⟨i,hi,w⟩:=j ⟨a,ha⟩;exact⟨⟨i,hi⟩,⟨a,ha⟩,w,rfl⟩) m
  (λq:EU G A B=>q.domain) (λq=>q.path)
 ·intro q a b ne;exact fDj.2 λv ha hb=>
   dm (q.Ae (λe=>ne (sEx e)))
    (q.ins a v ha) (q.ins b v hb)
 ·intro i;let D:=f i;have⟨s,t⟩:=c _ _ _ _ lR rfl z D (mIL.trans_lt (mk_Iic_lt i.1 g l.le))
  choose p hp using λa:D=>s.option a.1 (t _ a.2)
  exact⟨⟨s,D,p,hp⟩,sR',mIL.trans (leMaxR ..)⟩
 ·intro i q T contains bound;have⟨r,eq,o⟩:=q.extend lR rfl c T contains (bound.trans_lt ((mL (mL l (by
  rw[E,←Ordinal.cof_type,←g];exact d.cof_ord_lt)) (mk_Iic_lt i.1 g l.le))));refine⟨r,eq▸sR',eq▸bound,?_⟩;intro a;have⟨h,C⟩:=o a;exact⟨h,C.ge⟩
private structure Rp  [DecEq V] (G:UG V) (A B:sT V) where
 domain:sT A
 finite:domain.Finite
 path:∀a:domain,Options G A B a.1
 Ae:Pw λa c=>Dj (path a).1 (path c).1
 U:Type
 H:UG U
 incl:H ↪g G
 free:FW H (incl ⁻¹' A) (incl ⁻¹' B)
 survives:∀a:A,a∉domain->a.1∈ran incl
 away:∀a:domain,∀u,incl u∉(path a).1
def Rp.Dq [DecEq V]
  (r s:Rp G A B):=∀a:r.domain,∃h:a.1∈s.domain,
   (r.path a).1=(s.path ⟨a.1,h⟩).1
lemma Rp.add [DecEq V]
 (r:Rp G A B) (a:A) (ha:a∉r.domain)
 (f:∀(U:Type) (H:UG U) (X Y:sT U),FW H X Y->∀x:X,Bv H X Y x):
 ∃s:Rp G A B,a∈s.domain/\r.Dq s:=by
 have⟨u,o⟩:=r.survives a ha;have⟨v,y,w,q,only,k⟩:=f _ r.H _ _ r.free ⟨u,show r.incl u∈A from o▸a.2⟩;let R:={z|z∉ wS w};let p:=(w.map r.incl.toHom).copy o rfl;have support:wS p=(wS w).map r.incl:=(wCopy ..).trans (wMap ..);have mem {z} (m:z∈(wS p).toFinset):∃t∈wS w,r.incl t=z:=
  lm (support▸lFs.1 m)
 let c:Options G A B a:=⟨_,_,y,p,
  Walk.IsPath.mk' (by rw[support];exact q.nd.map r.incl.injective),rfl,
  λz m hA=>by
   obtain⟨t,n,rfl⟩:=mem m;exact(cArg r.incl (only t n hA)).trans o⟩
 let D:=insert a r.domain;let b (j:D):Options G A B j.1:=⟨if h:_ then c.1
  else (r.path ⟨j.1,j.2.rl h⟩).1,by
   grind (splits := 3)⟩
 have d (j):Dj c.1 (r.path j).1:=by
  apply fDj.2;rintro z m l;obtain⟨t,_,rfl⟩:=mem m;exact r.away j t l
 refine⟨⟨D,r.finite.insert a,b,?_,R,_,r.incl.comp (indEmb (G:=r.H) R),k,?_,?_⟩,mI _ _,?_⟩
 ·intro i j ne;by_cases hi:i.1=a<;>by_cases l:j.1=a
  ·grind
  ·grind
  ·grind
  ·simpa[b,hi,l] using r.Ae (λe=>ne (sEx (cArg (λz:r.domain=>z.1) e)))
 ·intro j l;have⟨t,n⟩:=r.survives j (λh=>l (oIr h))
  refine⟨⟨t,λh=>l (oIl (sEx ?_))⟩,n⟩
  grind (splits := 3)
 ·intro j t;change r.incl t.1∉(b j).1;by_cases l:j.1=a
  ·intro h;have⟨z,m,C⟩:=mem (by simpa[b,l] using h:r.incl t.1∈c.1)
   exact t.2 ((show z=t.1 from r.incl.injective C)▸m)
  ·simpa[b,l] using r.away ⟨j.1,j.2.rl l⟩ t.1
 ·intro j;grind (splits := 3)
lemma Rp.Da [DecEq V]
 (r:Rp G A B) {T:sT A} (f:T.Finite)
 (c:∀(U:Type) (H:UG U) (X Y:sT U),FW H X Y->∀x:X,Bv H X Y x):
 ∃s:Rp G A B,T⊆s.domain/\r.Dq s:=by
 induction T,f using iO with
 | empty=>exact⟨r,eS _,λj=>⟨j.2,rfl⟩⟩
 | @insert a T _ _ ih=>
  have⟨s,e,b⟩:=ih;by_cases ha:a∈s.domain
  ·exact⟨s,iX ha e,b⟩
  have⟨t,d,next⟩:=s.add a ha c;refine⟨t,iX d (λj hj=>(next ⟨j,e hj⟩).choose),?_⟩
  intro j;have⟨g,i⟩:=b j;have⟨h,eq⟩:=next ⟨j.1,g⟩;exact⟨h,i.trans eq⟩
lemma Js [DecEq V]
 (W:FW G A B) (S:sT A) (Z:S.Countable)
 (I:Lk G (A \(val '' S)) B)
 (F:∀(U:Type) (H:UG U) (X Y:sT U),FW H X Y->∀x:X,Bv H X Y x):Lk G A B:=by
 have:=Z.to_subtype;have⟨l,L⟩:=exists_injective_nat S;have⟨b,p,hb,R⟩:=I;let X:=A \(val '' S);let q (n:ℕ):={a:A | ∃j:S,l j=n/\j.1=a};have K (n):(q n).Subsingleton:=by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩;exact cArg val (L (hx.trans hy.symm))
 let f (r:Rp G A B):=⋃ a:r.domain,((r.path a).1:sT V);have Q (r:Rp G A B):(f r).Finite:=by
  have:=r.finite.to_subtype;exact finite_iUnion (λa=>(r.path a).1.fs)
 have t (n r):(q n∪⋃ v:f r,({a:A | ∃h:a.1∈X,v.1∈wS (p ⟨a.1,h⟩)})).Finite:=by
  have:=(Q r).to_subtype;exact(K n).finite.union (finite_iUnion λv=>(GM A R v.1).finite)
 choose next takes keeps using λn (r:Rp G A B)=>r.Da (t n r) F
 let c:ℕ->Rp G A B:=rec' (⟨∅,fE,λa=>a.2.elim,
  λ{a}=>a.2.elim,V,G,Embedding.refl,W,λa _=>⟨a.1,rfl⟩,λa=>a.2.elim⟩) next;let D (n:ℕ):=(c n).domain;have J:mT D:=monoSucc (λn a ha=>(keeps n (c n) ⟨a,ha⟩).choose)
 have k {n m} (h:n<=m) (a):
   ((c n).path a).1=((c m).path ⟨a.1,J h a.2⟩).1:=by
  induction m,h using jbn with
  | base=>rfl
  | succ m h ih=>exact ih.trans (keeps m _ ⟨a.1,J h a.2⟩).cs
 let C:=⋃ n,D n
 choose d ins using λa:C=>sUn.1 a.2
 let s (a:C):=(c (d a)).path ⟨a.1,ins a⟩;refine GI (λa=>(s a).1) ?_ ?_ ?_ b p hb R ?_
 ·intro a;have⟨z,T,w,_,N,_⟩:=(s a).2;exact⟨z,T,w,N⟩
 ·intro i j ne;let n:=max (d i) (d j);exact Disjoint.mono (k (leMaxL ..) ⟨i.1,ins i⟩).le (k (leMaxR ..) ⟨j.1,ins j⟩).le
   ((c n).Ae (λe=>ne (sEx (cArg (λz:D n=>z.1) e))))
 ·intro a ha;refine⟨a.2,?_⟩;rintro⟨j,P,N⟩;let x:S:=⟨j,P⟩;exact ha (sUn.2 ⟨l x+1,takes _ _ (oIl ⟨x,rfl,sEx N⟩)⟩)
 ·rintro a x ⟨v,hv,hp'⟩ j N;let n:=d a;exact sUn.2 ⟨n+1,takes n _ (oIr (sUn.2 ⟨⟨v,sUn.2 ⟨_,hv⟩ ⟩,(⟨_,by
   have M:(⟨j.1,N▸x.2⟩:X)=x:=sEx N;rw[M];exact hp'⟩)⟩))⟩
def Af (κ:Bl):Prop:=
 ∀(V) (G) (A B:sT V),FW G A B->∀S:sT A,max az0 (#S)=κ->Lk G (A \(val '' S)) B->Lk G A B
end CardRed
section
open Set
lemma FW.JG
 (t:FW G A B) (a:A)
 (d:∀T,Maximal (SR G A B a) T->Dj T B->∃F⊆T,a.1∈F/\∀u∈T,∀x∉T,x∉A->G.Adj u x->∃(r:x∉F) (K:sT ↥(Fᶜ)),
    WE (G.ind Fᶜ) (preV val A) (preV val B) K/\⟨x,r⟩∈Rf (G.ind Fᶜ) (preV val B) K):Bv G A B a:=by
 obtain safe|⟨T,hm,hB,_⟩:=t.JH a
 ·exact safe
 have⟨F,l,ha,g⟩:=d T hm hB;have⟨L,i,o⟩:=Fq (G.ind Fᶜ) (preV val A) (preV val B);have⟨s,⟨b,hb,p,_,v,only⟩,e⟩:=
  JE t hB l ha hm.1.AH hm.1.only i
 have⟨u,n,x,f,q,m⟩:=CJ p hm.1.root (λh=>dm hB h hb)
 have k:=v▸lFs.2 m;have⟨_,K,w,j⟩:=g u n x f (λr=>f (only x k r▸hm.1.root)) q
 have⟨_,c⟩:=(e x k).rl f;exact(c (o K w j)).elim
def AU (G:UG V) (B D K:sT V):sT V:=
 {x | ∀b∈B,∀p:wk G x b,(∀z∈wS p,z∉D)->∃z∈wS p,z∈K}
lemma DP {D K:sT V} (x:↥(Dᶜ)):
 x.1∈AU G B D K↔
  x∈Rf (G.ind Dᶜ) (preV val B) (preV val K):=by
 constructor
 ·intro h b hb w;let e:G.ind Dᶜ ↪g G:=indEmb _;have⟨z,a,f⟩:=h b.1 hb (w.map e.toHom) (by
   intro z a;obtain⟨c,_,rfl⟩:=lm (wMap ..▸a);exact c.2)
  obtain⟨v,d,rfl⟩:=lm (wMap ..▸a);exact⟨v,d,f⟩
 ·intro h b hb w ins;have⟨v,d,f⟩:=h _ hb (w.ind Dᶜ ins);exact⟨v.1,Ah d,f⟩
private structure GS (G:UG V) (A B D:sT V) where
 W:Fm G A
 valid:W.valid B D
 dom:∀K,WE (G.ind Dᶜ) (preV val A) (preV val B) K->Rf (G.ind Dᶜ) (preV val B) K⊆val ⁻¹' AU G B D W.K
def AX (G:UG V) (A B D:sT V):
  GS G A B D:=jac (by
 have⟨K,w,dom⟩:=Fq (G.ind Dᶜ) (preV val A) (preV val B);have⟨W,a,eq⟩:=(show ∃W:Fm G A,W.valid B D/\W.K=val '' K from by
   have⟨b,q,hb,E,_,H,k⟩:=w;let R:=Dᶜ;let L:sT V:=val '' K;have l (i:L):∃j:K,j.1.1=i.1:=by
    have⟨y,t,m⟩:=i.2;exact⟨⟨y,t⟩,m⟩
   choose d m using l
   have inj:iJ d:=λi j h=>
    sEx ((m i).symm.trans ((cArg (λy:K=>y.1.1) h).trans (m j)))
   let e:G.ind R ↪g G:=indEmb _;let p (i:L):=((q (d i)).map e.toHom).copy rfl (m i);have c (i):wS (p i)=(wS (q _)).map val:=
    (wCopy ..).trans (wMap ..)
   let W:Fm G A:={
    K:=L,s:=λi=>(b (d i)).1,p:=p,src:=λ_=>hb _
    path:=λi=>(iC _ _ _).2 ((E (d i)).map e.injective)
    Aj:=by
     intro i j o;apply dr;intro z hi F;obtain⟨u,C,rfl⟩:=lm (c i ▸hi);have⟨v,x,m⟩:=lm (c j ▸F);exact dm (H (inj.ne o)) C (sEx m▸x) }
   refine⟨W,⟨?_,?_⟩,rfl⟩
   ·apply dr;rintro z ⟨i,n⟩;obtain⟨v,_,rfl⟩:=lm (c i ▸n);exact v.2
   ·intro a ha b hb w avoid;let r:=w.ind R avoid;have⟨z,n,I⟩:=k _ ha _ hb _ r.toPath.2;exact⟨z.1,Ah (r.ps n),z,I,rfl⟩);refine⟨⟨W,a,λS wave x hx=>(DP x).2 ?_⟩⟩
 have b:(val ⁻¹' W.K)=K:=by
  rw[eq,Set.preimage_image_eq _ val_injective]
 rw[b];exact dom S wave hx)
abbrev GS.roof {D:sT V}
  (r:GS G A B D):=AU G B D r.W.K
lemma GS.AD {D:sT V}
 (r:GS G A B D):r.W.carrier⊆r.roof:=by
 intro x a;let v:↥(Dᶜ):=⟨x,dm r.valid.1 a⟩;exact(DP v).2 ((Fm.project r.valid).2 v a)
lemma GS.enlarge {D E:sT V}
 (s:GS G A B D) (t:GS G A B E) (c:D⊆E)
 (d:Dj s.W.carrier E):s.roof⊆t.roof:=by
 intro x f;by_cases e:x∈E
 ·exact λ_ _ w avoid=>(avoid _ w.sm e).elim
 exact t.dom _ (Fm.project (Fm.enlarge s.valid c d)).1 ((DP ⟨x,e⟩).1 (λb hb p avoid=>
  f b hb p (λz hz hd=>avoid z hz (c hd))))
def Gm (G:UG V) (D E:sT V):
 G.ind (D∪E)ᶜ ≃g (G.ind Dᶜ).ind (preV val E)ᶜ:=by
 let R:=(D∪E)ᶜ;let S:=(val ⁻¹' E:sT ↥(Dᶜ))ᶜ;exact⟨({
  toFun:=λv=>⟨⟨v.1,λh=>v.2 (oIl h)⟩,λh=>v.2 (oIr h)⟩
  invFun:=λv=>⟨v.1.1,λh=>h.elim v.1.2 v.2⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }),Iff.rfl⟩
lemma Gj {D E:sT V}:
 FO (G.ind Dᶜ) (preV val A) (preV val B) (preV val E)↔
  FO G A B (D∪E):=by
 let a:=Gm G D E;exact⟨λh=>FW.Av h a,λh=>FW.Av h a.symm⟩
lemma GS.DF {D F T:sT V}
 {a:sT V} (c:∀E⊆T,a⊆E->E.Finite->FO G A B E)
 (r:Dj (T \a) A) (s:GS G A B D)
 (n:D⊆T) (d:D.Finite) (q:F⊆T) (i:F.Finite) (ha:a⊆F)
 {x:V} (p:x∉T) (o:¬FO G A B (insert x F)) (b:F⊆s.roof):
 x∈s.roof:=by
 let H:=G.ind Dᶜ;let X:sT ↥(Dᶜ):=preV val A;let E:sT ↥(Dᶜ):=preV val F;let v:↥(Dᶜ):=⟨x,λh=>p (n h)⟩
 have m:v∉E:=λh=>p (q h)
 have e:=Jw o _ d.sdiff
  (dr λz hz hA=>dm r ⟨n hz.1,λh=>hz.2 (ha h)⟩ hA)
 have l:insert x F∪(D \F)=D∪insert x F:=by ext;simp;tauto
 rw[l] at e;have j:¬FO H X (preV val B) (insert v E):=by
  intro h;apply e;apply Gj.1;have eq:(val ⁻¹' insert x F)=insert v E:=by
   grind (splits := 4)
  rw[eq];exact h
 have⟨K,k,g⟩:=(Gj.2
  (c _ (uS n q) (ha.trans sR) (d.union i))).Fx _
  (λh=>j ((EE m).1 h))
 have a:=(Fm.project s.valid).1;have f:E⊆Rf H (preV val B) (val ⁻¹' s.W.K):=λz hz=>
  (DP z).1 (b hz)
 have mem:v∈val ⁻¹' s.W.K∪(E∪val '' K):=oIr (oIr ⟨_,k,rfl⟩);exact s.dom _ (a.GG f (ET g)) (Dd (Ac mem))
lemma HU {T X Q b:sT V}
 (k:∀E⊆T,b⊆E->E.Finite->FO G A B E) (U:Dj (T \b) A)
 (sub:X⊆T) (ha:b⊆X) (bf:b.Finite)
 (hc:X.Countable) (u:∀D⊆X,D.Finite->b⊆D->∀W:Fm G A,W.valid B D->Dj W.carrier Q):
 ∃R⊆X,b⊆R/\∃K,WE (G.ind (Q∪R)ᶜ) (preV val A)
  (preV val B) K/\∀x∉T,∀(N:x∉Q∪R),∀F⊆X,F.Finite->b⊆F->¬FO G A B (insert x F)->⟨x,N⟩∈Rf (G.ind (Q∪R)ᶜ) (preV val B) K:=by
 rcases X.eq_empty_or_nonempty with eq|ne
 ·subst X;let s:=AX G A B ∅;let t:=AX G A B (Q∪∅);refine⟨∅,Subset.rfl,ha,_,(Fm.project t.valid).1,λx N O F hf fin hb L=>?_⟩
  exact(DP ⟨x,O⟩).1 ((s.enlarge t (eS _) (Set.disjoint_union_right.2
   ⟨u _ Subset.rfl fE ha _ s.valid,s.valid.1⟩)) (s.DF k U (eS _) fE
   (hf.trans sub) fin hb N L (hf.trans (eS _))))
 have:=hc.to_subtype;have:NE X:=ne.to_subtype;have⟨f,C⟩:=exists_surjective_nat X;let D:ℕ->sT V:=rec' b (λn d=>
  if (f n).1∈(AX G A B d).roof then d else insert (f n).1 d)
 let a (n):=AX G A B (D n);have c (n):D (n+1)=if (f n).1∈(a n).roof then D n else insert (f n).1 (D n):=rfl;have v:mT D:=monoSucc (λn=>by rw[c];split<;>simp)
 have ins (n):D n⊆X:=by
  induction n with
  | zero=>exact ha
  | succ n ih=>
   rw[c]
   split
   ·exact ih
   ·exact iX (f n).2 ih
 have finite (n):(D n).Finite:=by
  induction n with
  | zero=>exact bf
  | succ n ih=>
   rw[c]
   split
   ·exact ih
   ·exact ih.insert _
 have l (n) {z} (J:z∈D (n+1)) (P:z∈(a n).roof):z∈D n:=by
  rw[c] at J
  split at J
  ·exact J
  ·grind
 have e:=monoSucc (λn=>
  (a n).enlarge (a (n+1)) (v n.le_succ) (dr λ_ M J=>
   dm (a n).valid.1 M (l n J ((a n).AD M))))
 have o (n m:ℕ) (le:n<=m) {z} (P:z∈(a n).roof):
   z∈D m->z∈D n:=by
  induction m,le using jbn with
  | base=>exact id
  | succ m h ih=>exact λh'=>ih (l m h' (e h P))
 let R:=⋃ n,D n;let g:=AX G A B (Q∪R);have w (n):(a n).roof⊆g.roof:=by
  apply(a n).enlarge g ((sI D n).trans sR);apply dr;intro z M J;rcases J with h|h
  ·exact dm (u _ (ins n) (finite n) (v (jbr n)) _ (a n).valid) M h
  ·have⟨m,hm⟩:=sUn.1 h;exact dm (a n).valid.1 M (o n _ (leMaxL ..)
    ((a n).AD M) (v (leMaxR ..) hm))
 refine⟨R,iU ins,sI D 0,_,(Fm.project g.valid).1,?_⟩;intro x N O F S ff Z L;have r:∃n,F⊆(a n).roof:=by
  have:∀z∈F,∃n,z∈(a n).roof:=λz J=>(by
   have⟨n,eq⟩:=C ⟨z,S J ⟩;have Y:(f n).1=z:=cArg val eq;by_cases h:(f n).1∈(a n).roof
   ·exact⟨n,Y▸h⟩
   exact⟨n+1,λ_ _ p avoid=>(avoid z p.sm (by rw[c,if_neg h,Y];exact mI _ _)).elim⟩)
  clear L Z S
  induction F,ff using iO with
  | empty=>exact⟨0,eS _⟩
  | @insert z F _ _ ih=>
   have⟨i,hi⟩:=this z (mI _ _);have⟨j,hj⟩:=ih (λt ht=>this t (oIr ht))
   exact⟨_,iX (e (leMaxL ..) hi) (hj.trans (e (leMaxR ..)))⟩
 have⟨n,hn⟩:=r;exact(DP ⟨x,O⟩).1 (w n ((a n).DF k U ((ins n).trans sub) (finite n)
  (S.trans sub) ff Z N L hn))
lemma Fm.Ai.trans {S T U:sT V}
 {P:Fm G S} {W:Fm G T} {N:Fm G U} (h:P.Ai W B)
 (d:W.Ai N B) (a:Rf G B P.K⊆Rf G B W.K):P.Ai N B:=by
 intro j;rcases d j with all|⟨k,l,eq,fresh⟩
 ·grind
 rcases h k with all|⟨i,m,old,away⟩
 ·grind
 ·grind
lemma Fm.Ez {S:sT V}
 (W:Fm G A) (g:A⊆Rf G B W.K) (k:A⊆S):
 ∃P:Fm G S,S⊆Rf G B P.K/\P.K=W.K∪(S \Rf G B W.K)/\(∀i:W.K,∃h:i.1∈P.K,wS (P.p ⟨i.1,h⟩)=wS (W.p i))/\W.Ai P B:=by
 let J:=W.K∪(S \Rf G B W.K);let a (j:J):=if h:j.1∈W.K then W.s ⟨j.1,h⟩ else j.1;let w (j:J):wk G (a j) j.1:=if h:j.1∈W.K then
  (W.p ⟨j.1,h⟩).copy (by simp[a,h]) rfl
  else nil'.copy (by simp[a,h]) rfl
 have d (j:J) (h:j.1∈W.K):wS (w j)=wS (W.p ⟨j.1,h⟩):=by
  simp[w,h,wCopy]
 have mem (j:J) {z} (l:z∈wS (w j)):
   (∃h:j.1∈W.K,z∈wS (W.p ⟨j.1,h⟩))\/(z=j.1/\z∉Rf G B W.K):=by
  by_cases h:j.1∈W.K
  ·exact oIl ⟨h,d j h▸l⟩
  ·have eq:z=j.1:=by simpa[w,h,wCopy] using l
   exact oIr ⟨eq,eq▸(j.2.rl h).2⟩
 refine⟨({
  K:=J,s:=a,p:=w
  src:=λj=>by
   by_cases h:j.1∈W.K
   ·simpa[a,h] using k (W.src ⟨j.1,h⟩)
   ·grind
  path:=λj=>by
   by_cases h:j.1∈W.K
   ·simpa[w,h] using W.path ⟨j.1,h⟩
   ·simp[w,h]
  Aj:=by
   intro i j ne;apply dr;intro z hi n;rcases mem i hi with⟨ki,pi⟩|⟨ei,ri⟩<;>rcases mem j n with⟨kj,pj⟩|⟨ej,rj⟩
   ·exact dm (W.Aj (λe=>
     ne (sEx (cArg (λz:W.K=>z.1) e)))) pi pj
   ·exact rj (AQ W.src W.path W.Aj (λ_ h _ hb p _=>g h _ hb p) _ pi)
   ·exact ri (AQ W.src W.path W.Aj (λ_ h _ hb p _=>g h _ hb p) _ pj)
   ·exact ne (sEx (ei.symm.trans ej)) }),?_,rfl,λi=>⟨oIl i.2,d _ i.2⟩,(by
  intro j;by_cases h:j.1∈W.K
  ·exact oIr ⟨⟨j.1,h⟩,[],(d j h).trans (aN _).symm,by simp⟩
  ·grind)⟩
 intro u m b hb r;by_cases c:u∈Rf G B W.K
 ·have⟨z,l,o⟩:=c b hb r;exact⟨z,l,oIl o⟩
 ·exact⟨u,r.sm,oIr ⟨m,c⟩⟩
lemma WE.Ez {K S:sT V}
 (a:WE G A B K) (d:A⊆S):
 WE G S B (K∪(S \Rf G B K)):=by
 have⟨s,p,i,j,_,k,e⟩:=a;let W:Fm G A:=⟨K,s,p,i,j,k⟩;have f:A⊆Rf G B W.K:=by
  intro u h b hb r;have⟨z,g,l⟩:=e u h b hb _ r.toPath.2;exact⟨z,r.ps g,l⟩
 have⟨P,c,eq,_⟩:=W.Ez f d;exact eq▸P.wave c
lemma Fy (G:UG V) (S B:sT V):
 ∃K,WE G S B K/\K⊆Es G B K/\∀A⊆S,∀L,WE G A B L->Rf G B L⊆Rf G B K/\Rf G B L \L⊆Rf G B K \K:=by
 have⟨T,f,d⟩:=Fq G S B;let K:=Es G B (T∪T);have c:Rf G B T⊆Rf G B K:=by
  intro z e;exact Dd (S:=T∪T) (by simpa using e)
 refine⟨K,f.join f,λ_ h=>⟨h,h.2.imp (λb hb=>⟨hb.1,hb.2.choose,λv m n=>hb.2.cs v m n.1⟩)⟩,λA hA L w=>?_⟩
 have a:Rf G B L⊆Rf G B K:=by
  intro z e;apply c (d _ (w.Ez hA) ?_);intro b hb p;have⟨u,g,h⟩:=e b hb p;exact⟨u,g,oIl h⟩
 exact⟨a,Eg a⟩
lemma Fm.limit 
 {S:ℕ->sT V} (W:∀n,Fm G (S n))
 (q:∀n,S n⊆Rf G B (W n).K) (o:mT λn=>Rf G B (W n).K)
 (l:∀n z (h:z∈(W n).K) (x:z∈(W (n+1)).K),
  wS ((W n).p ⟨z,h⟩)=wS ((W (n+1)).p ⟨z,x⟩)):
 ∃P:Fm G (⋃ n,S n),(⋃ n,S n)⊆Rf G B P.K/\(∀n,Rf G B (W n).K⊆Rf G B P.K)/\(∀j:P.K,∃n,∀m≥n,∃h:j.1∈(W m).K,
   wS (P.p j)=wS ((W m).p ⟨j.1,h⟩))/\P.K=Es G B (⋃ n,(W n).K) :=by
 let K:=Es G B (⋃ i,(W i).K)
 have later {z} (e:z∈K) {i j} (hi:z∈(W i).K) (le:i<=j):z∈(W j).K:=by
  have⟨_,b,hb,p,only⟩:=e;have⟨x,m,k⟩:=o le (Ac hi) b hb p;exact only x m (sUn.mpr ⟨j,k⟩)▸k
 have⟨P,c,d,f,_,eq⟩:=Fm.limitFamily W (·<=·) lT (λi j=>⟨_,leMaxL ..,leMaxR ..⟩) q (λ_ _ h=>o h) (λ(i j:ℕ) (le:i<=j) z (e:z∈K) (a:z∈(W i).K) (b:z∈(W j).K)=>by
  induction j,le using jbn with
  | base=>rfl
  | succ j le ih=>exact (ih (later e a le)).trans (l j z _ _))
 refine⟨P,c,d,λj=>?_,eq⟩
 have e:=(cArg (j.1∈·) eq).mp j.2;obtain⟨i,hi⟩:=sUn.mp e.1
 exact⟨i,λm le=>⟨later e hi le,(f m j.1 _ j.2).symm⟩⟩
def Fm.through 
  (W:Fm G A) (X:sT V):sT V:=
 {z | ∃i,z∈wS (W.p i)/\∃x∈X,x∈wS (W.p i)}
lemma Fm.HJ {X:sT V}
 (W:Fm G A) (d:X.Countable):(W.through X).Countable:=by
 have:=d.to_subtype;have c (x:X):({i:W.K|x.1∈wS (W.p i)}).Subsingleton:=
  λi hi j hj=>jab (λne=>dm (W.Aj ne) hi hj)
 apply(countable_iUnion (λ(x:X)=>(c x).countable.biUnion (λi _=>(wS (W.p i)).fs.countable))).mono;rintro z ⟨i,hi,x,hx,hxi⟩;exact sUn.2 ⟨⟨x,hx⟩,mem_iUnion₂.2 ⟨i,hxi,hi⟩⟩
private structure DO (G:UG V) (A B T:sT V) where
 X:sT V
 sub:X⊆T
 small:X.Countable
 W:Fm G (A∪X)
 cut:A∪X⊆Rf G B W.K
 dominates:∀D⊆X,∀L,WE G (A∪D) B L->Rf G B L⊆Rf G B W.K
lemma DO.first {T X:sT V}
 (a:X⊆T) (j:X.Countable):∃r:DO G A B T,r.X=X:=by
 have⟨K,w,_,d⟩:=Fy G (A∪X) B;have⟨s,p,g,h,_,i,c⟩:=w;refine⟨⟨X,a,j,⟨K,s,p,g,h,i⟩,?_,λ_ hD L wL=>(d _ (uR _ hD) L wL).1⟩,rfl⟩
 intro u f b hb p;have⟨z,e,k⟩:=c u f b hb _ p.toPath.2;exact⟨z,p.ps e,k⟩
lemma DO.next {T X:sT V}
 (r:DO G A B T) (le:r.X⊆X) (f:X⊆T) (u:X.Countable):
 ∃t:DO G A B T,t.X=X/\Rf G B r.W.K⊆Rf G B t.W.K/\∀z (h:z∈r.W.K) (l:z∈t.W.K),
   wS (r.W.p ⟨z,h⟩)=wS (t.W.p ⟨z,l⟩):=by
 have⟨P,cut,_,g,_⟩:=r.W.Ez r.cut (uR A le);have⟨L,m,_,i⟩:=Fy G (A∪X) B;have⟨N,eq,d,_⟩:=P.Dc cut m cut;have a (D) (x:D⊆X) (K) (n:WE G (A∪D) B K):Rf G B K⊆Rf G B N.K:=
  (i _ (uR A x) K n).1.trans (by
   rw[eq];intro z j;apply Dd;intro b hb p;have⟨v,k,o⟩:=j b hb p;exact⟨v,k,oIr o⟩)
 refine⟨⟨X,f,u,N,(cut.trans (by
  rw[eq];intro z j;apply Dd;intro b hb p;have⟨v,k,w⟩:=j b hb p;exact⟨v,k,oIl w⟩)),a⟩,rfl,a _ le _ (r.W.wave r.cut),λz h l=>?_⟩
 have⟨q,s⟩:=g ⟨z,h⟩;exact s.symm.trans (d z q l)
def Ep (G:UG V) (A B T:sT V) (v:V):Prop:=
 ∃X⊆T,X.Countable/\∃K,WE G (A∪X) B K/\v∈Rf G B K \K
lemma HI {T Y:sT V}
 (F:V->sT V) (C:∀y∈Y,F y⊆T) (f:∀y∈Y,(F y).Countable)
 (l:∀y∈Y,∃L,WE G (A∪F y) B L/\y∈Rf G B L)
 {y:V} (U:y∈Y):
 ∃X⊆T,X.Countable/\∃P:Fm G (A∪X),A∪X⊆Rf G B P.K/\y∈Rf G B P.K/\(∀z∈P.through X,z∈Y->F z⊆X)/\(∀z∈P.through X,z∈T->z∈X)/\
  ∀t∈X,Ep G A B T t->t∈Rf G B P.K \P.K:=by
 let a:=Ep G A B T;let O (t:V):=if h:a t then h.choose else ∅;have x (t):O t⊆T:=by
  grind (splits := 4)
 let c (r:DO G A B T):=r.W.through r.X;let Q (r:DO G A B T):=r.X∪(c r∩T)∪
  (⋃ z∈c r∩Y,F z)∪⋃ t∈r.X,O t
 have g (r):r.X⊆Q r:=λ_ h=>oIl (oIl (oIl h))
 have⟨D,w⟩:=DO.first (G:=G) (A:=A) (B:=B) (C y U) (f y U)
 choose next size grows keeps using λr:DO G A B T=>r.next (g r) ((uS (uS (uS r.sub inter_subset_right)
  (iUnion₂_subset (λz R=>C z R.2))) (iUnion₂_subset (λt _=>x t)))) ((by
  have hc:=r.W.HJ r.small;exact(((r.small.union (hc.mono iL)).union
   ((hc.mono iL).biUnion (λz R=>f z R.2))).union
   (r.small.biUnion (λt _=>(by
    by_cases h:a t
    ·simpa[O,h] using h.cs.2.1
    ·simp[O,h]))))))
 let r:ℕ->DO G A B T:=rec' D (λ_ s=>next s)
 have I:mT λn=>(r n).X:=monoSucc (λn=>size _ ▸g _)
 let X:=⋃ n,(r n).X;have eq:(⋃ n,A∪(r n).X)=A∪X:=by simp[X,union_iUnion]
 have⟨P,N,k,u,M⟩:=Fm.limit (λn=>(r n).W) (λn=>(r n).cut)
  (monoSucc (λn=>grows _)) (λn=>keeps _)
 let W:Fm G (A∪X):=⟨P.K,P.s,P.p,λi=>eq▸P.src i,P.path,P.Aj⟩
 have b {z} (h:z∈W.through X):∃n,z∈c (r n):=by
  obtain⟨j,hj,t,ht,J⟩:=h;obtain⟨i,hi⟩:=sUn.mp ht;obtain⟨n,hn⟩:=u j;let m:=max i n;obtain⟨hm,he⟩:=hn m (leMaxR ..);exact⟨m,_,he▸hj,t,I (leMaxL ..) hi,he▸J⟩
 have⟨L,S,H⟩:=l y U;refine⟨X,iU (λn=>(r n).sub),countable_iUnion (λn=>(r n).small),W,
  λ_ h=>N (eq.symm▸h),k 0 ((r 0).dominates _ w.ge _ S H),?_,?_,?_⟩
 ·intro z R hY v Z;have⟨n,h⟩:=b R;exact sUn.2 ⟨n+1,size _ ▸oIl (oIr (mem_iUnion₂.2 ⟨z,⟨h,hY⟩,Z⟩))⟩
 ·intro z R hT;have⟨n,h⟩:=b R;exact sUn.2 ⟨n+1,size _ ▸oIl (oIl (oIr ⟨h,hT⟩))⟩
 ·intro t ht h;have⟨n,hn⟩:=sUn.1 ht;have⟨L,S,hr⟩:=h.cs.2.2;have dom:=((r (n+1)).dominates _ (λv Z=>size _ ▸oIr
   (mem_iUnion₂.2 ⟨t,hn,show v∈O t from by simpa[O,show a t from h] using Z⟩)) _ S).trans (k (n+1));change t∈Rf G B P.K \P.K;rw[M] at dom ⊢;exact Eg dom hr
private lemma coverAfter {D T:sT V} (u:FO G A B D)
 (s:T->V) (p:∀i:T,wk G (s i) i.1) (K:∀i,s i∈A) (M:∀i,(p i).IsPath)
 (clean:∀i,(∀v∈(wS (p i)).tail,v∉A) ∧ ∀v∈(wS (p i)).dropLast,v∉B) (Ae:Br p)
 (cut:∀a∈A,∀b∈B,∀q:wk G a b,q.IsPath->∃v∈wS q,v∈T)
 (away:∀i:T,i.1∉D->∀z∈wS (p i),z∉D) {x:V} (H:x∈A) (o:x∉D):∃i:T,i.1∉D ∧ s i=x:=by
 let R:=Dᶜ;let I:=(val ⁻¹' T:sT R);let c (i:I):T:=⟨i.1.1,i.2⟩
 let q (i:I):=(p (c i)).ind R (away _ i.1.2);have y (i:I):(wS (q i)).map val=wS (p _):=
  (wMap (f:=(indEmb (G:=G) R).toHom) _).symm.trans
   (cArg wS ((p (c i)).mapInd _))
 have⟨i,eq⟩:=(u.cover _
  val q (λi=>K _) (λi=>AN (M _) _)
  (by
   intro i;have m:=cArg List.tail (y i);have n:=cArg List.dropLast (y i);rw[←jba] at m;rw[←jaz] at n;exact⟨λz w=>(clean _).1 z.1 (m▸lr ⟨z,w,rfl⟩),
    λz w=>(clean _).2 z.1 (n▸lr ⟨z,w,rfl⟩)⟩)
  (by
   intro i j ne;exact dr λz hi hj=>dm (Ae (show c i≠c j from
    λe=>ne (sEx (sEx (cArg (λt:T=>t.1) e)))))
    (Ah hi) (Ah hj))
  (by
   intro a ha b hb r L;let e:G.ind R ↪g G:=indEmb _;have⟨z,w,E⟩:=cut _ ha _ hb (r.map e.toHom) (L.map e.injective);obtain⟨v,J,rfl⟩:=lm (wMap ..▸w);exact⟨v,J,⟨v,E⟩,rfl⟩)) ⟨x,o⟩ H;exact⟨c i,i.1.2,cArg val eq⟩
lemma WE.HW {K:sT V}
 (w:WE G A B K) {x:V} (L:x∈K) (J:x∉A):¬FO G A B {x}:=by
 intro o;have⟨s,p,E,M,C,F,cut⟩:=w;let k:K:=⟨x,L⟩
 have⟨i,off,eq⟩:=coverAfter o s p E M C F cut (λ(i:K) (off:i.1∉({x}:Set V)) z (m:z∈wS (p i))=>by
  rintro rfl;exact dm (F (show i≠k from λe=>off (sSg.2 (cArg val e)))) m (p k).em) (E k) (λe=>J (sSg.1 e ▸E k))
 exact dm (F (show i≠k from λe=>off (sSg.mpr (cArg val e)))) (p i).sm ((cArg (·∈wS (p k)) eq).mpr (p k).sm)
lemma IQ {T D:sT V}
 (k:Dj T A) (i:∀E⊆T,E.Finite->FO G A B E)
 (m:D⊆T) (j:D.Finite) (W:Fm G A) (a:W.valid B D)
 {v} (n:v∈T) (g:v∈W.carrier):Ep G A B T v:=by
 have e:=dm a.1 g;have⟨w,f⟩:=Fm.project a;have c:⟨v,e⟩ ∉val ⁻¹' W.K:=λh=>w.HW h
  (dm k n)
  ((EE e).2 (i _ (iX n m) (j.insert _)))
 refine⟨D,m,j.countable,_,ET w,?_,?_⟩
 ·intro b hb p;by_cases h:∃z∈wS p,z∈D
  ·grind
  have ins z (l:z∈wS p):z∈Dᶜ:=λhd=>h ⟨z,l,hd⟩
  have⟨z,l,o⟩:=f ⟨v,e⟩ g ⟨b,ins _ p.em⟩ hb (p.ind Dᶜ ins);exact⟨z.1,Ah l,oIr ⟨z,o,rfl⟩⟩
 ·rintro(d|⟨z,l,eq⟩)
  ·exact e d
  ·grind
lemma CX {U:Type}{H:UG U}
 (e:G ≃g H) {A B K:sT U} (f:WE H A B K):
 WE G (e ⁻¹' A) (e ⁻¹' B) (e ⁻¹' K):=by
 have⟨s,p,n,_,_,q,k⟩:=f;let c (i:(e ⁻¹' K)):K:=⟨e i.1,i.2⟩;let w (i):=((p (c i)).map e.symm.toHom).reverse.copy (e.symm_apply_apply _) rfl;have d (i) {z} (l:z∈wS (w i)):e z∈wS (p (c i)):=by
  have h:z∈wS ((p (c i)).map e.symm.toHom):=by simpa[w,wCopy] using l
  obtain⟨v,m,rfl⟩:=lm (wMap ..▸h);simpa using m
 apply DZ
 ·intro a ha b hb r o;have⟨z,l,t⟩:=k _ ha _ hb (r.map e.toHom) (o.map e.injective);obtain⟨v,m,rfl⟩:=lm (wMap ..▸l);exact⟨v,m,t⟩
 ·refine⟨_,w,λi=>by simpa using n (c i),?_⟩
  intro i j h;exact dr λz hi hj=>dm (q (λeq=>
   h (sEx (e.injective (cArg val eq))))) (d i hi) (d j hj)
lemma CQ {U:Type}{H:UG U}
 (e:G ≃g H) {B K:sT U} {x:V} (h:e x∈Rf H B K):
 x∈Rf G (e ⁻¹' B) (e ⁻¹' K):=by
 intro b hb r;have⟨z,a,d⟩:=h _ hb (r.map e.toHom);obtain⟨v,c,rfl⟩:=lm (wMap ..▸a);exact⟨v,c,d⟩
lemma GW {D:sT V}{K J:sT ↥(Dᶜ)}
 (m:D⊆Rf G B (val '' K))
 (e:K⊆Rf (G.ind Dᶜ) (preV val B) J):
 Rf G B (val '' K)⊆Rf G B (val '' J):=by
 intro a ha b hb p;have⟨l,x,i⟩:=ha b hb p;let n:=p.reverse;have d:l∈wS n:=by simpa[n] using x
 let g:=n.takeUntil l d;have⟨c,o,r,h,only⟩:=AT (S:=D∪val '' K) g (oIr i);have j:c∈val '' K:=by
  rcases o with o|o
  ·have⟨v,q,s⟩:=m o b hb r.reverse;exact only v (by simpa using q) (oIr s)▸s
  ·exact o
 obtain⟨A,k,rfl⟩:=j;have f (v) (q:v∈wS r.reverse):v∈Dᶜ:=by
  intro t;exact A.2 (only v (by simpa using q) (oIl t)▸t)
 have⟨z,u,y⟩:=e k ⟨b,f _ r.reverse.em⟩ hb (r.reverse.ind Dᶜ f);exact⟨z.1,by simpa[n] using n.ts d (h (by simpa using Ah u)),z,y,rfl⟩
lemma CK {X T:sT V}{u k:V}
 (p:wk G u k) (f:X⊆T) (h:∃x∈X,x∈wS p) (a:k∉T):
 ∃z∉T,(∃t∈T,G.Adj t z)/\∃w:wk G k z,
  wS w ⊆ wS p/\∀v∈wS w,v∉X:=by
 have⟨x,s,B⟩:=h;let l:=p.reverse;have d:x∈wS l:=by simpa[l] using B
 have⟨c,o,r,A,only⟩:=AT (l.takeUntil x d) s;let q:=r.toPath;have⟨t,y,z,n,j,g⟩:=CJ q.1.reverse (f o) a;have mem:z∈wS q.1:=by simpa using g
 let w:=q.1.takeUntil z mem;have b {v} (m:v∈wS w):=
  r.ps (q.1.ts mem m)
 refine⟨z,n,⟨t,y,j⟩,w,λv m=>?_,λv m hX=>?_⟩
 ·simpa[l] using l.ts d (A (b m))
 ·have i:=only v (b m) hX ▸m;exact Walk.endOff q.2 mem (λeq=>n (eq▸f o)) i
lemma CM {T X Q Y:sT V}
 {y:V} (P:Fm G (A∪X)) (cut:A∪X⊆Rf G B P.K)
 (hy:y∈Rf G B P.K) (S:X⊆T) (U:X.Countable)
 (g:Q={t∈T | ¬Ep G A B T t})
 (M:∀v∈P.through X,v∈T->v∈X)
 (F:∀t∈X,Ep G A B T t->t∈Rf G B P.K \P.K)
 (r:∀z∉T,(∃u∈T,G.Adj u z)->z∈A\/z∈Y)
 {R:sT V} (hR:R⊆X) {K:sT ↥((Q∪R)ᶜ)}
 (o:WE (G.ind (Q∪R)ᶜ) (preV val A) (preV val B) K)
 (W:∀z∈P.through X,z∈Y->∀(hz:z∉Q∪R),
  ⟨z,hz⟩∈Rf (G.ind (Q∪R)ᶜ) (preV val B) K)
 (yQ:y∉Q):
 ∃L,WE (G.ind Qᶜ) (preV val A) (preV val B) L/\⟨y,yQ⟩∈Rf (G.ind Qᶜ) (preV val B) L:=by
 let H:=G.ind Qᶜ;let A':sT ↥(Qᶜ):=preV val A;let B':sT ↥(Qᶜ):=preV val B;let D:sT ↥(Qᶜ):=preV val R;let e:=Gm G Q R;let K':=e.symm ⁻¹' K;let L:sT ↥(Dᶜ):=(λz=>z.1.1) ⁻¹' P.K
 have C (j) {v} (hv:v∈wS (P.p j)):=
  AQ P.src P.path P.Aj (λ_ h _ hb p _=>cut h _ hb p) _ hv
 have noQ (j) (hj:j.1∉Q) {v} (hv:v∈wS (P.p j)):v∉Q:=by
  rintro hvQ;have⟨_,un⟩:=g▸hvQ;by_cases hK:v∈P.K
  ·have ej:j=⟨v,hK⟩:=by
    by_contra ne
    exact dm (P.Aj ne) hv (P.p ⟨v,hK⟩).em
   exact hj ((cArg val ej).symm▸hvQ)
  ·exact un ⟨X,S,U,P.K,P.wave cut,C j hv,hK⟩
 have l (j) (hj:j.1∉Q) (m:∃x∈X,x∈wS (P.p j)):j.1∉T:=by
  intro ht;have hx:=M _ ⟨j,(P.p j).em,m⟩ ht;grind (splits := 3)
 have I (j:P.K) (hj:j.1∉Q):j.1∉R:=λh=>
  l j hj ⟨j.1,hR h,(P.p j).em⟩ (S (hR h))
 have eqL:val '' L=(val ⁻¹' P.K):=by
  ext z;exact⟨λ⟨v,hv,eq⟩=>eq▸hv,λh=>⟨⟨z,I ⟨z.1,h⟩ z.2⟩,h,rfl⟩⟩
 have c (z:↥(Qᶜ)) (hr:z.1∈Rf G B P.K):z∈Rf H B' (val '' L):=by
  rw[eqL];intro b hb p;have⟨v,hv,hK⟩:=hr _ hb (p.map (indEmb _).toHom);obtain⟨u,hu,rfl⟩:=lm ((wMap ..)▸hv);exact⟨u,hu,hK⟩
 have O:D⊆Rf H B' (val '' L):=λz hz=>c z (cut (oIr (hR hz)))
 have q (j:L):∃(z:↥((Q∪R)ᶜ)) (w:wk G j.1.1.1 z.1),
   wS w ⊆ wS (P.p ⟨j.1.1.1,j.2⟩)/\(∀v∈wS w,v∉Q∪R)/\z∈Rf (G.ind (Q∪R)ᶜ) (preV val B) K:=by
  let k:P.K:=⟨j.1.1.1,j.2⟩;have n {z} (w:wk G k.1 z) (d:wS w ⊆ wS (P.p k))
    (s:∀v∈wS w,v∉X) (start:z∈A\/(z∈P.through X/\z∈Y)):
    ∃(z:↥((Q∪R)ᶜ)) (w:wk G k.1 z.1),wS w ⊆ wS (P.p k)/\(∀v∈wS w,v∉Q∪R)/\z∈Rf (G.ind (Q∪R)ᶜ) (preV val B) K:=by
   have out v (hv:v∈wS w):v∉Q∪R:=
    λh=>h.elim (noQ k j.1.1.2 (d hv)) (λhr=>s v hv (hR hr))
   refine⟨⟨z,out z w.em⟩,w,d,out,?_⟩;rcases start with ha|⟨touch,hy⟩
   ·intro b hb p;have⟨v,hv,hK⟩:=o.cs.cs.2.2.2.2 _ ha _ hb _ p.toPath.2;exact⟨v,p.ps hv,hK⟩
   ·exact W _ touch hy _
  by_cases m:∃x∈X,x∈wS (P.p k)
  ·have⟨z,hz,adj,w,d,s⟩:=CK (P.p k) S m (l k j.1.1.2 m);exact n w d s ((r z hz adj).imp_right λh=>⟨⟨k,d w.em,m⟩,h⟩)
  ·apply n (P.p k).reverse (by simp) (λv hv h=>m ⟨v,h,by simpa using hv⟩)
   exact oIl ((P.src k).rr (λh=>m ⟨_,h,(P.p k).sm⟩))
 choose z w d s roof using q
 let N (i:L):=((w i).ind (Q∪R)ᶜ (s i)).map e.toHom;have proj (i:L) {v} (hv:v∈wS (N i)):v.1.1∈wS (P.p ⟨i.1.1.1,i.2⟩):=by
  obtain⟨u,hu,rfl⟩:=lm (wMap ..▸hv);exact d i (Ah (R:=(Q∪R)ᶜ) (p:=w i) hu)
 refine⟨val '' (Es (H.ind Dᶜ) (preV val B') (K'∪L)),(CX e.symm o).ground (λa ha b hb p _=>?_) (by
  refine⟨λi=>e (z i),N,λi=>⟨ CQ e.symm (B:=preV val B) (K:=K) (x:=e (z i)) (by rw[e.symm_apply_apply];exact roof i),?_⟩,?_⟩
  ·intro b hb p;have⟨v,hv,hK⟩:=C ⟨_,i.2⟩ (d i (w i).em) _ hb (p.map ((indEmb (G:=G) Qᶜ).comp (indEmb (G:=H) Dᶜ)).toHom);obtain⟨u,hu,rfl⟩:=lm (wMap ..▸hv);exact⟨u,hu,hK⟩
  ·intro i j ne;exact dr λ_ hi hj=>dm (P.Aj (λh=>
    ne (sEx (sEx (sEx (cArg (λk:P.K=>k.1) h)))))) (proj i hi) (proj j hj)),?_⟩
 ·exact ha.elim (λh=>c a (cut (oIl h)) b hb p) (λh=>O h b hb p)
 ·exact GW O (λ_ h=>Dd (Ac (oIr h))) (c ⟨y,yQ⟩ hy)
lemma IX {T Y:sT V}
 (m:Dj T A) (g:∀E⊆T,E.Finite->FO G A B E)
 (n:∀y∈Y,y∉T)
 (a:∀z∉T,(∃u∈T,G.Adj u z)->z∈A\/z∈Y)
 (v:∀y∈Y,∃F⊆T,F.Finite/\¬FO G A B (insert y F)):
 ∃Q⊆T,∀y∈Y,∃(x:y∉Q) (K:sT ↥(Qᶜ)),
  WE (G.ind Qᶜ) (preV val A) (preV val B) K/\⟨y,x⟩∈Rf (G.ind Qᶜ) (preV val B) K:=by
 choose b sub C fail using v
 let F (y:V):=if h:_ then b y h else ∅;have d y (h:y∈Y):F y⊆T:=by simpa[F,h] using sub y h
 have e y (h:y∈Y):(F y).Finite:=by simpa[F,h] using C y h
 have l y (h:y∈Y):¬FO G A B (insert y (F y)):=by simpa[F,h] using fail y h
 have o y (h:y∈Y):∃L,WE G (A∪F y) B L/\y∈Rf G B L:=by
  have⟨K,r,w⟩:=(g _ (d y h) (e y h)).Fx _
   (λun=>l _ h ((EE (λf=>n y h (d y h f))).1 un))
  exact⟨_,ET w,Ac (oIr ⟨_,r,rfl⟩)⟩
 let Q:={t∈T | ¬Ep G A B T t};refine⟨Q,λ_ h=>h.1,λy x=>?_⟩
 have⟨X,c,H,P,s,roof,j,ins,i⟩:=
  HI F d (λz h=>(e z h).countable) o x
 have q D (sub:D⊆X) (C:D.Finite) (_:(∅)⊆D)
   (W:Fm G A) (valid:W.valid B D):Dj W.carrier Q:=
  dr λ_ hw hQ=>hQ.2 (IQ m g (sub.trans c) C W valid hQ.1 hw)
 have⟨R,I,_,K,w,p⟩:=HU (λE h _=>g E h) (by simpa using m)
  c (eS _) fE H q
 have k:y∉Q:=λh=>n y x h.1
 exact⟨k,CM P s roof c H (Q:=Q) rfl ins i a I w
  (λz hz x hn=>p z (n z x) hn _ (j z hz x) (e z x) (eS _) (l z x)) k⟩
def Bx (G:UG V) (D:sT V) (E:sT ↥(Dᶜ)):
 G.ind (D∪val '' E)ᶜ ≃g (G.ind Dᶜ).ind Eᶜ:=by
 let S:=(D∪val '' E)ᶜ;exact⟨({
  toFun:=λv=>⟨⟨v.1,λh=>v.2 (oIl h)⟩,λh=>v.2 (oIr ⟨_,h,rfl⟩)⟩
  invFun:=λv=>⟨v.1.1,λh=>h.elim v.1.2 (λ⟨z,hz,eq⟩=>
   v.2 (sEx eq ▸hz))⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }),Iff.rfl⟩
lemma FW.Et
 (C:FW G A B) (a:A):Bv G A B a:=by
 apply C.JG a;intro T r _;let D:sT V:={a.1};let H:=G.ind Dᶜ;let q:sT ↥(Dᶜ):=preV val A;let L:sT ↥(Dᶜ):=preV val B;let p:sT ↥(Dᶜ):=preV val T;let Y:={x:↥(Dᶜ)|x.1∉T/\x.1∉A/\∃u∈T,G.Adj u x.1};have J:D⊆T:=jbt.2 r.1.root;have i E (d:E⊆p) (I:E.Finite):FO H q L E:=by
  exact FW.Av (r.1.free (D∪val '' E) (uS J (image_subset_iff.2 d))
   (oIl rfl) ((finite_singleton _).union (I.image _))) (Bx G D E).symm
 have⟨Q,M,f⟩:=IX (dr λz n ha=>z.2 (r.1.only z.1 n ha)) i (λz h=>h.1) (λ z (n:z∉p) (adj:∃u∈p,H.Adj u z)=>by
  by_cases ha:z∈q
  ·exact oIl ha
  have⟨u,h,c⟩:=adj;exact oIr ⟨n,ha,u.1,h,c⟩) (λ z (N:z∈Y)=>by
   have⟨n,s,u,C,c⟩:=N;have⟨F,d,ff,P,m⟩:=SR.Gb r C c n s;let E:sT ↥(Dᶜ):=preV val F;refine⟨E,preimage_mono d,ff.preimage val_injective.injOn,λh=>m ?_⟩
   have eq:D∪val '' (insert z E)=insert z.1 F:=by
    ext v;constructor
    ·rintro(rfl|⟨t,rfl|n,rfl⟩)
     ·exact oIr P
     ·exact oIl rfl
     ·exact oIr n
    ·rintro(rfl|hv)
     ·exact oIr ⟨z,oIl rfl,rfl⟩
     ·by_cases h:v∈D
      ·exact oIl h
      ·exact oIr ⟨⟨v,h⟩,oIr hv,rfl⟩
   exact eq▸(FW.Av h (Bx G D _)))
 refine⟨D∪val '' Q,uS J (image_subset_iff.2 M),oIl rfl,?_⟩;intro u y x o s adj;let z:↥(Dᶜ):=⟨x,λh=>o (J h)⟩
 have⟨O,K,w,roof⟩:=f z ⟨o,s,u,y,adj⟩;have g:x∉D∪val '' Q:=λh=>h.elim z.2 (λ⟨t,n,eq⟩=>
  O ((show t=z from sEx eq)▸n))
 let e:=Bx G D Q;exact⟨g,_,CX e w,CQ e (x:=⟨x,g⟩) roof⟩
def Fm.AS {S:sT V} (W:Fm G S) (B:sT V):=
 S⊆Rf G B W.K/\(∀A⊆S,∀L,WE G A B L->Rf G B L⊆Rf G B W.K)/\W.K⊆Es G B W.K
lemma Fm.Gh {J:Type}[LinOrd J]
 {S:J->sT V}  (P:∀j,Fm G (S j)) (u:mT S)
 (sub:∀j,S j⊆A) (c:∀j,(P j).AS B)
 (f:∀i j,i<=j->(P i).Bd (P j)/\(P i).Ai (P j) B):
 ∃W:Fm G A,W.AS B/\∀j,(P j).Bd W/\(P j).Ai W B:=by
 have⟨U,O,d,s,a,_⟩:=Fm.limitFamily P (·<=·) lT (λi j=>⟨max i j,leMaxL ..,leMaxR ..⟩) (λj=>(c j).1)
  (λj k le=>(c k).2.1 _ (u le) _ ((P j).wave (c j).1))
  (λj k le z _=>(f j k le).1 z)
 have⟨E,N,r,l,n⟩:=U.Ez O (iU λj=>sub j)
 have⟨L,Q,_,D⟩:=Fy G A B;have⟨W,eq,m,o⟩:=E.Dc N Q N;have g {K:sT V} (sub:K⊆E.K∪L):Rf G B K⊆Rf G B W.K:=by
  rw[eq];intro z F;apply Dd;intro b hb p;have⟨v,I,M⟩:=F b hb p;exact⟨v,I,sub M⟩
 have H:W.AS B:=⟨N.trans (g sL),
  λA h L' w=>(D A h L' w).1.trans (g sR),by
   rw[eq];intro z F;exact⟨F,F.2.imp (λb hb=>⟨hb.1,_,λv I h=>hb.2.cs v I h.1⟩)⟩⟩
 refine⟨W,H,λj=>⟨λz F hzW=>?_,
  (a (λi k le=>(f i k le).2) j).trans (n.trans o (by
   intro z F b hb q;have⟨v,I,M⟩:=F b hb q;exact⟨v,I,r▸oIl M⟩)) (d j)⟩⟩
 have e:=H.2.1 _ (iU sub) _ (U.wave O);have x:z∈U.K:=by
  by_contra h
  rw[eq] at e hzW;exact(Eg e ⟨d j (Ac F),h⟩).2 hzW
 have⟨C,r⟩:=l ⟨z,x⟩;exact(s j z F x).trans (r.symm.trans (m z C hzW))
end
namespace CardRed
open Set Cardinal
lemma Ja {I:Type}{κ:Bl} (m:az0<=κ) (g:#I<=κ)
 (L:I->Type) (b:∀i,L i->fT V) (a:I->fT V)
 (p:Pw λi j=>Dj (a i) (a j))
 (r:∀i (D:sT V),#D<=κ->∃w:L i,∀z∈b i w,z∈D->z∈a i):
 ∃w:∀i,L i,Pw λi j=>Dj (b i (w i)) (b j (w j)):=by
 have⟨t,v,_⟩:=eOETL I;let:=t;let:=v;let c (i:I) (f:∀j,j< i->L j):=
  (⋃ i,(a i:sT V))∪⋃ j:Iio i,(b j.1 (f j.1 j.2))
 have l i f:#(c i f)<=κ:=CF m (Ce m g _ λi=>
  (cardCount.2 (a i).fs.countable).trans m)
  (Ce m ((mSL _).trans g) _ λj=>
   (cardCount.2 (b j.1 (f j.1 j.2)).fs.countable).trans m)
 choose n rule using r
 let d i f:=n i _ (l i f);let w:=wfLt.fix (C:=L) d;have o i z (y:z∈b i (w i)) (h:z∈c i (λj _=>w j)):z∈a i:=by
  let e:=λj (_:j< i)=>w j
  have eq:=wfLt.fix_eq d i;grind (splits := 3)
 have s {i j:I} (lt:i< j) {z} (hi:z∈b i (w i)) (u:z∈b j (w j)):False:=by
  have h:=o j z u (oIr (sUn.2 ⟨⟨i,lt⟩,hi⟩));exact fDj.1 (p lt.ne) (o i z hi (oIl (sUn.2 ⟨j,h⟩))) h
 exact⟨w,λ{i j} ne=>fDj.2 λ_ hi u=>
  (lOGON ne).elim (λh=>s h hi u) (λh=>s h u hi)⟩
def Fw (dir:Bo V) {u v} (p:wk G u v):Prop:=
 ∀d∈p.darts,dir d.fst d.snd
lemma Ft [DecEq V]{S:sT V}{u v}
 (p:wk G u v) (b:p.IsPath) (c:∃z∈wS p,z∈S):
 ∃x∈S,∃h:x∈wS p,∀z∈wS (p.dropUntil x h),z∈S->z=x:=by
 induction p with
 | nil=>
  have⟨z,h,d⟩:=c;obtain rfl:=lSg.1 h;exact⟨_,d,nil'.sm,by simp⟩
 | @cons u v w adj q ih=>
  by_cases a:∃z∈wS q,z∈S
  ·have f:=(cII adj q).1 b;have⟨x,i,h,only⟩:=ih f.1 a;have ne:u≠x:=λe=>f.2 (e▸h)
   exact⟨x,i,lCm _ h,by simpa[Walk.dropUntil,ne] using only⟩
  ·have⟨z,h,d⟩:=c;refine⟨u,((lCs.1 h).rr λh=>a ⟨z,h,d⟩)▸d,(q.cons adj).sm,?_⟩;rw[Walk.dropUntil_first];intro z g d;exact(lCs.1 g).rr λh=>a ⟨z,h,d⟩
def DE (G:UG V) (dir:Bo V) (C:sT V)
  (κ:Bl) (v:V):=∀D:sT V,#D<=κ->∃b∈C,∃p:wk G v b,
   Fw dir p/\∀z∈wS p,z∈D->z=v
lemma IS {κ:Bl} (c:az0<=κ)
 (G:UG V) (dir:Bo V) (C a:sT V) (e:#a<=κ):
 ∃U:sT V,a⊆U/\#U<=κ/\∀v∈U,∀b∈C,∀p:wk G v b,Fw dir p->(∀z∈wS p,z∈U->z=v)->DE G dir C κ v:=by
 have i (v:V):∃D:sT V,#D<=κ/\∀b∈C,∀p:wk G v b,Fw dir p->(∀z∈wS p,z∈D->z=v)->DE G dir C κ v:=by
  grind [DE]
 choose D size rule using i
 let U:ℕ->sT V:=rec' a (λ_ s=>s∪⋃ v∈s,D v)
 refine⟨_,sI U 0,Ce c (mLA.trans c) U (λ(n:ℕ)=>by
  induction n with
  | zero=>exact e
  | succ n ih=>
   have eq:(⋃ v∈U n,D v)=⋃ v:U n,D v.1:=by ext;simp
   apply CF c ih;rw[eq];exact Ce c ih _ λv=>size v.1),?_⟩;intro v l b hb p f only
 have⟨n,m⟩:=sUn.1 l;exact rule v b hb p f (λz j k=>only z j (sUn.2 ⟨n+1,oIr (mem_iUnion₂.2 ⟨v,m,k⟩)⟩))
lemma JI {α:Type}{κ:Bl} (t:az0<=κ) (m:#α<=κ)
 (G:UG V) (dir:Bo V) (X:α->sT V) (C:sT V):
 ∃U:sT V,#U<=κ/\∀c∈C,c∉U->∀I:sT α,∀s:I->V,
  ∀p:∀i,wk G (s i) c,(∀i,s i∈X i.1)->(∀i,(p i).IsPath/\Fw dir (p i))->(∀i j,i≠j->∀z∈wS (p i),z∈wS (p j)->z=c)->
  ∃(a b:I->V) (q:∀i,wk G (a i) (b i)),(∀i,a i∈X i.1/\b i∈C/\Fw dir (q i))/\Br q:=by
 let f (l:α):=(a:X l) × (b:C) × {p:wk G a.1 b.1 // Fw dir p};let g (l:α):=∀D:sT V,#D<=κ->∃r:f l,∀z∈wS r.2.2.1,z∉D;have K (l:α):∃E:sT V,#E<=κ/\(¬g l->∀r:f l,∃z∈wS r.2.2.1,z∈E):=by
  by_cases h:g l
  ·exact⟨∅,by simp,λhn=>(hn h).elim⟩
  change ¬(∀D:sT V,#D<=κ->∃r:f l,∀z∈wS r.2.2.1,z∉D) at h
  push Not at h
  have⟨E,M,n⟩:=h;exact⟨E,M,λ_=>n⟩
 choose E small blocked using K
 have⟨U,F,A,y⟩:=IS t G dir C _ (Ce t m E small);refine⟨U,A,λc hc out I s p hs hp fan=>?_⟩
 have o (i:I):∃D:fT V,(∀z∈D,z∈wS (p i)/\z≠c)/\∀T:sT V,#T<=κ->∃r:f i.1,∀z∈wS r.2.2.1,z∈T->z∈D:=by
  by_cases h:g i.1
  ·refine⟨∅,by simp,λT ht=>?_⟩
   have⟨r,u⟩:=h T ht;exact⟨r,λz hz hT=>(u z hz hT).elim⟩
  have⟨x,O,M⟩:=blocked i.1 h (⟨⟨s i,hs i⟩,⟨c,hc⟩,p i,(hp i).2⟩);have⟨v,N,mem,only⟩:=Ft (p i) (hp i).1 ⟨x,O,F (sUn.2 ⟨i.1,M⟩)⟩;let k:=(p i).takeUntil v mem;refine⟨_,λz hz=>⟨(p i).ts mem (lFs.1 hz),
   λeq=>Walk.endOff (hp i).1 mem (λe=>out (e▸N))
    (eqSub (motive:=λz=>z∈wS k) eq (lFs.1 hz))⟩,λT ht=>?_⟩
  have⟨b,hb,q,H,P⟩:=(y v N c hc ((p i).dropUntil v mem)
   (λd L=>(hp i).2 d ((p i).darts_dropUntil_subset_darts mem L)) only) T ht;refine⟨⟨⟨s i,hs i⟩,⟨b,hb⟩,k.append q,?_⟩,λz hz hT=>?_⟩
  ·intro d L;rw[dApp,lAp] at L;exact L.elim (λh=>(hp i).2 d ((p i).td mem h)) (H d)
  ·rcases(wApp ..).1 hz with h|h
   ·exact lFs.2 h
   ·exact eqSub (motive:=λv=>v∈(wS k).toFinset) (P z h hT).symm
     (lFs.2 k.em)
 choose D mem chooseR using o
 have⟨q,J⟩:=Ja t ((mSL I).trans m) (λi:I=>f i.1)
  (λ_ r=>(wS r.2.2.1).toFinset) D (λ{i j} ne=>
   fDj.2 λz hi hj=>(mem i z hi).2 (fan i j ne z (mem i z hi).1 (mem j z hj).1)) (λi T ht=>by
   have⟨r,h⟩:=chooseR i T ht;exact⟨r,λz hz=>h z (lFs.1 hz)⟩)
 exact⟨λi=>(q i).1.1,λi=>(q i).2.1.1,λi=>(q i).2.2.1,
  λi=>⟨(q i).1.2,(q i).2.1.2,(q i).2.2.2⟩,λ{i j} ne=>dr λ_ hi hj=>
   fDj.1 (J ne) (lFs.2 hi) (lFs.2 hj)⟩
open Order
lemma FC {α:Type}[LinOrd α]{S:sT α}
  (h:Stat S):cof α<=#S:=
 cL (λi=>by
  have⟨x,a,hi⟩:=h (BW i);exact⟨x,a,hi⟩)
lemma ww9 {α I:Type}[LinOrd α][WfLT α]
 [RegOrder α] (h:az0< cof α) (src f:I->α)
 (l:iJ f) (k:∀i,f i< src i):¬Stat (ran src):=by
 intro g;let c (a:ran src):=f a.2.choose;have⟨b,e⟩:=FA h g c (λa=>a.2.cs ▸k _)
 have j:({x | ∃a:ran src,a.1=x/\c a=b}).Subsingleton:=by
  rintro _ ⟨u,rfl,hu⟩ _ ⟨v,rfl,hv⟩;grind (splits := 3)
 exact h.not_ge ((FC e).trans (cardCount.2 j.countable))
def ED {α:Type} [LinOrd α] (G:UG V) (dir:Bo V) (X:α->sT V) (c:V):=
 ∃I:sT α,Stat I/\∃(s:I->V) (p:∀i,wk G (s i) c),
  (∀i,s i∈X i.1)/\(∀i,(p i).IsPath/\Fw dir (p i))/\∀i j,i≠j->∀z∈wS (p i),z∈wS (p j)->z=c
def CB {α:Type} [LinOrd α] (G:UG V) (dir:Bo V) (X:α->sT V) (C:sT V):=
 ∃I:sT α,Stat I/\∃(a b:I->V) (p:∀i,wk G (a i) (b i)),
  (∀i,a i∈X i.1/\b i∈C/\Fw dir (p i))/\Br p
variable {α:Type}[LinOrd α]{dir:Bo V}{X:α->sT V}
def FY (G:UG V) (dir:Bo V) (X:α->sT V) (C:sT V):=
 ∃I:sT α,Stat I/\∃(a b:I->V) (p:∀i,wk G (a i) (b i)),
  (∀i,a i∈X i.1/\b i∈C/\Fw dir (p i))/\∀i j,i≠j->∀z∈wS (p i),z∈wS (p j)->z=b i/\z=b j
lemma Gr {C D:sT V} (h:CB G dir X C) (f:C⊆D):
 CB G dir X D:=by
 have⟨I,e,a,b,p,c,d⟩:=h;exact⟨I,e,a,b,p,λi=>⟨(c i).1,f (c i).2.1,(c i).2.2⟩,d⟩
lemma HY [WfLT α][RegOrder α] (y:az0< cof α)
 {C:sT V} (h:FY G dir X C) (w:∀c∈C,¬ED G dir X c):
 CB G dir X C:=by
 have⟨I,v,a,b,p,g,o⟩:=h;let F (c:ran b):={l | ∃i:I,i.1=l/\b i=c.1};have⟨f,H,A⟩:=Iz y F (λc=>by
  have⟨i,h⟩:=c.2;exact⟨i.1,i,rfl,h⟩) (λ(c:ran b)=>by
   intro A;have⟨i,eq⟩:=c.2;apply w c.1 (eq▸(g i).2.1)
   choose m label endEq using λj:F c=>j.2
   let q (j:F c):=(p (m j)).toPath.1.copy rfl (endEq j);have u (j):wS (q j)⊆ wS (p (m j)):=by
    rw[wCopy ..];exact(p _).ps
   refine⟨F c,A,_,q,λj=>label j▸(g _).1,λj=>⟨?_,?_⟩,?_⟩
   ·exact(iC ..).2 (p _).toPath.2
   ·intro d K;exact(g _).2.2 d ((p _).darts_toPath_subset_darts (dC ..▸K))
   ·grind) (v.mono (λl hl=>sUn.2 ⟨⟨_,_,rfl⟩,⟨l,hl⟩,rfl,rfl⟩))
 choose m label dst using H
 let n (l:ran f):=m l.2.choose;have r {l k:ran f} (ne:l≠k):b (n l)≠b (n k):=by
  grind (splits := 4)
 refine⟨_,A,_,_,_,
  λl=>⟨(label l.2.choose).trans l.2.cs ▸(g _).1,(g _).2⟩,λ{l k} ne=>dr λz hl D=>?_⟩
 have⟨e,L⟩:=o _ _ (λh=>r ne (cArg b h)) z hl D
 exact r ne (e.symm.trans L)
def Al (G:UG V) (dir:Bo V) (C:sT V):=
 {v | ∃c∈C,G.Adj v c/\dir v c}
lemma Jn {C D:sT V} (h:CB G dir X D)
 (l:D⊆Al G dir C):FY G dir X C:=by
 have⟨I,o,a,b,p,c,g⟩:=h
 choose dst inC edge allowed using λi=>l (c i).2.1
 let w i:=(p i).append (edge i).toWalk;have y (i):Fw dir (w i):=by
  intro d m;rw[dApp ..,lAp] at m;rcases m with h|h
  ·exact(c i).2.2 d h
  ·obtain rfl:=lSg.1 h;exact allowed i
 have e (i):∃v∈C,∃r:wk G (a i) v,Fw dir r/\(∀z∈wS r,z∈wS (p i)\/z∈C)/\∀z∈wS r,z∈C->z=v:=by
  have⟨v,u,r,k,f,only⟩:=GD (w i) (inC i);refine⟨v,u,r,λd m=>y i d (f m),?_,only⟩
  intro z s;rcases (wApp ..).1 (k s) with hp|hp
  ·exact oIl hp
  ·rcases lCs.1 hp with he|he
   ·exact oIl (he▸(p i).em)
   ·exact oIr (lSg.1 he▸inC i)
 choose t ht q fwd cases' only using e
 refine⟨I,o,a,t,q,λi=>⟨(c i).1,ht i,fwd i⟩,λi j ne z hi hj=>?_⟩
 by_cases n:z∈C
 ·grind
 ·exact(dm (g ne) ((cases' i z hi).rr n) ((cases' j z hj).rr n)).elim
lemma IC {α:Type}[LinOrd α][WfLT α]
 [RegOrder α]  {dir:Bo V} {X:α->sT V}
 (q:az0< cof α) (C:ℕ->sT V) (h:CB G dir X (⋃ n,C n)):
 ∃n,CB G dir X (C n):=by
 have⟨I,s,a,b,p,c,g⟩:=h;let f n:={l | ∃i:I,i.1=l/\b i∈C n};have o:I⊆⋃ n,f n:=by
  intro l r;have⟨n,t⟩:=sUn.1 (c ⟨l,r⟩).2.1;exact sUn.2 ⟨n,_,rfl,t⟩
 have⟨n,m⟩:=(isStationary_iUnion_iff_of_countable q.ne').1 (s.mono o)
 choose d eq hc using λl:f n=>l.2
 exact⟨n,f n,m,_,_,_,
  λl=>⟨eq l▸(c _).1,hc l,(c _).2.2⟩,
  λ{i j} ne=>g (λe=>ne (sEx
   ((eq i).symm.trans ((cArg (λk:I=>k.1) e).trans (eq j)))))⟩
lemma Jz {α:Type}[LinOrd α][WfLT α]
 [RegOrder α] (r:az0< cof α)
 (G:UG V) (dir:Bo V) (X:α->sT V) (Y:sT V)
 (m:Y->α) (E:iJ m)
 (D:∀l u,u∈X l->∀y:Y,∀p:wk G u y.1,Fw dir p->m y< l):
 ∃S:sT V,(∀l u,u∈X l->∀y∈Y,∀p:wk G u y,Fw dir p->∃z∈wS p,z∈S)/\¬CB G dir X S/\#(S \⋃ l,X l:sT V)≤#α/\
  ∀c∈S,c∉⋃ l,X l->∃I:sT α,Stat I/\∃(a:I->V) (p:∀i,wk G (a i) c),
   (∀i,a i∈X i.1/\(p i).IsPath/\Fw dir (p i)/\∀v∈wS (p i),v∈S->v=c)/\∀i j,i≠j->∀z∈wS (p i),z∈wS (p j)->z=c:=by
 let o:=(⋃ l,X l)∪{v|ED G dir X v};let f:ℕ->sT V:=rec' Y (λ_ L=>Al G dir (L \o))
 have H (n):¬CB G dir X (f n):=by
  induction n with
  | zero=>exact (by
   rintro⟨I,st,a,b,p,h,Ae⟩;let q (i:I):Y:=⟨b i,(h i).2.1⟩;have B:=ww9 r _ _
    (E.comp (by
     intro i j eq
     by_contra ne
     exact dm (Ae ne) (p i).em
      (eqSub (motive:=λz=>z∈wS (p j)) (cArg val eq).symm (p j).em))) (λi=>D _ _ (h i).1 (q i) _ (h i).2.2)
   exact B (by simpa using st))
  | succ n ih=>
   intro h;exact ih (Gr (HY r (Jn h (Subset.rfl:f (n+1)⊆Al G dir (f n \o))) (λ_ N fan=>N.2 (oIr fan))) sS)
 let S:=⋃ n,f n∩o;have k:¬CB G dir X S:=by
  grind [IC,Gr]
 have x {u y:V} (p:wk G u y) (J:y∈Y) (M:Fw dir p)
   (g:∀z∈wS p,z∉S):u∈f p.length \o:=by
  induction p with
  | nil=>exact⟨J,λF=>g _ nil'.sm (sUn.2 ⟨0,J,F⟩)⟩
  | @cons u v y e p ih=>
   have K:u∈f (p.length+1):=⟨v,(ih J (λd hd=>M d (lCm _ hd))
    (λz hz=>g z (lCm _ hz))),e,M _ jbc⟩;exact⟨K,λF=>g _ (p.cons e).sm (sUn.2 ⟨p.length+1,K,F⟩)⟩
 refine⟨S,λl u K y J p M=>?_,k,?_,λc hc ns=>?_⟩
 ·by_contra! g
  exact(x p J M g).2 (oIl (sUn.2 ⟨l,K⟩))
 ·apply(cardSub (t:={c∈S|ED G dir X c}) ?_).trans
   ((by
     have⟨U,e,a⟩:=JI (r.le.trans_eq cardCof) lR G dir X S;apply(cardSub (t:=U) ?_).trans e;rintro c ⟨hc,I,hI,s,p,hs,hp,fan⟩
     by_contra g
     exact k ⟨I,hI,a c hc g I s p hs hp fan⟩))
  rintro c ⟨hc,ns⟩;have⟨n,_,F⟩:=sUn.1 hc;exact⟨hc,F.rl ns⟩
 ·have⟨n,_,F⟩:=sUn.1 hc;exact (by
   have⟨I,C,a,p,ha,y,g⟩:=F.rl ns;let D:={l | ∃i:I,i.1=l/\∃z∈wS (p i),z∈S/\z≠c};have m:¬Stat D:=by
    intro o
    choose f eq b mem hS ne using λl:D=>l.2
    let q (l:D):=(p (f l)).takeUntil _ (mem l);refine k ⟨D,o,_,b,q,λl=>⟨eq l▸ha _,hS l,
     λd hd=>(y _).2 d ((p _).td _ hd)⟩,?_⟩
    intro i j A;apply dr;intro z hi E;have t:f i≠f j:=λe=>A (sEx
     ((eq i).symm.trans ((cArg (λk:I=>k.1) e).trans (eq j))))
    have F:=g _ _ t z ((p _).ts _ hi)
     ((p _).ts _ E)
    exact Walk.endOff (y _).1 _ (ne i).symm
     (eqSub (motive:=λz=>z∈wS (q i)) F hi)
   have x:I⊆(I \D)∪D:=by
    grind (splits := 4)
   have r:=((isStationary_union_iff r.ne').1 (C.mono x)).rr m;let f (l:↥(I \D)):I:=⟨l.1,l.2.1⟩;refine⟨_,r,_,_,λl=>⟨ha (f l),(y (f l)).1,(y (f l)).2,
    λz B hS=>jab (λne=>l.2.2 ⟨f l,rfl,z,B,hS,ne⟩)⟩,?_⟩
   intro i j ne;exact g _ _ (λe=>ne (sEx (cArg (λk:I=>k.1) e))))
end CardRed
namespace CardRed
open Set
lemma EA {dir:Bo V}
 {S Y:sT V} {a c:V} (p:wk G a c) (k:p.IsPath) (l:Fw dir p)
 (only:∀v∈wS p,v∈S->v=c)
 (e:∀y∈Y,∀q:wk G a y,Fw dir q->∃t∈wS q,t∈S):
 ∀z∈wS p,z≠c->z∉S/\∀y∈Y,∀q:wk G z y,Fw dir q->∃t∈wS q,t∈S:=by
 intro z g ne;refine⟨λh=>ne (only z g h),λy hy q hq=>?_⟩
 let b:=p.takeUntil z g;have⟨t,f,j⟩:=e y hy (b.append q) (by
  intro d i;rw[dApp,lAp] at i;exact i.elim (λh=>l d (p.td g h)) (hq d))
 rcases(wApp ..).1 f with f|f
 ·exact(Walk.endOff k g ne.symm
   (eqSub (motive:=λv=>v∈wS b) (only t (p.ts g f) j) f)).elim
 ·exact⟨t,f,j⟩
end CardRed
section
open Set
end
namespace CardRed
open Set Cardinal Order
lemma IU {α:Type}[LinOrd α][WfLT α]
 [RegOrder α] (r:az0< cof α) {I:sT α} (P:I->sT V)
 (c:V) (p:∀i j,i≠j->∀z∈P i,z∈P j->z=c)
 (W:α->sT V) (g:∀β,#(W β)< cof α):
 ∃C:sT α,IsClub C/\∀i:I,i.1∈C->∀β< i.1,∀z∈P i,z∈W β->z=c:=by
 let d:sT α:={l | ∃i:I,i.1=l/\∃β< l,∃z∈P i,z∈W β/\z≠c}
 suffices ns:¬Stat d by
  have⟨C,t,q⟩:=not_isStationary_iff.1 ns;grind (splits := 3)
 intro h
 choose m label level reg z hp hw away using λl:d=>l.2
 have⟨β,s⟩:=FA r h _ reg;let F:={l | ∃j:d,j.1=l/\level j=β}
 choose a eq hit using λl:F=>l.2
 let f (l:F):W β:=⟨_,hit l▸hw _ ⟩;have o:iJ f:=by
  intro l k e
  grind (splits := 3)
 exact(g β).not_ge ((FC (S:=F) s).trans (cardInj o))
end CardRed
section
open Set
lemma DY {T X:sT V}
 (a:X⊆Rf G B T) (z:↥(Xᶜ)):
 z∈Rf (G.ind Xᶜ) (preV val B) (preV val T)↔
 z.1∈Rf G B T:=by
 rw[←DP];constructor
 ·intro h b hb p
  by_contra! c
  have⟨t,e,f⟩:=h b hb p (λ v (g:v∈wS p)=>by
   intro i;have⟨t,e,f⟩:=a i b hb (p.dropUntil v g);exact c t (p.ds g e) f);exact c t e f
 ·exact λh b hb p _=>h b hb p
lemma JU {T X:sT V}
  (a:X⊆Rf G B T)
  (c:FW (G.ind (Rf G B T \T)ᶜ) (preV val T) (preV val B)):
  let H:=G.ind Xᶜ;let C:sT ↥(Xᶜ):=preV val T;let i:sT ↥(Xᶜ):=preV val B
  FW (H.ind (Rf H i C \C)ᶜ) (preV val C) (preV val i):=by
 let R:=(Rf G B T \T)ᶜ;let D:sT R:=preV val X;let U:=(Rf (G.ind Xᶜ) (preV val B) (preV val T) \
  preV val T)ᶜ
 have b (z:↥(Xᶜ)):z∈U↔z.1∈R:=
  not_congr (and_congr_left λ_=>DY a z)
 let e:U ≃ ↥(Dᶜ):={
  toFun:=λz=>⟨⟨_,(b z.1).1 z.2⟩,z.1.2⟩
  invFun:=λz=>⟨⟨_,z.2⟩,(b _).2 z.1.2⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }
 exact FW.Av (c.EW D (by
  intro z j
  by_contra f
  exact z.2 ⟨a j,f⟩)) ⟨e,Iff.rfl⟩
end
namespace CardRed
open Set Cardinal
def BM {Aa:A->V}
  (p:∀a:A,wk G a.1 (Aa a)) (L:sT A):sT V:=
 ⋃ a:L,{v|v∈wS (p a.1)}
structure HL (G:UG V) (A B:sT V)
  (S:sT A) (κ:Bl) where
 batch:sT A
 contains:S⊆batch
 small:#batch<=κ
 Aa:A->V
 path:∀a:A,wk G a.1 (Aa a)
 simple:∀a,(path a).IsPath
 Ae:(Br path)
 done:∀a∈batch,Aa a∈B
 boundary:sT V
 outside:Dj boundary (BM path batch)
 cut:∀a:A,a∉batch->a.1∈AU G B (BM path batch) boundary
 Cp:∀a:A,a∉batch->Aa a∈boundary
 clean:∀a:A,a∉batch->∀z∈wS (path a),
  z∈AU G B (BM path batch) boundary/\(z∈boundary->z=Aa a)
 free:
  let D:=BM path batch;let H:=G.ind Dᶜ;let C:=preV val boundary;let b:=preV val B
  FW (H.ind (Rf H b C \C)ᶜ) (preV val C) (preV val b)
 altitude:∃Y:sT V,#Y<=κ/\∃K,WE G (A∪Y) B K/\boundary∪BM path batch⊆Rf G B K
namespace HL
variable {S:sT A}{κ:Bl}
  (h:HL G A B S κ)
lemma GV {a:A} (ha:a∉h.batch) {z:V} (c:z∈wS (h.path a)):
 z∉BM h.path h.batch:=by
 intro b;have⟨i,hi⟩:=sUn.1 b;exact dm (h.Ae (show a≠i.1 from λe=>ha (e▸i.2))) c hi
lemma cuts:A⊆Rf G B (h.boundary∪BM h.path h.batch):=by
 intro v g b hb p;let a:A:=⟨v,g⟩;by_cases c:∃z∈wS p,z∈BM h.path h.batch
 ·grind
 have⟨z,e,i⟩:=h.cut a (λha=>c ⟨v,p.sm,
  sUn.2 ⟨⟨a,ha⟩,(h.path a).sm⟩⟩) b hb p (λz e f=>c ⟨z,e,f⟩)
 exact⟨z,e,oIl i⟩
lemma Df {T:sT V} (b:Rf G B (h.boundary∪BM h.path h.batch)
⊆Rf G B T) (trim:T=Es G B T):
  ∀a∈A,∀t∈T,∀p:wk G a t,∃z∈wS p,z∈h.boundary∪BM h.path h.batch:=
 (by
   intro a ha t l p
   by_contra! c
   have f:t∈Rf G B (h.boundary ∪ BM h.path h.batch) \(h.boundary ∪ BM h.path h.batch):=by
    refine⟨?_,c _ p.em⟩;intro b hb q;have⟨z,k,j⟩:=h.cuts ha b hb (p.append q);exact⟨z,((wApp ..).1 k).rl (λh=>c z h j),j⟩
   have g:=b.trans Dd;exact(Eg g f).2 (trim▸l))
end HL
end CardRed
section
open Set
lemma IF {D:sT V}
 (h:D⊆A∩B) (u:FO G A B D):FW G A B:=by
 intro T s p K M clean Ae cut x H;have l (d) (C:d∈D):d∈T:=by
  have⟨z,w,E⟩:=cut d (h C).1 d (h C).2 .nil Walk.IsPath.nil;exact lSg.1 w▸E
 have start (d) (C:d∈D):s ⟨d,l d C⟩=d:=by
  by_contra ne
  exact(clean _).1 d ((p _).end_mem_tail_support_of_ne ne) (h C).1
 by_cases o:x∈D
 ·exact⟨_,start x o⟩
 have⟨i,_,eq⟩:=coverAfter u s p K M clean Ae cut (λ(i:T) (off:i.1∉D) z (m:z∈wS (p i))=>by
  intro hz;exact dm (Ae (λe=>off ((cArg val e).symm▸hz))) m (p ⟨z,l z hz⟩).em) H o;exact⟨i,eq⟩
end
namespace CardRed
open Set Cardinal
lemma HL.DM
 {S:sT A} {κ:Bl} (h:HL G A B S κ):
 ∃s:Stp G A B,∀a∈S,(s.Aa a).1∈B:=by
 let D:=BM h.path h.batch;let H:=G.ind Dᶜ;let C:=(val ⁻¹' h.boundary:sT ↥(Dᶜ));let P:=(val ⁻¹' B:sT ↥(Dᶜ));let U:=(Rf H P C \C)ᶜ;let M:sT U:={u|u.1∈C/\u.1.1∉ran h.Aa};let g (z:↥(Mᶜ)):=z.1.1.1;have W:iJ g:=λ_ _ e=>sEx (sEx (sEx e))
 have o (z:↥(Mᶜ)):g z∉D:=z.1.1.2;let R:=ran h.Aa∪ran g;let f (a:A):R:=⟨_,oIl ⟨a,rfl⟩⟩;let F:=(val ⁻¹' D:sT R);have c (a:A) (ha:a∈h.batch):h.Aa a∈D:=
  sUn.2 ⟨⟨a,ha⟩,(h.path a).em⟩
 have d (v:↥(Fᶜ)):∃z,g z=v.1.1:=by
  rcases v.1.2 with⟨a,eq⟩|hit
  ·have Q:=eq▸h.Cp a (λha=>v.2 (show v.1.1∈D from eq▸c a ha));let t:U:=⟨ ⟨_,v.2⟩,λhe=>he.2 Q⟩
   exact⟨⟨t,λL=>L.2 ⟨a,eq⟩⟩,rfl⟩
  ·exact hit
 let r (z:↥(Mᶜ)):↥(Fᶜ):=⟨⟨g z,oIr ⟨z,rfl⟩⟩,o z⟩;let k:(G.ind R).ind Fᶜ ≃g (H.ind U).ind Mᶜ:=⟨({
  toFun:=λv=>(d v).choose
  invFun:=r
  left_inv:=λv=>sEx (sEx (d v).cs)
  right_inv:=λz=>W (d (r z)).cs }),by
  intro i j;change G.Adj (g (d i).choose) (g (d j).choose)↔G.Adj i.1.1 j.1.1;rw[(d i).cs,(d j).cs]⟩
 have y (v:↥(Fᶜ)):g (k v)=v.1.1:=(d v).cs;have w:=FW.Av (h.free.EW M (λ_ N=>N.1)) k;have K:k ⁻¹' (val ⁻¹' preV val C)=val ⁻¹' ran f:=by
  ext v;change g (k v)∈h.boundary↔∃a,f a=v.1;constructor
  ·intro Q;have mem:g (k v)∈ran h.Aa:=by
    by_contra m
    exact(k v).2 ⟨Q,m⟩
   have⟨a,ha⟩:=mem;exact⟨a,sEx (ha.trans (y v))⟩
  ·rintro⟨a,ha⟩;have eq:=cArg val ha;rw[y v,←eq];exact h.Cp a (λhb=>v.2 (show v.1.1∈D from eq▸c a hb))
 have x:k ⁻¹' (val ⁻¹' preV val P)=
   val ⁻¹' preV val B:=by
  ext v;change g (k v)∈B↔v.1.1∈B;rw[y]
 rw[K,x] at w;refine⟨⟨R,f,_,h.Ae,?_,IF (by
  intro z N;rcases z.2 with⟨a,eq⟩|⟨v,eq⟩
  ·exact⟨⟨a,sEx eq⟩,show z.1∈B from eq▸h.done a ((by
   by_contra O
   exact h.GV O (h.path a).em (eq▸N)))⟩
  ·exact(o v (eq▸N)).elim) w⟩,
  λa ha=>h.done a (h.contains ha)⟩
 intro a z N T;rcases T with⟨b,eq⟩|⟨u,rfl⟩
 ·by_cases q:a=b
  ·exact eq.symm.trans (cArg h.Aa q.symm)
  ·exact(dm (h.Ae q) N (eq▸(h.path b).em)).elim
 ·have l:=h.clean a (λha=>o u (sUn.2 ⟨⟨a,ha⟩,N⟩)) _ N;exact l.2 (by
   by_contra m
   exact u.1.2 ⟨(DP _).1 l.1,m⟩)
def Eo (κ:Bl):Prop:=
 ∀(V) (G) (A B:sT V),FW G A B->∀S:sT A,max az0 (#S)=κ->NE (HL G A B S κ)
lemma Cf {T:sT V}{S L:sT A}
 {κ:Bl} (f:S⊆L) (o:#L<=κ)
 (t:A->V) (p:∀a:A,wk G a.1 (t a)) (m:∀a,(p a).IsPath)
 (l:(Br p))
 (y:∀a∈L,t a∈B) (x:∀a∉L,t a∈T)
 (g:∀a∉L,∀z∈wS (p a),z∈Rf G B T/\(z∈T->z=t a))
 (d:BM p L⊆Rf G B T) (C:A⊆Rf G B T)
 (w:FW (G.ind (Rf G B T \T)ᶜ) (preV val T) (preV val B))
 (j:∃Y:sT V,#Y<=κ/\∃K,WE G (A∪Y) B K/\T⊆Rf G B K):
 NE (HL G A B S κ):=by
 let D:=BM p L;have n (a:A) (ha:a∉L) (z) (H:z∈wS (p a)):z∉D:=by
  intro F;have⟨i,hi⟩:=sUn.1 F;exact dm (l (show a≠i.1 from λe=>ha (e▸i.2))) H hi
 have c {z} (M:z∈Rf G B T):z∈AU G B D (T \D):=by
  intro b hb q I;have⟨v,J,j⟩:=M b hb q;exact⟨v,J,j,I v J⟩
 have u:(val ⁻¹' (T \D):sT ↥(Dᶜ))=val ⁻¹' T:=by
  ext v;exact⟨λh=>h.1,λh=>⟨h,v.2⟩⟩
 refine⟨⟨L,f,o,t,p,m,l,y,T \D,disjoint_sdiff_left,λa _=>c (C a.2),
  λa ha=>⟨x a ha,n a ha _ (p a).em⟩,λa ha z H=>
   ⟨c (g a ha z H).1,λj=>(g a ha z H).2 j.1⟩,?_,?_⟩⟩
 ·dsimp only
  rw[u];exact JU d w
 ·have⟨Y,s,K,r,roof⟩:=j;refine⟨Y,s,K,r,λz H b hb q=>?_⟩
  have⟨v,J,j⟩:=(H.elim (λj=>Ac j.1) (λhD=>d hD)) b hb q;have⟨k,N,O⟩:=roof j b hb (q.dropUntil v J);exact⟨k,q.ds J N,O⟩
end CardRed
section
open Set
lemma FE {S T U K:sT V}
 (d:WE G S B T)
 (a:∀J,WE G S B J->Rf G B J⊆Rf G B T)
 (c:U⊆Rf G B T) (e:WE G U B K):Rf G B K⊆Rf G B T:=by
 have f:=d.AC;have⟨s,p,k,l,_,n,_⟩:=d;let W:Fm G S:=⟨T,s,p,k,l,n⟩;have⟨N,eq,_,_⟩:=W.Dc f e c;have g:=eq▸Dd;have left:Rf G B T⊆Rf G B (T∪K):=by
  intro z h b hb q;have⟨v,i,j⟩:=h b hb q;exact⟨v,i,oIl j⟩
 apply Subset.trans _ (a N.K (N.wave (f.trans (left.trans g))));apply Subset.trans _ g;intro z h b hb q;have⟨v,i,m⟩:=h b hb q;exact⟨v,i,oIr m⟩
end
namespace CardRed
open Set Cardinal
lemma Gc {I:Type}{κ:Bl} (b:az0<=κ)
 (P Q:I->sT V) (g:∀i,#(P i)<=κ) (f:∀i,#(Q i)<=κ)
 (p:Pw λi j=>Dj (P i) (P j))
 (o:Pw λi j=>Dj (Q i) (Q j))
 (E:sT I) (m:#E<=κ):
 ∃D:sT I,E⊆D/\#D<=κ/\∀i∈D,∀j∉D,Dj (P i∪Q i) (P j∪Q j):=by
 let d (i:I):=P i∪Q i;let k (z:V):={j:I|z∈P j}∪{j:I|z∈Q j};have q {F:I->sT V} (h:Pw λi j=>Dj (F i) (F j)) (z:V):
   #({j:I|z∈F j}:sT I)<=κ:=by
  have r:{j:I|z∈F j}.Subsingleton:=
   λ_ hi _ t=>jab λne=>dm (h ne) hi t
  exact(cardCount.2 r.countable).trans b
 let next (s:sT I):=s∪⋃ i:s,⋃ v:d i.1,k v.1;have l (s:sT I) (u:#s<=κ):#(next s)<=κ:=
  CF b u (Ce b u _ λi=>
   Ce b (CF b (g i.1) (f i.1)) _ λv=>
    CF b (q p v.1) (q o v.1))
 let a (n:ℕ):=next^[n] E;have c (n):a (n+1)=next (a n):=iSA ..;refine⟨_,sI a 0,Ce b (mLA.trans b) _ (λ n=>by
  induction n with
  | zero=>exact m
  | succ n ih=>exact c n▸l _ ih),?_⟩;intro i hi j t;have⟨n,w⟩:=sUn.1 hi;exact dr λz hz hz'=>t (sUn.2 ⟨n+1,c n ▸
  oIr (sUn.2 ⟨⟨i,w⟩,sUn.2 ⟨⟨z,hz⟩,hz'⟩⟩)⟩)
lemma GC [DecEq V]
 {C:sT V} {a b:V} (p:wk G a b) (d:∃z∈wS p,z∈C):
 ∃t∈C,∃g:t∈wS p,∀z∈wS (p.takeUntil t g),z∈C->z=t:=by
 induction p with
 | nil=>
  have⟨z,i,h⟩:=d;obtain rfl:=lSg.1 i;exact⟨z,h,nil'.sm,by simp⟩
 | @cons a v b adj p ih=>
  by_cases ha:a∈C
  ·exact⟨a,ha,(p.cons adj).sm,by simp⟩
  have⟨z,i,h⟩:=d;have⟨t,g,mem,only⟩:=ih ⟨z,(lCs.1 i).rl (λe=>ha (e▸h)),h⟩;have ne:a≠t:=λe=>ha (e▸g)
  refine⟨t,g,lCm _ mem,λx hx hc=>?_⟩
  have f:x=a\/x∈wS (p.takeUntil t mem):=by simpa[Walk.takeUntil,ne] using hx
  exact only x (f.rl (λe=>ha (e▸hc))) hc
lemma HL.Iy {T:sT V}
 {S:sT A} {κ:Bl} (h:HL G A B S κ) (D:az0<=κ)
 (H:Rf G B (h.boundary∪BM h.path h.batch)⊆Rf G B T)
 (I:T=Es G B T) (b:A->V) (w:∀a:A,wk G a.1 (b a))
 (o:∀a,(w a).IsPath)
 (Ae:(Br w))
 (C:#({a:A|b a∉T}:sT A)<=κ):
 ∃h':HL G A B S κ,h'.batch=h.batch/\h'.boundary=h.boundary/\BM h'.path h'.batch=BM h.path h.batch/\∃E:sT A,#E<=κ/\h'.batch⊆E/\
   (∀a∉E,b a∈T/\∃tail:wk G (h'.Aa a) (b a),(h'.path a).append tail=w a)/\∀a∈E,∀j∉E,Dj {z|z∈wS (h'.path a)} {z|z∈wS (w j)}:=by
 let P (a:A):={z|z∈wS (h.path a)};let Q (a:A):={z|z∈wS (w a)};let O:={a:A|b a∉T};have⟨E,e,J,g⟩:=Gc D P Q
  (λa=>(cardCount.2 (wS (h.path a)).fs.countable).trans D)
  (λa=>(cardCount.2 (wS (w a)).fs.countable).trans D)
  h.Ae Ae _ (CF D h.small C)
 let X:=BM h.path h.batch;have K (a:A) (ha:a∉E) {z} (i:z∈wS (w a)):z∉X:=by
  intro W;have⟨c,hc⟩:=sUn.1 W;exact dm (g c.1 (e (oIl c.2)) a ha) (oIl hc) (oIr i)
 have x (a:A) (U:a∉E):
   ∃t∈h.boundary,∃r:wk G a.1 t,r.IsPath/\wS r ⊆ wS (w a)/\(∃tail:wk G t (b a),r.append tail=w a)/\∀z∈wS r,z∈AU G B X h.boundary/\
     (z∈h.boundary->z=t):=by
  have⟨v,Z,W⟩:=h.Df H I _ a.2 _ (jab λhn=>U (e (oIr hn))) (w a);have⟨t,ht,s,only⟩:=GC _ ⟨v,Z,(W.rr (K a U Z))⟩;let q:=(w a).takeUntil t s;have L {z} (i:z∈wS q):=(w a).ts s i;have l z (i:z∈wS q) (W:z∈h.boundary∪X):=
   only z i (W.rr (K a U (L i)))
  refine⟨t,ht,q,(o a).takeUntil s,λ_ i=>L i,
   ⟨_,(w a).take_spec s⟩,λz i=>⟨?_,λhC=>l z i (oIl hC)⟩⟩
  intro y hy walk Y;by_cases eq:z=t
  ·exact⟨z,walk.sm,eq▸ht⟩
  have⟨v,Z,M⟩:=(EA (dir:=λ_ _=>True) q ((o a).takeUntil s)
   (λ_ _=>trivial) l (λy (hy) p _=>h.cuts a.2 y hy p)
   z i eq).2 y hy walk (λ_ _=>trivial)
  exact⟨v,Z,M.rr (Y _ Z)⟩
 choose t ht q path sub suffix l using λa:↥(Eᶜ)=>x a.1 a.2
 let f (a:A):(z:V) × wk G a.1 z:=if ha:_ then ⟨_,h.path a⟩
  else ⟨_,q ⟨a,ha⟩⟩
 have n a (ha:a∈E):f a=⟨_,h.path a⟩:=dP ha;have d a (ha:a∉E):f a=⟨_,q ⟨a,ha⟩⟩:=dN ha;have batch a (ha:a∈h.batch):=n a (e (oIl ha));have m:BM (λa=>(f a).2) h.batch=X:=by
  grind [BM]
 have u (a:A) {z} (i:z∈wS (f a).2):
   (a∈E/\z∈P a)\/(a∉E/\z∈Q a):=by
  by_cases ha:a∈E
  ·grind
  ·grind
 let U:HL G A B S κ:={
  batch:=h.batch,contains:=h.contains,small:=h.small,Aa:=λa=>(f a).1
  path:=λa=>(f a).2,simple:=(λ a=>by
   by_cases ha:a∈E
   ·rw[n a ha];exact h.simple a
   ·rw[d a ha];exact path _),Ae:=(by
   intro a c ne;apply dr;intro z ha hc;rcases u a ha with⟨ea,pa⟩|⟨ea,qa⟩<;>rcases u c hc with⟨ec,pc⟩|⟨ec,qc⟩
   ·exact dm (h.Ae ne) pa pc
   ·exact dm (g a ea c ec) (oIl pa) (oIr qc)
   ·exact dm (g c ec a ea) (oIl pc) (oIr qa)
   ·exact dm (Ae ne) qa qc)
  done:=λa ha=>by rw[batch a ha];exact h.done a ha
  boundary:=h.boundary,outside:=m▸h.outside
  cut:=m▸h.cut
  Cp:=λa ha=>by
   by_cases he:a∈E
   ·rw[n a he];exact h.Cp a ha
   ·rw[d a he];exact ht _
  clean:=λa ha=>by
   rw[m];by_cases he:a∈E
   ·rw[n a he];exact h.clean a ha
   ·rw[d a he];exact l _
  free:=m▸h.free
  altitude:=m▸h.altitude }
 refine⟨U,rfl,rfl,m,E,J,(λ_ ha=>e (oIl ha)),?_,?_⟩
 ·intro a ha;refine⟨jab (λhn=>ha (e (oIr hn))),?_⟩
  change ∃tail:wk G (f a).1 (b a),(f a).2.append tail=w a;rw[d a ha];exact suffix _
 ·intro a ha j hj;change Dj {z|z∈wS (f a).2} (Q j);rw[n a ha];exact(g a ha j hj).mono sL sR
end CardRed
section
open Set
lemma WE.Jp {T:sT V}
 (K:sT ↥((Rf G B T \T)ᶜ))
 (c:WE (G.ind (Rf G B T \T)ᶜ) (preV val T) (preV val B) K):
 WE G T B (val '' K):=by
 let D:=Rf G B T \T;let R:=Dᶜ;let C:=(val ⁻¹' T:sT R);have eq:val '' C=T:=by
  ext z;exact⟨λ⟨v,o,e⟩=>e▸o,λh=>⟨⟨z,λt=>t.2 h⟩,h,rfl⟩⟩
 have f:D⊆Rf G B (val '' C):=eq▸sS;have d:=GW f c.AC;rw[eq] at d;have⟨s,p,A,_,_,t,_⟩:=c;let F:=val '' K;let a (i:F):K:=⟨i.2.choose,i.2.cs.1⟩;have val (i:F):(a i).1.1=i.1:=i.2.cs.2;let e:G.ind R ↪g G:=indEmb _;let r (i:F):=((p (a i)).map e.toHom).reverse.copy (val i) rfl;have mem (i:F) {z} (x:z∈wS (r i)):∃v∈wS (p (a i)),v.1=z:=by
  have u:=wCopy ..▸x;rw[wRev,jbf,wMap] at u;exact lm u
 apply DZ (λ_ ht b hb q _=>d (Ac ht) b hb q)
 refine⟨_,r,λi=>A _,?_⟩
 intro i j ne;apply dr;intro z hi E;obtain⟨v,o,rfl⟩:=mem i hi;have⟨w,y,m⟩:=mem j E;exact dm (t (λhe=>ne (sEx
  ((val i).symm.trans ((cArg (λk:K=>k.1.1) he).trans (val j)))))) o (sEx m ▸y)
lemma Gu {S T:sT V}
 (g:WE G S B T) (e:T⊆Es G B T)
 (c:∀J,WE G S B J->Rf G B J⊆Rf G B T):
 FW (G.ind (Rf G B T \T)ᶜ) (preV val T) (preV val B):=by
 intro K s p n o clean Ae cut x i;let w:WE (G.ind (Rf G B T \T)ᶜ) (preV val T) (preV val B) K:=
  ⟨s,p,n,o,clean,Ae,cut⟩
 have a:=WE.Jp K w;have d:=FE g c Ac a;have f:val '' K⊆T:=by
  grind [Ac]
 have⟨_,b,hb,q,only⟩:=e i;have⟨z,m,r⟩:=a.AC i b hb q;have⟨u,h,eq⟩:=r;let k:K:=⟨x,sEx (eq.trans (only z m (f ⟨u,h,eq⟩)))▸h⟩;refine⟨k,?_⟩
 by_contra ne
 exact(clean k).1 x ((p k).end_mem_tail_support_of_ne ne) i
open DJ in
lemma Jy
 (Z:∀{U:Type} (H:UG U) (X Y:sT U),FW H X Y->Lk H X Y)
 (G:UG V) (A B:sT V):BH G A B:=by
 obtain⟨T,w,ess,dom⟩:=Fy G A B
 let R:=(Rf G B T \T)ᶜ
 let j (i:T):(preV val T:sT R):=⟨⟨i.1,λh=>h.2 i.2⟩,i.2⟩
 obtain⟨b,q,hb,D⟩:=Z _ _ _ (Gu w ess (λK e=>(dom _ sR' K e).1))
 obtain⟨a,p,src,sp,_,dis,cut⟩:=w
 let f (i:T):wk G i.1 (b (j i)).1:=(q (j i)).map (indEmb R).toHom
 have mem (i:T) {z} (h:z∈wS (f i)):∃y∈wS (q (j i)),y.1=z:=by
  change z∈wS ((q (j i)).map (indEmb R).toHom) at h;rw[wMap] at h;exact lm h
 have off:Br f:=by
  intro i k ne;apply dr;intro z m n
  obtain⟨x,mx,rfl⟩:=mem i m;obtain⟨y,my,h⟩:=mem k n
  exact dm (D (show j i≠j k from λe=>ne (sEx (cArg (λv=>v.1.1) e)))) mx (sEx h▸my)
 let t (i:T):=(p i).append (f i)
 let P (i:T):=(t i).toPath.1
 have parts (i:T) {z} (h:z∈wS (P i)):= (wApp ..).mp ((t i).ps h)
 have right (i:T) {z} (h:z∈wS (P i)) (r:z∈R):z∈wS (f i):=by
  rcases parts i h with m|m
  ·have hit:z∈T:=jab λn=>r ⟨AQ src sp dis cut i m,n⟩
   have eq:(⟨z,hit⟩:T)=i:=jab λn=>dm (dis n) (p ⟨z,hit⟩).em m
   rw[show z=i.1 from cArg val eq];exact (f i).sm
  ·exact m
 have only (i:T) {z} (m:z∈T) (h:z∈wS (P i)):z=i.1:=
  cArg val (show (⟨z,m⟩:T)=i from jab λne=>dm (off ne) (f ⟨z,m⟩).sm (right i h (λk=>k.2 m)))
 have hit (i:T):i.1∈wS (P i):=by
  obtain⟨z,h,m⟩:=cut _ (src i) _ (hb _) _ (t i).toPath.2;exact only i m h▸h
 refine⟨T,a,_,P,T,src,λi=>hb _,λi=>(t i).toPath.2,?_,λv m=>⟨⟨v,m⟩,hit _⟩,λi=>⟨_,⟨i.2,hit i⟩,λv h=>only i h.1 h.2⟩,cut⟩
 intro i k ne;apply dr;intro z m n
 by_cases r:z∈R
 ·exact dm (off ne) (right i m r) (right k n r)
 have left (i:T) (m:z∈wS (P i)):= (parts i m).rr (λh=>by obtain⟨y,_,rfl⟩:=mem i h;exact r y.2)
 exact dm (dis ne) (left i m) (left k n)
end
namespace CardRed
open Set Cardinal Order
lemma JL (b:Bl->Prop)
 (i:∀κ,b κ->∀(V:Type) (G:UG V) (A B:sT V),FW G A B->∀S:sT A,max az0 (#S)=κ->∃s:Stp G A B,∀a∈S,(s.Aa a).1∈B)
 (j:∀(U:Type) (H:UG U) (X Y:sT U),FW H X Y->∀x:X,Bv H X Y x)
 (m:∀κ,az0< κ->κ.IsRegular->(∀u,az0<=u->u< κ->Af u/\b u)->Af κ)
 (f:∀κ,az0<=κ->(∀u,az0<=u->u< κ->Af u/\b u)->Af κ->b κ):
 ∀(V:Type) (G:UG V) (A B:sT V),DJ.BH G A B:=by
 have e (κ:Bl):az0<=κ->Af κ/\b κ:=by
  induction κ using(wfLt:wF ((· < ·):Bl->Bl->Prop)).induction with
  | h κ ih=>
   intro g;have c (u) (n:az0<=u) (lt:u< κ):=ih u lt n
   suffices d:Af κ from⟨d,f κ g c d⟩
   rcases g.eq_or_lt with eq|larger
   ·intro V G A B free S size l;apply Js free S _ l j;exact cardCount.1 ((leMaxR ..).trans_eq (size.trans eq.symm))
   rcases isRegular_or_isSingular g with regularCard|sing
   ·grind
   intro V G A B free S size l;have card:#S=κ:=by
    grind (splits := 4)
   apply Ib free S (card▸sing) l;intro W H X Y _ _ o D lt;let u:=max az0 (#D);exact i u (c u (leMaxL ..) (mL larger (lt.trans_eq card))).2 W H X Y o D rfl
 intro t p r q;apply Jy _ p r q;intro V G A B free;let S:sT A:=univ;apply(e _ (leMaxL az0 (#S))).1 V G A B free S rfl;exact Jr G A B
lemma solution_of_regular_and_halfway
  (b:∀κ,az0< κ->κ.IsRegular->(∀ν,az0<=ν->ν< κ->Af ν/\Eo ν)->Af κ)
  (a:∀κ,az0<=κ->(∀ν,az0<=ν->ν< κ->Af ν/\Eo ν)->Af κ->Eo κ):
  ∀(V:Type) (G:UG V) (A B:sT V),Dj A B->G.IsIndepSet A->G.IsIndepSet B->DJ.BH G A B:=
 λ V G A B _ _ _=>JL Eo
  (λ_ half V G A B hu S hs=>(half V G A B hu S hs).elim λh=>h.DM) (λ_ _ _ _ h=>h.Et) b a V G A B
end CardRed
section
open Set
lemma FW.Cc {T:sT V}
 (k:FW G A B) (l:A⊆Rf G B T):
 FW (G.ind (Rf G B T)) (preV val A) (preV val T):=by
 let R:=Rf G B T;let h:G.ind R ↪g G:=indEmb _;intro K s q F H clean Ae sep x E;let w (i:K):wk G (s i).1 i.1.1:=(q i).map h.toHom;have c (i):wS (w i)=(wS (q i)).map val:=wMap ..;apply Exists.imp (λi e=>sEx e)
 apply k.cover _ _ w F
  (λi=>(H i).map h.injective) _ _ _ x.1 E
 ·intro i;rw[c,←jba,←jaz];constructor
  ·grind
  ·rintro _ n hb;obtain⟨v,m,rfl⟩:=lm n;have⟨u,D,o⟩:=v.2 v.1 hb .nil;exact(clean i).2 v m (show v.1∈T from lSg.1 D▸o)
 ·intro i j ne;apply dr;intro z hi J;obtain⟨u,D,rfl⟩:=lm (c i ▸hi);have⟨v,m,eq⟩:=lm (c j ▸J);exact dm (Ae ne) D (sEx eq▸m)
 ·intro a ha b hb p simple;have⟨t,o,mem,only⟩:=CardRed.GC p (l ha b hb p);let r:=p.takeUntil t mem;have f (z) (n:z∈wS r):z∈R:=by
   by_cases eq:z=t
   ·exact eq▸Ac o
   exact λy C q=>(CardRed.EA (dir:=λ_ _=>True)
    r (simple.takeUntil mem) (λ_ _=>trivial) only
    (λy C q _=>l ha y C q) z n eq).2 y C q (λ_ _=>trivial)
  have⟨v,m,I⟩:=sep _ ha _ o (r.ind R f) (AN (simple.takeUntil mem) f);exact⟨v.1,p.ts mem (Ah m),⟨v,I⟩,rfl⟩
end
namespace CardRed
open Set Cardinal
lemma IK 
 {κ:Bl} (q:az0<=κ) (E:sT A) (o:#E<=κ) (l:A->V->Prop)
 (c:A->V) (r:∀a:A,wk G a.1 (c a)) (y:∀a,l a (c a))
 (x:(Br r))
 (b:A->V) (w:∀a:A,wk G a.1 (b a))
 (u:∀a∉E,l a (b a)/\(w a).IsPath)
 (n:(Br w)):
 ∃(D:sT A) (d:A->V) (p:∀a:A,wk G a.1 (d a)),
  E⊆D/\#D<=κ/\(∀a,l a (d a)/\(p a).IsPath)/\(Br p)/\(∀a∈D,wS (p a)⊆ wS (r a))/\∀a∉D,wS (p a)=wS (w a):=by
 let P (a:A):={z|z∈wS (r a)};let Q (a:A):={z|z∈wS (w a)};have⟨D,s,t,m⟩:=Gc q P Q
  (λa=>(cardCount.2 (wS (r a)).fs.countable).trans q)
  (λa=>(cardCount.2 (wS (w a)).fs.countable).trans q)
  x n E o
 let f (a:A):(z:V) × wk G a.1 z:=
  if a∈D then ⟨c a,(r a).toPath.1⟩ else ⟨b a,w a⟩
 have e a (ha:a∈D):f a=⟨c a,(r a).toPath.1⟩:=if_pos ha;have g a (ha:a∉D):f a=⟨b a,w a⟩:=if_neg ha;refine⟨D,λa=>(f a).1,λa=>(f a).2,s,t,?_,?_,?_,?_⟩
 ·grind (splits := 3)
 ·intro i j ne;apply dr;intro z hi v;change z∈wS (f i).2 at hi;change z∈wS (f j).2 at v;by_cases h:i∈D<;>by_cases k:j∈D
  ·rw[e i h] at hi;rw[e j k] at v;exact dm (x ne) ((r i).ps hi) ((r j).ps v)
  ·rw[e i h] at hi;rw[g j k] at v;exact dm (m i h j k) (oIl ((r i).ps hi)) (oIr v)
  ·rw[g i h] at hi;rw[e j k] at v;exact dm (m j k i h) (oIl ((r j).ps v)) (oIr hi)
  ·rw[g i h] at hi;rw[g j k] at v;exact dm (n ne) hi v
 ·intro a ha;change wS (f a).2 ⊆_;rw[e a ha];exact(r a).ps
 ·grind
open Order
lemma Ha {α:Type}[LinOrd α][WfLT α]
 [RegOrder α] (r:az0< cof α) 
 {dir:Bo V} {X:α->sT V} {C:sT V} {I:sT α} (u:Stat I)
 (s t:I->V) (q:∀i,wk G (s i) (t i))
 (c:∀i,s i∈X i.1/\t i∈C/\Fw dir (q i))
 (w:∀z,{i:I|z∈wS (q i)}.Countable):CB G dir X C:=by
 let x (i:I):=⋃ z∈((wS (q i)).toFinset:sT V),{j:I|z∈wS (q j)};have p i:¬IsCofinal (val '' x i):=λh=>r.not_ge ((cL h).trans
  (cardCount.2 ((((wS (q i)).toFinset.fs.countable.biUnion
   (λz _=>w z))).image _)))
 choose v below using λi=>not_isCofinal_iff.1 (p i)
 let o (l:α):=if h:l∈I then v ⟨l,h⟩ else l;let D:={l:α | ∀k< l,l∈Ici (o k)};have y:IsClub D:=Gg r _ (λ_=>BW _)
 let J:=I∩D;have B:Stat J:=by
  intro E K;have⟨l,hi,H,F⟩:=u (y.inter r.ne' K);exact⟨l,⟨hi,H⟩,F⟩
 let a (i:J):I:=⟨i.1,i.2.1⟩;have b (i j:J) (lt:i.1< j.1) {z} (hi:z∈wS (q (a i)))
   (A:z∈wS (q (a j))):False:=by
  have m:a j∈x (a i):=sUn.2 ⟨z,sUn.2
   ⟨lFs.2 hi,A⟩⟩
  have d:=below _ j.1 ⟨a j,m,rfl⟩;grind (splits := 3)
 refine⟨J,B,_,_,_,λi=>c (a i),?_⟩
 intro i j ne;exact dr λ_ hi A=>(lOGON (λe=>ne (sEx e))).elim
  (λlt=>b i j lt hi A) (λlt=>b j i lt A hi)
lemma Jg {α J:Type}[LinOrd α][WfLT α]
 [RegOrder α] (D:az0< cof α) 
 {dir:Bo V} {X:α->sT V} {C:sT V} (n:¬CB G dir X C)
 {I:sT α} {c:V} (a:I->V) (p:∀i,wk G (a i) c)
 (src:∀i,a i∈X i.1) (u:∀i,(p i).IsPath) (L:∀i,Fw dir (p i))
 (x:∀i j,i≠j->∀z∈wS (p i),z∈wS (p j)->z=c)
 (W:J->sT V) (s:∀j,(W j).Countable) (m:Pw λj k=>Dj (W j) (W k))
 (w:∀i,∃j,∃v∈wS (p i),v≠c/\v∈W j/\∃t∈C,∃r:wk G v t,Fw dir r/\∀z∈wS r,z∈W j):
 ¬Stat I:=by
 intro H
 choose e v hit away ins t ends r fwd stays using w
 let g (i:I):=(p i).takeUntil _ (hit i);let q (i:I):=(g i).append (r i);have l (j:J):{i|e i=j}.Countable:=by
  let f (i:{i // e i=j}):W j:=⟨_,eqSub (motive:=λk=>v i.1∈W k) i.2 (ins i.1)⟩
  have B:iJ f:=by
   intro i k eq
   grind (splits := 3)
  exact cardCount.1 ((cardInj B).trans (cardCount.2 (s j)))
 apply n (Ha D H a t q (λi=>⟨src i,ends i,(by
  intro d K;rcases lAp.1 (dApp ..▸K) with h|h
  ·exact L i d ((p i).td _ h)
  ·exact fwd i d h)⟩) ?_)
 ·intro z;have A:{i:I|z∈wS (g i)}.Subsingleton:=by
   intro i hi j E
   by_contra ne
   exact Walk.endOff (u i) _ (away i).symm
    (eqSub (motive:=λy=>y∈wS (g i)) (x i j ne z ((p i).ts _ hi)
     ((p j).ts _ E)) hi)
  exact(A.countable.union (by
   by_cases F:∃j,z∈W j
   ·have⟨j,E⟩:=F;exact(l j).mono λi hi=>jab λne=>dm (m ne) (stays i z hi) E
   ·exact countable_empty.mono λi hi=>(F ⟨e i,stays i z hi⟩).elim)).mono λi hi=>(wApp ..).1 hi
end CardRed
section
open Set
lemma FW.Gx {K:sT V}
 (m:FW G A B) (f:A⊆Rf G B K) (s:K->V)
 (p:∀i,wk G (s i) i.1) (src:∀i,s i∈A)
 (d:(Br p))
 (a:A):∃i,a.1∈wS (p i):=m.rawCover p src d (λ_ h b hb q _=>by have⟨v,j,k⟩:=f h b hb q;exact⟨v,j,⟨v,k⟩,rfl⟩) a.2
lemma IG {R C:sT V}
 (a:∀u∈R,u∉C->∀v,G.Adj u v->v∈R)
 {u v:V} (p:wk G u v) (d:u∈R) (g:v∈C):
 ∃c:R,c.1∈C/\∃q:(G.ind R).Walk ⟨u,d⟩ c,
  ∀z∈wS q,z.1∈wS p:=by
 induction p with
 | nil=>
  refine⟨_,g,.nil,λz hz=>?_⟩
  exact lSg.2 (cArg (λt:R=>t.1) (lSg.1 hz))
 | @cons u w v adj p ih=>
  by_cases e:u∈C
  ·refine⟨_,e,.nil,λz hz=>?_⟩
   exact(cArg val (lSg.1 hz)).symm▸(p.cons adj).sm
  have f:=a u d e w adj;have⟨c,e,q,b⟩:=ih f g;refine⟨c,e,.cons (show(G.ind R).Adj ⟨u,d⟩ ⟨w,f⟩ from adj) q,λz hz=>?_⟩
  obtain eq|mem:=lCs.1 hz
  ·grind
  ·exact lCm _ (b z mem)
lemma JS {C R:sT V}
 (l:A⊆C) (f:C⊆R)
 (n:∀u∈R,u∉C->∀v,G.Adj u v->v∈R)
 (D:FW (G.ind R) (preV val C) (preV val B)):
 FW G A B:=by
 intro T s p U X clean Ae cut x P;let H:=G.ind R;let I:sT R:=val ⁻¹' T∪val ⁻¹' (C \Rf G B T);have o:A⊆Rf G B T:=by
  intro a ha b hb q;have⟨z,M,S⟩:=cut _ ha b hb _ q.toPath.2;exact⟨z,q.ps M,S⟩
 have F:val ⁻¹' C⊆Rf H (preV val B) I:=by
  intro a ha b hb q;by_cases h:a.1∈Rf G B T
  ·have⟨z,M,S⟩:=h b.1 hb (q.map (indEmb _).toHom);obtain⟨v,W,rfl⟩:=lm (wMap ..▸M);exact⟨v,W,oIl S⟩
  ·exact⟨a,q.sm,oIr ⟨ha,h⟩⟩
 let d (k:I) (z:R):=if h:k.1.1∈T then z.1∈wS (p ⟨k.1.1,h⟩) else z=k.1;have r (k:I):∃c:R,c.1∈C/\∃q:wk H c k.1,∀z∈wS q,d k z:=by
  by_cases h:k.1.1∈T
  ·let i:T:=⟨k.1.1,h⟩;have⟨c,Q,q,E⟩:=IG n (p i).reverse k.1.2 (l (U i));refine⟨c,Q,q.reverse,λz M=>?_⟩
   simpa[d,h,i] using E z (by simpa using M)
  ·exact⟨k.1,(k.2.rl h).1,.nil,λz M=>by simpa[d,h] using M⟩
 choose c Q q hq using r
 let y:R:=⟨x,f (l P)⟩;have⟨k,K⟩:=D.Gx F c q Q (by
  intro i j ne;apply dr;intro z hi Y;have w (k:I) (h:k.1.1∈T) (mem:d k z):z.1∈Rf G B T:=
   AQ U X Ae cut ⟨_,h⟩ (by simpa[d,h] using mem)
  by_cases a:i.1.1∈T<;>by_cases b:j.1.1∈T
  ·exact dm (Ae (
    λe=>ne (sEx (sEx (cArg (λt:T=>t.1) e)))))
    (by simpa[d,a] using hq i z hi) (by simpa[d,b] using hq j z Y)
  ·grind
  ·grind
  ·grind) ⟨y,l P⟩;by_cases h:k.1.1∈T
 ·let i:T:=⟨_,h⟩;have m:x∈wS (p i):=by simpa[d,h,i,y] using hq k y K
  rw[←(p i).ct] at m;exact⟨i,((lCs.1 m).rr (λht=>(clean i).1 x ht P)).symm⟩
 ·grind
lemma JV {C T U D:sT V}
 (j:U⊆C) (d:Rf G B C⊆Rf G B T)
 (m:Rf G B T∩(Rf G B C \C)ᶜ⊆D) (o:D⊆Rf G B T)
 (l:FW (G.ind (Rf G B C \C)ᶜ) (preV val C) (preV val B)):
 FW (G.ind D) (preV val U) (preV val T):=by
 let Q:=(Rf G B C \C)ᶜ;let S:=Rf (G.ind Q) (preV val B) (preV val T);let R:sT D:=preV val Q;have c (v:Q):v∈S↔v.1∈Rf G B T:=
  DY (λ_ h=>d h.1) v
 have f:=l.Cc (λv q=>(c v).2 (d (Ac q)));let e:R ≃ S:={
  toFun:=λz=>⟨⟨_,z.2⟩,(c _).2 (o z.1.2)⟩
  invFun:=λz=>⟨⟨z.1.1,m ⟨(c _).1 z.2,z.1.2⟩⟩,z.1.2⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }
 apply JS (C:=preV val C) (R:=R)
  (λ_ r=>j r) (λ_ hc h=>h.2 hc) _ (f.Av ⟨e,Iff.rfl⟩)
 intro u r p v adj q;apply r;refine⟨?_,p⟩;intro b hb w;have⟨z,s,k⟩:=q.1 b hb (.cons adj.symm w);exact⟨z,(lCs.1 s).rl (λeq=>q.2 (eq▸k)),k⟩
end
namespace CardRed
section
open Set Cardinal
lemma HL.Iw {T:sT V}
  {S:sT A} {κ:Bl} (h:HL G A B S κ)
  (c:Rf G B (h.boundary∪BM h.path h.batch)⊆Rf G B T):
  let X:=BM h.path h.batch;let H:=G.ind Xᶜ;let C:=val ⁻¹' h.boundary;let j:=preV val B;let k:=preV val T;let U:sT ↥(Xᶜ):={z | ∃a∉h.batch,h.Aa a=z.1}
  ∀F⊆Rf H j k,
   let D:=(Rf H j k \(Rf H j C \C))∪F
   FW (H.ind D) (preV val U) (preV val k):=by
 intro X H C j k U F i D;apply JV (C:=C) (B:=j) _ _ _ _ h.free
 ·rintro z ⟨a,out,eq⟩;exact eqSub (motive:=λv=>v∈h.boundary) eq (h.Cp a out)
 ·intro z m;apply(DY (λ_ hx=>c (Ac (oIr hx))) z).2;apply c;intro b hb w;by_cases l:∃v∈wS w,v∈X
  ·grind
  ·have⟨v,g,f⟩:=(DP z).2 m b hb w (λv g hx=>l ⟨v,g,hx⟩)
   exact⟨v,g,oIl f⟩
 ·exact λ_ g=>oIl g
 ·exact λ_ g=>g.elim lef (λhF=>i hF)
lemma Gz {a b u v:V}
 (p:wk G a b) (q:wk G u v) {l:List V} (eq:wS q=wS p ++ l)
 {d:G.Dart} (h:d∈q.darts) (c:d.snd∉l):d∈p.darts:=by
 apply Walk.mf.2;have inf:=Walk.mf.1 h;rw[eq] at inf;rcases List.infix_append_iff_ne_nil.1 inf with yes|no|⟨f,g,_,ng,split,_,pre⟩
 ·exact yes
 ·exact(c (no.sublist.subset (by simp))).elim
 ·have i:[d.snd] <:+ g:=by
   exact List.suffix_of_suffix_length_le (split▸(show [d.snd] <:+ [d.fst,d.snd] from⟨[d.fst],rfl⟩)) (List.suffix_append ..) (by
    cases g<;>simp_all)
  exact(c (pre.sublist.subset (i.sublist.subset (by simp)))).elim
inductive Bf (X Y U E:Type) where
 | source (x:X)
 | sink (y:Y)
 | bare (v:U)
 | AD (e:E)
namespace Bf
variable {X Y U E:Type}
def BP (b:X->sT V) (a:U->V) (edge:E->G.Dart):
  Bf X Y U E->sT V
 | .source x=>b x
 | .sink _=>∅
 | .bare u=>{a u}
 | .AD e=>{(edge e).fst}
def Az (b:Y->V) (a:U->V) (edge:E->G.Dart):
  Bf X Y U E->sT V
 | .source _=>∅
 | .sink y=>{b y}
 | .bare u=>{a u}
 | .AD e=>{(edge e).snd}
def Ev (b:X->sT V) (c:Y->V) (a:U->V) (edge:E->G.Dart)
  (p q:Bf X Y U E):Prop:=
 ∃u∈BP b a edge p,∃v∈Az c a edge q,u=v\/G.Adj u v
lemma JA {α:Type}[LinOrd α] (B:sT V) (T:α->sT V)
 (F:mT λi=>Rf G B (T i)) (k:X->α) (A:Y->α)
 (g:X->sT V) (h:Y->V) (c:U->V) (j:E->G.Dart)
 (s:∀x,g x⊆Rf G B (T (k x)) \T (k x))
 (H:∀y,h y∉Rf G B (T (A y)))
 (o:∀i u,c u∉T i)
 (I:∀i e,(j e).snd∈Rf G B (T i)->(j e).fst∈Rf G B (T i) \T i)
 (P:UG (Bf X Y U E)) {x:X} {y:Y} (p:wk P (.source x) (.sink y))
 (O:Fw (Ev g h c j) p):A y< k x:=by
 let i:=k x;let R:=Rf G B (T i);let m:Bf X Y U E->Prop
  | .source a=>g a⊆R \T i
  | .sink b=>h b∈R
  | .bare u=>c u∈R \T i
  | .AD e=>(j e).fst∈R \T i
 have r (a b) (ha:m a) (step:Ev g h c j a b):m b:=by
  have⟨u,K,v,J,D⟩:=step;have n:u∈R \T i:=by
   cases a with
   | source a=>exact ha K
   | sink _=>exact K.elim
   | bare _=>exact(sSg.1 K).symm▸ha
   | AD _=>exact(sSg.1 K).symm▸ha
  have C:v∈R:=by
   rcases D with rfl|adj
   ·exact n.1
   intro z M q;have⟨t,N,L⟩:=n.1 z M (.cons adj q);exact⟨t,(lCs.1 N).rl (λeq=>n.2 (eq▸L)),L⟩
  cases b with
  | source _=>exact J.elim
  | sink y=>exact show h y∈R from sSg.1 J▸C
  | bare u=>exact⟨sSg.1 J▸C,o i u⟩
  | AD e=>exact I i e (sSg.1 J▸C)
 have l {a b} (w:wk P a b) (ha:m a)
   (f:Fw (Ev g h c j) w):m b:=by
  induction w with
  | nil=>exact ha
  | @cons u v z adj w ih=>
   exact ih (r u v ha (f _ (jbc ..))) (λd hd=>f d (lCm _ hd))
 exact ltNotGe λle=>H y (F le (l p (s x) O))
end Bf
end
section
open Set Cardinal Order
lemma IR {α I J:Type}[LinOrd α]
 [WfLT α] [RegOrder α] (v:az0< cof α) (p:#I<=cof α)
 (b:I->sT α) (o:∀i,Stat (b i))
 (d:∀i,b i->fT J)
 (x:∀i j,{a:b i|j∈d i a}.Countable):
 ∃z:∀i,b i,Pw λi j=>Dj (d i (z i)) (d j (z j)):=by
 have⟨w,B,s⟩:=eOETL I;let:=w;let:=B;let e (i:I) (f:∀j,j< i->b j):=⋃ j:Iio i,(d j.1 (f j.1 j.2):sT J);have m i f:#(e i f)< cof α:=Gi v ((mk_Iio_lt i s).trans_le p) _;have z (i:I) (D:sT J) (small:#D< cof α):
   ∃a:b i,∀j∈d i a,j∉D:=by
  by_contra! t
  let K:=max az0 (#D);have r:K< cof α:=mL v small;have y:(univ:sT (b i))⊆⋃ j:D,{a|j.1∈d i a}:=by
   intro a _;have⟨j,A,E⟩:=t a;exact sUn.2 ⟨⟨j,E⟩,A⟩
  exact r.not_ge ((FC (o i)).trans (by simpa using ((cardSub y).trans (Ce (κ:=K) (leMaxL ..)
   (leMaxR ..) _ (λj=>(cardCount.2 (x i j.1)).trans (leMaxL ..))))))
 choose n rule using z
 let g (i:I) (f:∀j,j< i->b j):=n i (e i f) (m i f);let c:=wfLt.fix (C:=λi=>↥(b i)) g
 have q (i:I) (j:J) (h:j∈d i (c i)):j∉e i (λk _=>c k):=by
  let l:=λk (_:k< i)=>c k
  have eq:=wfLt.fix_eq g i;grind (splits := 3)
 have u (i j:I) (lt:i< j):=
  fDj.2 λ_ hi A=>q j _ A (sUn.2 ⟨⟨i,lt⟩,hi⟩)
 exact⟨c,λ{i j} ne=>(lOGON ne).elim (u i j) (λlt=>(u j i lt).symm)⟩
lemma HL.Io {T:sT V}
 {S:sT A} {κ:Bl} (h:HL G A B S κ) (big:az0<=κ)
 (P:∀ν,az0<=ν->ν<=κ->Af ν)
 (I:Rf G B (h.boundary∪BM h.path h.batch)⊆Rf G B T)
 (trim:T=Es G B T) (b:A->V) (w:∀a:A,wk G a.1 (b a))
 (N:∀a,(w a).IsPath)
 (M:(Br w))
 (O:∀a,b a∈T->∀z∈wS (w a),z∈Rf G B T)
 (s:#({a:A|b a∉T}:sT A)<=κ):
 ∃(g:HL G A B S κ) (R:sT V),
  (∀a∈g.batch,g.Aa a∈T)/\Dj R (BM g.path g.batch)/\(∀a∉g.batch,g.Aa a∈R)/\(∀a z,z∈wS (g.path a)->z∈R->z=g.Aa a)/\
  (∀a z,z∈wS (g.path a)->z∈Rf G B T)/\R⊆Rf G B T/\Lk (G.ind R) (val ⁻¹' (g.Aa '' g.batchᶜ)) (preV val T):=by
 have⟨g,E,_,bc,xc,sm,inc,q,eq,n⟩:=(show ∃(i:HL G A B S κ) (E:sT A),i.batch=h.batch/\i.boundary=h.boundary/\BM i.path i.batch=BM h.path h.batch/\
    #E<=κ/\i.batch⊆E/\∃q:∀a:↥(Eᶜ),wk G (i.Aa a.1) (b a.1),
     (∀a,b a.1∈T/\(i.path a.1).append (q a)=w a.1)/\∀a j z,z∈wS (q a)->z∈wS (i.path j)->j=a.1/\z=i.Aa j from by
   have⟨i,batch,boundary,c,E,o,p,s,g⟩:=h.Iy big I trim b w N M s
   choose q eq using λa:↥(Eᶜ)=>(s a.1 a.2).2
   have k (a:↥(Eᶜ)) {z} (u:z∈wS (q a)):=
    eq a▸(wApp ..).2 (oIr u)
   have n (a:↥(Eᶜ)) {z} (u:z∈wS (i.path a.1)):=
    eq a▸(wApp ..).2 (oIl u)
   refine⟨i,E,batch,boundary,c,o,p,q,λa=>⟨(s _ a.2).1,eq a⟩,?_⟩
   intro a j z t v;have x:j=a.1:=by
    by_contra ne
    by_cases y:j∈E
    ·exact dm (g j y a.1 a.2) v (k a t)
    ·exact dm (M ne) (n ⟨j,y⟩ v) (k a t)
   subst j;refine⟨rfl,?_⟩;rw[←(q a).ct] at t;apply(lCs.1 t).rr;have nd:=(N a.1).nd;rw[←eq a,wAppend] at nd;exact jat nd v);let X:=BM g.path g.batch;have l:Rf G B (g.boundary∪X)⊆Rf G B T:=by simpa[X,bc,xc] using I
 have c:X⊆Rf G B T:=λ_ hx=>l (Ac (oIr hx))
 let H:=G.ind Xᶜ;let C:sT ↥(Xᶜ):=val ⁻¹' g.boundary;let B':sT ↥(Xᶜ):=preV val B;let F:sT ↥(Xᶜ):={z | ∃i,z.1∈wS (q i)};have sub (i:↥(Eᶜ)) {z} (hz:z∈wS (q i)):z∈wS (w i.1):=
  (eq i).2▸(wApp ..).2 (oIr hz)
 have W:F⊆Rf H B' (preV val T):=by
  rintro z ⟨i,hit⟩;exact(DY c z).2 (O i.1 (eq i).1 _ (sub i hit))
 let D:=(Rf H B' (preV val T) \(Rf H B' C \C))∪F;let R:sT V:={z | ∃hz:z∉X,(⟨z,hz⟩:↥(Xᶜ))∈D};let L:sT R:=preV val (g.Aa '' g.batchᶜ);let iso:G.ind R ≃g H.ind D:=⟨({
  toFun:=λz=>⟨_,z.2.cs⟩
  invFun:=λz=>⟨_,_,z.2⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }),Iff.rfl⟩;have o (i:↥(Eᶜ)) (z) (hit:z∈wS (q i)):z∈R:=by
  exact⟨(by
   rintro ins;have⟨a,ha⟩:=sUn.1 ins;exact i.2 ((n i a.1 z hit ha).1▸inc a.2)),oIr ⟨i,hit⟩⟩
 choose J out Aa using λu:L=>u.2
 let Q:={u:L|J u∈E};let d:=L \(val '' Q);let u (x:d):L:=⟨x.1,x.2.1⟩;let i (x:d):↥(Eᶜ):=⟨_,λh=>x.2.2 ⟨u x,h,rfl⟩⟩
 let path (x:d):=
  ((q (i x)).ind R (o _)).copy (sEx (Aa _)) rfl
 have mem (x:d) {z:R} (hit:z∈wS (path x)):=
  sub _ (Ah (wCopy ..▸hit))
 refine⟨g,R,?_,dr (λz hz=>hz.choose),?_,?_,?_,?_,
  P _ (leMaxL ..) (max_le big (by
   let f (u:Q):E:=⟨_,u.2⟩;have inj:iJ f:=by
    intro u v ee;exact sEx (sEx (sEx
     ((Aa u.1).symm.trans ((cArg g.Aa (cArg (λi:E=>i.1) ee)).trans (Aa v.1)))))
   exact(cardInj inj).trans sm)) R _ L _ ((g.Iw l F W).Av iso) Q rfl (by
   refine⟨ λ(x:d)=>⟨_,o _ _ (q (i x)).em⟩,path,λx=>(eq (i x)).1,λ{x y} ne=>dr λz hx hy=>?_⟩
   exact dm (M (λr=>
    ne (sEx (sEx ((Aa (u x)).symm.trans ((cArg g.Aa r).trans (Aa _)))))))
    (mem x hx) (mem y hy))⟩
 ·intro a ha;have⟨t,ht,hT⟩:=c (sUn.2 ⟨⟨a,ha⟩,(g.path a).em⟩) _ (g.done a ha) .nil;exact lSg.1 ht▸hT
 ·intro a ha;have hX:=g.GV ha (g.path a).em;exact⟨hX,oIl ⟨(DY c ⟨_,hX⟩).2 (l (Ac (oIl (g.Cp a ha)))),λbad=>bad.2 (g.Cp a ha)⟩⟩
 ·rintro a z hz ⟨outX,core|⟨j,hj⟩⟩
  ·have K:=g.clean a (λh=>outX (sUn.2 ⟨⟨a,h⟩,hz⟩)) z hz;exact K.2 (jab λhn=>core.2 ⟨(DP ⟨z,outX⟩).1 K.1,hn⟩)
  ·exact(n j a z hj hz).2
 ·intro a z hz;by_cases ha:a∈g.batch
  ·exact c (sUn.2 ⟨⟨a,ha⟩,hz⟩)
  apply l;intro b hb p;by_cases m:∃x∈wS p,x∈X
  ·grind
  have⟨x,hx,mem⟩:=(g.clean a ha z hz).1 b hb p (λx hx h=>m ⟨x,hx,h⟩)
  exact⟨x,hx,oIl mem⟩
 ·rintro z ⟨k,hz⟩;exact(DY c ⟨z,k⟩).1 (hz.elim lef (λh=>W h))
lemma HL.Ic {T:sT V}
 {S:sT A} {κ:Bl} (h:HL G A B S κ) (O:az0<=κ)
 (y:∀ν,az0<=ν->ν<=κ->Af ν)
 (M:Rf G B (h.boundary∪BM h.path h.batch)⊆Rf G B T)
 (P:T=Es G B T) (b:A->V) (w:∀a:A,wk G a.1 (b a))
 (n:∀a,(w a).IsPath)
 (x:(Pw λi j=>Dj {z|z∈wS (w i)} {z|z∈wS (w j)}))
 (o:∀a,b a∈T->∀z∈wS (w a),z∈Rf G B T)
 (l:#({a:A|b a∉T}:sT A)<=κ):
 ∃(E:sT A) (d:A->V) (p:∀a,wk G a.1 (d a)),
  #E<=κ/\(∀a,d a∈T/\(a∈S->d a∈B)/\(p a).IsPath)/\(Pw λi j=>Dj {z|z∈wS (p i)} {z|z∈wS (p j)})/\
  (∀a z,z∈wS (p a)->z∈Rf G B T)/\∀a∉E,wS (p a)=wS (w a):=by
 have⟨g,R,done,N,Q,Y,ins,W,c,r,hc,hr⟩:=
  h.Io O y M P b w n x o l
 let L:sT R:=val ⁻¹' (g.Aa '' g.batchᶜ);let f (a:A) (ha:a∉g.batch):L:=⟨⟨g.Aa a,Q a ha⟩,a,ha,rfl⟩;have Z {a j:A} {ha hj} (e:f a ha=f j hj):a=j:=by
  by_contra ne
  exact dm (g.Ae ne) (g.path a).em
   (eqSub (motive:=λz=>z∈wS (g.path j)) (cArg (λi:L=>i.1.1) e).symm (g.path j).em)
 let k (a:A):(z:V) × wk G a.1 z:=if ha:a∈g.batch then ⟨g.Aa a,g.path a⟩
  else ⟨_,(g.path a).append ((r (f a ha)).map (indEmb R).toHom)⟩
 let s (a:A) (z:V):=∃ha:a∉g.batch,∃u∈wS (r (f a ha)),(u:R).1=z;have m (a:A) {z} (hz:z∈wS (k a).2):z∈wS (g.path a)\/s a z:=by
  by_cases ha:a∈g.batch
  ·grind (splits := 3)
  ·let ext:=(r (f a ha)).map (indEmb R).toHom;have eq:k a=⟨_,(g.path a).append ext⟩:=dN ha;rw[eq] at hz;rcases(wApp ..).1 hz with h|h
   ·exact oIl h
   ·have U:wS ext=(wS (r _)).map val:=wMap ..;exact oIr ⟨ha,lm (U▸h)⟩
 have t {a j:A} (ne:a≠j) {z} (ha:z∈wS (g.path a)):¬s j z:=by
  rintro⟨hj,u,hu,rfl⟩;have C:a∉g.batch:=λh=>dm N u.2
   (sUn.2 ⟨⟨a,h⟩,ha⟩)
  exact dm (hr (show f a C≠f j hj from λe=>ne (@Z a j C hj e))) (r (f a C)).sm
   (eqSub (motive:=λv=>v∈wS (r _)) (sEx (Y a u.1 ha u.2).symm).symm hu)
 have dis:Pw λi j=>Dj {z|z∈wS (k i).2} {z|z∈wS (k j).2}:=by
  intro i j ne;apply dr;intro z hi hj;rcases m i hi with pi|qi<;>rcases m j hj with pj|qj
  ·exact dm (g.Ae ne) pi pj
  ·exact t ne pi qj
  ·exact t ne.symm pj qi
  ·obtain⟨oi,u,hu,rfl⟩:=qi;have⟨oj,v,hv,eq⟩:=qj;exact dm (hr (λe=>ne (@Z i j oi oj e))) hu
    (sEx eq▸hv)
 let H (a:A) (v:V):=v∈T/\(a∈S->v∈B);have⟨D,d,p,inc,K,I,q,sub,F⟩:=IK O (S∪{a:A|b a∉T}) (CF O ((cardSub h.contains).trans h.small) l) H _
  _ (λ(a:A)=>by
   by_cases ha:a∈g.batch
   ·have eq:k a=⟨_,g.path a⟩:=dP ha;rw[eq];exact⟨done a ha,λ_=>g.done a ha⟩
   ·have eq:k a=⟨_,(g.path a).append ((r (f a ha)).map (indEmb R).toHom)⟩:=
     dN ha
    rw[eq];exact⟨hc _,λhs=>(ha (g.contains hs)).elim⟩) dis b w (λa ha=>⟨⟨jab (λhn=>ha (oIr hn)),
   λhs=>(ha (oIl hs)).elim⟩,n a⟩) x
 refine⟨D,d,p,K,λa=>⟨(I a).1.1,(I a).1.2,(I a).2⟩,q,?_,F⟩
 intro a z hz;by_cases ha:a∈D
 ·rcases m a (sub a ha hz) with old|⟨_,u,_,rfl⟩
  ·exact ins a z old
  ·exact W u.2
 ·exact o a (jab λno=>ha (inc (oIr no))) z ((F a ha)▸hz)
def Aq {P:Type} (a:sT P) (inner:P->sT V) (H:sT P):Prop:=
 H⊆a/\H.PairwiseDisjoint inner
lemma KT {P:Type} (a:sT P) (b:P->sT V)
 (κ:Bl):
 ∃K:sT P,Aq a b K/\#K<=κ/\∀μ≤ κ,∃H⊆K,
  Aq a b H/\#H<=μ/\(Maximal (Aq a b) H\/(#H=μ/\∃W,Aq a b W/\#W=succ μ)):=by
 have⟨M,o⟩:=zorn_subset {H|Aq a b H} (λc sub chain=>
  ⟨⋃₀ c,⟨sUnion_subset (λi hi=>(sub hi).1),
   (chain.pairwiseDisjoint_sUnion b).2 (λi hi=>(sub hi).2)⟩,
   λ_ hi=>sM hi⟩)
 have f:=o.1;have d {H:sT P} (h:H⊆M):Aq a b H:=
  ⟨h.trans f.1,f.2.subset h⟩
 have⟨K,n,m⟩:=lMIES.1 (min_le_left (#M) κ);let e:=if #M<=κ then M else K;have g:e⊆M:=by by_cases h:#M<=κ<;>simp[e,h,n]
 have j:#e=min (#M) κ:=by
  grind (splits := 4)
 refine⟨e,d g,j.le.trans (min_le_right ..),λμ small=>?_⟩
 by_cases k:#M<=μ
 ·exact⟨M,by simp[e,k.trans small],f,k,oIl o⟩
 have lt:=ltNotGe k;have⟨H,p,eq⟩:=lMIES.1 (j▸le_min lt.le small);have⟨W,q,l⟩:=lMIES.1 (succ_le_of_lt lt);exact⟨H,p,d (p.trans g),eq.le,oIr ⟨eq,W,d q,l⟩⟩
lemma Aq.avoid {P:Type}{a:sT P}{b:P->sT V}
 {H:sT P} (h:Aq a b H) (c:sT V) (d:#c<#H):
 ∃p∈H,Dj (b p) c:=by
 by_contra! k
 choose v ins taken using λp:H=>Set.not_disjoint_iff.1 (k p.1 p.2)
 let f (p:H):c:=⟨v p,taken p⟩;have l:iJ f:=by
  intro i j eq
  by_contra ne
  exact dm (h.2 i.2 j.2 (λe=>ne (sEx e)))
   (ins i) (eqSub (motive:=λz=>z∈b j.1) (cArg (λz:c=>z.1) eq).symm (ins j))
 exact d.not_ge (cardInj l)
def Ad {I:Type} [LinOrd I] (T:I->sT V):sT V:=
 {z | ∃i,∀j≥i,z∈T j}
lemma GX {I:Type}[LinOrd I]
 (T:I->sT V) (d:mT λi=>Rf G B (T i)) (i:I):
 Rf G B (T i)⊆Rf G B (Ad T):=by
 intro x m b hb p;have a:x∈Rf G B (⋃ j,T j):=λc h q=>by
  have⟨v,g,f⟩:=m c h q;exact⟨v,g,sUn.2 ⟨i,f⟩⟩
 have⟨v,g,e,c,h,q,only⟩:=Dd a b hb p;have⟨j,n⟩:=sUn.1 e;refine⟨v,g,j,λk le=>?_⟩
 have⟨z,l,f⟩:=d le (Ac n) c h q;exact only z l (sUn.2 ⟨k,f⟩)▸f
structure Ladder {I:Type} [LinOrd I] (G:UG V) (A B:sT V)
  (y:I->V) where
 T:I->sT V
 s:∀i,T i->V
 p:∀i (k:T i),wk G (s i k) k.1
 wave:∀i,WE G (A∪y '' Iio i) B (T i)
 trim:∀i,T i=Es G B (T i)
 mono:mT λi=>Rf G B (T i)
 src:∀i k,s i k∈A∪y '' Iio i
 simple:∀i k,(p i k).IsPath
 Ae:∀i,Pw λj k=>Dj {z|z∈wS (p i j)} {z|z∈wS (p i k)}
 agree:∀i j,i<=j->∀z (h:z∈T i) (a:z∈T j),(wS (p i ⟨z,h⟩))=(wS (p j ⟨z,a⟩))
 Cz:∀i j,i<=j->∀k,(∀z∈wS (p j k),z∉Rf G B (T i))\/∃t l,(wS (p j k))=(wS (p i t)) ++ l/\∀z∈l,z∉Rf G B (T i)
namespace Ladder
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y)
def track (u:V):sT V:={z | ∃i k,L.s i k=u/\z∈wS (L.p i k)}
lemma AL (i) (k:L.T i):L.s i k∈Rf G B (L.T i):=
 (L.wave i).AC (L.src i k)
lemma BJ (i) (k:L.T i) {z} (a:z∈wS (L.p i k)):
  z∈Rf G B (L.T i):=
 AQ (L.AL i) (L.simple i) (L.Ae i) (λ_ h _ hb q _=>h _ hb q) k a
lemma edgeBelow {i j:I} (k:L.T j) {d:G.Dart} (b:d∈(L.p j k).darts) (o:d.snd∈Rf G B (L.T i)):
 d.fst∈Rf G B (L.T i) \L.T i:=by
 have e (n:I) (t:L.T n) (C:d∈(L.p n t).darts):d.fst∈Rf G B (L.T n) \L.T n:=by
  have mem:=(L.p n t).fm C;refine⟨AQ (L.AL n) (L.simple n) (L.Ae n) (λ_ h _ hb q _=>h _ hb q) t mem,?_⟩
  intro A;exact jat (by simpa using(L.simple n t).nd) ((L.p n t).map_fst_darts▸lr ⟨d,C,rfl⟩) (lSg.2 (cArg val (jab λne=>dm (L.Ae n ne)
   (L.p n ⟨_,A⟩).em mem)))
 rcases lT i j with le|le
 ·have⟨t,l,eq,D⟩:=(L.Cz i j le k).rl
   (λw=>w _ ((L.p j k).sn b) o)
  exact e i t (Gz _ _ eq b (λh=>D _ h o))
 ·have A:=L.trim i;have v:Rf G B (L.T j)⊆Rf G B (Es G B (L.T i)):=A▸L.mono le;have x:=Eg v (e j k b);rwa [←A] at x
lemma Bm {i j}{t:L.T i}{k:L.T j}{l:List V}
 (eq:wS (L.p j k)=wS (L.p i t) ++ l):L.s j k=L.s i t:=by
 rw[←(L.p j k).ct,←(L.p i t).ct,List.cons_append] at eq;exact(List.cons.inj eq).1
lemma Em {i j} (le:i<=j) {t:L.T i}{k:L.T j}{z}
 (hi:z∈wS (L.p i t)) (e:z∈wS (L.p j k)):
 ∃l,wS (L.p j k)=wS (L.p i t) ++ l:=by
 have d:=L.BJ i t hi;have⟨u,l,eq,f⟩:=(L.Cz i j le k).rl (λb=>b z e d)
 exact⟨l,(jab λne=>dm (L.Ae i ne) ((lAp.1 (eq▸e)).rr (λhl=>f z hl d)) hi)▸eq⟩
lemma De:Pw λu v=>Dj (L.track u) (L.track v):=by
 intro u v ne;apply dr;rintro z ⟨i,t,rfl,hi⟩ ⟨j,k,rfl,hj⟩;rcases lT i j with le|le
 ·have⟨_,eq⟩:=L.Em le hi hj;exact ne (L.Bm eq).symm
 ·have⟨_,eq⟩:=L.Em le hj hi;exact ne (L.Bm eq)
lemma FD (u:V):(L.track u).Countable:=by
 let e:={t:(i:I) × L.T i // L.s t.1 t.2=u};let c (t:e):=wS (L.p t.1.1 t.1.2);have d (a b:e) (le:a.1.1<=b.1.1):∃l,c b=c a ++ l:=by
  apply L.Em le (L.p _ a.1.2).sm;exact(a.2.trans b.2.symm).symm▸(L.p _ b.1.2).sm
 have g (a b:e) (m:(c a).length=(c b).length):c a=c b:=by
  have j (x w:e) (le:x.1.1<=w.1.1) (eq:(c x).length=(c w).length):
    c x=c w:=by
   have⟨l,h⟩:=d x w le;rw[h,List.length_append] at eq;grind (splits := 3)
  grind (splits := 3)
 let length (t:e):=(c t).length;have eq (n:ran length):length n.2.choose=n.1:=n.2.cs;apply(countable_iUnion (λn:ran length=>(c n.2.choose).fs.countable)).mono
 rintro z ⟨i,k,src,hz⟩;let t:e:=⟨⟨i,k⟩,src⟩;let n:ran length:=⟨_,t,rfl⟩;exact sUn.2 ⟨n,g t _ (eq n).symm▸hz⟩
lemma El {u:V}{i j:I} (le:i<=j) (c:u∈Rf G B (L.T i))
 (a:u∉ran (L.s i)):u∉ran (L.s j):=by
 rintro⟨k,rfl⟩;have⟨t,l,eq,_⟩:=(L.Cz i j le k).rl (λb=>b _ (L.p j k).sm c)
 exact a ⟨t,(L.Bm eq).symm⟩
end Ladder
lemma GZ {K:sT V}
 (f:FW G A B) (g:A⊆Rf G B K) (s:K->V) (p:∀k,wk G (s k) k.1)
 (src:∀k,s k∈A) (d:∀k,(p k).IsPath)
 (c:(Br p)):
 A⊆ran s:=by
 choose x hx mem last using λk:K=>Ft (S:=A) (p k) (d k)
  ⟨_,(p k).sm,src k⟩
 let q (k:K):=(p k).dropUntil (x k) (mem k);have b:=f.Gx g x q hx (λ{k t} ne=>
  dr λ_ h h'=>dm (c ne) ((p k).ds _ h) ((p t).ds _ h'))
 have eq (k:K):s k=x k:=by
  have⟨t,i⟩:=b ⟨_,src k⟩;have e:=jab λne=>dm (c ne) ((p t).ds _ i) (p k).sm
  subst t;exact last k _ i (src k)
 intro a ha;have⟨k,h⟩:=b ⟨a,ha⟩;exact⟨k,(eq k).trans (last k a h ha).symm⟩
namespace Ladder
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y)
lemma EB [OrderBot I] (a:FW G A B):A⊆ran (L.s ⊥):=by
 apply GZ a (sL.trans (L.wave ⊥).AC)
  (L.s ⊥) (L.p ⊥) _ (L.simple ⊥) (L.Ae ⊥)
 intro k;exact(L.src ⊥ k).elim id (by rintro⟨j,h,_⟩;exact(not_lt_bot h).elim)
lemma Bj {u:V} (b:u∈A) {i:I} (a:u∉ran (L.s i)):
 L.track u⊆Rf G B (L.T i) \L.T i:=by
 rintro z ⟨j,k,eq,hz⟩;by_cases le:j<=i
 ·refine⟨L.mono le (L.BJ j k hz),λht=>?_⟩
  let t:L.T i:=⟨z,ht⟩
  have⟨_,p⟩:=L.Em le hz (L.p i t).em
  exact a ⟨t,(L.Bm p).trans eq⟩
 ·exact(L.El (le_of_not_ge le) ((L.wave i).AC (oIl b)) a ⟨k,eq⟩).elim
end Ladder
end
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y)
def fresh:sT I:={j|y j∉Rf G B (L.T j)/\∃i,y j∈ran (L.s i)}
lemma GE:Set.InjOn y L.fresh:=by
 intro j c k b eq;have a {t v:I} (lt:t< v):=
  (L.wave v).AC (oIr ⟨t,lt,rfl⟩)
 exact lA (leNotGt λlt=>c.1 (eq.symm▸a lt))
  (leNotGt λlt=>b.1 (eq▸a lt))
lemma GY [WfLT I]{i} (k:L.T i):
 L.s i k∈A\/∃j∈L.fresh,j< i/\y j=L.s i k:=by
 by_cases h:L.s i k∈A
 ·exact oIl h
 have⟨b,hb,f⟩:=(L.src i k).rl h;let F:={j|y j=L.s i k};let j:=wfLt.min F ⟨b,f⟩;have c:=wfLt.min_mem F ⟨b,f⟩;have lt:=(leNotGt (wfLt.not_lt_min F f)).trans_lt hb;refine oIr ⟨j,⟨?_,i,k,c.symm⟩,lt,c⟩;intro g;have⟨t,l,eq,_⟩:=(L.Cz j i lt.le k).rl
  (λa=>a _ (L.p i k).sm (c▸g))
 have e:=L.Bm eq;have⟨d,m,o⟩:=(L.src j t).rl (λha=>h (e▸ha))
 exact wfLt.not_lt_min F (o.trans e.symm) m
variable {Ψ:sT I} (a:Ψ->A) (exd:sT A)
def DT:sT V:=Rf G B (Ad L.T) \{z | ∃u,z∈L.track u}
def BE:sT G.Dart:=
 {d | ∃i k,L.s i k∉val '' exd/\d∈(L.p i k).darts}
abbrev Si (p:sT I):=Bf p L.fresh L.DT (L.BE exd)
def step:L.Si exd Ψ->L.Si exd Ψ->Prop:=
 Bf.Ev (λl=>L.track (a l).1) (λj=>y j.1) val val
def starts (i:I):sT (L.Si exd Ψ):={v | ∃l:Ψ,l.1=i/\v=.source l}
lemma Cn (d:∀l:Ψ,(a l).1∉ran (L.s l.1))
  (n:UG (L.Si exd Ψ)) {l:Ψ} {j:L.fresh} (p:wk n (.source l) (.sink j))
  (m:Fw (L.step a exd) p):j.1< l.1:=by
 have b (i) (u:L.DT) (h:u.1∈L.T i):False:=
  u.2.2 ⟨_,i,⟨u.1,h⟩,rfl,(L.p i ⟨u.1,h⟩).em⟩
 have c (i) (e:L.BE exd) (f:e.1.snd∈Rf G B (L.T i)):
   e.1.fst∈Rf G B (L.T i) \L.T i:=by
  have⟨j,k,_,g⟩:=e.2;exact L.edgeBelow k g f
 exact Bf.JA B L.T L.mono val val _
  _ val val (λt=>L.Bj (a t).2 (d t))
  (λt=>t.2.1) b c n p m
lemma HM [WfLT I][RegOrder I] (A:az0< cof I)
  (o:∀l:Ψ,(a l).1∉ran (L.s l.1)):
  let M:UG (L.Si exd Ψ):=⊤
  ∃S:sT (L.Si exd Ψ),
   (∀(l:Ψ) (j:L.fresh) (p:wk M (.source l) (.sink j)),Fw (L.step a exd) p->∃z∈wS p,z∈S)/\¬CB M (L.step a exd) (L.starts (Ψ:=Ψ) exd) S/\
   ¬Stat {i | ∃l:Ψ,l.1=i/\Bf.source l∈S}/\#(S \⋃ i,L.starts (Ψ:=Ψ) exd i:sT (L.Si exd Ψ))<=cof I/\∀c∈S,c∉⋃ i,L.starts (Ψ:=Ψ) exd i->∃J:sT I,Stat J/\
    ∃(f:J->Ψ) (p:∀j,wk M (.source (f j)) c),
    (∀j,(f j).1=j.1/\(p j).IsPath/\Fw (L.step a exd) (p j)/\∀v∈wS (p j),v∈S->v=c)/\∀j k,j≠k->∀v∈wS (p j),v∈wS (p k)->v=c:=by
 let sink:L.fresh->L.Si exd Ψ:=Bf.sink;let d (v:ran sink):=v.2.choose;have r (i u) (G:u∈L.starts (Ψ:=Ψ) exd i) (v:ran sink) (p:wk (⊤) u v.1)
   (B:Fw (L.step a exd) p):(d v).1< i:=by
  rcases G with⟨l,rfl,rfl⟩;exact L.Cn a exd o (⊤) (p.copy rfl v.2.cs.symm) (by simpa[Fw,dC] using B)
 have⟨S,y,e,g,t⟩:=Jz A (⊤) _ (L.starts (Ψ:=Ψ) exd) _
  _ (λv w eq=>sEx (v.2.cs.symm.trans
   ((cArg sink (sEx eq)).trans w.2.cs))) r
 refine⟨S,λl j p B=>y l.1 _ ⟨l,rfl,rfl⟩ _ ⟨j,rfl⟩ p B,e,?_,
  g.trans_eq cardCof.symm,?_⟩
 ·intro m;let D:={i | ∃l:Ψ,l.1=i/\Bf.source l∈S}
  choose f eq hit using λi:D=>i.2
  let v (i:D):L.Si exd Ψ:=.source (f i);apply e;refine⟨D,m,v,v,λ_=>nil',λi=>⟨⟨f i,eq i,rfl⟩,hit i,by simp[Fw]⟩,?_⟩
  intro i j ne;apply dr;intro z hi H;have n:=(lSg.1 hi).symm.trans (lSg.1 H);grind (splits := 3)
 ·intro c K F;have⟨J,E,b,q,h,x⟩:=t c K F
  choose f eq src using λj=>(h j).1
  refine⟨J,E,f,λj=>(q j).copy (src j) rfl,λj=>⟨eq j,?_,?_,?_⟩,?_⟩
  ·exact(iC ..).2 (h j).2.1
  ·simpa[Fw,dC] using(h j).2.2.1
  ·simpa[wCopy] using(h j).2.2.2
  ·simpa[wCopy] using x
end Ladder
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I][WfLT I][RegOrder I]
variable {y:I->V} (L:Ladder G A B y)
def DC:Prop:=
 ∀D:sT I,Stat D->∀a:D->A,iJ a->¬∀i,(a i).1∉ran (L.s i.1)
lemma Bu (d:az0< cof I) (a:L.DC) (j:I):
 #({u:A|u.1∉ran (L.s j)}:sT A)< cof I:=by
 by_contra! b
 have c:#(Ici j)≤#({u:A|u.1∉ran (L.s j)}):=(mSL _).trans (cardCof.symm.le.trans b);have⟨f⟩:=(lD _ _).1 c;have:NE I:=⟨j⟩;exact a _ (IsClub.isStationary d.ne' (BW j)) (λi=>(f i).1)
  (val_injective.comp f.injective) (λi=>L.El i.2
   ((L.wave j).AC (oIl (f i).1.2)) (f i).2)
lemma GJ (g:az0< cof I) (c:L.DC) (i j:I):
 #({k:L.T i|L.s i k∉ran (L.s j)}:sT (L.T i))< cof I:=by
 let E:=val '' ({a:A|a.1∉ran (L.s j)})∪y '' Iio i;let f (k:{k:L.T i // L.s i k∉ran (L.s j)}):E:=
  ⟨L.s i k.1,(L.src i k.1).elim (λh=>oIl ⟨⟨_,h⟩,k.2,rfl⟩) oIr⟩
 apply(cardInj (f:=f) ?_).trans_lt ((mUL _ _).trans_lt (aLOL g.le
  (mIL.trans_lt (L.Bu g c j)) (mIL.trans_lt ((mk_Iio_lt i (ord_cardinalMk (α:=I))).trans_eq cardCof.symm))));intro k t h;apply sEx
 by_contra ne
 have e:L.s i k.1=L.s i t.1:=cArg val h;exact dm (L.Ae i ne) (L.p i k.1).sm
  (e.symm▸(L.p i t.1).sm)
def Cj (i:I) (u:V):Prop:=
 (∃j< i,u∈ran (L.s j))/\(∀j< i,∃k,j<=k/\k< i/\u∈ran (L.s k))/\u∉ran (L.s i)
omit [WfLT I] [RegOrder I] in
lemma BZ {i j:I} {u:V} (hi:L.Cj i u) (e:L.Cj j u):i=j:=by
 have a {b c:I} (hb:L.Cj b u) (h:L.Cj c u) (lt:b< c):False:=by
  have⟨d,g,t,l⟩:=hb.1;have⟨k,f,_,w⟩:=h.2.1 b lt;exact L.El f (L.mono g.le (l▸L.AL d t)) hb.2.2 w
 exact lA (leNotGt (a e hi)) (leNotGt (a hi e))
lemma AA (l:az0< cof I) (a:L.DC):
 ∃C:sT I,IsClub C/\∀i∈C,∀u:V,
  (∃j< i,u∈ran (L.s j))->(∀j< i,∃k,j<=k/\k< i/\u∈ran (L.s k))->u∈ran (L.s i):=by
 let D:={i | ∃u:A,L.Cj i u.1};let E:={i | ∃u∉A,L.Cj i u};have q:¬Stat D:=by
  intro p
  choose u hu using λi:D=>i.2
  exact a D p u (λi j eq=>sEx (L.BZ (hu i) (eq▸hu j))) (λi=>(hu i).2.2)
 have⟨C,r,avoid⟩:=not_isStationary_iff.1 q;have m:¬Stat E:=by
  choose u out hu using λi:E=>i.2
  have f (i:E):∃w< i.1,y w=u i:=by
   have⟨j,lt,t,eq⟩:=(hu i).1;have⟨w,c,e⟩:=(L.src j t).rl (λh=>out i (eq▸h))
   exact⟨w,c.trans lt,e.trans eq⟩
  choose w lt eq using f
  simpa using ww9 l val w (λi j e=>sEx
   (L.BZ (hu i) ((eq i).symm.trans ((cArg y e).trans (eq j))▸hu j))) lt
 have⟨v,o,b⟩:=not_isStationary_iff.1 m;refine⟨_,r.inter l.ne' o,λi hi u some often=>?_⟩
 by_contra g
 have d:L.Cj i u:=⟨some,often,g⟩;by_cases ha:u∈A
 ·exact dm avoid ⟨⟨u,ha⟩,d⟩ hi.1
 ·grind
end Ladder
section
open Set Relation
lemma Jk (G:UG V) (A K:sT V)
 (r:Bo V) (C:∀{x y},r x y->x=y\/G.Adj x y)
 (d:∀{u v w},r u v->r u w->v=w)
 (l:∀k∈K,∀v,¬r k v)
 (finite:∀k∈K,{v|Steps r v k}.Finite)
 (m:∀k∈K,∀v,Steps r v k->(∀t,¬r t v)->v∈A):
 ∃(s:K->V) (p:∀k,wk G (s k) k.1),(∀k,s k∈A/\(p k).IsPath/\∀z∈wS (p k),Steps r z k.1)/\Br p:=by
 have n (k:K):∃a∈A,Steps r a k.1:=by
  let D:={v|Steps r v k.1};have:Finite D:=(finite k.1 k.2).to_subtype
  by_contra! j
  have q (x:D):∃t,r t x.1:=by
   grind (splits := 4)
  choose g hp using q
  let f (x:D):D:=⟨g x,x.2.head (hp x)⟩;have F:iJ f:=λx y eq=>sEx
   (d (hp x) ((show g x=g y from cArg val eq).symm▸hp y))
  have⟨x,e⟩:=Finite.surjective_of_injective F (⟨k.1,.refl⟩:D);exact l _ k.2 _ ((show g x=k.1 from cArg val e)▸hp x)
 have o (k:K) {u} (AH:Steps r u k.1):
   ∃p:wk G u k.1,∀z∈wS p,Steps r z k.1:=by
  induction AH using hIO with
  | refl=>exact⟨.nil,λ_ hz=>lSg.1 hz ▸ref'⟩
  | head step hr ih=>
   have⟨p,h⟩:=ih;rcases C step with rfl|adj
   ·exact⟨p,h⟩
   ·exact⟨.cons adj p,λz hz=>(lCs.1 hz).elim
     (λeq=>eq▸hr.head step) (h z)⟩
 have E {x} (b c:K) (i:Steps r x b.1):
   Steps r x c.1->b=c:=by
  induction i using hIO with
  | refl=>
   grind (splits := 3)
  | head step _ ih=>
   intro h;rcases h.cases_head with eq|⟨v,next,hv⟩
   ·grind
   ·exact ih (d step next▸hv)
 choose s hs AH using n
 choose p all using λk=>o k (AH k)
 refine⟨s,_,λk=>⟨hs k,(p k).toPath.2,λz hz=>all k z ((p k).ps hz)⟩,?_⟩
 intro b c ne;exact dr λz hb hc=>ne (E b c
  (all b z ((p b).ps hb)) (all c z ((p c).ps hc)))
end
namespace Bf
open Set
variable {X Y U:Type}{E:sT G.Dart}
lemma Gs (g:X->sT V) (i:Y->V) (j:U->V)
  {u v:V} (w:wk G u v) (s:∀d∈w.darts,d∈E)
  (t:Bf X Y U E) (l:u∈Az i j val t)
  (d:E) (x:d.1∈w.darts):
  let A:UG (Bf X Y U E):=⊤
  ∃q:wk A (.AD d) t,Fw (Ev g i j val) q/\∀z∈wS q,z=t\/∃e:E,z=.AD e/\e.1∈w.darts:=by
 let A:UG (Bf X Y U E):=⊤;induction w generalizing t d with
 | nil=>simp at x
 | @cons a b v adj w ih=>
  let e:E:=⟨_,s _ jbc⟩;let c:Bf X Y U E:=.AD e;have m:∃r:wk A c t,Fw (Ev g i j (val:E->G.Dart)) r/\∀z∈wS r,z=c\/z=t:=by
   by_cases eq:c=t
   ·subst t;exact⟨.nil,by simp[Fw],by simp⟩
   have ne:A.Adj c t:=eq;exact⟨ne.toWalk,by
    intro f o;obtain rfl:=lSg.1 o;exact⟨a,rfl,a,l,oIl rfl⟩,by simp⟩
  have⟨r,rf,k⟩:=m;have right {z} (h:z∈wS r):z=t\/∃f:E,z=.AD f/\f.1∈(w.cons adj).darts:=
   (k z h).elim (λh=>oIr ⟨e,h,jbc⟩) oIl
  rcases lCs.1 x with he|hw
  ·have eq:d=e:=sEx he;subst d;exact⟨r,rf,λ_=>right⟩
  ·have⟨p,y,mem⟩:=ih (λf h=>s f (lCm _ h)) c rfl d hw
   refine⟨p.append r,λf o=>?_,λz hz=>?_⟩
   ·rw[dApp,lAp] at o;exact o.elim (y f) (rf f)
   ·rcases(wApp ..).1 hz with hl|hr
    ·rcases mem z hl with rfl|⟨f,rfl,o⟩
     ·exact right r.sm
     ·exact oIr ⟨f,rfl,lCm _ o⟩
    ·exact right hr
end Bf
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y) {Ψ:sT I} (a:Ψ->A) (exd:sT A)
def Cr (u:V):sT (L.BE exd):=
 {d | ∃i k,L.s i k=u/\d.1∈(L.p i k).darts}
lemma Fv (u:V):(L.Cr exd u).Countable:=by
 let D:=L.Cr exd u;have a (d:D):d.1.1.fst∈L.track u/\d.1.1.snd∈L.track u:=by
  have⟨i,k,eq,h⟩:=d.2;exact⟨⟨i,k,eq,(L.p i k).fm h⟩,
   ⟨i,k,eq,(L.p i k).sn h⟩⟩
 let f (d:D):L.track u × L.track u:=(⟨_,(a d).1⟩,⟨_,(a d).2⟩);have b:iJ f:=λd e eq=>sEx (sEx
  (Dart.ext _ _ (Prod.ext (cArg (λt=>t.1.1) eq)
   (cArg (λt=>t.2.1) eq))))
 have:=(L.FD u).to_subtype;exact cCI.1 b.countable
lemma Jf [WfLT I][RegOrder I] (u:az0< cof I)
  (t:∀l:Ψ,(a l).1∉ran (L.s l.1)) {J:sT I} (f:J->Ψ) (g:∀j,(f j).1=j.1)
  {c:L.Si exd Ψ} (p:∀j,(⊤:UG (L.Si exd Ψ)).Walk (.source (f j)) c)
  (F:∀j,Fw (L.step a exd) (p j))
  (x:∀j k,j≠k->∀z∈wS (p j),z∈wS (p k)->z=c):
  ∃C:sT I,IsClub C/\∀j:J,j.1∈C->∀H:L.fresh,∀d∈L.Cr exd (y H.val),
   .AD d∈wS (p j)->.AD d=c:=by
 have⟨C,G,m⟩:=IU u (λj=>{v|v∈wS (p j)}) c x (λ(H:I)=>Bf.AD '' L.Cr exd (y H)) (λ H=>(cardCount.2 ((L.Fv exd _).image _)).trans_lt u)
 refine⟨C,G,λj hj H d hd hit=>?_⟩
 have⟨i,k,b,B⟩:=hd;have D (e) (h:e∈(L.p i k).darts):e∈L.BE exd:=by
  refine⟨i,k,?_,h⟩;rintro⟨l,_,eq⟩;exact (λha=>H.2.1 ((L.wave H.val).AC (oIl ha))) (eq.trans b▸l.2)
 have⟨q,E,_⟩:=Bf.Gs (λl=>L.track (a l).1)
  (λj:L.fresh=>y j.1) (val:L.DT->V) _ D (.sink H) b d B
 let n:=(p j).takeUntil _ hit;exact m j hj _ (g j▸L.Cn a exd t ⊤ _ (by
  intro e mem;rw[dApp,lAp] at mem;exact mem.elim (λh=>F j e ((p j).td hit h)) (E e))) _ hit ⟨d,⟨i,k,b,B⟩,rfl⟩
def An (d:L.BE exd):V:=
 L.s d.2.choose d.2.cs.choose
lemma Ao (d:L.BE exd):d∈L.Cr exd (L.An exd d):=
 ⟨_,_,rfl,d.2.cs.cs.2⟩
lemma BN {d:L.BE exd} {u:V} (c:d∈L.Cr exd u):L.An exd d=u:=by
 have a (v:V) (b:d∈L.Cr exd v):d.1.fst∈L.track v:=by
  have⟨i,k,e,f⟩:=b;exact⟨i,k,e,(L.p i k).fm f⟩
 exact jab λne=>dm (L.De ne) (a _ (L.Ao exd d)) (a u c)
def Ak:L.Si exd Ψ->V ⊕ V
 | .source l=>.inl (a l).1
 | .sink j=>.inl (y j.1)
 | .AD e=>.inl (L.An exd e)
 | .bare u=>.inr u.1
lemma Ij (c:iJ a) (w:V ⊕ V):
 {v:L.Si exd Ψ|L.Ak a exd v=w}.Countable:=by
 cases w with
 | inl u=>
  let X:={j:Ψ | (a j).1=u};have f:X.Subsingleton:=λi hi j hj=>c (sEx (hi.trans hj.symm))
  have d:({j:L.fresh|y j.1=u}).Subsingleton:=λi hi j hj=>sEx (L.GE i.2 j.2 (hi.trans hj.symm))
  apply(((f.countable.image Bf.source).union (d.countable.image Bf.sink)).union
   ((L.Fv exd u).image Bf.AD)).mono
  rintro(i|j|z|e) eq
  ·exact oIl (oIl ⟨i,ilInj eq,rfl⟩)
  ·exact oIl (oIr ⟨j,ilInj eq,rfl⟩)
  ·cases eq
  ·exact oIr ⟨e,ilInj eq ▸L.Ao exd e,rfl⟩
 | inr u=>
  have b:{z:L.DT|z.1=u}.Subsingleton:=λi hi j hj=>sEx (hi.trans hj.symm)
  apply(b.countable.image Bf.bare).mono;rintro(i|j|z|e) eq
  ·cases eq
  ·cases eq
  ·exact⟨z,irInj eq,rfl⟩
  ·cases eq
lemma Ik [WfLT I][RegOrder I] (t:az0< cof I)
  (q:iJ a) {C:sT (L.Si exd Ψ)} (l:#C<=cof I)
  (J:C->sT I) (A:∀c,Stat (J c)) (f:∀c,J c->Ψ)
  (p:∀c j,(⊤:UG (L.Si exd Ψ)).Walk (.source (f c j)) c.1)
  (s:∀c i j,i≠j->∀v∈wS (p c i),v∈wS (p c j)->v=c.1):
  ∃x:∀c,J c,∀b c,b≠c->∀u∈wS (p b (x b)),u≠b.1->∀v∈wS (p c (x c)),v≠c.1->L.Ak a exd u≠L.Ak a exd v:=by
 let o (c:C) (j):=(wS (p c j)).toFinset.erase c.1;let h (c:C) (j):=(o c j).image (L.Ak a exd);have⟨x,m⟩:=IR t l J A h (λ c w=>by
  let H:={j:J c|w∈h c j};have d (j:H):∃v∈o c j.1,L.Ak a exd v=w:=jah.1 j.2
  choose v hv eq using d
  let W:={v:L.Si exd Ψ|L.Ak a exd v=w};let g (j:H):W:=⟨v j,eq j⟩;have n:iJ g:=by
   intro j k y
   by_contra ne
   have e:v j=v k:=cArg val y;have z:=jaf.1 (hv j);have B:=jaf.1 (hv k);exact z.1 (s c j.1 k.1 (λex=>ne (sEx ex)) (v j)
    (lFs.1 z.2) (e.symm▸lFs.1 B.2))
  have:=(L.Ij a exd q w).to_subtype;exact cCI.1 n.countable);refine⟨x,λb c ne u hu off v hv away eq=>?_⟩
 exact fDj.1 (m ne)
  (jah.2 ⟨u,jaf.2 ⟨off,lFs.2 hu⟩,rfl⟩)
  (jah.2 ⟨v,jaf.2 ⟨away,lFs.2 hv⟩,eq.symm⟩)
end Ladder
namespace Ladder
open Set
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y) {Ψ:sT I} (a:Ψ->A) {exd:sT A}
abbrev FG:=(⊤:UG (L.Si exd Ψ))
def live (S:sT (L.Si exd Ψ)):sT (L.Si exd Ψ):=
 {v | ∃j:L.fresh,∃p:L.FG.Walk v (.sink j),Fw (L.step a exd) p/\∀z∈wS p,z∉S}
def entry (S:sT (L.Si exd Ψ)):sT V:={v |
 ∃t∈L.live a S,v∈Bf.Az (λj:L.fresh=>y j.1)
  val val t}
def Ca (S:sT (L.Si exd Ψ)):sT V:=
 {v | ∃w∈L.entry a S,v=w\/G.Adj v w}
def Am (S:sT (L.Si exd Ψ)):sT V:=
 ((L.Ca a S∩Rf G B (Ad L.T))∪Ad L.T) \L.entry a S
lemma EI {S:sT (L.Si exd Ψ)}{u v} (h:u∉S)
  (g:v∈L.live a S) (b:L.step a exd u v):u∈L.live a S:=by
 by_cases eq:u=v
 ·exact eq▸g
 have⟨j,p,i,c⟩:=g;exact⟨j,.cons eq p,λd hd=>(lCs.1 hd).elim (λe=>e▸b)
  (i d),λz hz=>(lCs.1 hz).elim (λe=>e▸h) (c z)⟩
lemma Gl {S:sT (L.Si exd Ψ)} (e:L.BE exd)
  (g:Bf.AD e∉S):
  .AD e∈L.live a S↔e.1.fst∈L.Ca a S:=by
 constructor
 ·intro h;have⟨j,p,m,f⟩:=h;have c {u} (q:L.FG.Walk u (.sink j)) (eq:u=.AD e) (k:Fw (L.step a exd) q)
    (n:∀z∈wS q,z∉S):e.1.fst∈L.Ca a S:=by
   cases q with
   | nil=>cases eq
   | @cons u v _ adj q=>
    subst u;have⟨x,l,w,i,b⟩:=k _ jbc;exact⟨w,⟨v,(⟨j,q,λd hd=>k d (lCm _ hd),
     λz hz=>n z (lCm _ hz)⟩),i⟩,sSg.1 l ▸b⟩
  exact c p rfl m f
 ·rintro⟨w,⟨v,live,i⟩,b⟩;exact L.EI a g live ⟨_,rfl,w,i,b⟩
lemma HN {S:sT (L.Si exd Ψ)}{e:L.BE exd}
  (h:.AD e∈L.live a S):e.1.snd∈L.entry a S:=⟨_,h,rfl⟩
lemma FZ {S:sT (L.Si exd Ψ)} (e:L.BE exd)
  (c:Bf.AD e∉S) (d:e.1.fst∈L.Ca a S):
  e.1.snd∈L.entry a S/\e.1.snd∈L.Ca a S/\e.1.snd∉L.Am a S:=by
 have b:=L.HN a ((L.Gl a e c).2 d);exact⟨b,⟨_,b,oIl rfl⟩,λhb=>hb.2 b⟩
lemma JM [OrderBot I] (h:FW G A B)
 (S:sT (L.Si exd Ψ)):Dj A (L.entry a S):=by
 apply dr;rintro u hu ⟨t,_,recv⟩;have⟨k,d⟩:=L.EB h hu;have g:u∈L.track u:=⟨⊥,k,d,d▸(L.p ⊥ k).sm⟩;cases t with
 | source _=>exact recv.elim
 | sink j=>
  exact j.2.1 ((L.wave j.1).AC (oIl (eqSub (motive:=λw=>w∈A) recv hu)))
 | bare b=>exact b.2.2 ⟨u,sSg.1 recv▸g⟩
 | AD e=>
  have⟨i,k,_,l⟩:=e.2;have eq:=recv;have nd:=(L.simple i k).nd;rw[←(L.p i k).ct] at nd;exact(jbh.1 nd).1 ((L.p i k).map_snd_darts ▸
   lr ⟨e.1,l,eq.symm.trans (jab λne=>dm (L.De ne) g ⟨i,k,rfl,eq▸(L.p i k).sn l⟩)⟩)
lemma IP [OrderBot I] (f:FW G A B) (S:sT (L.Si exd Ψ)):
  A⊆Rf G B (L.Am a S):=by
 intro u j b hb p;have d:=GX L.T L.mono ⊥ ((L.wave ⊥).AC (oIl j));have c:=dm (L.JM a f S) j;clear j
 induction p with
 | nil=>
  have⟨z,i,g⟩:=d _ hb nil';exact⟨_,nil'.sm,oIr (lSg.1 i▸g),c⟩
 | @cons x v b adj q ih=>
  by_cases k:x∈Ad L.T
  ·exact⟨x,(q.cons adj).sm,oIr k,c⟩
  by_cases e:v∈L.entry a S
  ·exact⟨x,(q.cons adj).sm,oIl ⟨⟨v,e,oIr adj⟩,d⟩,c⟩
  have⟨w,l,h⟩:=ih hb (by
   intro t n r;have⟨z,i,h⟩:=d _ n (r.cons adj);exact⟨z,(lCs.1 i).rl (λeq=>k (eq▸h)),h⟩) e;exact⟨w,lCm _ l,h⟩
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I]
variable {y:I->V} (L:Ladder G A B y)
variable {Ψ:sT I} (a:Ψ->A) (exd:sT A)
lemma HK (o:iJ a) {S:sT (L.Si exd Ψ)}
  (m:¬CB ⊤ (L.step a exd) (L.starts (Ψ:=Ψ) exd) S):
  ¬Stat {i | ∃l:Ψ,l.1=i/\∃e∈L.Cr exd (a l).1,
   Bf.AD e∈S}:=by
 intro s;let D:={i | ∃l:Ψ,l.1=i/\∃e∈L.Cr exd (a l).1,Bf.AD e∈S}
 choose f label e own cut using λi:D=>i.2
 let c (i:D):L.Si exd Ψ:=.source (f i);let b (i:D):L.Si exd Ψ:=.AD (e i);have q (i:D):(⊤:SimpleGraph _).Adj (c i) (b i):=by simp[c,b]
 have g:iJ f:=λi j eq=>sEx ((label i).symm.trans
  ((cArg val eq).trans (label j)))
 have n:iJ e:=by
  intro i j eq;have hi:=L.BN exd (own i);have r:=L.BN exd (own j);exact g (o (sEx (hi.symm.trans ((cArg (L.An exd) eq).trans r))))
 apply m;refine⟨D,s,c,b,λi=>(q i).toWalk,λi=>⟨⟨_,label i,rfl⟩,cut i,?_⟩,?_⟩
 ·intro d w;obtain rfl:=lSg.1 w;have⟨j,k,eq,v⟩:=own i;exact⟨_,⟨j,k,eq,(L.p j k).sn v⟩,
   (e i).1.snd,rfl,oIl rfl⟩
 ·intro i j ne;apply dr;intro z hi r;have t:z=c j\/z=b j:=by simpa using r
  rcases (by simpa using hi) with rfl|rfl<;>rcases t with h|h
  ·grind
  ·cases h
  ·cases h
  ·exact ne (n (Bf.AD.inj h))
end Ladder
namespace Ladder
open Set
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y) {Ψ:sT I} (a:Ψ->A) {exd:sT A}
lemma Gn (e:L.BE exd):e.1.fst∉Ad L.T:=by
 rintro⟨i,stable⟩;have⟨j,k,_,a⟩:=e.2;exact(L.edgeBelow k a (L.mono (leMaxR i j) (L.BJ j k ((L.p j k).sn a)))).2
  (stable (max i j) (leMaxL ..))
lemma HQ {S:sT (L.Si exd Ψ)}
  (i:∀(l:Ψ) (j:L.fresh) (q:L.FG.Walk (.source l) (.sink j)),
   Fw (L.step a exd) q->∃z∈wS q,z∈S)
  {l:Ψ} {c} (p:L.FG.Walk (.source l) c)
  (d:p.IsPath) (o:Fw (L.step a exd) p)
  (only:∀v∈wS p,v∈S->v=c) (e:L.BE exd)
  (g:.AD e∈wS p) (ne:.AD e≠c):e.1.fst∉L.Ca a S:=by
 have b:=EA (Y:=ran (Bf.sink:L.fresh->L.Si exd Ψ))
  p d o only (λt ht=>by obtain⟨j,rfl⟩:=ht;exact i l j) (.AD e) g ne
 intro h;have⟨j,q,n,f⟩:=(L.Gl a e b.1).2 h;have⟨z,k,m⟩:=b.2 _ ⟨j,rfl⟩ q n;exact f z k m
lemma IM {S:sT (L.Si exd Ψ)} (v:L.DT)
  (hb:v.1∈L.Am a S):.bare v∈S:=by
 by_contra e
 have⟨w,⟨t,c,b⟩,d⟩:=(hb.1.rr (by
  rintro⟨i,stable⟩;let k:L.T i:=⟨v.1,stable i lR⟩;exact v.2.2 ⟨_,i,k,rfl,(L.p i k).em⟩)).1;exact hb.2 ⟨.bare v,L.EI a e c ⟨v.1,rfl,w,b,d⟩,rfl⟩
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I][WfLT I][RegOrder I]
variable {y:I->V} (L:Ladder G A B y)
variable {Ψ:sT I} (a:Ψ->A) {exd:sT A}
def BV (S:sT (L.Si exd Ψ)) (d:L.BE exd):Prop:=
 ∃(u:V) (e:L.BE exd),e∈L.Cr exd u/\.AD e∈S/\∃(v:V) (w:wk G e.1.snd v),d.1∈w.darts/\∀b∈w.darts,∃h:b∈L.BE exd,⟨b,h⟩ ∈L.Cr exd u
lemma HP (x:az0< cof I) {S:sT (L.Si exd Ψ)}
  (n:¬CB ⊤ (L.step a exd) (L.starts (Ψ:=Ψ) exd) S)
  {J:sT I} (f:J->Ψ) (k:∀j,(f j).1=j.1) {c:L.Si exd Ψ}
  (p:∀j,L.FG.Walk (.source (f j)) c) (g:∀j,(p j).IsPath)
  (H:∀j,Fw (L.step a exd) (p j))
  (s:∀i j,i≠j->∀z∈wS (p i),z∈wS (p j)->z=c):
  ∃C:sT I,IsClub C/\∀i:J,i.1∈C->∀d,.AD d∈wS (p i)->L.BV S d->.AD d=c:=by
 let D:={l | ∃i:J,i.1=l/\∃d,.AD d∈wS (p i)/\L.BV S d/\.AD d≠c}
 suffices ns:¬Stat D by
  have⟨C,G,t⟩:=not_isStationary_iff.1 ns;grind (splits := 3)
 choose r eq d hit cut ne using λj:D=>j.2
 apply Jg x n (λj=>.source (f (r j))) _
  (λj=>⟨_,(k _).trans (eq j),rfl⟩) (λj=>g _) (λj=>H _)
  (λi j B=>s _ _ (λe=>B (sEx ((eq i).symm.trans ((cArg val e).trans (eq j))))))
  (λ(u:V)=>Bf.AD '' L.Cr exd u) (λu=>(L.Fv exd u).image _) (by
   intro u v B;apply dr;rintro _ ⟨e,E,rfl⟩ ⟨b,hb,eb⟩;obtain rfl:=Bf.AD.inj eb;exact B ((L.BN exd E).symm.trans (L.BN exd hb)))
 intro j;have⟨u,e,E,h,v,w,o,A⟩:=cut j
 choose on belong using A
 have⟨q,F,mem⟩:=Bf.Gs (λl=>L.track (a l).1) (λb:L.fresh=>y b.1)
  (val:L.DT->V) w on (.AD e) rfl (d j) o
 refine⟨u,_,hit j,ne j,⟨_,belong _ o,rfl⟩,_,h,q,F,λz hz=>?_⟩
 grind (splits := 3)
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y) {Ψ:sT I} (a:Ψ->A) {exd:sT A}
structure GA (S:sT (L.Si exd Ψ)) (c:L.Si exd Ψ) where
 label:Ψ
 walk:L.FG.Walk (.source label) c
 path:walk.IsPath
 fwd:Fw (L.step a exd) walk
 clean:∀z∈wS walk,z∈S->z=c
 Cl:∀e∈L.Cr exd (a label).1,.AD e∉S
 BR:∀e,.AD e∈wS walk->.AD e≠c->L.An exd e∈A/\¬L.BV S e/\e.1.fst∉L.Ca a S
lemma IZ [WfLT I][RegOrder I] (n:az0< cof I)
  (M:iJ a) (w:∀l:Ψ,(a l).1∉ran (L.s l.1))
  (d:sT A):
  ∃S:sT (L.Si d Ψ),
   (∀(l:Ψ) (j:L.fresh) (q:L.FG.Walk (.source l) (.sink j)),Fw (L.step a d) q->∃z∈wS q,z∈S)/\¬CB ⊤ (L.step a d) (L.starts (Ψ:=Ψ) d) S/\
   ¬Stat {i | ∃l:Ψ,l.1=i/\Bf.source l∈S}/\∃g:∀c:↥(S \⋃ i,L.starts (Ψ:=Ψ) d i),L.GA a S c.1,
   ∀b c,b≠c->∀u∈wS (g b).walk,u≠b.1->∀v∈wS (g c).walk,v≠c.1->L.Ak a d u≠L.Ak a d v:=by
 have⟨S,P,o,Y,y,O⟩:=L.HM a d n w;let K:=S \⋃ i,L.starts (Ψ:=Ψ) d i;have⟨D,hD,B⟩:=not_isStationary_iff.1 (L.HK a d M o);have Q (c:K):∃J:sT I,Stat J/\∃g:∀i:J,L.GA a S c.1,
   ∀i j,i≠j->∀z∈wS (g i).walk,z∈wS (g j).walk->z=c.1:=by
  have⟨J,W,f,p,h,U⟩:=O _ c.2.1 c.2.2;have⟨E,hE,N⟩:=L.Jf a d n w f (λj=>(h j).1) p
   (λj=>(h j).2.2.1) U
  have⟨F,hF,G⟩:=L.HP a n o f (λj=>(h j).1) p
   (λj=>(h j).2.1) (λj=>(h j).2.2.1) U
  let V:=J∩(D∩E∩F);let m (i:V):J:=⟨i.1,i.2.1⟩;exact⟨V,(by
   intro Z hz;have⟨x,hx,hc,R⟩:=W (((hD.inter n.ne' hE).inter n.ne' hF).inter n.ne' hz);exact⟨x,⟨hx,hc⟩,R⟩),(λ(i:V)=>{
   label:=f (m i),walk:=p (m i),path:=(h _).2.1,fwd:=(h _).2.2.1,clean:=(h _).2.2.2
   Cl:=λe he hs=>dm B
    ⟨_,(h (m i)).1,e,he,hs⟩ i.2.2.1.1
   BR:=λe he ne=>by
    refine⟨?_,λr=>ne (G (m i) i.2.2.2 e he r),
     L.HQ a P _ (h _).2.1 (h _).2.2.1 (h _).2.2.2 e he ne⟩
    have⟨t,k,et,mem⟩:=L.Ao d e;rcases L.GY k with ha|⟨γ,hγ,_,eq⟩
    ·exact et▸ha
    ·exact(ne (N (m i) i.2.2.1.2 ⟨γ,hγ⟩ e ⟨t,k,eq.symm,mem⟩ he)).elim }),λi j ne=>U _ _ (λe=>ne (sEx (cArg (λx:J=>x.1) e)))⟩
 choose J W g U using Q
 have⟨H,T⟩:=L.Ik a d n M y J W
  _ _ U
 exact⟨S,P,o,Y,_,T⟩
lemma Jb (c:iJ a) (l:Ψ) (z:L.Si exd Ψ)
  (eq:L.Ak a exd z=.inl (a l).1):
  ∃p:L.FG.Walk (.source l) z,Fw (L.step a exd) p/\∀v∈wS p,v=.source l\/v=z:=by
 cases z with
 | source j=>
  have e:j=l:=c (sEx (ilInj eq));subst j;exact⟨.nil,by simp[Fw],by simp⟩
 | sink j=>
  exact(j.2.1 ((L.wave j.1).AC (oIl (ilInj eq ▸(a l).2)))).elim
 | bare v=>cases eq
 | AD d=>
  have e:=ilInj eq;have⟨i,k,b,h⟩:=L.Ao exd d;have g:(⊤:UG (L.Si exd Ψ)).Adj (.source l) (.AD d):=by simp
  exact⟨g.toWalk,λf hf=>lSg.1 hf ▸
   ⟨_,⟨i,k,b.trans e,(L.p i k).sn h⟩,
    _,rfl,oIl rfl⟩,by simp⟩
lemma HC [WfLT I][RegOrder I] (B:az0< cof I)
  (inj:iJ a) {S:sT (L.Si exd Ψ)}
  (r:¬CB ⊤ (L.step a exd) (L.starts (Ψ:=Ψ) exd) S)
  {K:Type} (b t:K->L.Si exd Ψ) (p:∀k,L.FG.Walk (b k) (t k))
  (n:∀k,t k∈S) (G:∀k,Fw (L.step a exd) (p k))
  (o:(Br p)):
  ¬Stat {i | ∃l:Ψ,l.1=i/\∃k,∃z∈wS (p k),L.Ak a exd z=.inl (a l).1}:=by
 intro C;let D:={i | ∃l:Ψ,l.1=i/\∃k,∃z∈wS (p k),L.Ak a exd z=.inl (a l).1}
 choose f label k z hit same using λi:D=>i.2
 choose s ok mem using λi=>L.Jb a inj (f i) (z i) (same i)
 let q (i:D):=(s i).append ((p (k i)).dropUntil _ (hit i));have m:iJ f:=λi j eq=>sEx ((label i).symm.trans ((cArg val eq).trans (label j)))
 have u:iJ z:=λi j eq=>m (inj (sEx (ilInj
  ((same i).symm.trans ((cArg (L.Ak a exd) eq).trans (same j))))))
 have x (i:D) {v} (F:v∈wS (q i)):v=.source (f i)\/v∈wS (p (k i)):=by
  rcases(wApp ..).1 F with h|h
  ·grind
  ·exact oIr ((p _).ds _ h)
 apply r;apply Ha B C _ _ q
 ·intro i;refine⟨⟨_,label i,rfl⟩,n _,λd hd=>?_⟩
  rw[show(q i).darts=_ from dApp ..,lAp] at hd;exact hd.elim (ok i d) (λh=>G _ d ((p _).darts_dropUntil_subset_darts _ h))
 ·intro v;have y:({i:D|v=.source (f i)}).Subsingleton:=λi hi j hj=>m (Bf.source.inj (hi.symm.trans hj))
  let Y:={i:D|v∈wS (p (k i))};have A:Y.Countable:=by
   rcases Y.eq_empty_or_nonempty with eq|⟨j,hj⟩
   ·simp[eq]
   let g (i:Y):{w // w∈wS (p _)}:=⟨_,(by
    exact (jab λne=>dm (o ne) i.2 hj)▸hit i.1)⟩;have E:iJ g:=λi j eq=>sEx (u (cArg val eq))
   have:=(wS (p (k j))).fs.to_subtype;exact cCI.1 E.countable
  exact(y.countable.union A).mono (λi hi=>x i hi)
end Ladder
namespace Ladder
open Set
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y) {exd:sT A}
lemma Bw {a b c d:V} (p:wk G a b) (q:wk G c d) {l:List V}
 (eq:wS q=wS p ++ l) {e:G.Dart} (f:e∈p.darts):e∈q.darts:=by
 apply Walk.mf.2;rw[eq];exact(Walk.mf.1 f).trans (List.prefix_append ..).isInfix
lemma Gy (i) (k:L.T i) (e:L.BE exd)
 (a:e.1.snd∈wS (L.p i k)):e.1∈(L.p i k).darts:=by
 have⟨j,t,_,f⟩:=e.2;have h:=(L.p j t).sn f;rcases lT j i with le|le
 ·have⟨l,eq⟩:=L.Em le h a;exact Bw _ _ eq f
 ·have g:=L.BJ i k a;have⟨n,l,eq,b⟩:=(L.Cz i j le t).rl (λd=>d _ h g)
  have m:=Gz _ _ eq f (λmem=>b _ mem g)
  exact (jab λne=>dm (L.Ae i ne)
   ((L.p i n).sn m) a)▸m
lemma Ey:
 iJ (λe:L.BE exd=>e.1.fst)/\iJ (λe:L.BE exd=>e.1.snd):=by
 have a (d e:L.BE exd) (z:V) (i) (k) (j) (t)
   (hi:z∈wS (L.p i k)) (f:z∈wS (L.p j t))
   (b:d.1∈(L.p i k).darts) (c:e.1∈(L.p j t).darts):
   ∃(n:I) (u:L.T n),d.1∈(L.p n u).darts/\e.1∈(L.p n u).darts:=by
  rcases lT i j with le|le
  ·have⟨l,eq⟩:=L.Em le hi f;exact⟨j,t,Bw _ _ eq b,c⟩
  ·have⟨l,eq⟩:=L.Em le f hi;exact⟨i,k,b,Bw _ _ eq c⟩
 constructor
 ·intro d e eq;change d.1.fst=e.1.fst at eq;have⟨i,k,_,b⟩:=d.2;have⟨j,t,_,c⟩:=e.2;have⟨n,u,h,g⟩:=a d e _ i k j t ((L.p i k).fm b)
   (eq▸(L.p j t).fm c) b c
  have nd:=(L.simple n u).nd;rw[←(L.p n u).map_fst_darts_append] at nd;exact sEx (jay (jbg.1 nd).1 h g eq)
 ·intro d e eq;change d.1.snd=e.1.snd at eq;have⟨i,k,_,b⟩:=d.2;have nd:=(L.simple i k).nd.tail;rw[←(L.p i k).map_snd_darts] at nd;exact sEx (jay nd b (L.Gy i k e (eq▸(L.p i k).sn b)) eq)
end Ladder
namespace Ladder
open Set
variable {I:Type}[LinOrd I]{y:I->V}
variable {L:Ladder G A B y}{Ψ:sT I}{a:Ψ->A}{exd:sT A}
variable {S:sT (L.Si exd Ψ)}{c:L.Si exd Ψ}
lemma GA.Jo (g:L.GA a S c) (I:c∈S) (G:c≠.source g.label):
 ∃h:L.GA a S c,h.label=g.label/\wS h.walk ⊆ wS g.walk/\∀e∈L.Cr exd (a h.label).1,.AD e∉ wS h.walk:=by
 let m:L.Si exd Ψ:=.source g.label;let n:=insert m (Bf.AD '' L.Cr exd (a g.label).1);have o:c∉n:=by
  rintro(eq|⟨d,C,rfl⟩)
  ·exact G eq
  ·exact g.Cl d C I
 have⟨z,H,l,y⟩:=Ft (S:=n) g.walk g.path ⟨m,g.walk.sm,mI ..⟩;have f {u} (F:u∈n) (r:L.FG.Walk u c) (path:r.IsPath)
   (D:Fw (L.step a exd) r) (only:∀v∈wS r,v∈n->v=u)
   (sub:wS r ⊆ wS g.walk):
   ∃p:L.FG.Walk m c,Fw (L.step a exd) p/\wS p ⊆ wS g.walk/\∀d∈L.Cr exd (a g.label).1,.AD d∉ wS p:=by
  cases r with
  | nil=>exact(o F).elim
  | @cons u v _ adj w=>
   have⟨x,E,b,hb,t⟩:=D _ jbc;refine⟨.cons (by
    intro eq;subst v;exact hb.elim) w,?_,?_,?_⟩
   ·intro d h;rcases lCs.1 h with rfl|hw
    ·exact⟨x,(by
     rcases F with rfl|⟨d,C,rfl⟩
     ·exact E
     have⟨i,k,eq,A⟩:=C;exact⟨i,k,eq,E▸(L.p i k).fm A⟩),b,hb,t⟩
    ·exact D d (lCm _ hw)
   ·exact λ_ h=>(lCs.1 h).elim (λe=>e▸g.walk.sm)
     (λhw=>sub (lCm _ hw))
   ·intro d C h;rcases lCs.1 h with e|hw
    ·grind
    exact((cII adj w).1 path).2 (only _ (lCm _ hw) (oIr ⟨d,C,rfl⟩)▸hw)
 have⟨p,D,sub,B⟩:=f H _ (g.path.dropUntil l)
  (λd h=>g.fwd d (g.walk.darts_dropUntil_subset_darts l h)) y (g.walk.ds l)
 let q:=p.toPath.1;have j:wS q ⊆ wS g.walk:=λ_ h=>sub (p.ps h)
 exact⟨({
  label:=g.label,walk:=q,path:=p.toPath.2,fwd:=λd C=>D d (p.darts_toPath_subset_darts C)
  clean:=λv hv=>g.clean v (j hv),Cl:=g.Cl,BR:=λe he=>g.BR e (j he) }),rfl,j,λe he l=>B e he (p.ps l)⟩
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I][WfLT I][RegOrder I]
variable {y:I->V} (L:Ladder G A B y)
lemma HV [OrderBot I] (O:FW G A B) (r:az0< cof I) {Ψ:sT I}
  (st:Stat Ψ) (a:Ψ->A) (N:iJ a) (T:∀i,(a i).1∉ran (L.s i.1)):
  ∃(S:sT (L.Si ∅ Ψ)) (l:Ψ),
   (∀(x:Ψ) (j:L.fresh) (q:L.FG.Walk (.source x) (.sink j)),Fw (L.step a ∅) q->∃v∈wS q,v∈S)/\A⊆Rf G B (L.Am a S)/\Dj (L.track (a l).1) (L.Am a S)/\
   ∃g:∀c:↥(S \⋃ i,L.starts (Ψ:=Ψ) ∅ i),L.GA a S c.1,
    (∀c e,e∈L.Cr ∅ (a (g c).label).1->.AD e∉ wS (g c).walk)/\(∀c v,v∈wS (g c).walk->L.Ak a ∅ v≠.inl (a l).1)/\∀b c,b≠c->∀u∈wS (g b).walk,u≠b.1->
     ∀v∈wS (g c).walk,v≠c.1->L.Ak a ∅ u≠L.Ak a ∅ v:=by
 have⟨S,P,E,nx,g,R⟩:=L.IZ a r N T ∅;let K:=S \⋃ i,L.starts (Ψ:=Ψ) ∅ i;choose h lab sub own using λc:K=>(g c).Jo c.2.1 ((λeq=>
  c.2.2 (sUn.2 ⟨_,(g c).label,rfl,eq⟩)))
 have d (b c:K) (ne:b≠c) (u) (hu:u∈wS (h b).walk) (V:u≠b.1)
   (v) (W:v∈wS (h c).walk) (k:v≠c.1):=R b c ne u (sub b hu) V v (sub c W) k
 have⟨C,hC,U⟩:=not_isStationary_iff.1 (L.HC a r N E _
  _ (λc=>(h c).walk) (λc=>c.2.1) (λc=>(h c).fwd) (by
   intro b c ne;apply dr;intro z hb Z;by_cases n:z=b.1
   ·exact ne (sEx (n.symm.trans ((h c).clean z Z (n▸b.2.1))))
   by_cases Q:z=c.1
   ·exact n ((h b).clean z hb (Q▸c.2.1))
   exact d b c ne z hb n z Z Q rfl));have⟨D,hD,o⟩:=not_isStationary_iff.1 nx;have⟨i,hi,h₁,h₂⟩:=st (hC.inter r.ne' hD);let l:Ψ:=⟨i,hi⟩;refine⟨S,l,P,L.IP a O S,?_,h,own,?_,d⟩
 ·apply dr;intro z Y hb;rcases hb.1 with dep|⟨t,stable⟩
  ·have⟨w,⟨v,M,F⟩,H⟩:=dep.1;have⟨j,p,fw,k⟩:=L.EI a (λmem=>dm o ⟨l,rfl,mem⟩ h₂) M ⟨z,Y,w,F,H⟩;have⟨v,W,hs⟩:=P l j p fw;exact k v W hs
  ·exact(L.Bj (a l).2 (L.El (leMaxL i t) ((L.wave i).AC (oIl (a l).2)) (T l)) Y).2 (stable (max i t) (leMaxR ..))
 ·intro c v X eq;exact dm U ⟨l,rfl,c,v,X,eq⟩ h₁
end Ladder
namespace Ladder
open Set Relation
variable {I:Type}[LinOrd I]{y:I->V}
variable {L:Ladder G A B y}{Ψ:sT I}{a:Ψ->A}{S:sT (L.Si ∅ Ψ)}
abbrev BB (L:Ladder G A B y) {Ψ:sT I} (S:sT (L.Si ∅ Ψ)):=
 ↥(S \⋃ i,L.starts (Ψ:=Ψ) ∅ i)
abbrev DQ (a:Ψ->A) (S:sT (L.Si ∅ Ψ)):=
 ∀c:L.BB S,L.GA a S c.1
abbrev BT (g:DQ a S):=
 Σ c:L.BB S,{d:L.FG.Dart // d∈(g c).walk.darts}
def BD (L:Ladder G A B y):V ⊕ V->sT V
 | .inl u=>L.track u
 | .inr v=>{v}
lemma Ag (d:L.BE ∅):
 d.1.fst∈L.track (L.An ∅ d)/\d.1.snd∈L.track (L.An ∅ d):=by
 have⟨i,k,e,h⟩:=L.Ao ∅ d;exact⟨⟨i,k,e,(L.p i k).fm h⟩,
  i,k,e,(L.p i k).sn h⟩
lemma Bg {s t:L.Si ∅ Ψ}{v:V}
  (e:v∈L.BD (L.Ak a ∅ s)) (d:v∈L.BD (L.Ak a ∅ t)):
  L.Ak a ∅ s=L.Ak a ∅ t:=by
 cases s<;>cases t
 all_goals first
  | exact cArg Sum.inl ((λ{x y:V} (g:v∈L.track x) (f:v∈L.track y)=>jab λne=>dm (L.De ne) g f) e d)
  | exact cArg Sum.inr ((sSg.1 e).symm.trans (sSg.1 d))
  | rename_i b;exact(b.2.2 ⟨_,sSg.1 d ▸e⟩).elim
  | rename_i b _;exact(b.2.2 ⟨_,sSg.1 e ▸d⟩).elim
abbrev BP (a:Ψ->A) (s:L.Si ∅ Ψ):=
 Bf.BP (λl=>L.track (a l).1) val val s
abbrev Az (L:Ladder G A B y) (s:L.Si ∅ Ψ):=
 Bf.Az (λj:L.fresh=>y j.1) val val s
lemma EC {s:L.Si ∅ Ψ}{v:V} (h:v∈BP a s):
  v∈L.BD (L.Ak a ∅ s):=by
 cases s with
 | source _|bare _=>exact h
 | sink _=>exact h.elim
 | AD d=>exact sSg.1 h ▸(Ag d).1
lemma Fu {s:L.Si ∅ Ψ}{v:V} (h:v∈L.Az s):
  v∈L.BD (L.Ak a ∅ s):=by
 cases s with
 | source _=>exact h.elim
 | bare _=>exact h
 | sink j=>
  have⟨i,k,e⟩:=j.2.2;exact⟨i,k,e,by rw[show v=y j.1 from h,←e];exact(L.p i k).sm⟩
 | AD d=>exact sSg.1 h ▸(Ag d).2
variable (g:DQ a S)
lemma BA (i:BT g):
  ∃x∈BP a i.2.1.fst,∃v∈L.Az i.2.1.snd,x=v\/G.Adj x v:=
 (g i.1).fwd _ i.2.2
def As (i:BT g):=(BA g i).choose
def AE (i:BT g):=(BA g i).cs.2.choose
lemma Ax (i:BT g):As g i∈BP a i.2.1.fst:=
 (BA g i).cs.1
lemma AO (i:BT g):AE g i∈L.Az i.2.1.snd:=
 (BA g i).cs.2.cs.1
lemma Ef (i:BT g):i.2.1.fst≠i.1.1:=by
 have h:=(g i.1).path.nd;rw[←(g i.1).walk.map_fst_darts_append] at h;exact λeq=>(jbg.1 h).2.2 _ (lr ⟨_,i.2.2,rfl⟩) _ (by simp[eq]) rfl
lemma En (c:L.BB S) {l:Ψ} (h:.source l∈wS (g c).walk):
 l=(g c).label:=by
 rw[←(g c).walk.ct] at h;rcases lCs.1 h with eq|ht
 ·exact Bf.source.inj eq
 rw[←(g c).walk.map_snd_darts] at ht;have⟨d,b,eq⟩:=lm ht;have⟨_,_,_,a,_⟩:=(g c).fwd _ b;rw[eq] at a;exact a.elim
abbrev BC (g:DQ a S):=∀b c,b≠c->∀u∈wS (g b).walk,u≠b.1->∀v∈wS (g c).walk,v≠c.1->L.Ak a ∅ u≠L.Ak a ∅ v
lemma JO
 (q:∀c e,e∈L.Cr ∅ (a (g c).label).1->.AD e∉ wS (g c).walk)
 (k:BC g):iJ (As g):=by
 rintro i j eq;have hi:=(g i.1).walk.fm i.2.2;have n:=(g j.1).walk.fm j.2.2;have m:=Bg (EC (Ax g i)) (eq▸EC (Ax g j));have f:i.1=j.1:=jab λne=>
  k _ _ ne _ hi (Ef g i) _ n (Ef g j) m
 have⟨c,i⟩:=i;have⟨b,j⟩:=j;dsimp at f;subst b;have r {l:Ψ} {d:L.BE ∅} (s:.source l∈wS (g c).walk)
   (u:.AD d∈wS (g c).walk) (t:(a l).1=L.An ∅ d):False:=by
  obtain rfl:=(En g c s).symm;exact q c d (t▸L.Ao ∅ d) u
 have p:=Ax g ⟨c,i⟩;have o:=Ax g ⟨c,j⟩;change L.Ak a ∅ i.1.fst=L.Ak a ∅ j.1.fst at m;change _∈BP a i.1.fst at p;change _∈BP a j.1.fst at o;change i.1.fst∈_ at hi;change j.1.fst∈_ at n;have nd:=(g c).path.nd;rw[←(g c).walk.map_fst_darts_append] at nd;exact cArg (Sigma.mk c) (sEx (jay (jbg.1 nd).1 i.2 j.2 (by
  cases ei:i.1.fst<;>cases ej:j.1.fst<;>rw[ei] at hi p m<;>rw[ej] at n o m
  all_goals first
   | exact p.elim
   | exact o.elim
   | solve|cases m
   | exact cArg _ (sEx (irInj m))
   | exact cArg _ ((En g c hi).trans (En g c n).symm)
   | exact(r hi n (ilInj m)).elim
   | exact(r n hi (ilInj m).symm).elim
   | exact cArg _ (L.Ey.1 ((sSg.1 p).symm.trans
     (eq.trans (sSg.1 o)))))))
end Ladder
section
open Set Relation
lemma Ji {J C:Type} (n:Bo V) (m:J->C)
 (f head:J->V) (a:∀z,{x|Steps n x z}.Finite)
 (e:∀c,{j|m j=c}.Finite) (d:∀v,{j|head j=v}.Finite)
 (b:∀i j,Steps n (head i) (f j)->m i=m j) (z:V):
 {x|Steps (λu v=>n u v\/∃i,f i=u/\head i=v) x z}.Finite:=by
 let g:={i|head i∈({x|Steps n x z})};let p:={i|m i∈m '' g};apply ((a z).union (((((a z).preimage' λw _=>d w).image m).preimage' λc _=>e c).biUnion λi _=>a (f i))).subset;intro u AH
 induction AH using hIO with
 | refl=>exact oIl ref'
 | head step _ ih=>
  rcases step with step|⟨i,rfl,rfl⟩
  ·rcases ih with hz|more
   ·exact oIl (hz.head step)
   have⟨j,o,h⟩:=mem_iUnion₂.1 more;exact oIr (mem_iUnion₂.2 ⟨j,o,h.head step⟩)
  ·apply oIr;apply mem_iUnion₂.2;refine⟨i,?_,ref'⟩;rcases ih with hz|more
   ·exact⟨i,hz,rfl⟩
   have⟨j,o,h⟩:=mem_iUnion₂.1 more;change m i∈m '' g;rw[b i j h];exact o
end
namespace Ladder
open Set Relation
variable {I:Type}[LinOrd I]{y:I->V}
variable {L:Ladder G A B y}{Ψ:sT I}{a:Ψ->A}{S:sT (L.Si ∅ Ψ)}
variable (g:DQ a S)
abbrev Du (a:Ψ->A) (S:sT (L.Si ∅ Ψ)):=
 ∀(x:Ψ) (j:L.fresh) (q:L.FG.Walk (.source x) (.sink j)),Fw (L.step a ∅) q->∃v∈wS q,v∈S
lemma Hb (d:Du a S) (i:BT g):
 As g i∉L.Ca a S:=by
 let p:=(g i.1).walk;have b:=EA (Y:=ran (Bf.sink:L.fresh->L.Si ∅ Ψ))
  p (g i.1).path (g i.1).fwd (g i.1).clean
  (λv ⟨j,e⟩=>e▸d (g i.1).label j) i.2.1.fst (p.fm i.2.2) (Ef g i)
 rintro⟨z,⟨t,live,recv⟩,edge⟩;have⟨j,q,k,c⟩:=L.EI a b.1 live ⟨_,Ax g i,z,recv,edge⟩;have⟨v,f,h⟩:=b.2 _ ⟨j,rfl⟩ q k;exact c v f h
lemma ID (f:Du a S) (m:∀i,(a i).1∉ran (L.s i.1))
 (i:BT g):As g i∉L.Am a S:=by
 intro h;have⟨t,c⟩:=h.1.rl (λh=>Hb g f i h.1)
 have k:=Ax g i;cases eq:i.2.1.fst with
 | sink _=>rw[eq] at k;exact k.elim
 | AD d=>
  rw[eq] at k;exact L.Gn d (sSg.1 k▸⟨t,c⟩)
 | bare b=>
  rw[eq] at k;have mem:=sSg.1 k▸c t lR;exact b.2.2 ⟨_,t,⟨b.1,mem⟩,rfl,(L.p t ⟨b.1,mem⟩).em⟩
 | source l=>
  rw[eq] at k;exact(L.Bj (a l).2 (L.El (leMaxL l.1 t) ((L.wave l.1).AC (oIl (a l).2)) (m l)) k).2 (c (max l.1 t) (leMaxR ..))
def Dv (x v:V):Prop:=∃d:L.BE ∅,
 d.1.fst=x/\d.1.snd=v/\Bf.AD d∉S/\x∉ran (As g)/\x∉L.Am a S
def BF (x v:V):Prop:=Dv g x v\/∃i,As g i=x/\AE g i=v
lemma Di (v:V):{x|Steps (Dv g) x v}.Finite:=by
 by_cases b:∃u,v∈L.track u
 ·have⟨_,i,k,_,a⟩:=b;apply(wS (L.p i k)).fs.subset;intro x AH
  induction AH using hIO with
  | refl=>exact a
  | head step _ ih=>
   obtain⟨d,rfl,rfl,_⟩:=step;exact(L.p i k).fm (L.Gy i k d ih)
 ·apply(fS' v).subset;intro x AH;rcases AH.cases_tail with eq|⟨_,_,d,_,rfl,_⟩
  ·exact eq.symm
  ·exact(b ⟨_,(Ag d).2⟩).elim
lemma Dm {x v}:BF g x v->x=v\/G.Adj x v
 | oIl ⟨d,eq,e,_⟩=>eq▸e▸oIr d.1.adj
 | oIr ⟨i,eq,e⟩=>eq▸e▸(BA g i).cs.2.cs.2
lemma Iq (a:iJ (As g)) {u v w}:
 BF g u v->BF g u w->v=w:=by
 rintro(⟨d,rfl,rfl,_,out,_⟩|⟨i,rfl,rfl⟩) h
 ·rcases h with⟨e,eq,rfl,_⟩|⟨i,eq,_⟩
  ·exact cArg (λt:L.BE ∅=>t.1.snd) (L.Ey.1 eq).symm
  ·exact(out ⟨i,eq⟩).elim
 ·rcases h with⟨_,_,_,_,out,_⟩|⟨j,eq,rfl⟩
  ·exact(out ⟨i,rfl⟩).elim
  ·exact cArg (AE g) (a eq).symm
lemma Dn (c:Du a S) (b:∀i,(a i).1∉ran (L.s i.1))
 {k} (d:k∈L.Am a S) {v}:¬BF g k v:=by
 rintro(⟨_,_,_,_,_,off⟩|⟨i,rfl,_⟩)
 ·exact off d
 ·exact ID g c b i d
lemma Go {x v t} (h:Dv g x v):
 x∈L.track t↔v∈L.track t:=by
 obtain⟨d,rfl,rfl,_⟩:=h;have a:=Ag d;constructor
 ·intro b;exact (jab λne=>dm (L.De ne) a.1 b)▸a.2
 ·intro c;exact (jab λne=>dm (L.De ne) a.2 c)▸a.1
lemma CR [OrderBot I] (e:FW G A B) (l:Ψ)
 (f:Dj (L.track (a l).1) (L.Am a S))
 (d:∀c v,v∈wS (g c).walk->L.Ak a ∅ v≠.inl (a l).1)
 {k} (m:k∈L.Am a S):¬Steps (BF g) (a l).1 k:=by
 have⟨t,eq⟩:=L.EB e (a l).2;intro b;apply dm f _ m;clear m
 induction b with
 | refl=>exact ⟨⊥,t,eq,eq▸(L.p ⊥ t).sm⟩
 | tail _ step ih=>
  rcases step with h|⟨i,rfl,rfl⟩
  ·exact(Go g h).1 ih
  ·exact(d _ _ ((g i.1).walk.fm i.2.2) (Bg (EC (Ax g i)) (s:=i.2.1.fst) (t:=.source l) ih)).elim
lemma Fz {x v t} (h:Steps (Dv g) x v):
 x∈L.track t↔v∈L.track t:=by
 induction h with
 | refl=>rfl
 | tail _ step ih=>exact ih.trans (Go g step)
lemma Jx {x v} (b:L.DT) (h:Steps (Dv g) x v):
 x=b.1↔v=b.1:=by
 induction h with
 | refl=>rfl
 | tail _ step ih=>
  obtain⟨d,rfl,rfl,_⟩:=step;exact ih.trans ⟨λe=>(b.2.2 ⟨_,e▸(Ag d).1⟩).elim,
   λe=>(b.2.2 ⟨_,e▸(Ag d).2⟩).elim⟩
lemma CO (i j:BT g) (h:Steps (Dv g) (AE g i) (As g j)):
 L.Ak a ∅ i.2.1.snd=L.Ak a ∅ j.2.1.fst:=by
 apply Bg _ (EC (Ax g j));have hi:=Fu (a:=a) (AO g i);cases eq:i.2.1.snd<;>rw[eq] at hi
 all_goals first|exact(Fz g h).1 hi|exact(Jx g _ h).1 hi
lemma DK {u v t} (h:Steps (Dv g) u v) (b:v∈L.track t):
 ∃p:wk G u v,∀d∈p.darts,∃hn:d∈L.BE ∅,
  (⟨d,hn⟩:L.BE ∅)∈L.Cr ∅ t:=by
 induction h using hIO with
 | refl=>exact⟨.nil,by simp⟩
 | head step hr ih=>
  obtain⟨e,rfl,rfl,_⟩:=step;have⟨q,c⟩:=ih;refine⟨q.cons e.1.adj,λd hd=>?_⟩
  rcases lCs.1 hd with rfl|hm
  ·exact⟨e.2,(jab λne=>dm (L.De ne) (Ag e).2 ((Fz g hr).2 b))▸L.Ao ∅ e⟩
  ·exact c d hm
lemma Il (q:BC g) (i j:BT g)
 (h:Steps (Dv g) (AE g i) (As g j)):i.1=j.1:=by
 by_contra ne
 have r:=(g j.1).walk.fm j.2.2;have f:=CO g i j h;have o:i.2.1.snd=i.1.1:=jab λno=>q _ _ ne _ ((g i.1).walk.sn i.2.2) no _ r (Ef g j) f
 have mem:i.2.1.snd∈S:=by rw[o];exact i.1.2.1
 have p:j.2.1.fst∉S:=λhs=>Ef g j ((g j.1).clean _ r hs)
 have n:=AO g i;have m:=Ax g j;have k:=Ef g j;cases ei:i.2.1.snd<;>cases ej:j.2.1.fst<;>rw[ei] at f mem n<;>rw[ej] at f p m r k
 all_goals try (first|exact n.elim|exact m.elim|solve|cases f)
 case bare.bare b c=>
  obtain rfl:b=c:=sEx (irInj f);exact p mem
 case sink.source t l=>
  exact t.2.1 ((L.wave t.1).AC (oIl (ilInj f▸(a l).2)))
 case sink.AD t d=>
  exact t.2.1 ((L.wave t.1).AC (oIl (ilInj f▸((g j.1).BR d r k).1)))
 case AD.source e l=>
  obtain rfl:=(En g j.1 r).symm;exact(g j.1).Cl e (ilInj f▸L.Ao ∅ e) mem
 case AD.AD e d=>
  have eq:=ilInj f;have x:=L.Ao ∅ d;have v:=sSg.1 m ▸(Ag d).1;have⟨w,s⟩:=DK g h v;have y:AE g i=e.1.snd:=n;have z:As g j=d.1.fst:=m;let u:=w.copy y z;apply((g j.1).BR d r k).2.1;refine⟨_,e,eq▸L.Ao ∅ e,mem,_,u.append d.1.adj.toWalk,?_,?_⟩
  ·simp
  ·intro b hb;rw[dApp,lAp] at hb;rcases hb with old|new
   ·exact s b (by simpa[u] using old)
   ·obtain rfl:=lSg.1 new;exact⟨d.2,x⟩
lemma Fs (d:L.BE ∅):d.1.snd≠L.An ∅ d:=by
 have⟨i,k,eq,b⟩:=L.Ao ∅ d;intro e;have nd:=(L.simple i k).nd;rw[←(L.p i k).ct] at nd;exact(jbh.1 nd).1 ((L.p i k).map_snd_darts ▸
  lr ⟨_,b,e.trans eq.symm⟩)
lemma In {s t:L.Si ∅ Ψ}{v:V}
  (e:v∈L.Az s) (c:v∈L.Az t) (a:Ψ->A):s=t:=by
 have b:=Bg (Fu (a:=a) e) (Fu (a:=a) c);cases s<;>cases t
 all_goals try (first|exact e.elim|exact c.elim|solve|cases b)
 case sink.sink j k=>exact cArg _ (sEx (L.GE j.2 k.2 (ilInj b)))
 case sink.AD j d=>
  exact(Fs d ((sSg.1 c).symm.trans ((sSg.1 e).trans (ilInj b)))).elim
 case AD.sink d j=>
  exact(Fs d ((sSg.1 e).symm.trans ((sSg.1 c).trans (ilInj b).symm))).elim
 case bare.bare _ _=>exact cArg _ (sEx (irInj b))
 case AD.AD _ _=>exact cArg _ (L.Ey.2 ((sSg.1 e).symm.trans (sSg.1 c)))
lemma Jl (f:BC g):iJ (AE g):=by
 intro i j eq;have d:=In (AO g i) (eq▸AO g j) a;have hi:=(g i.1).walk.sn i.2.2;have k:=(g j.1).walk.sn j.2.2;have e:i.1=j.1:=by
  by_contra ne
  by_cases left:i.2.1.snd=i.1.1
  ·exact ne (sEx (left.symm.trans (d.trans ((g j.1).clean _ k (by rw[←d,left];exact i.1.2.1)))))
  by_cases right:j.2.1.snd=j.1.1
  ·exact left ((g i.1).clean _ hi (by rw[d,right];exact j.1.2.1))
  exact f _ _ ne _ hi left _ k right (cArg (L.Ak a ∅) d)
 have⟨c,i⟩:=i;have⟨b,j⟩:=j;dsimp at e;subst b;have nd:=(g c).path.nd.tail;rw[←(g c).walk.map_snd_darts] at nd;exact cArg (Sigma.mk c) (sEx (jay nd i.2 j.2 d))
lemma Ih (d:L.BE ∅):¬Steps (Dv g) d.1.snd d.1.fst:=by
 let R (u v:V):=∃e:L.BE ∅,e.1.fst=u/\e.1.snd=v;have⟨i,k,_,t⟩:=d.2;have c {u v} (p:wk G u v) (w:∀e∈p.darts,e∈L.BE ∅)
   (o:Acc R u):∀x∈wS p,Acc R x:=by
  induction p with
  | nil=>exact λ_ h=>lSg.1 h ▸o
  | @cons u b _ adj q ih=>
   exact λ_ h=>(lCs.1 h).elim (λeq=>eq▸o)
    (ih (λd t=>w d (lCm _ t)) (by
     constructor;rintro x ⟨f,rfl,eq⟩;have r:f=⟨⟨(u,b),adj⟩,w _ jbc⟩:=L.Ey.2 eq;exact r▸o) _)
 have A:=c _ (λe r=>⟨i,k,by simp,r⟩) (by
  constructor;rintro x ⟨e,_,eq⟩;have j:L.An ∅ e=L.s i k:=jab λne=>
   dm (L.De ne) (Ag e).2 ⟨i,k,rfl,by rw[eq];exact(L.p i k).sm⟩
  exact(Fs e (eq.trans j.symm)).elim) _ ((L.p i k).fm t)
 have y {x} (h:Acc (TransGen R) x):¬TransGen R x x:=by
  induction h with
  | intro _ _ ih=>exact λa=>ih _ a a
 intro n;have l {z} (b:Steps (Dv g) d.1.snd z):TransGen R d.1.fst z:=by
  induction b with
  | refl=>exact .single ⟨d,rfl,rfl⟩
  | tail _ step ih=>
   obtain⟨e,rfl,rfl,_⟩:=step;exact ih.tail ⟨e,rfl,rfl⟩
 exact y A.transGen (l n)
lemma GR (c:L.BB S) {s} (a:s∈wS (g c).walk)
 (ne:s≠.source (g c).label):∃i:BT g,i.2.1.snd=s:=by
 rw[←(g c).walk.ct] at a;have h:=(lCs.1 a).rl ne;rw[←(g c).walk.map_snd_darts] at h;have⟨d,b,eq⟩:=lm h;exact⟨⟨c,⟨d,b⟩⟩,eq⟩
lemma Cy {s:L.Si ∅ Ψ} (f:s∈S)
  (b:∀l,s≠.source l) {v} (d:v∈L.Az s):∃i,AE g i=v:=by
 let c:L.BB S:=⟨s,f,λh=>by have⟨_,l,_,e⟩:=sUn.1 h;exact b l e⟩
 have⟨i,eq⟩:=GR g c (g c).walk.em (b _);have a:=AO g i;change i.2.1.snd=s at eq;rw[eq] at a;refine⟨i,?_⟩;cases s<;>first|exact d.elim|exact(sSg.1 a).trans (sSg.1 d).symm
abbrev BU (v:V):=v∈L.Am a S\/v∈ran (As g)
lemma Db {u k} (b:Steps (BF g) u k) (d:k∈L.Am a S):
 ∃t,Steps (Dv g) u t/\BU g t:=by
 induction b using hIO with
 | refl=>exact⟨_,.refl,oIl d⟩
 | head step _ ih=>
  rcases step with old|⟨i,rfl,_⟩
  ·have⟨t,h,c⟩:=ih;exact⟨t,h.head old,c⟩
  ·exact⟨_,.refl,oIr ⟨i,rfl⟩⟩
lemma Im {v t} (h:Steps (Dv g) v t) (e:t∉L.entry a S):v∉L.entry a S:=by
 induction h using hIO with
 | refl=>exact e
 | head step _ ih=>
  obtain⟨d,rfl,rfl,b,_⟩:=step;exact λc=>ih (L.FZ a d b ⟨_,c,oIl rfl⟩).1
lemma Cu (c:L.BB S) {s} (a:s∈wS (g c).walk)
 (ne:∀l,s≠.source l) {v} (b:v∈L.Az s):∃i,AE g i=v:=by
 have⟨i,eq⟩:=GR g c a (ne _);have h:=AO g i;rw[eq] at h;refine⟨i,?_⟩;cases s<;>first|exact b.elim|exact(sSg.1 h).trans (sSg.1 b).symm
lemma CS (o:Du a S) (w:∀i,(a i).1∉ran (L.s i.1))
 (x:∀c e,e∈L.Cr ∅ (a (g c).label).1->.AD e∉ wS (g c).walk)
 (k:BC g) (i:BT g) {l:Ψ} (src:i.2.1.fst=.source l)
 {t} (y:t∈L.track (a l).1) (D:BU g t):t=As g i:=by
 have hi:=(g i.1).walk.fm i.2.2;have A:=Ef g i;rw[src] at hi A;rcases D with hb|⟨j,rfl⟩
 ·exfalso;rcases hb.1 with⟨⟨v,⟨s,live,recv⟩,edge⟩,_⟩|⟨n,stable⟩
  ·have⟨j,q,F,H⟩:=L.EI a (λB=>A ((g i.1).clean _ hi B)) live ⟨t,y,v,recv,edge⟩;have⟨v,C,B⟩:=o l j q F;exact H v C B
  ·exact(L.Bj (a l).2 (L.El (leMaxL l.1 n) ((L.wave l.1).AC (oIl (a l).2)) (w l)) y).2 (stable _ (leMaxR ..))
 ·have p:=Bg (s:=.source l) (t:=j.2.1.fst) y (EC (Ax g j));have u:=(g j.1).walk.fm j.2.2;have G:i.1=j.1:=jab λne=>k _ _ ne _ hi A _ u (Ef g j) p
  have⟨b,i⟩:=i;have⟨c,j⟩:=j;dsimp at G;subst c;change L.Ak a ∅ (.source l)=L.Ak a ∅ j.1.fst at p;change j.1.fst∈_ at u;have r:=Ax g ⟨b,j⟩;change _∈BP a j.1.fst at r;have nd:=(g b).path.nd;rw[←(g b).walk.map_fst_darts_append] at nd;obtain rfl:i=j:=sEx (jay (jbg.1 nd).1 i.2 j.2 (by
   cases ej:j.1.fst with
   | sink _=>rw[ej] at r;exact r.elim
   | bare _=>rw[ej] at p;cases p
   | AD d=>
    rw[ej] at p u;exact(x b d ((ilInj p).symm.trans (cArg (λz:Ψ=>(a z).1) (En g _ hi))▸L.Ao ∅ d) u).elim
   | source m=>
    rw[ej] at u;exact src.trans (cArg Bf.source ((En g _ hi).trans (En g _ u).symm))));rfl
lemma Ip [WfLT I] (H:Du a S) (F:∀i,(a i).1∉ran (L.s i.1))
 (Q:∀c e,e∈L.Cr ∅ (a (g c).label).1->.AD e∉ wS (g c).walk)
 (K:BC g) {v k} (Y:k∈L.Am a S) (C:Steps (BF g) v k)
 (z:∀u,¬BF g u v):v∈A:=by
 have⟨t,o,x⟩:=Db g C Y;have q:=Im g o ((by
   rcases x with hk|⟨i,rfl⟩
   ·exact hk.2
   ·exact λb=>Hb g H i ⟨_,b,oIl rfl⟩));have m:¬∃i,AE g i=v:=λ⟨i,e⟩=>z _ (oIr ⟨i,rfl,e⟩)
 by_cases O:∃u,v∈L.track u
 ·have⟨u,n,P,src,U⟩:=O;rw[←(L.p n P).ct] at U;rcases lCs.1 U with origin|later
  ·rcases L.GY P with ground|⟨j,hj,_,eq⟩
   ·exact origin▸ground
   let b:L.fresh:=⟨j,hj⟩;have V:=origin.trans eq.symm;by_cases N:(.sink b:L.Si ∅ Ψ)∈S
   ·exact(m (Cy g N (by intro l;simp) V)).elim
   ·exact(q ⟨.sink b,⟨b,.nil,by simp[Fw],by simpa using N⟩,V⟩).elim
  rw[←(L.p n P).map_snd_darts] at later;have⟨e,Z,eq⟩:=lm later;let d:L.BE ∅:=⟨e,n,P,by simp,Z⟩
  change d.1.snd=v at eq;subst v;by_cases N:.AD d ∈S
  ·exact(m (Cy g N (by intro l;simp) rfl)).elim
  by_cases r:d.1.fst∈L.Am a S
  ·exact(q (L.FZ a d N (r.1.rr (L.Gn d)).1).1).elim
  by_cases E:d.1.fst∈ran (As g)
  ·have⟨i,hi⟩:=E;have h:=Ax g i;have w:=(g i.1).walk.fm i.2.2;cases si:i.2.1.fst with
   | sink _=>rw[si] at h;exact h.elim
   | bare b=>
    rw[si] at h;exact(b.2.2 ⟨_,hi.symm.trans (sSg.1 h)▸(Ag d).1⟩).elim
   | AD f=>
    rw[si] at h w;have ef:=L.Ey.1 ((sSg.1 h).symm.trans hi);subst f;exact(m (Cu g _ w (by intro l;simp) rfl)).elim
   | source l=>
    rw[si] at h;have W:=hi▸h;exact(Ih g d (((CS g H F Q K i si ((Fz g o).1 ((jab λne=>dm (L.De ne) (Ag d).1 W)▸(Ag d).2)) x).trans hi)▸o)).elim
  ·exact(z _ (oIl ⟨d,rfl,rfl,N,E,r⟩)).elim
 ·have R:v=t:=by
   rcases o.cases_head with e|⟨_,⟨d,rfl,_⟩,_⟩
   ·exact e
   ·exact(O ⟨_,(Ag d).1⟩).elim
  subst t;rcases x with hb|⟨i,eq⟩
  ·exact(m (Cy g (L.IM a (⟨v,(hb.1.elim And.right
    (λJ _ _ p=>⟨v,p.sm,J⟩)),O⟩) hb) (by intro l;simp) rfl)).elim
  ·have h:=Ax g i;have w:=(g i.1).walk.fm i.2.2;rw[eq] at h;cases si:i.2.1.fst with
   | source _=>rw[si] at h;exact(O ⟨_,h⟩).elim
   | AD d=>rw[si] at h;exact(O ⟨_,sSg.1 h ▸(Ag d).1⟩).elim
   | sink _=>rw[si] at h;exact h.elim
   | bare b=>
    rw[si] at h w;exact(m (Cu g _ w (by intro l;simp) h)).elim
open Cardinal Order in
lemma Bn [WfLT I][RegOrder I][OrderBot I]
 (b:FW G A B) (d:az0< cof I):L.DC:=by
 intro Ψ D a inj e
 have⟨S,l,cut,roof,m,g,i,j,f⟩:=L.HV b d D a inj e
 have⟨s,p,h,c⟩:=Jk G A (L.Am a S) (BF g)
  (Dm g) (Iq g (JO g i f)) (λ_ hk _=>Dn g cut e hk)
  (λk _=>(by
    apply Ji (Dv g) _ _ _ (Di g) _ _ (Il g f)
    ·intro c;let T:={d:L.FG.Dart // d∈(g c).walk.darts};have:Finite T:=(g c).walk.darts.fs.to_subtype;apply(Set.finite_range (λd:T=>⟨c,d⟩)).subset
     rintro⟨b,i⟩ rfl;exact⟨i,rfl⟩
    ·exact λw=>(fS' w).preimage (Jl g f).injOn)) (λ_ hk _ hr=>Ip g cut e i f hk hr)
 have⟨k,eq⟩:=GZ b roof s p (λk=>(h k).1) (λk=>(h k).2.1) c (a l).2
 exact CR g b l m j k.2 (eq▸(h k).2.2 _ (p k).sm)
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y)
lemma Je {u v x z:V} (p:wk G u v) (q:wk G x z) {l:List V}
 (eq:wS q=wS p ++ l):∃w:wk G v z,wS w=v::l:=by
 induction p generalizing x with
 | @nil u=>
  exact⟨q.copy (by
   rw[←q.ct] at eq;exact(List.cons.inj eq).1) rfl,(wCopy ..).trans eq⟩
 | cons adj p ih=>
  cases q with
  | nil=>
   have a:=cArg List.length eq;simp at a
  | cons _ q=>exact ih q (List.cons.inj eq).2
lemma Ir {i j} (le:i<=j):
 ∃(b:L.T i->V) (w:∀k,wk G k.1 (b k)),
  (∀k,(w k).IsPath/\(L.s i k∈ran (L.s j)->∃f:L.T j,b k=f.1/\L.s j f=L.s i k/\wS (L.p j f)=wS (L.p i k) ++ (wS (w k)).tail)/\
   ∀v∈wS (w k),v∈L.track (L.s i k)/\v∈Rf G B (L.T j)/\(v=k.1\/v∉Rf G B (L.T i)))/\Pw λi j=>Dj {z|z∈wS (w i)} {z|z∈wS (w j)}:=by
 have m (k):∃(z:V) (w:wk G k.1 z),w.IsPath/\(L.s i k∈ran (L.s j)->∃f:L.T j,z=f.1/\L.s j f=L.s i k/\
    wS (L.p j f)=wS (L.p i k) ++ (wS w).tail)/\∀v∈wS w,v∈L.track (L.s i k)/\v∈Rf G B (L.T j)/\(v=k.1\/v∉Rf G B (L.T i)):=by
  by_cases a:L.s i k∈ran (L.s j)
  ·have⟨t,d⟩:=a;have⟨q,l,eq,e⟩:=(L.Cz i j le t).rl (λn=>n _ (L.p j t).sm (d▸L.AL i k))
   have u:q=k:=jab λne=>dm (L.Ae i ne)
    (L.p i q).sm (by rw[(L.Bm eq).symm.trans d];exact(L.p i k).sm)
   subst q;have⟨w,r⟩:=Je _ _ eq;have tail:wS (L.p j t)=(wS (L.p i k)).dropLast ++ wS w:=by
    rw[eq,r,←sA,←jas,(L.p i k).dropLast_support_concat]
   refine⟨_,w,(iD _).2 (jbg.1 (tail▸(L.simple j t).nd)).2.1,
    λ_=>⟨t,rfl,d,by simpa[r] using eq⟩,λv o=>⟨⟨j,t,d,tail▸mAR _ o ⟩,L.BJ j t (tail▸mAR _ o),?_⟩⟩
   exact(lCs.1 (r▸o)).imp_right (e v)
  ·refine⟨_,.nil,Walk.IsPath.nil,λh=>(a h).elim,λv o=>?_⟩
   obtain rfl:=lSg.1 o;exact⟨⟨i,k,rfl,(L.p i k).em⟩,L.mono le (Ac k.2),oIl rfl⟩
 choose b w valid using m
 refine⟨b,w,valid,λk t ne=>dr λz hk ht=>?_⟩
 exact dm (L.De (λeq=>dm (L.Ae i ne)
  (L.p i k).sm (by rw[eq];exact(L.p i t).sm))) ((valid k).2.2 z hk).1 ((valid t).2.2 z ht).1
end Ladder
section
open Set Cardinal Order
lemma Co {S T:sT V}
 (h:S⊆Rf G B T):Rf G B S⊆Rf G B T:=by
 intro v d b hb p;have⟨s,c,a⟩:=d b hb p;have⟨t,e,mem⟩:=h a b hb (p.dropUntil s c);exact⟨t,p.ds c e,mem⟩
lemma JQ {D T:sT V}
 (c:D⊆Rf G B T) (f:T⊆Es G B T):
 preV val T=Es (G.ind Dᶜ) (preV val B) (preV val T):=by
 refine Subset.antisymm (λz hz=>?_) (λ_ h=>h.1)
 have⟨_,b,hb,p,only⟩:=f hz;let q:=p.toPath.1;have d (x) (n:x∈wS q):=only x (p.ps n);refine⟨hz,_,hb,(q.ind Dᶜ (λ x (n:x∈wS q)=>by
  intro r;have⟨t,o,mem⟩:=c r b hb (q.dropUntil x n);have i:=d t (q.ds n o) mem ▸o;by_cases e:x=z.1
  ·exact z.2 (e▸r)
  have⟨l,eq⟩:=q.support_dropUntil_suffix_support n;cases l with
  | nil=>
   have m:z.1=x:=by
    change wS (q.dropUntil x n)=wS q at eq;rw[←(q.dropUntil x n).ct,←q.ct] at eq;exact(List.cons.inj eq).1.symm
   exact e m.symm
  | cons u l=>
   have nd:=p.toPath.2.nd;change (wS q).Nodup at nd;rw[←q.ct] at nd;exact(jbh.1 nd).1 (by rw[←eq];exact mAR _ i))),λt o hit=>sEx (d _ (Ah o) hit)⟩
structure Bb (G:UG V) where
 T:sT V
 s:T->V
 p:∀k,wk G (s k) k.1
def BQ  (W:Fm G A):Bb G:=
 ⟨W.K,W.s,W.p⟩
abbrev Ladder.rung {I:Type}[LinOrd I]{y:I->V}
  (L:Ladder G A B y) (i:I):Bb G:=⟨L.T i,L.s i,L.p i⟩
private abbrev remainder (G:UG V) (B T:sT V):=(Rf G B T \T)ᶜ
private abbrev boundary (G:UG V) (B T:sT V):sT (remainder G B T):=preV val T
def AW (G:UG V) (B T:sT V)
  (U:sT (boundary G B T)):sT V:=by
 exact if h:NE (HL (G.ind (remainder G B T)) (boundary G B T) (preV val B) U (max az0 (#U))) then val '' (jac h).altitude.choose else ∅
lemma Ga (G:UG V) (B T:sT V) (U:sT (boundary G B T)):
 #(AW G B T U)<=max az0 (#U):=by
 dsimp only[AW]
 split
 next h=>exact mIL.trans (jac h).altitude.cs.1
 next=>simp
namespace Ladder
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][OrderBot I]
variable {y:I->V} (L:Ladder G A B y)
abbrev Ed (i:I):=(Rf G B (L.T i) \L.T i)ᶜ
private abbrev Boundary (i:I):sT (L.Ed i):=val ⁻¹' L.T i
def Dw (i j:I) (U:sT (L.Boundary i)):Prop:=
 ∃(E:sT (L.Boundary i)) (d:L.Boundary i->L.Ed i)
    (p:∀a,(G.ind (L.Ed i)).Walk a.1 (d a)),#E< cof I/\(∀a,(d a).1∈L.T j/\(a∈U->(d a).1∈B)/\(p a).IsPath)/\
    (Pw λi j=>Dj {z|z∈wS (p i)} {z|z∈wS (p j)})/\(∀a z,z∈wS (p a)->z.1∈Rf G B (L.T j))/\∀a∉E,∃f:L.T j,(d a).1=f.1/\L.s j f=L.s i ⟨a.1.1,a.2⟩/\
     wS (L.p j f)=wS (L.p i ⟨_,a.2⟩) ++ (wS (p a)).tail.map val
lemma JK (W:FW G A B) (v:az0< cof I)
 (ih:∀ν,az0<=ν->ν< cof I->Af ν/\Eo ν) (i:I)
 (res:FW (G.ind (L.Ed i)) (L.Boundary i) (preV val B))
 (U:sT (L.Boundary i)) (o:#U< cof I):
 ∀j,i<=j->AW G B (L.T i) U⊆Rf G B (L.T j)->(∀C K,C⊆Rf G B (L.T j)->WE G C B K->Rf G B K⊆Rf G B (L.T j))->L.Dw i j U:=by
 let R:=L.Ed i;let H:=G.ind R;let C:=L.Boundary i;let μ:=max az0 (#U);have V:=(ih μ (leMaxL ..) (mL v o)).2 R H C (preV val B) res U rfl;let h:=jac V;let Y:=h.altitude.choose;have⟨sm,K,n,u⟩:=h.altitude.cs;let X:=val '' Y;have eq:AW G B (L.T i) U=X:=dP V;rw[eq];intro j le roof dom;let T:sT R:=val ⁻¹' L.T j;have c:(Rf G B (L.T i) \L.T i)⊆Rf G B (L.T j):=sS.trans (L.mono le);have pre:C∪Y=val ⁻¹' (L.T i∪X):=by ext z;simp[C,Boundary,X]
 rw[pre] at n;have⟨b,w,g,N⟩:=L.Ir le;let k (a:C):L.T i:=⟨a.1.1,a.2⟩;have J:iJ k:=λ_ _ e=>sEx (sEx (cArg (λt:L.T i=>t.1) e))
 have ins (a:C) (z) (hz:z∈wS (w (k a))):z∈R:=by
  rintro⟨hr,out⟩;exact out ((g _).2.2 z hz |>.2.2.rr (λno=>no hr)▸a.2)
 let ref (a:C):=(w (k a)).ind R (ins a);let f (a:C):R:=⟨b (k a),ins _ _ (w (k a)).em⟩;let D:={a:C|L.s i (k a)∉ran (L.s j)};have y:#D< cof I:=by
  exact(cardInj (f:=(λ(a:D)=>⟨k a.1,a.2⟩)) (λ_ _ e=>sEx (J (cArg val e)))).trans_lt
   (L.GJ v (L.Bn W v) i j)
 let ν:=max μ (#D);have lt:=mL (mL v o) y;have⟨E,d,p,es,Z,dis,r,S⟩:=({ h with
  small:=h.small.trans (leMaxL ..)
  altitude:=⟨Y,sm.trans (leMaxL ..),K,pre▸n,u⟩ }).Ic ((leMaxL ..).trans (leMaxL ..))
  (λξ large le=>(ih ξ large (le.trans_lt lt)).1) (by
   apply Co;apply u.trans;apply Co;intro z hz;apply(DY c z).2;exact dom _ _ (uS (uS (λ_ hz=>L.mono le (Ac hz)) roof) c) (ET n) (Ac (oIr ⟨z,hz,rfl⟩)))
  (JQ c (L.trim j).le) f ref
  (λa=>by
   apply(iD _).2;apply List.Nodup.of_map (f:=val);have eq:=cArg wS ((w (k a)).mapInd (ins a));rw[wMap] at eq;exact eq▸(g _).1.nd)
  (λa b ne=>dr λz ha hb=>dm (N (J.ne ne)) (Ah ha) (Ah hb))
  (λa _ z hz=>(DY c z).2 ((g _).2.2 _ (Ah hz)).2.1)
  ((cardSub (by
   intro a ha present;have⟨t,eq,_,_⟩:=(g (k a)).2.1 present;apply ha;change b (k a)∈L.T j;exact eq▸t.2)).trans (leMaxR ..))
 refine⟨E∪D,d,p,(mUL _ _).trans_lt (aLOL v.le (es.trans_lt lt) y),Z,dis,
  λa z hz=>(DY c z).1 (r a z hz),λa ha=>?_⟩
 have⟨t,eq,src,ext⟩:=(g (k a)).2.1 (jab λmiss=>ha (oIr miss))
 have F:=S a (λh=>ha (oIl h))
 have l:=cArg wS ((w (k a)).mapInd (ins a));rw[wMap] at l;change (wS (ref a)).map val=_ at l;refine⟨t,(cArg val (by
  have M {x z:R} (q:wk H x z):(wS q).getLast?=some z:=by
   rw[←q.dropLast_support_concat,List.getLast?_concat]
  exact soInj ((M (p a)).symm.trans ((cArg List.getLast? F).trans (M (ref a)))))).trans eq,src,?_⟩;rw[F,jba,l];exact ext
end Ladder
end
section
open Set Cardinal Order
abbrev BT (I V:Type) [LinOrd I]:={Z:sT V // #Z<=cof I}
def Ds {I:Type}[LinOrd I][WfLT I][RegOrder I]
  (Z:BT I V):Z.val ↪ I:=
 ((lD ..).1 (Z.2.trans_eq cardCof)).some
def Cg {I:Type}[LinOrd I][WfLT I][RegOrder I]
  (i:I) (h:Iio i->BT I V):sT V:=
 {v | ∃j:Iio i,∃hv:v∈(h j).1,Ds (h j) ⟨v,hv⟩ < i}
lemma HG {I:Type}[LinOrd I][WfLT I][RegOrder I]
  [OrderBot I] (r:az0< cof I) (Z:I->sT V) (g:∀i,#(Z i)<=cof I):
  let D i:=Cg i (λj=>⟨_,g j.1⟩)
  mT D/\(∀i,#(D i)< cof I/\D i⊆⋃ j< i,Z j)/\(∀U⊆⋃ j,Z j,#U< cof I->∃i,U⊆D i)/\∀i,(∀j< i,∃k,j< k/\k< i)->D i=⋃ j< i,D j:=by
 let d (i:I):=Ds (I:=I) ⟨Z i,g i⟩;let D (i:I):=Cg i (λj=>⟨_,g j.1⟩)
 have p:mT D:=λ_ _ le _ ⟨j,s,h⟩=>⟨⟨j.1,j.2.trans_le le⟩,s,h.trans_le le⟩
 refine⟨p,λi=>⟨?_,λv ⟨j,s,_⟩=>mem_iUnion₂.2 ⟨j.1,j.2,s⟩⟩,?_,?_⟩
 ·have m (v:D i):∃j< i,∃h:v.1∈Z j,d j ⟨v.1,h⟩ < i:=by
   have⟨j,s,lt⟩:=v.2;exact⟨j.1,j.2,s,lt⟩
  choose j lt mem f using m
  let q (v:D i):Iio i × Iio i:=(⟨j v,lt v⟩,⟨_,f v⟩);have inj:iJ q:=by
   intro x y h;have e:j x=j y:=cArg (λa:Iio i × Iio i=>a.1.1) h
   have n:=cArg (λa:Iio i × Iio i=>a.2.1) h
   change d (j x) ⟨x.1,mem x⟩=d (j y) ⟨y.1,mem y⟩ at n;have A:x.1∈Z (j y):=e▸mem x;exact sEx (cArg (λz:Z (j y)=>z.1) ((d _).injective (by
    have l {b c:I} (e:b=c) {v} (h:v∈Z b):d b ⟨v,h⟩=d c ⟨v,e▸h⟩:=by subst c;rfl
    exact(l e (mem x)).symm.trans n)))
  have lt:=(mk_Iio_lt i (ord_cardinalMk (α:=I))).trans_eq cardCof.symm;exact(cardInj inj).trans_lt (by simpa only[mk_prod,Cardinal.lift_id] using mul_lt_of_lt r.le lt lt)
 ·intro U sub small
  choose j hit using λu:U=>sUn.1 (sub u.2)
  let o (u:U):=max (j u) (d (j u) ⟨u.1,hit u⟩);have w:¬IsCofinal (ran o):=λh=>(cL h).not_gt (mRL.trans_lt small)
  have⟨i,f⟩:=not_isCofinal_iff.1 w;exact⟨i,λv s=>⟨⟨_,(leMaxL ..).trans_lt (f _ ⟨_,rfl⟩)⟩,
   hit ⟨v,s⟩,(leMaxR ..).trans_lt (f _ ⟨⟨v,s⟩,rfl⟩)⟩⟩
 ·intro i limit;refine Subset.antisymm ?_ (iUnion₂_subset λj h=>p h.le)
  rintro v ⟨j,s,sm⟩;have⟨k,t,hi⟩:=limit _ (mL j.2 sm);exact mem_iUnion₂.2 ⟨k,hi,⟨j.1,(leMaxL ..).trans_lt t⟩,s,(leMaxR ..).trans_lt t⟩
lemma IJ {I Q:Type}[LinOrd I][WfLT I]
 (G:UG V) (A B:sT V) (d:Q->V)
 (next:∀i:I,(Iio i->Bb G × Q)->Bb G->Q):
 ∃(q:I->Q) (L:Ladder G A B (d ∘ q)),
  (∀i,q i=next i (λj=>(L.rung j.1,q j.1)) (L.rung i))/\(∀i,FW (G.ind (L.Ed i)) (L.Boundary i) (preV val B))/\
  ∀i C K,C⊆Rf G B (L.T i)->WE G C B K->Rf G B K⊆Rf G B (L.T i):=by
 let M:=Σ S:sT V,Fm G S × Q;let c {i:I} (h:Iio i->M):=A∪ran (λj=>d (h j).2.2)
 let e {i:I} (h:Iio i->M) (W:Fm G (c h)):=
  W.AS B/\∀j,(h j).2.1.Bd W/\(h j).2.1.Ai W B
 let g {i:I} (h:Iio i->M):Fm G (c h):=
  if E:∃W,e h W then E.choose else
   ⟨∅,λj=>j.2.elim,λj=>j.2.elim,λj=>j.2.elim,λj=>j.2.elim,λ{j}=>j.2.elim⟩
 let u (i:I) (f:∀j,j< i->M):M:=
  let h (j:Iio i):=f j.1 j.2
  ⟨c h,g h,next i (λj=>(BQ (h j).2.1,(h j).2.2)) (BQ (g h))⟩
 let D:=wfLt.fix (C:=λ_:I=>M) u
 let n (i:I) (j:Iio i):=D j.1;have b (i):D i=u i (λj _=>D j):=wfLt.fix_eq _ i
 let q (i):=(D i).2.2;have src (i):(D i).1=A∪(d ∘ q) '' Iio i:=by
  calc
   _=c (n i):=cArg Sigma.fst (b i)
   _=_:=by ext z;simp[c,n,q,Function.comp]
 have v:mT (λi=>(D i).1):=λi j le=>by
  change (D i).1⊆(D j).1;rw[src,src];exact uR _ (image_mono (Iio_subset_Iio le))
 let W (i):=(D i).2.1;have a (i):(W i).AS B/\∀j< i,(W j).Bd (W i)/\(W j).Ai (W i) B:=by
  induction i using(wfLt:wF ((· < ·):I->I->Prop)).induction with
  | h i ih=>
   have E:∃w,e (n i) w:=Fm.Gh (λj:Iio i=>W j.1)
    (λ_ _ h=>v h) (λ(j:Iio i)=>(v j.2.le).trans (subset_of_eq (cArg Sigma.fst (b i)))) (λj=>(ih _ j.2).1) (λj k le=>by
     rcases(show j.1<=k.1 from le).eq_or_lt with eq|lt
     ·rw[eq];exact⟨λ_ _ _=>rfl,λt=>oIr ⟨t,[],by simp,by simp⟩⟩
     ·exact(ih _ k.2).2 _ lt)
   have F:e (n i) (g (n i)):=by
    simpa only[g,dP E] using E.cs
   change ((D i).2.1.AS B/\∀j< i,(W j).Bd (D i).2.1/\(W j).Ai (D i).2.1 B);rw[b];exact⟨F.1,λj hj=>F.2 ⟨j,hj⟩⟩
 have o (i j:I) (le:i<=j):(W i).Bd (W j)/\(W i).Ai (W j) B:=by
  rcases le.eq_or_lt with rfl|lt
  ·exact⟨λ_ _ _=>rfl,λt=>oIr ⟨t,[],by simp,by simp⟩⟩
  ·exact(a j).2 i lt
 have l (i):=(W i).wave (a i).1.1;refine⟨q,(⟨_,_,_,λi=>src i▸l i,
  λi=>Subset.antisymm (a i).1.2.2 (λ_ h=>h.1),
  λi j le=>(a j).1.2.1 _ (v le) _ (l i),λi t=>src i▸(W i).src t,
  λi=>(W i).path,λi=>(W i).Aj,λi j h=>(o i j h).1,λi j h=>(o i j h).2⟩),?_,λi=>Gu (l i) (a i).1.2.2
  ((a i).1.2.1 _ Subset.rfl),λi _ _ sub wave=>
  FE (l i) ((a i).1.2.1 _ Subset.rfl) sub wave⟩
 intro i;change (D i).2.2=next i (λj=>(BQ (W j.1),q j.1)) (BQ (D i).2.1);rw[b]
open scoped Ordinal
lemma Iu {I:Type}[LinOrd I][WfLT I]
 (c:ord #I=typeLT I) (n:az0<=#I):∃e:I × I ↪ I,∀j k,j< e (j,k):=by
 have⟨b⟩:=Cardinal.eq.1 (show #(I × I)=#I by
  simpa only[mk_prod,Cardinal.lift_id] using mul_eq_self n)
 have d (i:I) (h:Iio i->I):∃t,(b.symm i).1< t/\t∉ran h:=by
  let g:=Iic (b.symm i).1∪ran h;have o:#g<#I:=(mUL _ _).trans_lt
   (aLOL n (mk_Iic_lt _ c n) (mRL.trans_lt (mk_Iio_lt i c)))
  have ne:g≠Set.univ:=λeq=>o.ne (by rw[eq,mk_univ])
  grind (splits := 3)
 let f:=wfLt.fix (C:=λ_:I=>I) λi h=>(d i (λj=>h j.1 j.2)).choose
 have l (i):(b.symm i).1< f i/\f i∉ran (λj:Iio i=>f j.1):=by
  have eq:f i=(d i (λj=>f j.1)).choose:=wfLt.fix_eq _ _
  exact eq.symm▸(d i (λj=>f j.1)).cs
 have m {i j:I} (lt:i< j):f i≠f j:=λeq=>(l j).2 ⟨⟨i,lt⟩,eq⟩
 have p:iJ f:=λi j eq=>(lT' i j).rl (λlt=>m lt eq)
  |>.resolve_right (λlt=>m lt eq.symm)
 exact⟨b.toEmbedding.trans ⟨f,p⟩,λj k=>by simpa using(l (b (j,k))).1⟩
lemma BG {I:Type}[LinOrd I][WfLT I][NE V]
 (d:ord #I=typeLT I) (m:az0<=#I):
 ∃n:(i:I)->(Iio i->{S:sT V // #S≤#I})->V,
  ∀(b:I->{S:sT V // #S≤#I}) i v,v∈(b i).1->∃j > i,n j (λk=>b k.1)=v:=by
 have⟨e,lt⟩:=Iu d m;let f:V:=jaa V;have l (Z:{S:sT V // #S≤#I}):=
  (lD ..).1 Z.2
 let a (Z):=(l Z).some;let c (Z:{S:sT V // #S≤#I}) (k:I):=if h:∃z,a Z z=k then h.choose.1 else f;have g (Z:{S:sT V // #S≤#I}) (z):c Z (a Z z)=z.1:=by
  have h:∃t,a Z t=a Z z:=⟨z,rfl⟩;exact(dP h).trans (cArg val ((a Z).injective h.cs))
 let n (i:I) (o:Iio i->{S:sT V // #S≤#I}):=
  if h:∃p,e p=i then c (o ⟨h.choose.1,(lt h.choose.1 h.choose.2).trans_le h.cs.le⟩) h.choose.2 else f
 refine⟨n,?_⟩;intro b i v q;let z:(b i).1:=⟨v,q⟩;let p:=(i,a (b i) z);have h:∃t,e t=e p:=⟨p,rfl⟩;refine⟨e p,lt ..,?_⟩;dsimp only[n];rw[dP h];change c (b h.choose.1) h.choose.2=v;rw[e.injective h.cs];exact g _ z
lemma IT {I:Type}[LinOrd I][WfLT I][RegOrder I]
 [nM I] [OrderBot I] [NE V] (c:az0< cof I) (G:UG V) (A B d:sT V)
 (n:#d<=cof I)
 (a:Bb G->Bb G->sT V->sT V)
 (f:∀r t (D:sT V),#D< cof I->#(a r t D)<=cof I):
 ∃(y:I->V) (L:Ladder G A B y) (Z:sT V) (D:I->sT V),
  d⊆Z/\#Z<=cof I/\ran y=Z/\mT D/\(∀i,#(D i)< cof I/\D i⊆Z)/\(∀U⊆Z,#U< cof I->∃i,U⊆D i)/\(∀i j k,a (L.rung i) (L.rung j) (D k)⊆Z)/\
  (∀i,FW (G.ind (L.Ed i)) (L.Boundary i) (preV val B))/\∀i C K,C⊆Rf G B (L.T i)->WE G C B K->Rf G B K⊆Rf G B (L.T i):=by
 let e (r t:Bb G) (U:sT V):=if #U< cof I then a r t U else ∅;have l (r t U):#(e r t U)<=cof I:=by
  dsimp[e]
  split
  next h=>exact f _ _ _ h
  next=>simp
 let batch (i:I) (h:Iio i->Bb G × BT I V) (k:Iio i):=
  Cg k.1 (λj=>(h ⟨j.1,j.2.trans k.2⟩).2)
 let v (i:I) (h:Iio i->Bb G × BT I V) (_:Bb G):BT I V:=
  ⟨(d∪{jaa V})∪⋃ r:Iio i,⋃ t:Iio i,⋃ k:Iio i,e (h r).1 (h t).1 (batch i h k),by
   have sm:=(mSL (Iio i)).trans_eq (cardCof (α:=I)).symm;exact CF c.le (CF c.le n ((cardCount.2 (cS _)).trans c.le)) (Ce c.le sm _ λ_=>
    Ce c.le sm _ λ_=>Ce c.le sm _ λ_=>l ..)⟩
 have⟨y,L,F,p,o,rangeY,s,w⟩:=(show ∃(y:I->V) (L:Ladder G A B y) (Z:I->BT I V),
    (∀i,Z i=v i (λj=>(L.rung j.1,Z j.1)) (L.rung i))/\(∀i v,v∈(Z i).1->∃j > i,y j=v)/\(∀i,y i=jaa V∨∃k,y i∈(Z k).1)/\(∀i,FW (G.ind (L.Ed i)) (L.Boundary i) (preV val B))/\
    ∀i C K,C⊆Rf G B (L.T i)->WE G C B K->Rf G B K⊆Rf G B (L.T i) from by
   have⟨d,a⟩:=BG (V:=V) (ord_cardinalMk (α:=I)) (c.le.trans_eq cardCof);let c (Z:BT I V):{S:sT V // #S≤#I}:=⟨Z.val,Z.2.trans_eq cardCof⟩;let raw (i:I) (n:Iio i->BT I V):=d i (λj=>c (n j))
   let b (i:I) (n:Iio i->BT I V):=if ∃j,raw i n∈(n j).1 then raw i n else jaa V
   let next (i:I) (n:Iio i->Bb G × (BT I V × V)) (t):=
    (v i (λj=>((n j).1,(n j).2.1)) t,b i (λj=>(n j).2.1))
   have⟨q,L,f,g,l⟩:=IJ G A B Prod.snd next;refine⟨_,L,_,λi=>cArg fst (f i),?_,?_,g,l⟩
   ·intro i v o;have⟨j,lt,h⟩:=a (λk=>c (q k).1) i v o
    change raw j (λk=>(q k.1).1)=v at h
    have hit:∃k:Iio j,raw j (λk=>(q k.1).1)∈(q k.1).1.1:=⟨⟨i,lt⟩,h.symm▸o⟩
    exact⟨j,lt,(cArg Prod.snd (f j)).trans ((if_pos hit).trans h)⟩
   ·intro i;change (q i).2=jaa V∨∃k,(q i).2∈(q k).1.1;rw[show (q i).2=b i (λk=>(q k.1).1) from cArg Prod.snd (f i)]
    unfold b;split
    next h=>have⟨k,h⟩:=h;exact oIr ⟨k.1,h⟩
    next=>exact oIl rfl);let Z:=⋃ i,(F i).1;let D (i):=Cg i (λj=>F j.1)
 have⟨q,b,g,_⟩:=HG c _ (λi=>(F i).2)
 refine⟨y,L,⋃ i,(F i).1,D,?_,Ce c.le cardCof.ge _ (λi=>(F i).2),?_,q,
  λi=>⟨(b i).1,(b i).2.trans (iUnion₂_subset λj _=>sI (λi=>(F i).1) j)⟩,g,?_,s,w⟩
 ·intro z x;apply sUn.2 ⟨ jaa I,?_⟩;rw[p];exact oIl (oIl x)
 ·apply Subset.antisymm
  ·rintro _ ⟨i,rfl⟩;rcases rangeY i with eq|⟨k,h⟩
   ·apply sUn.2 ⟨i,?_⟩;rw[p];exact oIl (oIr eq)
   ·exact sUn.2 ⟨k,h⟩
  ·intro z x;have⟨i,hi⟩:=sUn.1 x;have⟨j,_,J⟩:=o i z hi;exact⟨j,J⟩
 ·intro i j k z x;have⟨m,E⟩:=eG (max (max i j) k);apply sUn.2 ⟨m,?_⟩;rw[p];refine oIr (sUn.2 ⟨ ⟨i,((leMaxL ..).trans (leMaxL ..)).trans_lt E⟩,sUn.2 ⟨ ⟨j,((leMaxR ..).trans (leMaxL ..)).trans_lt E⟩,sUn.2 ⟨ ⟨k,(leMaxR ..).trans_lt E⟩,?_⟩⟩⟩);change z∈e (L.rung i) (L.rung j) (D k);exact(show e (L.rung i) (L.rung j) (D k)=_ from if_pos (b k).1)▸x
abbrev BX (G:UG V) (B T D:sT V):sT (boundary G B T):=
 (λa=>a.1.1) ⁻¹' D
lemma GU (G:UG V) (B T D:sT V):#(BX G B T D)≤#D:=
 cardInj (f:=λa=>(⟨_,a.2⟩:D))
  (λ_ _ e=>sEx (sEx (sEx (cArg (λx:D=>x.1) e))))
structure DX (B:sT V) (κ:Bl)
  (r t:Bb G) (D:sT V) where
 E:sT (boundary G B r.T)
 d:boundary G B r.T->remainder G B r.T
 p:∀a,(G.ind (remainder G B r.T)).Walk a.1 (d a)
 small:#E< κ
 ends:∀a,(d a).1∈t.T/\(a.1.1∈D->(d a).1∈B)/\(p a).IsPath
 Aj:(Br p)
 roof:∀a z,z∈wS (p a)->z.1∈Rf G B t.T
 keep:∀a∉E,∃f:t.T,(d a).1=f.1/\t.s f=r.s ⟨a.1.1,a.2⟩/\(wS (t.p f))=(wS (r.p ⟨_,a.2⟩)) ++ (wS (p a)).tail.map val
def DX.AK {D:sT V}{κ:Cardinal}
  {r t:Bb G} (w:DX B κ r t D):sT V:=
 ⋃ a:w.E,{z|z∈(wS (w.p a.1)).map val}
lemma DX.Jc {D:sT V}{κ:Cardinal}
 {r t:Bb G} (w:DX B κ r t D) (b:az0< κ):#w.AK< κ:=by
 simpa[AK] using Gi b w.small (λa:w.E=>((wS (w.p a.1)).map val).toFinset)
def BO (B:sT V) (κ:Cardinal)
  (r t:Bb G) (D:sT V):sT V:=by
 exact if h:NE (DX B κ r t D) then (jac h).AK else ∅
lemma Dk (B:sT V) {κ:Cardinal} (a:az0< κ)
 (r t:Bb G) (D:sT V):#(BO B κ r t D)< κ:=by
 unfold BO
 split
 next h=>exact(jac h).Jc a
 next=>simpa using aP.trans a
def Bk {J:Type} (paths:J->sT V) (D:sT V):sT V:=
 ⋃ z:D,⋃ q:{j // z.1∈paths j},paths q.1
lemma GN {J:Type}{κ:Cardinal} (b:az0<=κ) {D:sT V} (d:#D<=κ)
 {paths:J->sT V} (a:∀j,#(paths j)<=κ) (c:Pw λi j=>Dj (paths i) (paths j)):
 #(Bk paths D)<=κ:=by
 apply Ce b d;intro z;have e:({j|z.1∈paths j}).Subsingleton:=
  λ_ ha _ hb=>jab λne=>dm (c ne) ha hb
 exact Ce b ((cardCount.2 e.countable).trans b) _ λj=>a j.1
lemma Gp {J:Type}{paths:J->sT V}{D:sT V}{z:V}
  (a:z∈D) {j} (b:z∈paths j):paths j⊆Bk paths D:=
 λ_ h=>sUn.2 ⟨⟨z,a⟩,sUn.2 ⟨⟨j,b⟩,h⟩⟩
lemma JC {I J:Type}[LinOrd I][WfLT I][RegOrder I]
 [OrderBot I] [nM I] [NE V]   (S:FW G A B)
 (e:az0< cof I) (ih:∀ν,az0<=ν->ν< cof I->Af ν/\Eo ν)
 (M:sT V) (size:#M<=cof I) (H:J->sT V) (finite:∀j,(H j).Countable)
 (Ae:Pw λi j=>Dj (H i) (H j)):
 ∃(y:I->V) (L:Ladder G A B y) (Z:sT V) (C:sT I),
  M⊆Z/\#Z<=cof I/\(∀z∈Z,∃i,y i=z)/\IsClub C/\(∀i∈C,∀u:V,(∃j< i,u∈ran (L.s j))->(∀j< i,∃k,j<=k/\k< i/\u∈ran (L.s k))->u∈ran (L.s i))/\
  (∀j z,z∈H j->z∈Z->H j⊆Z)/\(∀u z,z∈L.track u->z∈Z->L.track u⊆Z)/\∀i U,U⊆Z->#U< cof I->∃j∈C,i< j/\∃w:DX B (cof I) (L.rung i) (L.rung j) U,
   w.AK⊆Z:=by
 let K:=cof I;let paths (r:Bb G) (k:r.T):={z|z∈wS (r.p k)};let f (r:Bb G) (D:sT V):=if #(Bk (paths r) D)<=K then (Bk (paths r) D) else ∅;let alt (r:Bb G) (D:sT V):=AW G B r.T (BX G B r.T D);have⟨y,L,Z,D,base,X,rangeY,_,q,N,o,res,dom⟩:=
  IT e G A B M size (λ(r t:Bb G) (D:sT V)=>(Bk H D∪f r D)∪(alt r D∪BO B K r t D)) (λ r t (D:sT V) (sm:#D< K)=>by
   have h:#(f r D)<=K:=by dsimp only[f];split<;>simp_all
   exact CF e.le (CF e.le (GN e.le sm.le
    (λj=>(cardCount.2 (finite j)).trans e.le) Ae) h)
    (CF e.le ((Ga ..).trans (max_le e.le ((GU ..).trans sm.le)))
     (Dk B e r t D).le))
 have⟨C,club,cont⟩:=L.AA e (L.Bn S e);have single {z:V} (hz:z∈Z):∃k,z∈D k:=by
  have⟨k,h⟩:=N {z} (jbt.2 hz)
   ((cardCount.2 (cS z)).trans_lt e)
  exact⟨k,h (mem_singleton _)⟩
 have g (i:I) (t) {z} (hit:z∈wS (L.p i t)) (hz:z∈Z):
   paths (L.rung i) t⊆Z:=by
  have⟨k,hk⟩:=single hz;intro v hv;apply o i i k (oIl (oIr ?_));rw[show f (L.rung i) (D k)=Bk (paths (L.rung i)) (D k) from if_pos (GN e.le (q k).1.le
   (λt=>(cardCount.2 (wS (L.p i t)).fs.countable).trans e.le) (L.Ae i))];exact Gp (paths:=paths (L.rung i)) hk hit hv
 refine⟨y,L,Z,C,base,X,λ z (hz:z∈Z)=>rangeY.ge hz,club,cont,?_,?_,?_⟩
 ·intro j z hit hz v hv;have⟨k,hk⟩:=single hz;exact o ⊥ ⊥ k (oIl (oIl (Gp hk hit hv)))
 ·rintro u z ⟨i,t,rfl,hit⟩ hz v ⟨j,k,eq,hv⟩;exact g j k (L.p j k).sm (eq▸ g i t hit hz (L.p i t).sm) hv
 ·intro i U sub sm;have⟨k,inc⟩:=N U sub sm;let T:=L.rung i;let R:=BX G B T.T (D k);have small:=(GU G B T.T (D k)).trans_lt (q k).1;have ins:alt T (D k)⊆Z:=λ_ h=>o i i k (oIr (oIl h))
  choose Q hit using λx:alt T (D k)=>rangeY.ge (ins x.2)
  have nc:¬IsCofinal (ran Q):=λc=>(cL c).not_gt (mRL.trans_lt ((Ga G B T.T R).trans_lt (mL e small)))
  have⟨b,bound⟩:=not_isCofinal_iff.1 nc;have⟨n,hn⟩:=eG i;have⟨j,hj,le⟩:=club.isCofinal (max b n);have lt:=hn.trans_le ((leMaxR ..).trans le);have⟨E,d,p,P,W,dis,roof,keep⟩:=L.JK S e ih i (res i) R small j lt.le
   (λx hx=>(L.wave j).AC (oIr ⟨Q ⟨x,hx⟩,
    (bound _ ⟨⟨x,hx⟩,rfl⟩).trans_le ((leMaxL ..).trans le),hit _⟩)) (dom j)
  have h:NE (DX B K (L.rung i) (L.rung j) (D k)):=
   ⟨⟨E,d,p,P,W,dis,roof,keep⟩⟩
  let w:=jac h;exact⟨j,hj,lt,{ w with ends:=λa=>⟨(w.ends a).1,λha=>(w.ends a).2.1 (inc ha),(w.ends a).2.2⟩ },(λ_ x=>o i j k (oIr (oIr
   (by rwa [BO,dP h]))))⟩
end
namespace Ladder
open Set Cardinal Order
variable {I J:Type}[LinOrd I]{Z:sT V}{y:I->V}
variable {L:Ladder G A B y}{src:J ↪ V}
private structure AJ (L:Ladder G A B y) (src:J ↪ V) (Z:sT V) where
 level:I
 Aa:J->V
 p:∀a,wk G (src a) (Aa a)
 Aj:(Br p)
 ins:∀a v,v∈wS (p a)->v∈Z/\v∈Rf G B (L.T level)
 Bp:∀a,Aa a∉B->Aa a∈L.T level
 debt:sT V
 small:#debt< cof I
 paid:debt⊆Z
 track:∀a,Aa a∉B->Aa a∉debt->∃t:L.T level,L.s level t=src a/\t.1=Aa a/\∀z,z∈wS (p a)↔z∈wS (L.p _ t)
namespace AJ
def Bi (P Q:AJ L src Z):Prop:=
 P.level< Q.level/\(∀a,wS (P.p a)⊆ wS (Q.p a))/\(∀a v,v∈wS (Q.p a)->v∈Rf G B (L.T P.level)->v∈wS (P.p a))/\
 (∀a,P.Aa a∈B->Q.Aa a=P.Aa a/\wS (Q.p a)=wS (P.p a))/\∀a,P.Aa a∈P.debt->Q.Aa a∈B
lemma Bi.trans {P Q R:AJ L src Z} (h:P.Bi Q) (k:Q.Bi R):P.Bi R:=
 ⟨h.1.trans k.1,λa _ hz=>k.2.1 a (h.2.1 a hz),
  λa v hv roof=>h.2.2.1 a v (k.2.2.1 a v hv (L.mono h.1.le roof)) roof,λa hb=>by
    have⟨e,p⟩:=h.2.2.2.1 a hb;have⟨f,q⟩:=k.2.2.2.1 a (e▸hb);exact⟨f.trans e,q.trans p⟩,λa d=>by
    have hb:=h.2.2.2.2 a d;exact(k.2.2.2.1 a hb).1▸hb⟩
lemma first [OrderBot I] (g:az0< cof I) (f:FW G A B)
 (start:∀a,src a∈A/\src a∈Z)
 (d:∀u z,z∈L.track u->z∈Z->L.track u⊆Z):
 ∃P:AJ L src Z,P.level=⊥:=by
 choose t eq using λa=>L.EB f (start a).1
 let p (a):=(L.p ⊥ (t a)).copy (eq a) rfl;have c (a):wS (p a)=wS (L.p ⊥ (t a)):=wCopy ..;have inj:iJ t:=λa b e=>src.injective ((eq a).symm.trans ((cArg _ e).trans (eq b)))
 refine⟨⟨⊥,_,p,?_,?_,λa _=>(t a).2,∅,by simpa using aP.trans g,
  eS _,λa _ _=>⟨t a,eq a,rfl,λz=>by rw[c]⟩⟩,rfl⟩
 ·intro a b ne;simp only[c];exact L.Ae ⊥ (inj.ne ne)
 ·intro a v h;rw[c] at h;exact⟨d _ _ ⟨⊥,t a,eq a,eq a▸(L.p ⊥ (t a)).sm⟩ (start a).2 ⟨⊥,t a,eq a,h⟩,L.BJ _ _ h⟩
lemma Dy (Y:az0< cof I) (P:AJ L src Z) (m:J)
 (K:∀u z,z∈L.track u->z∈Z->L.track u⊆Z) {C:sT I}
 (H:∀i U,U⊆Z->#U< cof I->∃j∈C,i< j/\∃w:DX B (cof I) (L.rung i) (L.rung j) U,w.AK⊆Z):
 ∃Q:AJ L src Z,P.Bi Q/\Q.level∈C/\Q.Aa m∈B:=by
 let U:=P.debt∪{P.Aa m};have M a:=(P.ins a _ (P.p a).em).1;have⟨j,hj,lt,w,ex⟩:=H P.level U (uS P.paid (jbt.2 (M _))) ((mUL ..).trans_lt (aLOL Y.le P.small
  ((cardCount.2 (cS _)).trans_lt Y)));let k (a:J) (h:P.Aa a∉B):boundary G B (L.T P.level):=
  ⟨⟨P.Aa a,λno=>no.2 (P.Bp a h)⟩,P.Bp a h⟩
 let D:=(indEmb (G:=G) (remainder G B (L.T P.level))).toHom;let tail (a:J) (h:P.Aa a∉B):=(w.p (k a h)).map D;have mem {a h z}:z∈wS (tail a h)↔∃v,v∈wS (w.p (k a h))/\v.1=z:=by
  rw[show wS (tail a h)=_ from wMap D (w.p (k a h)),lMp];rfl
 have F {a h v} (hv:v∈wS (w.p (k a h))) (hr:v.1∈Rf G B (L.T P.level)):
   v.1=P.Aa a:=by
  have e:=jab λne=>dm (w.Aj ne) (w.p ⟨v,jab λno=>v.2 ⟨hr,no⟩ ⟩).sm hv
  exact cArg (λt:boundary G B (L.T P.level)=>t.1.1) e
 have S {a b} {ha hb} (eq:k a ha=k b hb):a=b:=by
  have e:P.Aa a=P.Aa b:=cArg (λt:boundary G B (L.T P.level)=>t.1.1) eq
  exact jab λne=>dm (P.Aj ne) (P.p a).em (by rw[e];exact(P.p b).em)
 let d (a:J):=if h:P.Aa a∈B then P.Aa a else (w.d (k a h)).1;let g (a:J):wk G (src a) (d a):=if h:P.Aa a∈B then
  (P.p a).copy rfl (by simp[d,h]) else ((P.p a).append (tail a h)).copy rfl (by change (w.d (k a h)).1=d a;simp only[d,dN h])
 have W (a) (h:P.Aa a∉B):d a=(w.d (k a h)).1:=dN h;have c (a) (h:P.Aa a∈B):d a=P.Aa a/\wS (g a)=wS (P.p a):=by
  simp[g,d,h]
 have o (a) (h:P.Aa a∉B) (z):z∈wS (g a)↔z∈wS (P.p a)\/z∈wS (tail a h):=by
  simp only[g,dN h,wCopy];exact wApp ..
 have l {a z} (hz:z∈wS (g a)):z∈wS (P.p a)\/∃h,z∈wS (tail a h):=by
  by_cases h:P.Aa a∈B
  ·exact oIl ((c a h).2▸hz)
  ·grind
 have V (a):wS (P.p a)⊆ wS (g a):=by
  by_cases h:P.Aa a∈B
  ·grind
  ·grind
 have n (a z) (hz:z∈wS (g a)) (hr:z∈Rf G B (L.T P.level)):z∈wS (P.p a):=by
  rcases l (a:=a) hz with x|⟨h,hz⟩
  ·exact x
  ·obtain⟨v,hv,rfl⟩:=(mem (a:=a) (h:=h)).1 hz;rw[F (a:=a) (h:=h) hv hr];exact(P.p a).em
 have A (a) (u:P.Aa a∈U):d a∈B:=by
  by_cases h:P.Aa a∈B
  ·exact(c a h).1▸h
  ·simpa[d,h] using(w.ends (k a h)).2.1 u
 refine⟨⟨j,d,g,?_,?_,?_,(λb:w.E=>(w.d b.1).1) '' univ,mIL.trans_lt ((mSL _).trans_lt w.small),(by
  rintro _ ⟨b,_,rfl⟩;exact ex (sUn.2 ⟨b,lr ⟨_,(w.p b.1).em,rfl⟩⟩)),?_⟩,
  ⟨lt,V,n,c,λa h=>A a (oIl h)⟩,hj,A m (oIr (mem_singleton _))⟩
 ·intro a b ne;apply dr;intro z ha hb;by_cases hr:z∈Rf G B (L.T P.level)
  ·exact dm (P.Aj ne) (n _ _ ha hr) (n _ _ hb hr)
  have⟨r,ta⟩:=(l (a:=a) ha).rl (λh=>hr (P.ins _ _ h).2)
  have⟨q,tb⟩:=(l (a:=b) hb).rl (λh=>hr (P.ins _ _ h).2)
  obtain⟨v,hv,rfl⟩:=(mem (a:=a) (h:=r)).1 ta;have⟨u,hu,eq⟩:=(mem (a:=b) (h:=q)).1 tb;exact dm (w.Aj (i:=k a r) (j:=k b q) (λe=>ne (S (ha:=r) (hb:=q) e))) hv (sEx eq▸hu)
 ·intro a z hz;rcases l (a:=a) hz with x|⟨h,ht⟩
  ·exact⟨(P.ins _ _ x).1,L.mono lt.le (P.ins _ _ x).2⟩
  obtain⟨v,hv,rfl⟩:=(mem (a:=a) (h:=h)).1 ht;refine⟨?_,w.roof (k a h) v hv⟩;by_cases e:k a h∈w.E
  ·exact ex (sUn.2 ⟨⟨_,e⟩,lr ⟨v,hv,rfl⟩⟩)
  have⟨f,_,_,eq⟩:=w.keep (k a h) e;have start:P.Aa a∈L.track (L.s j f):=⟨j,f,rfl,eq▸jbb _ (L.p _ _).em⟩;apply K _ _ start (M _);refine⟨j,f,rfl,?_⟩;rw[eq];rw[←(w.p (k a h)).ct] at hv;rcases lCs.1 hv with rfl|hh
  ·exact jbb _ (L.p _ _).em
  ·grind
 ·intro a Bp;have h:P.Aa a∉B:=λhb=>Bp ((c a hb).1▸hb)
  simpa[d,h] using(w.ends (k a h)).1
 ·intro a Bp no;have h:P.Aa a∉B:=λhb=>Bp ((c a hb).1▸hb)
  have⟨t,eq,Aa,x⟩:=P.track a h (λX=>Bp (A a (oIl X)))
  have⟨f,O,y,ext⟩:=w.keep (k a h) (λe=>no (by exact⟨⟨k a h,e⟩,mem_univ _,(W a h).symm⟩));have kt:(⟨(k a h).1.1,(k a h).2⟩:L.T P.level)=t:=sEx Aa.symm;rw[kt] at y ext;refine⟨f,y.trans eq,O.symm.trans (W a h).symm,λz=>?_⟩
  rw[o _ h,x,ext,lAp];by_cases N:z∈wS (L.p P.level t)
  ·simp[N]
  simp only[N,false_or];change z∈wS ((w.p (k a h)).map D)↔_;rw[wMap,←(w.p (k a h)).ct,List.tail_cons,List.map_cons,lCs];apply or_iff_right;intro e;apply N;change z=P.Aa a at e;rw[e,←Aa];exact(L.p _ t).em
end AJ
end Ladder
namespace Ladder.AJ
open Set Order Cardinal
variable {I J:Type}[LinOrd I]{Z:sT V}{y:I->V}
variable {L:Ladder G A B y}{src:J ↪ V}
lemma Dg {K:Type}[LinOrd K][nM K][NE K]
 (Y:az0< cof I) (P:K->AJ L src Z)
 (n:∀j k,j< k->(P j).Bi (P k)) (m:I) (y:∀k,(P k).level< m)
 (F:∀j< m,∃k,j≤(P k).level)
 (U:∀u:V,(∃j< m,u∈ran (L.s j))->(∀j< m,∃k,j<=k/\k< m/\u∈ran (L.s k))->u∈ran (L.s m))
 (H:∀u z,z∈L.track u->z∈Z->L.track u⊆Z):
 ∃Q:AJ L src Z,Q.level=m/\∀k,(P k).Bi Q:=by
 let q (a:J):=∃k,(P k).Aa a∈B;have ref (a) (ha:¬q a) (k):∃t:L.T (P k).level,
   L.s _ t=src a/\t.1=(P k).Aa a/\∀z,z∈wS ((P k).p a)↔z∈wS (L.p _ t):=by
  have⟨j,lt⟩:=eG k;exact(P k).track a (λhb=>ha ⟨k,hb⟩) (λd=>ha ⟨j,(n k j lt).2.2.2.2 a d⟩)
 have i (a) (ha:¬q a):∃t,L.s m t=src a:=by
  have D k:src a∈ran (L.s (P k).level):=(ref a ha k).imp λ_ h=>h.1
  let k:=jaa K;exact U _ ⟨_,y k,D k⟩ λj hj=>by
   have⟨w,hw⟩:=F j hj;exact⟨_,hw,y w,D w⟩
 let A (a:J):Σ t,wk G (src a) t:=
  if h:q a then ⟨_,(P h.choose).p a⟩ else
   let f:=(i a h).choose
   ⟨f.1,(L.p m f).copy (i a h).cs rfl⟩
 let d (a):=(A a).1;let p (a):=(A a).2;have g (a k) (hk:(P k).Aa a∈B):
   d a=(P k).Aa a/\wS (p a)=wS ((P k).p a):=by
  have h:q a:=⟨k,hk⟩;have eq:A a=⟨_,(P h.choose).p a⟩:=dP h;have ed:d a=(P h.choose).Aa a:=cArg Sigma.fst eq;have ep:wS (p a)=wS ((P h.choose).p a):=cArg (λt:Σ z,wk G (src a) z=>wS t.2) eq
  rw[ed,ep];rcases lT' h.choose k with lt|eq|lt
  ·have⟨e,ep⟩:=(n _ _ lt).2.2.2.1 a h.cs;exact⟨e.symm,ep.symm⟩
  ·rw[eq];exact⟨rfl,rfl⟩
  ·exact(n _ _ lt).2.2.2.1 a hk
 have c (a) (h:¬q a):∃t:L.T m,L.s m t=src a/\t.1=d a/\wS (p a)=wS (L.p m t):=by
  let f:=(i a h).choose;have eq:A a=⟨f.1,(L.p m f).copy (i a h).cs rfl⟩:=dN h;exact⟨f,(i a h).cs,(cArg Sigma.fst eq).symm,
   (cArg (λt:Σ z,wk G (src a) z=>wS t.2) eq).trans (wCopy _ _ rfl)⟩
 have o (k a z) (hz:z∈Rf G B (L.T (P k).level)):
   z∈wS (p a)↔z∈wS ((P k).p a):=by
  by_cases C:q a
  ·have⟨t,ht⟩:=C;rw[(g a t ht).2];rcases lT' t k with lt|rfl|lt
   ·rw[((n _ _ lt).2.2.2.1 a ht).2]
   ·rfl
   ·exact⟨λh=>(n _ _ lt).2.2.1 a z h hz,λh=>(n _ _ lt).2.1 a h⟩
  have⟨t,M,_,S⟩:=ref a C k;have⟨f,N,_,x⟩:=c a C;have⟨t',l,ext,R⟩:=(L.Cz _ _ (y k).le f).rl (λno=>no _ (L.p m f).sm (N.trans M.symm ▸L.AL _ t))
  have eq:t'=t:=jab λne=>dm (L.Ae _ ne) (L.p _ t').sm
   (by rw[(L.Bm ext).symm.trans (N.trans M.symm)];exact(L.p _ t).sm)
  rw[x,S z,ext,eq,lAp];exact or_iff_left (λh=>R _ h hz)
 have r (a) (h:q a):d a∈B:=(g a _ h.cs).1▸h.cs;refine⟨⟨m,d,p,?_,(λ a z (hz:z∈wS (p a))=>by
  by_cases h:q a
  ·have⟨k,hk⟩:=h;have⟨X,hr⟩:=(P k).ins a _ ((g a k hk).2▸hz);exact⟨X,L.mono (y k).le hr⟩
  have⟨f,eq,_,x⟩:=c a h;rw[x] at hz;exact⟨H _ _ ⟨m,f,eq,eq▸(L.p _ f).sm⟩ ((P (jaa K)).ins a _ ((P _).p a).sm).1 ⟨m,f,eq,hz⟩,L.BJ _ _ hz⟩),?_,∅,by simpa using aP.trans Y,eS _,?_⟩,rfl,?_⟩
 ·intro a b ne;apply dr;intro z ha hb;by_cases E:∃k,z∈Rf G B (L.T (P k).level)
  ·have⟨k,hk⟩:=E;exact dm ((P k).Aj ne) ((o k a z hk).1 ha) ((o k b z hk).1 hb)
  have O (v) (hv:z∈wS (p v)):¬q v:=by
   rintro⟨k,hk⟩;exact E ⟨k,((P k).ins v z ((g _ _ hk).2▸hv)).2⟩
  have⟨t,st,_,ht⟩:=c a (O a ha);have⟨f,sf,_,hf⟩:=c b (O b hb);exact dm (L.Ae m (λe=>ne (src.injective (st.symm.trans ((cArg _ e).trans sf)))))
   (ht▸ha) (hf▸hb)
 ·grind
 ·intro a hb _;have⟨t,h,eq,s⟩:=c a (λh=>hb (r _ h))
  exact⟨t,h,eq,λz=>by rw[s]⟩
 ·intro k;refine⟨y k,λa z hz=>(o k a z ((P k).ins a z hz).2).2 hz,
   λa z hz hr=>(o k a z hr).1 hz,λa h=>g a k h,λa d=>?_⟩
  have⟨j,lt⟩:=eG k;exact r _ ⟨j,(n _ _ lt).2.2.2.2 a d⟩
end Ladder.AJ
namespace Ladder.AJ
open Set Cardinal Order
variable {I J:Type}[LinOrd I][WfLT I][RegOrder I][OrderBot I][nM I]
variable {Z:sT V}{y:I->V}{L:Ladder G A B y}{src:J ↪ V}
lemma splice (S:az0< cof I) (free:FW G A B) (N:∀a,src a∈A/\src a∈Z)
 (n:∀u z,z∈L.track u->z∈Z->L.track u⊆Z) (y:I->J) (X:Surjective y)
 {C:sT I} (club:IsClub C)
 (cont:∀i∈C,∀u:V,(∃j< i,u∈ran (L.s j))->(∀j< i,∃k,j<=k/\k< i/\u∈ran (L.s k))->u∈ran (L.s i))
 (F:∀i U,U⊆Z->#U< cof I->∃j∈C,i< j/\∃w:DX B (cof I) (L.rung i) (L.rung j) U,w.AK⊆Z):
 ∃(b:J->V) (p:∀a,wk G (src a) (b a)),(∀a,b a∈B)/\(∀a z,z∈wS (p a)->z∈Z)/\Br p:=by
 let e:=AJ L src Z;let C':=Iic (⊥:I)∪C;have O:IsClub C':=⟨(dirSupClosed_Iic (⊥:I)).union club.dirSupClosed,λi=>by
  have⟨j,h,le⟩:=club.isCofinal i;exact⟨j,oIr h,le⟩⟩
 have⟨M,T⟩:=first S free N n;let o (i:I) (h:Iio i->e) (P:e):=P.level∈C'/\∀k:Iio i,(h k).Bi P/\P.Aa (y k.1)∈B
 have R (i:I) (h:Iio i->e)
   (prior:∀k,o k.1 (λj=>h ⟨j.1,j.2.trans k.2⟩) (h k)):
   ∃P,o i h P:=by
  cases isEmpty_or_nonempty (Iio i) with
  | inl hempty=>exact⟨M,oIl (T▸lR),λk=>isEmptyElim k⟩
  | inr ne=>
   by_cases W:∃t:Iio i,∀k,k<=t
   ·have⟨t,hi⟩:=W;have⟨P,ext,hC,x⟩:=Dy S (h t) (y t.1) n F;refine⟨P,oIr hC,λk=>?_⟩
    rcases(hi k).eq_or_lt with rfl|lt
    ·exact⟨ext,x⟩
    have⟨old,g⟩:=(prior t).2 ⟨k.1,lt⟩;exact⟨old.trans ext,(ext.2.2.2.1 _ g).1▸g⟩
   ·have:nM (Iio i):=⟨λk=>jab λno=>W ⟨k,λj=>leNotGt (λgt=>no ⟨j,gt⟩)⟩⟩
    let:=WfLT.conditionallyCompleteLinearOrderBot I;let d (k):=(h k).level;let m:=sSup (ran d);have Y:=isLUB_csSup (rN d) (.of_not_isCofinal λc=>(cL c).not_gt
     (mRL.trans_lt ((mk_Iio_lt i (ord_cardinalMk (α:=I))).trans_eq cardCof.symm)));have hC:=O.isLUB_mem (by rintro _ ⟨k,rfl⟩;exact(prior k).1) (rN d) Y
    have D (k j:Iio i) (lt:k< j):=((prior j).2 ⟨k.1,lt⟩).1;have E (k):d k< m:=by
     have⟨j,lt⟩:=eG k;exact(D k j lt).1.trans_le (Y.1 ⟨j,rfl⟩)
    have⟨P,eq,ext⟩:=Dg S h D m E (λj hj=>by
     obtain⟨_,⟨k,rfl⟩,lt⟩:=exists_lt_of_lt_csSup (rN d) hj;exact⟨k,lt.le⟩) (cont _ (hC.rl (λle=>(E (jaa (Iio i))).not_ge (le.trans bot_le)))) n
    refine⟨P,eq▸hC,λk=>?_⟩
    have⟨j,lt⟩:=eG k;have g:=((prior j).2 ⟨k.1,lt⟩).2;exact⟨ext k,((ext j).2.2.2.1 _ g).1▸g⟩
 let r (i:I) (f:∀j,j< i->e):e:=
  if h:∃P,o i (λj=>f j.1 j.2) P then h.choose else M
 let P:=wfLt.fix (C:=λ_:I=>e) r
 have q (i):o i (λj=>P j.1) (P i):=by
  induction i using(wfLt:wF ((· < ·):I->I->Prop)).induction with
  | h i ih=>
   have Q:=R i _ (λj=>ih _ j.2)
   have eq:P i=r i (λj _=>P j):=wfLt.fix_eq _ _
   rw[eq,show r i (λj _=>P j)=Q.choose from dP Q]
   exact Q.cs
 have x (a:J):∃k,(P k).Aa a∈B:=by
  obtain⟨j,rfl⟩:=X a;have⟨k,lt⟩:=eG j;exact⟨k,((q k).2 ⟨j,lt⟩).2⟩
 choose l hb using x
 refine⟨_,_,hb,λa z hz=>((P _).ins a z hz).1,?_⟩
 intro a b ne;let m:=max (l a) (l b);have K (v) (le:l v<=m):wS ((P (l v)).p v)⊆ wS ((P m).p v):=by
  rcases le.eq_or_lt with eq|lt
  ·grind
  ·exact((q m).2 ⟨_,lt⟩).1.2.1 v
 exact dr λz ha hc=>dm ((P m).Aj ne)
  (K a (leMaxL ..) ha) (K b (leMaxR ..) hc)
end Ladder.AJ
section
open Set Cardinal Order
lemma regular_batch_repair (κ:Bl) (E:az0< κ) (Q:κ.IsRegular)
 (ih:∀ν,az0<=ν->ν< κ->Af ν/\Eo ν):Af κ:=by
 intro V G A B free S size W;let o:=val '' S;let X:=A \o;have⟨b,p,hb,H⟩:=W;by_cases empty:IsEmpty S
 ·have h:o=∅:=Set.eq_empty_iff_forall_notMem.2 (by rintro _ ⟨x,hx,rfl⟩;exact isEmptyElim (⟨x,hx⟩:S))
  have eq:A \o=A:=by simp[h]
  exact eq▸(show Lk G (A \o) B from⟨b,p,hb,H⟩)
 let a₀:S:=jac (not_isEmpty_iff.1 empty);let:NE V:=⟨a₀.val.1⟩;let I:=κ.ord.ToType;have U:cof I=κ:=(Ordinal.cof_toType _).trans Q.cof_ord;let:RegOrder I:=⟨by rw[U];exact(Ordinal.type_toType _).le⟩
 let:NE I:=Cardinal.mk_ne_zero_iff.1 (by rw[←cardCof,U];exact(aP.trans E).ne')
 let:=WfLT.toOrderBot I;let:nM I:=⟨λi=>by
  have nc:¬IsCofinal ({i}:sT I):=λc=>(cL c).not_gt
   ((cardCount.2 (cS _)).trans_lt (E.trans_eq U.symm))
  have⟨j,hj⟩:=not_isCofinal_iff.1 nc;exact⟨j,hj i (mem_singleton _)⟩⟩
 have⟨y,L,Z,C,q,F,_,P,Y,old,s,D⟩:=JC free
  (E.trans_eq U.symm) (λν large lt=>ih ν large (lt.trans_eq U)) o (mIL.trans ((leMaxR ..).trans_eq (size.trans U.symm))) (λx:X=>{v|v∈wS (p x)})
  (λx=>(wS (p x)).fs.countable) H
 let J:=A∩Z;let:NE J:=⟨⟨_,a₀.val.2,q ⟨_,a₀.2,rfl⟩⟩⟩;have⟨O⟩:=(lD J I).1 ((cardSub (show J⊆Z from inter_subset_right)).trans
  (F.trans_eq cardCof))
 have⟨d,w,hd,R,M⟩:=Ladder.AJ.splice (L:=L) (src:=⟨val,val_injective⟩)
  (E.trans_eq U.symm) free (λa=>a.2) s (Function.invFun O)
  (Function.leftInverse_invFun O.injective).surjective P Y D
 let x (a:A) (h:a.1∉Z):X:=⟨a.1,a.2,λhs=>h (q hs)⟩
 let f (a:A):Σ v,wk G a.1 v:=
  if h:_ then ⟨_,w ⟨a.1,a.2,h⟩⟩ else ⟨_,p (x a h)⟩
 have l (a:A) (h:a.1∈Z):
   f a=⟨_,w ⟨a.1,a.2,h⟩⟩:=dP h
 have g (a:A) (h:a.1∉Z):f a=⟨_,p (x a h)⟩:=dN h;refine⟨λa=>(f a).1,λa=>(f a).2,λa=>?_,?_⟩
 ·grind
 ·intro a c ne;apply dr;intro z ha T;have r (u:J) (t:X) (out:t.1∉Z) (m:z∈wS (w u)) (n:z∈wS (p t)):=
   out (old t z n (R u z m) (p t).sm)
  change z∈wS (f a).2 at ha;change z∈wS (f c).2 at T;by_cases h:a.1∈Z<;>by_cases k:c.1∈Z
  ·rw[l a h] at ha;rw[l c k] at T;exact dm (M (λe=>ne (sEx (cArg (λt:J=>t.1) e)))) ha T
  ·rw[l a h] at ha;rw[g c k] at T;exact r _ (x c k) k ha T
  ·rw[g a h] at ha;rw[l c k] at T;exact r _ (x a h) h T ha
  ·rw[g a h] at ha;rw[g c k] at T;exact dm (H (λe=>ne (sEx (cArg (λt:X=>t.1) e)))) ha T
end
end CardRed
namespace CardRed
section
open Set Relation Cardinal
structure FWp (G:UG V) where
 Ix:Type
 sx:Ix->V
 AF:Ix->V
 px:∀i,wk G (sx i) (AF i)
 CH:∀i,(px i).IsPath
 Aj:(Pw λi j=>Dj {z|z∈wS (px i)} {z|z∈wS (px j)})
private def FWp.AI (W:FWp G) (x y:V):=
 ∃i,x∈wS (W.px i)/\y∈wS (W.px i)
lemma IB (W:FWp G)
 (b:ℕ ↪ V) (a:ℕ->Prop) (c:∀n,¬a n->W.AI (b n) (b (n+1))):
 ∀n,∃k≥ n,a k:=by
 intro n
 by_contra! l
 have⟨i,d,_⟩:=c n (l n lR);have g (m:ℕ):b (n+m)∈wS (W.px i):=by
  induction m with
  | zero=>exact d
  | succ m ih=>
   have⟨j,h,t⟩:=c (n+m) (l _ (Nat.le_add_right ..));exact (jab λne=>dm (W.Aj ne) h ih)▸t
 let f (m:ℕ):({z|z∈wS (W.px i)}):=⟨_,g m⟩;have:=(wS (W.px i)).fs.to_subtype;exact not_injective_infinite_finite f λ_ _ e=>aLC (b.injective (cArg val e))
namespace FWp
variable (W:FWp G)
def Ay (i:W.Ix) (n:ℕ) (x:V):=(wS (W.px i))[n]?=some x
def vx:={x | ∃i,x∈wS (W.px i)}
def edge (x y:V):=∃i,lIf [x,y] (wS (W.px i))
lemma Ck {i j n m x} (h:W.Ay i n x) (g:W.Ay j m x):
 i=j/\n=m:=by
 have eq:=jab λne=>dm (W.Aj ne)
  (jbd h) (jbd g)
 subst j;have⟨b,a⟩:=jav.1 h;have⟨c,em⟩:=jav.1 g;exact⟨rfl,(W.CH i).nd.getElem_inj_iff.1 (a.trans em.symm)⟩
lemma CY {x y} (h:W.edge x y):∃i n,W.Ay i n x/\W.Ay i (n+1) y:=by
 have⟨i,l,r,eq⟩:=h;refine⟨i,l.length,?_,?_⟩<;>unfold Ay <;>
  rw[←eq,jas,List.getElem?_append_right (by omega)]<;>simp
lemma GK (f:ℕ->V) (h:∀n,W.edge (f n) (f (n+1))):False:=by
 have⟨i,k,p,_⟩:=W.CY (h 0);have a (n:ℕ):W.Ay i (k+n) (f n):=by
  induction n with
  | zero=>exact p
  | succ n ih=>
   have⟨j,m,q,r⟩:=W.CY (h n);obtain⟨rfl,rfl⟩:=W.Ck ih q;exact r
 have⟨lt,_⟩:=jav.1 (a (wS (W.px i)).length);omega
lemma GB {x y}:W.edge x y->W.AI x y:=
 λ⟨i,h⟩=>⟨i,h.subset (by simp),h.subset (by simp)⟩
def away (X:sT V):FWp G where
 Ix:={i:W.Ix // ∀x∈wS (W.px i),x∉X}
 sx i:=W.sx i.1
 AF i:=W.AF i.1
 px i:=W.px i.1
 CH i:=W.CH i.1
 Aj:=λ_ _ h=>W.Aj (λe=>h (sEx e))
def TC (W Y:FWp G):=
 ∀v∈ran W.AF,v∈Y.vx->v∈ran Y.AF
lemma IN {W Y:FWp G} (h:W.TC Y)
 {i n m x z} (c:Y.Ay i n x) (a:Y.Ay i m z) (lt:n< m):
 x∉ran W.AF:=by
 intro d;have⟨j,e⟩:=h _ d ⟨i,jbd c⟩;have b:Y.Ay j (Y.px j).length x:=by simp[Ay,e]
 obtain⟨rfl,eq⟩:=Y.Ck c b;have hi:=(jav.mp a).1;rw[wLen] at hi;omega
end FWp
variable {W Y:FWp G}
structure Fa (W Y:FWp G) where
 CL:Bo V
 Cs:∀{x y},CL x y->W.edge x y
 lo:Y.Ix->ℕ
 hi:Y.Ix->ℕ
 ordered:∀i,lo i<=hi i
 AY:∀{i k x y},CL x y->Y.Ay i k y->lo i< k/\k<=hi i
 AZ:∀{i k x y},CL x y->Y.Ay i k x->lo i<=k/\k< hi i
namespace Fa
variable (Q:Fa W Y)
def retained (x y:V):=∃i n,Y.Ay i n x/\Y.Ay i (n+1) y/\(n< Q.lo i\/Q.hi i<=n)
def Fl (x y:V):=Q.CL x y\/Q.retained x y
private def suffix (x:V):=∃i n,Y.Ay i n x/\Q.hi i<=n
lemma KP {x y} (s:Q.suffix x) (e:Q.Fl x y):Q.suffix y:=by
 have⟨i,k,a,le⟩:=s;rcases e with f|⟨j,n,h,g,_⟩
 ·exact False.elim ((Q.AZ f a).2.not_ge le)
 ·obtain⟨rfl,rfl⟩:=Y.Ck a h;exact⟨i,k+1,g,lSOL le⟩
lemma KD {u y} (c:u∉Y.vx) (p:Steps Q.Fl u y):
 Q.suffix y\/(Steps W.edge u y/\∀i n,Y.Ay i n y->Q.lo i<=n):=by
 induction p with
 | refl=>exact oIr ⟨.refl,λi _ h=>(c ⟨i,jbd h⟩).elim⟩
 | tail _ e ih=>
  rcases ih with s|⟨a,b⟩
  ·exact oIl (Q.KP s e)
  ·rcases e with f|⟨i,n,h,g,lt|le⟩
   ·exact oIr ⟨a.tail (Q.Cs f),λ_ _ h=>(Q.AY f h).1.le⟩
   ·grind
   ·exact oIl ⟨i,n+1,g,lSOL le⟩
lemma FB {u v} (c:u∉Y.vx) (b:v∉Y.vx)
 (a:u∈W.vx) (d:Steps Q.Fl u v):
 Steps W.edge u v/\W.AI u v:=by
 rcases Q.KD c d with⟨i,_,h,_⟩|⟨p,_⟩
 ·exact(b ⟨i,jbd h⟩).elim
 ·have f {z} (q:Steps W.edge u z):W.AI u z:=by
   induction q with
   | refl=>have⟨i,h⟩:=a;exact⟨i,h,h⟩
   | tail _ e ih=>exact (by
     have⟨i,a,b⟩:=ih;have⟨j,c,d⟩:=(W.GB e);have eq:=jab λne=>dm (W.Aj ne) c b
     exact⟨i,a,eq▸d⟩)
  exact⟨p,f p⟩
end Fa
abbrev JX (f r:ℕ) (b d a c x:V):Prop:=
  (r=f+1/\x=a)\/(f=r+1/\x=b)\/(x=d/\x=c)\/(x=b/\x=a)\/(r< f/\x≠b/\x≠d/\x≠a/\x≠c)
structure AB (W Y:FWp G) where
 size:Option ℕ
 Ba:ℕ->V
 back:ℕ->Bool
 link:∀n,wk G (Ba n) (Ba (n+1))
 nt:∀n,(∀k,size=some k->n< k)->Ba n≠Ba (n+1)
 alt:∀n,(∀k,size=some k->n+1< k)->back n≠back (n+1)
 ff:∀n,(∀k,size=some k->n< k)->back n=false->∃i,lIf (wS (link n)) (wS (W.px i))
 rf:∀n,(∀k,size=some k->n< k)->back n=true->∃i,lIf (wS (link n).reverse) (wS (Y.px i))
 first:(∀k,size=some k->0< k)->back 0=false->Ba 0∉Y.vx
 last:∀n,size=some (n+1)->back n=false->Ba (n+1)∉Y.vx
 ov:∀i j,(∀k,size=some k->i< k)->(∀k,size=some k->j< k)->i≠j->back i=back j->∀x∈wS (link i),x∈wS (link j)->
  (x=Ba i/\x=Ba (j+1))\/(x=Ba (i+1)/\x=Ba j)
 cross:∀f r,(∀k,size=some k->f< k)->(∀k,size=some k->r< k)->back f=false->back r=true->∀x∈wS (link f),x∈wS (link r)->
  JX f r (Ba f) (Ba (f+1)) (Ba r) (Ba (r+1)) x
namespace AB
variable (Q:AB W Y)
abbrev liveAt (n:ℕ):=∀k,Q.size=some k->n<k
def CL (x y:V):=∃n,Q.liveAt n/\Q.back n=false/\lIf [x,y] (wS (Q.link n))
def CE (i:Y.Ix) (n:ℕ):=∃x y,Y.Ay i n x/\Y.Ay i (n+1) y/\∃r,Q.liveAt r/\Q.back r=true/\lIf [x,y] (wS (Q.link r).reverse)
structure AP where
 lo:Y.Ix->ℕ
 hi:Y.Ix->ℕ
 ordered:∀i,lo i<=hi i
 interval:∀i n,Q.CE i n↔lo i<=n/\n< hi i
 AY:∀{i k x y},Q.CL x y->Y.Ay i k y->∃n,k=n+1/\Q.CE i n
 AZ:∀{i k x y},Q.CL x y->Y.Ay i k x->Q.CE i k
def AP.FX {Q:AB W Y} (s:Q.AP):Fa W Y where
 CL:=Q.CL
 Cs:=by
  rintro _ _ ⟨n,h,b,f⟩;have⟨i,p⟩:=Q.ff n h b;exact⟨i,f.trans p⟩
 lo:=s.lo
 hi:=s.hi
 ordered:=s.ordered
 AY:=by
  intro i k x y f p;obtain⟨n,rfl,h⟩:=s.AY f p;have⟨l,r⟩:=(s.interval i n).1 h;exact⟨lSOL' l,r⟩
 AZ:=λf p=>(s.interval ..).1 (s.AZ f p)
def Fo (x y:V):=Q.CL x y\/∃i n,Y.Ay i n x/\Y.Ay i (n+1) y/\¬Q.CE i n
lemma AP.JZ {Q:AB W Y} (s:Q.AP) {x y}:
 Q.Fo x y↔s.FX.Fl x y:=by
 change (_\/∃i n,_/\_/\¬Q.CE i n)↔
  (_\/∃i n,_/\_/\(n< s.lo i\/s.hi i<=n))
 simp only[s.interval,not_and_or,not_le,not_lt,AP.FX]
lemma AP.FB {Q:AB W Y} (s:Q.AP) {u v}
    (c:u∉Y.vx) (b:v∉Y.vx) (a:u∈W.vx)
    (p:Steps Q.Fo u v):Steps W.edge u v/\W.AI u v:=
 s.FX.FB c b a (ReflTransGen.mono (λ_ _=>s.JZ.1) _ _ p)
private def zero (u:V):AB W Y where
 size:=some 0
 Ba _:=u
 back _:=false
 link _:=.nil
 nt n h:=(jbp n (h 0 rfl)).elim
 alt n h:=(jbp _ (h 0 rfl)).elim
 ff n h:=(jbp n (h 0 rfl)).elim
 rf n h:=(jbp n (h 0 rfl)).elim
 first h:=(jbp _ (h 0 rfl)).elim
 last n e:=by simp at e
 ov i _ h:=(jbp i (h 0 rfl)).elim
 cross i _ h:=(jbp i (h 0 rfl)).elim
end AB
lemma Jv (D:FWp G) (p:ℕ->V)
    (c:∀n,D.edge (p (n+1)) (p n)):False:=by
 have⟨i,k,_,d⟩:=D.CY (c 0);have e (n:ℕ):∃m,D.Ay i m (p n)/\m+n=k+1:=by
  induction n with
  | zero=>exact⟨_,d,rfl⟩
  | succ n ih=>
   have⟨m,h,eq⟩:=ih;have⟨j,l,a,b⟩:=D.CY (c n);obtain⟨rfl,rfl⟩:=D.Ck h b;exact⟨_,a,by omega⟩
 have⟨_,_,f⟩:=e (k+2);omega
structure DG (V:Type) where
 vx:sT V
 edge:Bo V
 BL:Bo V
namespace DG
variable {I:Type}
def ia (D:DG V):={x∈D.vx | ∀y,¬D.edge y x}
def tm (D:DG V):={x∈D.vx | ∀y,¬D.edge x y}
def Bh (D:DG V) (a:Bo V):DG V:=
 ⟨D.vx,λx y=>D.edge x y/\D.BL x y/\a x y,D.BL⟩
def AG (D:DG V) (S:sT V):=
 {x∈D.vx | ∃s∈S,EqvGen D.edge x s}
structure Au (D:DG V):Prop where
 Ar:∀{x y},D.edge x y->x∈D.vx/\y∈D.vx
 next:∀{x y z},D.edge x y->D.edge x z->y=z
 prev:∀{x y z},D.edge y x->D.edge z x->y=z
 Dl:wF D.edge
lemma Au.JW {D:DG V} (w:D.Au) {κ:Bl}
 (j:az0<=κ) (g:#D.ia<=κ):#D.vx<=κ:=by
 let c (x:V):=if h:∃y,D.edge x y then h.choose else x;have d {x y} (e:D.edge x y):c x=y:=by
  have h:∃z,D.edge x z:=⟨y,e⟩;exact(dP h).trans (w.next h.cs e)
 let b (a:D.ia):=ran (λn:ℕ=>c^[n] a.1)
 exact(cardSub (by
  intro x
  induction x using w.Dl.induction with
  | h x ih=>
   intro k;by_cases f:∃y,D.edge y x
   ·have⟨y,e⟩:=f;have⟨a,n,l⟩:=sUn.1 (ih y e (w.Ar e).1);exact sUn.2 ⟨a,n+1,(iSA ..).trans ((cArg c l).trans (d e))⟩
   ·exact sUn.2 ⟨⟨x,k,λy e=>f ⟨y,e⟩⟩,0,rfl⟩)).trans (Ce j g b
  (λ_=>mRL.trans (mLA.trans j)))
structure DD (D Y:DG V) (c d b:Bo V)
    (A B T Z a:sT V) (G:UG V) (κ:Bl):Prop where
 warp:D.Au
 ambient:∀{x y},D.edge x y->(D.BL x y->c x y)/\(¬D.BL x y->d x y)
 Bs:D.vx⊆Rf G B T
 covered:∀x∈A,x∈D.ia\/(x∈Y.ia/\x∈Y.AG T/\x∉Y.AG D.vx)
 inside:D.vx⊆Z
 small:#D.ia<=κ
 Er:∀r:ℕ ↪ V,(∀n,D.edge (r n) (r (n+1)))->∀n,∃k≥ n,b (r k) (r (k+1))/\¬D.BL (r k) (r (k+1))
 CT:D.tm⊆a∪T
lemma DD.KA {D Y:DG V}{real zcm strong A B T Z popular G κ}
 (b:DD D Y real zcm strong A B T Z popular G κ) (r:ℕ ↪ V)
 (px:∀n,(D.Bh real).edge (r n) (r (n+1))):False:=by
 have⟨k,_,_,a⟩:=b.Er r (λn=>(px n).1) 0
 exact a (px k).2.1
lemma DD.Gq {D Y:DG V}{real zcm strong A B T Z popular G κ}
 (h:DD D Y real zcm strong A B T Z popular G κ) {a x} (ha:a∈A) (e:D.edge x a):False:=by
 rcases h.covered a ha with m|⟨m,_,off⟩
 ·exact m.2 x e
 ·exact off ⟨m.1,a,(h.warp.Ar e).2,.refl a⟩
def Fb (D:DG V) (T top:sT V):=D.tm∩T⊆top
def PF (b:Bo V) (A:sT V) (D E:DG V):=
 ∀y∈D.vx,∀x,E.edge x y->(∃u,D.edge u y/\(E.edge u y\/TransGen (E.Bh b).edge u y))\/∃a∈A,TransGen (E.Bh b).edge a y
lemma PF.trans {D E F:DG V}{real A} (h:PF real A D E)
 (k:PF real A E F) (w:E.Au) (c:D.vx⊆E.vx)
 (b:(E.Bh real).edge<=(F.Bh real).edge):PF real A D F:=by
 intro y d x e;rcases k y (c d) x e with⟨v,ev,fv⟩|root
 ·rcases h y d v ev with⟨u,du,eu|walk⟩|⟨a,ha,walk⟩
  ·exact oIl ⟨u,du,w.prev ev eu▸fv⟩
  ·exact oIl ⟨u,du,oIr (TransGen.mono b _ _ walk)⟩
  ·exact oIr ⟨a,ha,TransGen.mono b _ _ walk⟩
 ·exact oIr root
structure Ch (a:Bo V) (A B:sT V) (D E:DG V):Prop where
 vx:D.vx⊆E.vx
 Aw:(D.Bh a).edge<=(E.Bh a).edge
 keep:∀x∈D.vx,(x∈D.tm∩E.tm)\/(∃y,D.edge x y/\E.edge x y/\(D.BL x y↔E.BL x y))\/x∈(E.Bh a).AG B
 Al:PF a A D E
lemma Ch.trans {D E F:DG V}{real A B}
 (h:Ch real A B D E) (k:Ch real A B E F) (w:E.Au):
 Ch real A B D F:=by
 refine⟨h.vx.trans k.vx,h.Aw.trans k.Aw,?_,?_⟩
 ·intro x a;rcases h.keep x a with Aa|⟨y,d,e,tag⟩|⟨mem,b,hb,p⟩
  ·rcases k.keep x (h.vx a) with t|⟨y,e,_⟩|done
   ·exact oIl ⟨Aa.1,t.2⟩
   ·exact(Aa.2.2 y e).elim
   ·exact oIr (oIr done)
  ·rcases k.keep x (h.vx a) with t|⟨z,e',f,tag'⟩|done
   ·exact(t.1.2 y e).elim
   ·obtain rfl:=w.next e' e;exact oIr (oIl ⟨_,d,f,tag.trans tag'⟩)
   ·exact oIr (oIr done)
  ·exact oIr (oIr ⟨k.vx mem,b,hb,EqvGen.mono k.Aw _ _ p⟩)
 ·exact h.Al.trans k.Al w h.vx k.Aw
variable [LinOrd I] (F:I->DG V)
def AR:DG V:=⟨⋃ i,(F i).vx,λx y=>∃i,∀j≥ i,(F j).edge x y,
 λx y=>∃i,∀j≥ i,(F j).BL x y⟩
lemma EG (h:∀i,(F i).Au):
 (∀{x y z},(AR F).edge x y->(AR F).edge x z->y=z)/\∀{x y z},(AR F).edge y x->(AR F).edge z x->y=z:=by
 constructor
 ·rintro x y z ⟨i,p⟩ ⟨j,q⟩;exact(h (max i j)).next (p _ (leMaxL ..)) (q _ (leMaxR ..))
 ·rintro x y z ⟨i,p⟩ ⟨j,q⟩;exact(h (max i j)).prev (p _ (leMaxL ..)) (q _ (leMaxR ..))
lemma GO {k:Bo V} (h:∀i,(F i).Au)
 (c:∀i j,i<=j->((F i).Bh k).edge<=((F j).Bh k).edge)
 (f:∀i j,i<=j->PF k A (F i) (F j)) (i:I):
 PF k A (F i) (AR F):=by
 rintro y hy x ⟨j,p⟩;let m:=max i j;have em:=p m (leMaxR ..);have g:((F m).Bh k).edge<=((AR F).Bh k).edge:=
  λa b e=>⟨⟨m,λl le=>(c m l le a b e).1⟩,⟨m,λl le=>(c m l le a b e).2.1⟩,e.2.2⟩
 rcases f i m (leMaxL ..) y hy x em with⟨u,d,eu|walk⟩|⟨a,ha,walk⟩
 ·exact oIl ⟨u,d,oIl ((h m).prev em eu▸⟨j,p⟩)⟩
 ·exact oIl ⟨u,d,oIr (TransGen.mono g _ _ walk)⟩
 ·exact oIr ⟨a,ha,TransGen.mono g _ _ walk⟩
lemma FT {v:Bo V} (h:∀i,(F i).Au)
 (a:∀i j,i<=j->Ch v A B (F i) (F j)) (i:I):
 Ch v A B (F i) (AR F):=by
 have c (k:I):((F k).Bh v).edge<=((AR F).Bh v).edge:=
  λx y e=>⟨⟨k,λj le=>((a k j le).Aw x y e).1⟩,⟨k,λj le=>((a k j le).Aw x y e).2.1⟩,e.2.2⟩
 refine⟨sI (λj=>(F j).vx) i,c i,?_,?_⟩
 ·intro x w;by_cases n:∃j,x∈((F j).Bh v).AG B
  ·have⟨j,u,b,hb,p⟩:=n;exact oIr (oIr ⟨sUn.2 ⟨j,u⟩,b,hb,EqvGen.mono (c j) _ _ p⟩)
  have l (j) (le:i<=j):=((a i j le).keep x w).imp_right
   (λp=>p.rr (λq=>n ⟨j,q⟩))
  by_cases o:∃y,(F i).edge x y
  ·have⟨y,e⟩:=o;have d (j) (le:i<=j):(F j).edge x y/\((F i).BL x y↔(F j).BL x y):=by
    have⟨z,f,g,s⟩:=(l j le).rl (λp=>p.1.2 y e)
    exact(h i).next f e▸⟨g,s⟩
   exact oIr (oIl ⟨y,e,⟨i,λj le=>(d j le).1⟩,
    λm=>⟨i,λj le=>(d j le).2.1 m⟩,
    λ⟨j,t⟩=>(d _ (leMaxL ..)).2.2 (t _ (leMaxR ..))⟩)
  ·refine oIl ⟨ ⟨w,λy e=>o ⟨y,e⟩⟩,sUn.2 ⟨i,w⟩,?_⟩;rintro y ⟨j,p⟩;exact ((l (max i j) (leMaxL ..)).rr (λ⟨z,e,_⟩=>o ⟨z,e⟩)).2.2 y (p _ (leMaxR ..))
 ·exact GO F h (λi j le=>(a i j le).Aw) (λi j le=>(a i j le).Al) i
lemma Jq {r:Bo V}
 (h:∀i,(F i).Au) (c:∀a∈A,∀i x,¬(F i).edge x a)
 (n:∀i j,i<=j->((F i).Bh r).edge<=((F j).Bh r).edge)
 (l:∀i j,i<=j->PF r A (F i) (F j)):(AR F).Au:=by
 have⟨f,g⟩:=EG F h;have s {x y} (e:(AR F).edge x y):
   x∈(AR F).vx/\y∈(AR F).vx:=by
  have⟨i,p⟩:=e;have m:=(h i).Ar (p i lR);exact⟨sUn.2 ⟨i,m.1⟩,sUn.2 ⟨i,m.2⟩⟩
 have o {x y} (a:Acc (AR F).edge x) (e:(AR F).edge x y):
   Acc (AR F).edge y:=.intro y λ_ d=>g e d▸a
 have b {x y} (a:Acc (AR F).edge x) (p:TransGen ((AR F).Bh r).edge x y):
   Acc (AR F).edge y:=by
  induction p with
  | single e=>exact o a e.1
  | tail _ e ih=>exact o ih e.1
 refine⟨s,f,g,⟨λy=>?_⟩⟩
 by_cases m:y∈(AR F).vx
 ·have⟨i,t⟩:=sUn.1 m;clear m;revert t
  induction y using(h i).Dl.induction with
  | h y ih=>
   intro t;constructor;intro x e;rcases GO F h n l i y t x e with⟨u,d,eu|walk⟩|⟨a,ha,walk⟩
   ·exact g eu e▸ih u d ((h i).Ar d).1
   ·exact(b (ih u d ((h i).Ar d).1) walk).inv e
   ·exact(b (.intro a λz ⟨k,q⟩=>(c a ha k z (q k lR)).elim) walk).inv e
 ·exact .intro y λ_ e=>(m (s e).2).elim
lemma GQ {D:DG V}
 (d:∀{x y z},D.edge x y->D.edge x z->y=z) {x a b}
 (sx:∀z,¬D.edge x z) (e:EqvGen D.edge a b):
 Steps D.edge a x↔Steps D.edge b x:=by
 induction e with
 | rel a b h=>
  constructor
  ·intro q;rcases q.cases_head with rfl|⟨c,f,r⟩
   ·exact(sx _ h).elim
   ·exact d f h▸r
  ·exact λq=>q.head h
 | refl=>rfl
 | symm _ _ _ ih=>exact ih.symm
 | trans _ _ _ _ _ ih ij=>exact ih.trans ij
lemma EV {D:DG V} (a:∀{x y z},D.edge x y->D.edge x z->y=z)
 {x y} (p:EqvGen D.edge x y) (sx:∀z,¬D.edge x z) (b:∀z,¬D.edge y z):x=y:=by
 exact((GQ a sx p).1 .refl).cases_head.rr (λ⟨z,e,_⟩=>b z e) |>.symm
lemma HZ {k:Bo V}{a:sT V} (h:∀i,(F i).Au)
 (c:∀i j,i<=j->Ch k A B (F i) (F j))
 (g:∀i b,b∈B->∀y,¬(F i).edge b y) (d:∀i,(F i).tm⊆a):
 (AR F).tm⊆a∪B:=by
 intro x l;have⟨i,mem⟩:=sUn.1 l.1;rcases(FT F h c i).keep x mem with t|⟨y,_,e,_⟩|⟨_,b,hb,p⟩
 ·exact oIl (d i t.1)
 ·exact(l.2 y e).elim
 ·have eq:=EV (D:=(AR F).Bh k)
   (λe f=>(EG F h).1 e.1 f.1) p
   (λy e=>l.2 y e.1) (λy e=>by have⟨j,q⟩:=e.1;exact g j b hb y (q j lR))
  exact oIr (eq▸hb)
lemma Gk [NE I]{T:sT V}{S:I->sT V}{Y:DG V}
 (h:∀i,(F i).Au)
 (a:∀i x,x∈A->x∈(F i).ia\/(x∈Y.ia/\x∈Y.AG (S i)/\x∉Y.AG (F i).vx))
 (d:∀x∈A,(∀i,x∈Y.AG (S i))->x∈Y.AG T):
 ∀x∈A,x∈(AR F).ia\/(x∈Y.ia/\x∈Y.AG T/\x∉Y.AG (AR F).vx):=by
 intro x f;have e (i) (m:x∈(F i).vx):x∈(F i).ia:=by
  exact(a i x f).rr (λ⟨u,_,no⟩=>no ⟨u.1,x,m,.refl x⟩)
 by_cases m:x∈(AR F).vx
 ·refine oIl ⟨m,?_⟩;rintro y ⟨i,p⟩;exact(e i ((h i).Ar (p i lR)).2).2 y (p i lR)
 ·have c i:=(a i x f).rl (λu=>m (sUn.2 ⟨i,u.1⟩))
  refine oIr ⟨(c (jaa I)).1,d x f (λi=>(c i).2.1),?_⟩
  rintro⟨u,b,v,p⟩;have⟨i,hi⟩:=sUn.1 v;exact(c i).2.2 ⟨u,b,hi,p⟩
lemma KL {s:Bo V} (w:∀i,(F i).Au)
 (a:∀i j,i<=j->((F i).Bh s).edge<=((F j).Bh s).edge)
 (o:∀i b,b∈B->∀y,¬(F i).edge b y)
 (g:∀i x,x∈((F i).Bh s).tm->x∉B->∃j,x∈((F j).Bh s).AG B):
 (AR F).tm⊆B/\AR F=(AR F).Bh s:=by
 have n (i):((F i).Bh s).edge<=((AR F).Bh s).edge:=
  λx y e=>⟨⟨i,λj le=>(a i j le x y e).1⟩,⟨i,λj le=>(a i j le x y e).2.1⟩,e.2.2⟩
 have l (b) (hb:b∈B) (y):¬(AR F).edge b y:=
  λ⟨i,p⟩=>o i b hb y (p i lR)
 have⟨r,_⟩:=EG F w;have k:((AR F).Bh s).tm⊆B:=by
  intro x t
  by_contra c
  have⟨i,hi⟩:=sUn.1 t.1;have⟨j,_,b,hb,q⟩:=g i x ⟨hi,λy e=>t.2 y (n i x y e)⟩ c
  exact c ((EV (D:=(AR F).Bh s) (λe f=>r e.1 f.1)
   (EqvGen.mono (n j) _ _ q) t.2 (λy e=>l b hb y e.1)).symm▸hb)
 refine⟨λx h=>k ⟨h.1,λy e=>h.2 y e.1⟩,?_⟩
 have d {x y} (e:(AR F).edge x y):(AR F).BL x y/\s x y:=by
  by_contra v
  have⟨i,p⟩:=e;exact l x (k ⟨ sUn.2 ⟨i,((w i).Ar (p i lR)).1⟩,λz ez=>v (r ez.1 ⟨i,p⟩▸ez.2)⟩) y ⟨i,p⟩
 apply cArg (λe=>DG.mk (AR F).vx e (AR F).BL)
 funext x y
 exact propext ⟨λe=>⟨e,d e⟩,lef⟩
lemma KM [NE I]{Y:DG V}{Q o g:Bo V}
 {Z c top:sT V} {T:I->sT V}  {κ:Bl}
 (O:az0<=κ) (H:#I<=κ)
 (a:∀i,DD (F i) Y Q o g A B (T i) Z c G κ)
 (s:∀i,(F i).Fb (T i) top)
 (d:∀i j,i<=j->Ch Q A B (F i) (F j))
 (L:mT λi=>Rf G B (T i))
 (N:∀x∈A,(∀i,x∈Y.AG (T i))->x∈Y.AG (Ad T))
 (sink:∀i b,b∈B->∀y,¬(F i).edge b y)
 (C:top⊆c) (v:B∩Ad T⊆top):
 DD (AR F) Y Q o g A B (Ad T) Z c G κ/\(AR F).Fb (Ad T) top/\∀i,Ch Q A B (F i) (AR F):=by
 have w i:=(a i).warp;have ext:=FT F w d;have roof:=
  iU λi=>(a i).Bs.trans (GX T L i)
 have P {b} (m:b∈(AR F).vx) (hb:b∈B):b∈Ad T:=by
  have⟨x,h,t⟩:=roof m b hb .nil;exact lSg.1 h▸t
 have K (i):(F i).tm⊆c:=λx h=>
  ((a i).CT h).elim id (λt=>C (s i ⟨h,t⟩))
 refine⟨⟨?_,?_,roof,Gk F w (λi=>(a i).covered) N,?_,?_,?_,?_⟩,?_,ext⟩
 ·exact Jq F w (λ_ ha i _=>(a i).Gq ha)
   (λi j le=>(d i j le).Aw) (λi j le=>(d i j le).Al)
 ·rintro x y ⟨i,p⟩;constructor
  · rintro⟨j,t⟩;exact((a (max i j)).ambient (p _ (leMaxL ..))).1 (t _ (leMaxR ..))
  · intro u
    by_contra S
    exact u ⟨i,λj le=>jab (λJ=>
     S (((a j).ambient (p j le)).2 J))⟩
 ·exact iU λi=>(a i).inside
 ·exact(cardSub (λ_ h=>h.1)).trans
   (Ce O H _ (λi=>(w i).JW O (a i).small))
 ·intro r px;have⟨i,h⟩:=(show ∃i,∀n,(F i).edge (r n) (r (n+1))/\((F i).BL (r n) (r (n+1))↔(AR F).BL (r n) (r (n+1))) from by
   have⟨i,hi⟩:=px 0;have ext:=FT F w d i;have⟨g,_⟩:=EG F w;have d (n) (u:r n∈(F i).vx):(F i).edge (r n) (r (n+1))/\((F i).BL (r n) (r (n+1))↔(AR F).BL (r n) (r (n+1))):=by
    rcases ext.keep _ u with t|⟨z,e,f,tag⟩|⟨_,b,hb,p⟩
    ·exact(t.2.2 _ (px n)).elim
    ·exact g f (px n)▸⟨e,tag⟩
    ·have c (y):¬(AR F).edge b y:=λ⟨j,q⟩=>sink j b hb y (q j lR)
     have o:=
      EqvGen.mono (λ_ _ e=>e.1) _ _ p
     have mem {z} (q:Steps (AR F).edge (r n) z):z∈ran r:=by
      induction q with
      | refl=>exact⟨n,rfl⟩
      | tail _ e ih=>
       obtain⟨m,rfl⟩:=ih;exact⟨m+1,g (px m) e⟩
     have⟨m,em⟩:=mem ((GQ g c o).2 .refl);exact(c _ (em▸px m)).elim
   refine⟨i,λn=>d n ?_⟩
   induction n with
   | zero=>exact((w i).Ar (hi i lR)).1
   | succ n ih=>exact((w i).Ar (d n ih).1).2);intro n;have⟨k,U,g,M⟩:=(a i).Er r (λk=>(h k).1) n
  exact⟨k,U,g,λt=>M ((h k).2.2 t)⟩
 ·intro x R;exact(HZ F w d sink K R).imp_right (P R.1)
 ·rintro x ⟨R,ht⟩;have⟨j,E⟩:=sUn.1 R.1;have⟨k,z⟩:=ht;let i:=max j k;rcases(ext i).keep x ((d j i (leMaxL ..)).vx E) with Aa|⟨y,_,e,_⟩|⟨_,b,hb,px⟩
  ·exact s i ⟨Aa.1,z i (leMaxR ..)⟩
  ·exact(R.2 y e).elim
  ·exact v ⟨(EV (D:=(AR F).Bh Q)
    (λe f=>(EG F w).1 e.1 f.1) px (λy e=>R.2 y e.1)
    (λy e=>by have⟨l,q⟩:=e.1;exact sink l b hb y (q l lR))).symm▸hb,k,z⟩
end DG
open Order in
lemma Jd {I:Type}[LinOrd I][WfLT I][nM I]
 {κ:Bl} (e:az0<=κ) (l:κ< cof I) {C:sT I} (q:IsClub C)
 (α:I) (p:V->I) (H:I->sT V) (D:∀i,#(H i)<=κ)
 (E:∀(f:ℕ->I) β,(∀n,f n∈C)->StrictMono f->IsLUB (ran f) β->H β⊆⋃ n,H (f n))
 (r:V->V->sT V) (z:∀u v,#(r u v)<=κ)
 (o:sT V) (B:#o<=κ):
 ∃β∈C,α< β/\∃X:sT V,o⊆X/\#X<=κ/\H β⊆X/\(∀x∈X,p x< β)/\∀u∈X,∀v∈X,r u v⊆X:=by
 have:NE I:=⟨α⟩;let:=WfLT.toOrderBot I;let:=WfLT.conditionallyCompleteLinearOrderBot I;let c:=C × {s:sT V // #s<=κ};have next (s:c):∃t:c,s.1.1< t.1.1/\
   (∀x∈s.2.1,p x< t.1.1)/\s.2.1⊆t.2.1/\H s.1.1⊆t.2.1/\∀u∈s.2.1,∀v∈s.2.1,r u v⊆t.2.1:=by
  let f (x:s.2.1):=p x.1;have P:¬IsCofinal (ran f):=λh=>(cL h).not_gt (mRL.trans_lt (s.2.2.trans_lt l))
  have⟨b,A⟩:=not_isCofinal_iff.1 P;have⟨a,ha⟩:=eG s.1.1;have⟨j,N,le⟩:=q.isCofinal (max b a);let F:=⋃ u:s.2.1,⋃ v:s.2.1,r u.1 v.1;have O:=Ce e s.2.2 _ λu=>Ce e s.2.2 _ λv=>z u v
  refine⟨(⟨j,N⟩,⟨_,CF e (CF e s.2.2 (D _)) O⟩),
   ha.trans_le ((leMaxR ..).trans le),λx J=>(A _ ⟨⟨x,J⟩,rfl⟩).trans_le ((leMaxL ..).trans le),
   λ_ h=>oIl (oIl h),λ_ h=>oIl (oIr h),?_⟩
  exact λu L v K _ h=>oIr (sUn.2 ⟨⟨u,L⟩,sUn.2 ⟨⟨v,K⟩,h⟩⟩)
 have⟨a,ha⟩:=eG α;have⟨j,N,le⟩:=q.isCofinal a;let g:ℕ->c:=rec' (⟨⟨j,N⟩,⟨o,B⟩⟩:c) (λ_ s=>(next s).choose)
 let f (n:ℕ):=(g n).1.1;let X (n:ℕ):=(g n).2.1;have d n:=(next (g n)).cs;have y:=monoSucc λn=>(d n).2.2.1
 let β:=sSup (ran f);have w:=isLUB_csSup (rN f) (.of_not_isCofinal λh=>(cL h).not_gt
  (mRL.trans_lt (mk_nat▸e.trans_lt l)));refine⟨β,q.isLUB_mem (by rintro _ ⟨n,rfl⟩;exact(g n).1.2) (rN f) w,
  (ha.trans_le le).trans_le (w.1 ⟨0,rfl⟩),_,sI X 0,
  Ce e (mLA.trans e) X (λn=>(g n).2.2),?_,?_,?_⟩
 ·exact(E f β (λn=>(g n).1.2) (strictMono_nat_of_lt_succ λn=>(d n).1) w).trans (iU λn=>(d n).2.2.2.1.trans (sI X (n+1)))
 ·rintro x J;have⟨n,M⟩:=sUn.1 J;exact((d n).2.1 x M).trans_le (w.1 ⟨n+1,rfl⟩)
 ·intro u L v K;have⟨n,M⟩:=sUn.1 L;have⟨m,Q⟩:=sUn.1 K;exact((d (max n m)).2.2.2.2 u (y (leMaxL ..) M) v (y (leMaxR ..) Q)).trans (sI X (max n m+1))
end
end CardRed
end OMA.Web
namespace OMA.Web.CardRed
section
open Set Relation
namespace AB
lemma Ht {s:List V}{k:ℕ} (a:k+1< s.length):
    lIf [s[k],s[k+1]] s:=by
 refine jax.2 ⟨k,by simp;omega,?_⟩
 rintro(_|_|j) hj
 · simp
 · simp[jbk]
 · simp at hj
end AB
namespace DG
lemma Ch.Ko {D E:DG V}{real A B z}
    (h:Ch real A (insert z B) D E)
    (a:z∈(E.Bh real).AG B):Ch real A B D E:=by
 refine⟨h.vx,h.Aw,?_,h.Al⟩;intro x c;rcases h.keep x c with t|e|⟨mem,b,hb,p⟩
 · exact oIl t
 · exact oIr (oIl e)
 · rcases hb with rfl|hb
   · have⟨_,w,d,q⟩:=a;exact oIr (oIr ⟨mem,w,d,EqvGen.trans _ _ _ p q⟩)
   · exact oIr (oIr ⟨mem,b,hb,p⟩)
lemma Ch.trans_at {D E F:DG V}{real A B z}
    (h:Ch real A (insert z B) D E)
    (k:Ch real A B E F) (w:E.Au)
    (a:z∈(F.Bh real).AG B):Ch real A B D F:=by
 apply Ch.Ko (z:=z) _ a;apply h.trans _ w;refine⟨k.vx,k.Aw,?_,k.Al⟩;intro x c;exact(k.keep x c).imp_right (Or.imp_right (λ⟨m,b,hb,p⟩=>⟨m,b,oIr hb,p⟩))
lemma Ch.KQ {D E:DG V}{real A B}
    (h:Ch real A B D E) (w:E.Au) {x}
    (a:x∈(D.Bh real).tm):
    x∈(E.Bh real).tm\/x∈(E.Bh real).AG B:=by
 rcases h.keep x a.1 with t|⟨y,d,e,tag⟩|done
 · exact oIl ⟨h.vx a.1,λz f=>t.2.2 z f.1⟩
 · exact oIl ⟨h.vx a.1,λz f=>a.2 y ⟨d,tag.2 (w.next f.1 e▸f.2.1),w.next f.1 e▸f.2.2⟩⟩
 · exact oIr done
open Cardinal Order Ordinal in
lemma scheduled_limit {I:Type}[LinOrd I][WfLT I][NE V]
    (a:ord #I=typeLT I) (e:az0<=#I) (f:Bo V) (A B:sT V):
 ∃g:(j:I)->(Iio j->{S:sT V // #S<=#I})->V,
   ∀(F:I->DG V) (_w:∀i,(F i).Au) (c:∀i,#((F i).Bh f).tm<=#I),
     (∀i j,i<=j->Ch f A B (F i) (F j))->(∀i b,b∈B->∀y,¬(F i).edge b y)->(∀j,let x:=g j (λk=>⟨_,c k.1⟩);
           x∈((F j).Bh f).tm->x∉B->∃l,x∈((F l).Bh f).AG B)->(AR F).tm⊆B/\AR F=(AR F).Bh f:=by
 have⟨g,h⟩:=BG (V:=V) a e;refine⟨g,?_⟩;intro F w c chain sink step;apply KL F w (λi j le=>(chain i j le).Aw) sink
 intro i x n m;let d (k:I):{S:sT V // #S<=#I}:=⟨_,c k⟩;have⟨j,lt,eq⟩:=h d i x n;rcases(chain i j lt.le).KQ (w j) n with Aa|done
 ·grind
 · exact⟨j,done⟩
lemma Gf {D:DG V}
 (c:∀{x y},D.edge x y->G.Adj x y) {a b} (p:EqvGen D.edge a b):
 ∃q:wk G a b,∀z∈wS q,EqvGen D.edge a z:=by
 induction p with
 | refl=>exact⟨.nil,by intro z d;obtain rfl:=lSg.mp d;exact .refl _⟩
 | rel x y e=>
  refine⟨(c e).toWalk,?_⟩;intro z d;change z∈[x,y] at d;rcases lCs.mp d with he|he
  ·exact he▸.refl _
  ·exact lSg.mp he ▸.rel _ _ e
 | symm x y p ih=>
  have⟨q,h⟩:=ih;exact⟨q.reverse,λz d=>.trans _ _ _ (.symm _ _ p) (h z (by simpa using d))⟩
 | trans x y z p _ ih ij=>
  have⟨q,h⟩:=ih;have⟨r,k⟩:=ij;exact⟨_,λt ht=>((Walk.mem_support_append_iff ..).mp ht).elim (h t)
   (λm=>.trans _ _ _ p (k t m))⟩
lemma Gw {D:DG V} (w:D.Au) {x y}
 (g:x∈D.ia) (d:y∈D.ia) (p:EqvGen D.edge x y):x=y:=by
 let R:DG V:=⟨D.vx,λa b=>D.edge b a,λa b=>D.BL b a⟩
 exact EV (D:=R) (λe f=>w.prev e f) (EqvGen.eqvGen_le (r':=EqvGen R.edge)
  (λa b e=>EqvGen.symm _ _ (.rel _ _ e)) _ _ p) g.2 d.2
open Cardinal in
lemma DD.halfway {D Y:DG V}{real zcm strong A B T Z popular κ}
 (d:DD D Y real zcm strong A B T Z popular G κ) (roots:∀{x y},x∈Y.ia->y∈Y.ia->EqvGen Y.edge x y->x=y)
 (Q:∀{x y},real x y->G.Adj x y) (F:∀{x y},Y.edge x y->G.Adj x y)
 (g:∀{x y},D.edge x y->D.BL x y)
 (H:D.tm⊆B) (S:sT A) (E:∀a∈S,a.1∈D.vx)
 (J:A⊆Rf G B T)
 (N:FW (G.ind (Rf G B T \T)ᶜ) (preV val T) (preV val B))
 (u:∃U:sT V,#U<=κ/\∃K,WE G (A∪U) B K/\T⊆Rf G B K):
 NE (HL G A B S κ):=by
 have l {x y} (e:D.edge x y):real x y:=(d.ambient e).1 (g e);let L:={a:A|a.1∈D.ia};have wf:wF (λx y=>D.edge y x):=by
   let:IsWellFounded V D.edge:=⟨d.warp.Dl⟩;apply wellFounded_iff_isEmpty_descending_chain.mpr;constructor;rintro⟨p,h⟩;exact d.KA (⟨p,λ_ _ eq=>(strictMono_nat_of_lt_succ (λn=>rLOR (h n))).injective (cArg (ran' D.edge) eq)⟩) (λn=>⟨h n,g (h n),l (h n)⟩)
 have w (x):x∈D.vx->∃b∈B,EqvGen D.edge x b:=by
   induction x using wf.induction with
   | h x ih=>
     intro hx;by_cases i:∃y,D.edge x y
     · have⟨y,e⟩:=i;have⟨b,hb,p⟩:=ih y e (d.warp.Ar e).2;exact⟨b,hb,.trans _ _ _ (.rel _ _ e) p⟩
     · exact⟨x,H ⟨hx,λy e=>i ⟨y,e⟩⟩,.refl _⟩
 have v {a z} (ha:a∈D.vx) (p:EqvGen D.edge a z):z∈D.vx:=by
   suffices prop:a∈D.vx↔z∈D.vx from prop.1 ha
   clear ha
   induction p with
   | refl=>rfl
   | rel a b e=>exact⟨λ_=>(d.warp.Ar e).2,λ_=>(d.warp.Ar e).1⟩
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih ij=>exact ih.trans ij
 have k (a:A) (h:a∉L):=(d.covered _ a.2).rl h;have C (a:A):∃t,∃q:wk G a.1 t,q.IsPath/\(if a∈L then t∈B/\∀z∈wS q,EqvGen D.edge a.1 z else
      t∈T/\(∀z∈wS q,EqvGen Y.edge a.1 z)/\∀z∈wS q,z∈T->z=t):=by
   by_cases h:a∈L
   · have⟨b,hb,p⟩:=w _ h.1;have⟨q,j⟩:=Gf (λe=>Q (l e)) p
     refine⟨_,_,q.toPath.2,?_⟩;rw[if_pos h];exact⟨hb,λz R=>j z (q.ps R)⟩
   · have⟨_,b,hb,p⟩:=(k a h).2.1;have⟨q,j⟩:=Gf F p;have⟨t,ht,r,O,only⟩:=AT q hb;refine⟨_,_,r.toPath.2,?_⟩;rw[if_neg h];exact⟨ht,λz R=>j z (O (r.ps R)),
       λz R=>only z (r.ps R)⟩
 choose t q CH spec using C
 have o (a:A) (ha:a∈L):=(if_pos ha).mp (spec a);have X (a:A) (ha:a∉L):=(if_neg ha).mp (spec a);have s (a c:A) (h:a∈L) (W:c∉L) {z} (m:z∈wS (q a)) (n:z∈wS (q c)):=
   (k c W).2.2 ⟨(k c W).1.1,z,v h.1 ((o a h).2 z m),(X c W).2.1 z n⟩
 apply Cf (L:=L) (λa ha=>⟨E a ha,λ_ e=>d.Gq a.2 e⟩) ((cardInj (f:=λa:L=>(⟨_,a.2⟩:D.ia))
  (λ_ _ eq=>sEx (sEx (cArg (λt:D.ia=>t.1) eq)))).trans d.small) t q CH _ (λa h=>(o a h).1)
   (λa h=>(X a h).1) _ _ J N u
 · intro a c ne;apply dr;intro z m n;by_cases ha:a∈L<;>by_cases W:c∈L
   · exact ne (sEx (Gw d.warp ha W (.trans _ _ _ ((o a ha).2 z m) (.symm _ _ ((o c W).2 z n)))))
   · exact s a c ha W m n
   · exact s c a W ha n m
   · exact ne (sEx (roots (k a ha).1 (k c W).1
       (.trans _ _ _ ((X a ha).2.1 z m) (.symm _ _ ((X c W).2.1 z n)))))
 · intro a h z R;have only:=(X a h).2.2;refine⟨?_,only z R⟩;by_cases eq:z=t a
   · exact eq▸Ac ((X a h).1)
   · exact λy hy p=>(EA (dir:=λ_ _=>True) (q a) (CH a) (λ_ _=>trivial)
      only (λy hy p _=>J a.2 y hy p) z R eq).2 y hy p (λ_ _=>trivial)
 · intro z R;have⟨a,m⟩:=sUn.1 R;exact d.Bs (v a.2.1 ((o a a.2).2 z m))
end DG
variable {W Z Y:FWp G}
namespace AB
lemma Hn {s:List V} (k:1< s.length)
  (f:∀x y,lIf [x,y] s->W.edge x y):
  ∃i,lIf s (wS (W.px i)):=by
 have⟨i,a,d,_⟩:=W.CY (f _ _ (Ht k));have g (n:ℕ) (l:n< s.length):W.Ay i (a+n) s[n]:=by
  induction n with
  | zero=>simpa using d
  | succ n ih=>
   have⟨j,b,h,next⟩:=(W.CY (f _ _ (Ht l)));obtain⟨rfl,e⟩:=W.Ck (ih _) h
   simpa only[←e,Nat.add_succ] using next
 have⟨bound,_⟩:=jav.1 (g (s.length-1) (by omega))
 exact⟨i,jax.2 ⟨a,by omega,λn h=>by
  simpa only[FWp.Ay,jbk n a] using g n h⟩⟩
def Kv (Q:AB Z Y) (a:∀x y,Q.CL x y->W.edge x y):
  AB W Y:={ Q with
 ff:=by
  intro n b d;have c:0< (Q.link n).length:=by
   by_contra! h
   exact Q.nt n b (walkZero.mp ⟨_,jbm h⟩)
  apply Hn
  ·rw[wLen];omega
  ·exact λx y e=>a x y ⟨n,b,d,e⟩ }
end AB
end
namespace AB
open Set Relation
variable {Z Y:FWp G}
def Hd (Z Y:FWp G) (u:V):sT V:=
 {v|v∈ran Z.AF \Y.vx/\∃(Q:AB Z Y) (n:ℕ),
  NE Q.AP/\Q.size=some n/\Q.Ba 0=u/\Q.Ba n=v}
def AV (Z Y:FWp G) (u:V):=
 ∃Q:AB Z Y,NE Q.AP/\Q.size=none/\Q.Ba 0=u
def EZ (Z Y:FWp G) (S:sT V):Prop:=
  ∃q:S->AB Z Y,(∀u,NE (q u).AP/\(q u).Ba 0=u.1/\∀n,(q u).size=some n->(q u).Ba n∈ran Z.AF \Y.vx)/\∀u v n m,(q u).size=some n->(q v).size=some m->
    (q u).Ba n=(q v).Ba m->u=v
open scoped Classical in
lemma Kf (S:sT V)
  (g:{x // x∈S/\¬AV Z Y x}->sT V)
  (p:∀u,g u⊆Hd Z Y u.1) (b:∀u,(g u).Finite)
  (o:∀F:fT {x // x∈S/\¬AV Z Y x},
   F.card<=(F.biUnion (λu=>(b u).toFinset)).card):
  EZ Z Y S:=by
 let L:={x // x∈S/\¬AV Z Y x};have⟨f,r,A⟩:=(Finset.all_card_le_biUnion_card_iff_exists_injective
  (λu:L=>(b u).toFinset)).1 o
 have c (i:L):=p i ((b i).mem_toFinset.1 (A i))
 choose l len safe size sx last using λi:L=>(c i).2
 let q (u:S):=if h:AV Z Y u.1 then cho h else l ⟨u.1,u.2,h⟩;have a (u:S) {n} (h:(q u).size=some n):
   ∃i:L,i.1=u.1/\(q u).Ba n=f i:=by
  by_cases s:AV Z Y u.1
  ·grind
  ·grind
 refine⟨q,?_,?_⟩
 ·intro u;have d:NE (q u).AP/\(q u).Ba 0=u.1:=by
   by_cases s:AV Z Y u.1
   ·grind
   ·grind
  refine⟨d.1,d.2,λn h=>?_⟩
  have⟨i,_,e⟩:=a u h;exact e▸(c i).1
 ·grind
end AB
namespace FWp
open Set Relation
variable {Z Y:FWp G}
lemma Fg {x y z:V} (e:Z.edge x z) (f:Z.edge y z):x=y:=by
 have⟨i,n,a,b⟩:=Z.CY e;have⟨j,m,c,d⟩:=Z.CY f;obtain⟨rfl,eq⟩:=Z.Ck b d;obtain rfl:=Nat.succ.inj eq;exact soInj (a.symm.trans c)
lemma Ew {x w:V} (e:Z.edge x w):w∉ran Z.sx:=by
 rintro⟨j,rfl⟩;have⟨i,n,_,b⟩:=Z.CY e;have h:Z.Ay j 0 (Z.sx j):=by simp[Ay]
 exact Nat.succ_ne_zero n (Z.Ck b h).2
structure Bt (Z Y:FWp G) (a:sT V) where
 Aa:V
 top:Y.Ix->ℕ
 hold:Y.Ix->V
 position:∀i,Y.Ay i (top i) (hold i)
 used:sT V
 DL:Aa∈Z.vx
 BI:ran hold⊆Z.vx
 fresh:Aa∉used
 Ae:Aa∉ran hold
 Bq:Dj (ran hold) used
 AM:insert Aa (ran hold∪used) =
  a∪(ran Y.sx∪{w | ∃d∈used,Z.edge d w})
 continues:Aa∈Y.vx->∃i k m y,Y.Ay i k Aa/\Y.Ay i m y/\k< m
abbrev BS (Z Y:FWp G) (u:V):=Bt Z Y {u}
def BS.ia {u:V} (s:u∈ran Z.sx) (a:u∉Y.vx)
  (b:ran Y.sx⊆ran Z.sx):BS Z Y u where
 Aa:=u
 top _:=0
 hold:=Y.sx
 position i:=by simp[Ay]
 used:=∅
 DL:=by obtain⟨j,rfl⟩:=s;exact⟨j,(Z.px j).sm⟩
 BI:=by
  intro x h;obtain⟨j,rfl⟩:=b h;exact⟨j,(Z.px j).sm⟩
 fresh:=by simp
 Ae:=by rintro⟨i,rfl⟩;exact a ⟨i,(Y.px i).sm⟩
 Bq:=by simp
 AM:=by ext;simp
 continues:=λh=>(a h).elim
lemma Bt.Fj {a:sT V}{w:V} (r:Bt Z Y a)
  (s:a⊆ran Z.sx) (b:ran Y.sx⊆ran Z.sx) (e:Z.edge r.Aa w):
  w∉insert r.Aa (ran r.hold∪r.used):=by
 rw[r.AM];rintro(eq|old|⟨d,hd,ed⟩)
 ·exact Ew e (s eq)
 ·exact Ew e (b old)
 ·exact r.fresh (Fg e ed▸hd)
lemma Bt.DU {c:sT V} (r:Bt Z Y c) (b:Z.TC Y):
  r.Aa∈ran Z.AF \Y.vx\/∃w,Z.edge r.Aa w:=by
 have⟨i,hi⟩:=r.DL;by_cases a:r.Aa=Z.AF i
 ·left
  refine⟨⟨i,a.symm⟩,?_⟩;intro h;have⟨j,k,m,y,e,d,lt⟩:=r.continues h;exact Z.IN b e d lt ⟨i,a.symm⟩
 ·right
  have⟨k,g,eq⟩:=atElem.mp hi;have bound:k< (Z.px i).length:=by
   rw[wLen] at g
   by_contra! ge
   have h:k=(Z.px i).length:=by omega
   exact a (by simpa[h] using eq.symm)
  have f:k+1< (wS (Z.px i)).length:=by simpa
  refine⟨(wS (Z.px i))[k+1],i,jax.mpr ⟨k,by change 2+k<=_;omega,?_⟩⟩
  intro n l;have:n< 2:=l
  interval_cases n
  ·grind
  ·grind
lemma Kt {a b c d e f g h i:Prop} (x:a\/b↔c\/d)
  (y:e\/d\/f↔g\/h\/i):(a\/b\/e\/f)↔g\/h\/c\/i:=by tauto
lemma Bt.Hf {l:sT V}{w:V} (r:Bt Z Y l)
  (s:l⊆ran Z.sx) (E:ran Y.sx⊆ran Z.sx) (e:Z.edge r.Aa w)
  (d:V) (t:Y.Ix->ℕ) (h:Y.Ix->V) (F:∀i,Y.Ay i (t i) (h i))
  (D:insert d (ran h)=insert w (ran r.hold)) (B:d∉ran h)
  (v:d∈Y.vx->∃i k m y,Y.Ay i k d/\Y.Ay i m y/\k< m):
  ∃q:Bt Z Y l,q.Aa=d/\q.top=t/\q.hold=h/\q.used=insert r.Aa r.used:=by
 have A:=r.Fj s E e;have g (x):=eI.1 D x;have u (x) (H:x=d\/x∈ran h):x∈Z.vx:=by
  rcases(g x).1 H with rfl|o
  ·have⟨i,sub⟩:=e;exact⟨i,sub.subset (by simp)⟩
  ·exact r.BI o
 have p (x) (H:x=d\/x∈ran h):x∉insert r.Aa r.used:=by
  rcases(g x).1 H with rfl|o
  ·grind
  ·rintro(rfl|used)
   ·exact r.Ae o
   ·exact dm r.Bq o used
 have C (x):(∃z∈insert r.Aa r.used,Z.edge z x)↔x=w\/∃z∈r.used,Z.edge z x:=by
  constructor
  ·rintro⟨z,rfl|hz,ex⟩
   ·have⟨i,n,a,b⟩:=Z.CY ex;have⟨j,m,c,I⟩:=Z.CY e;obtain⟨rfl,rfl⟩:=Z.Ck a c;exact .inl (soInj (b.symm.trans I))
   ·exact .inr ⟨z,hz,ex⟩
  ·grind
 refine⟨⟨d,t,h,F,_,u _ (.inl rfl),λ_ H=>u _ (.inr H),
  p _ (.inl rfl),B,dr (λ_ H=>p _ (.inr H)),?_,v⟩,
  rfl,rfl,rfl,rfl⟩
 ext x;have o:=eI.1 r.AM x;change (x=d\/x∈ran h\/x=r.Aa\/x∈r.used)↔(x∈l\/x∈ran Y.sx\/∃z∈insert r.Aa r.used,Z.edge z x);rw[C];simp only[mII,mU,mOE] at o;exact Kt (g x) o
lemma Bt.KG {b:sT V}{w:V} (r:Bt Z Y b)
  (s:b⊆ran Z.sx) (c:ran Y.sx⊆ran Z.sx) (e:Z.edge r.Aa w):
  ∃q:Bt Z Y b,q.used=insert r.Aa r.used/\((q.Aa=w/\q.top=r.top/\∀i k,Y.Ay i k w->k< r.top i)\/∃i k,Y.Ay i k w/\r.top i< k/\q.Aa=r.hold i/\
    q.top i=k/\∀j≠i,q.top j=r.top j):=by
 have a:w∉ran r.hold:=λhx=>(r.Fj s c e) (.inr (.inl hx))
 have u {i k} (v:Y.Ay i k w):k≠r.top i:=by
  rintro rfl;exact a ⟨i,soInj ((r.position i).symm.trans v)⟩
 by_cases f:∃i k,Y.Ay i k w/\r.top i< k
 ·have⟨i,k,v,lt⟩:=f;let h:=Function.update r.hold i w;let t:=Function.update r.top i k;have z (j):Y.Ay j (t j) (h j):=by
   by_cases eq:j=i
   ·subst j;simpa[t,h] using v
   ·simpa[t,h,jaq eq] using r.position j
  have⟨q,Aa,top,_,used⟩:=r.Hf s c e _ t h z (by
   ext x;constructor
   ·grind (splits := 3)
   ·rintro(rfl|⟨j,rfl⟩)
    ·exact .inr ⟨i,jar ..⟩
    ·by_cases eq:j=i
     ·subst j;exact .inl rfl
     ·exact .inr ⟨j,jaq eq ..⟩) (by
   rintro⟨j,he⟩;have C:=(Y.Ck (he▸z j) (r.position i)).1;subst j;exact a ⟨i,he.symm.trans (jar ..)⟩)
   (λ_=>⟨i,_,k,w,r.position i,v,lt⟩)
  exact⟨q,used,.inr ⟨i,k,v,lt,Aa,top▸jar ..,
   λj hj=>top▸jaq hj ..⟩⟩
 ·have o (i k) (v):=
   ltOfNe (leNotGt (λlt=>f ⟨i,k,v,lt⟩)) (u v)
  have⟨q,Aa,top,_,used⟩:=r.Hf s c e w _ _ r.position rfl a (λ(A:w∈Y.vx)=>by
   have⟨i,hi⟩:=A;have⟨k,B,eq⟩:=atElem.1 hi;have p:=(jau B).trans (cArg some eq);exact⟨i,k,_,_,p,r.position i,o i k p⟩);exact⟨q,used,.inl ⟨Aa,top,o⟩⟩
def Bt.Step {a:sT V} (r q:Bt Z Y a):Prop:=
 ∃w,Z.edge r.Aa w/\q.used=insert r.Aa r.used/\((q.Aa=w/\q.top=r.top/\∀i k,Y.Ay i k w->k< r.top i)\/∃i k,Y.Ay i k w/\r.top i< k/\q.Aa=r.hold i/\
    q.top i=k/\∀j≠i,q.top j=r.top j)
abbrev Bt.Run {a:sT V} (r:ℕ->Bt Z Y a) (n:ℕ):=∀j<n,(r j).Step (r (j+1))
lemma Bt.EQ {b:sT V}{r:ℕ->Bt Z Y b}{n}
  (a:FWp.Bt.Run r n) {i j} (c:i<=j) (d:j<=n):(r i).used⊆(r j).used:=by
 induction c with
 | refl=>exact Subset.rfl
 | @step j c ih=>
  have⟨_,_,eq,_⟩:=a j (by omega)
  exact(ih (by omega)).trans (eq▸Set.subset_insert ..)
lemma Bt.At {b:sT V}{r:ℕ->Bt Z Y b}{n}
  (a:FWp.Bt.Run r n) {i j} (lt:i< j) (le:j<=n):
  (r i).Aa≠(r j).Aa:=by
 have⟨_,_,eq,_⟩:=a i (by omega)
 exact λe=>(r j).fresh (e▸EQ a lt le (eq▸mI ..))
lemma Bt.KO {c:sT V}{r:ℕ->Bt Z Y c}
  (a:Y.vx.Finite) (b:∀j,(r j).Step (r (j+1))):False:=by
 have inj:iJ (λj=>(r j).Aa):=by
  intro i j eq;rcases lT' i j with h|h|h
  ·exact(At (n:=j) (λm _=>b m) h lR eq).elim
  ·exact h
  ·exact(At (n:=i) (λm _=>b m) h lR eq.symm).elim
 let N:=((a.preimage inj.injOn).toFinset).sup id;apply Z.GK (λj=>(r (N+j)).Aa)
 intro j;obtain⟨w,e,_,d|⟨i,k,hw,_,g,_⟩⟩:=b (N+j)
 ·exact d.1▸e
 ·have mem:(r (N+j+1)).Aa∈Y.vx:=
   g▸⟨i,jbd ((r (N+j)).position i)⟩
  have le:N+j+1<=N:=Finset.le_sup (f:=id) ((a.preimage inj.injOn).mem_toFinset.2 mem);omega
lemma Bt.FH [Finite Y.Ix]{a:sT V} (c:Bt Z Y a)
  (s:a⊆ran Z.sx) (f:ran Y.sx⊆ran Z.sx) (d:Z.TC Y):
  ∃q:Bt Z Y a,q.Aa∈ran Z.AF \Y.vx/\c.used⊆q.used/\∃(r:ℕ->Bt Z Y a) (n:ℕ),r 0=c/\r n=q/\FWp.Bt.Run r n:=by
 have k:Y.vx.Finite:=(finite_iUnion λi=>(wS (Y.px i)).fs).subset
  (λ_ ⟨i,hi⟩=>sUn.2 ⟨i,hi⟩)
 obtain⟨r,h0,g|h⟩:=(show ∃r:ℕ->Bt Z Y a,r 0=c/\((∃n,(r n).Aa∈ran Z.AF \Y.vx/\FWp.Bt.Run r n)\/∀j,(r j).Step (r (j+1))) from by
   have f (r:Bt Z Y a) (m:r.Aa∉ran Z.AF \Y.vx):
     ∃q,r.Step q:=by
    have⟨w,e⟩:=(r.DU d).rl m;have⟨q,i,k⟩:=r.KG s f e;exact⟨q,w,e,i,k⟩
   let next (r:Bt Z Y a):=
    if h:_ then (f r h).choose else r
   let r:ℕ->Bt Z Y a:=rec' c (λ_ q=>next q)
   have d (j) (h:(r j).Aa∉ran Z.AF \Y.vx):(r j).Step (r (j+1)):=by
    grind (splits := 4)
   refine⟨r,rfl,?_⟩;by_cases b:∃n,(r n).Aa∈ran Z.AF \Y.vx
   ·exact .inl ⟨_,fS b,λj hj=>d j (fM' b hj)⟩
   ·grind)
 ·have⟨n,e,b⟩:=g;exact⟨r n,e,h0▸EQ b (jbr _) lR,r,n,h0,rfl,b⟩
 ·exact(KO ((finite_iUnion λi=>(wS (Y.px i)).fs).subset
  (λ_ ⟨i,hi⟩=>sUn.2 ⟨i,hi⟩)) h).elim
lemma Fk {x y:V} (h:x∈ran Z.AF) (e:Z.edge x y):False:=by
 obtain⟨j,rfl⟩:=h;have⟨i,k,a,b⟩:=Z.CY e;have d:Z.Ay j (Z.px j).length (Z.AF j):=by simp[Ay]
 obtain⟨rfl,rfl⟩:=Z.Ck a d;have c:=(jav.mp b).1;simp at c
def Bt.Ea {a:sT V} (q:Bt Z Y a) (f:q.Aa∈ran Z.AF)
  {u:V} (sx:u∈ran Z.sx) (j:u∉Y.vx) (k:u∉a):
  Bt Z Y (insert u a):=by
 have c:u∉insert q.Aa (ran q.hold∪q.used):=by
  rw[q.AM];rintro(b|⟨i,rfl⟩|⟨d,_,e⟩)
  ·exact k b
  ·exact j ⟨i,(Y.px i).sm⟩
  ·exact Ew e sx
 refine⟨u,q.top,q.hold,q.position,insert q.Aa q.used,?_,q.BI,?_,?_,?_,?_,λhu=>(j hu).elim⟩
 ·obtain⟨i,rfl⟩:=sx;exact⟨i,(Z.px i).sm⟩
 ·grind
 ·exact λh=>c (.inr (.inl h))
 ·apply dr;rintro x hx (rfl|b)
  ·exact q.Ae hx
  ·exact dm q.Bq hx b
 ·have g:{w | ∃d∈insert q.Aa q.used,Z.edge d w}={w | ∃d∈q.used,Z.edge d w}:=by
   ext w;constructor
   ·grind [Fk]
   ·grind
  rw[g];ext x;have b:=eI.1 q.AM x;simp only[mII,mU] at b ⊢
  tauto
lemma Bt.HB {b:sT V}{r:ℕ->Bt Z Y b}{n:ℕ}
  (a:FWp.Bt.Run r n) {d} (mem:d∈(r n).used):
  d∈(r 0).used\/∃w,Z.edge d w:=by
 induction n with
 | zero=>exact .inl mem
 | succ n ih=>
  have⟨w,e,used,_⟩:=a n (jbo _);rw[used] at mem;rcases mem with rfl|old
  ·exact .inr ⟨w,e⟩
  ·grind
lemma EM {x y z:V} (e:Z.edge x y) (f:Z.edge x z):y=z:=by
 have⟨i,n,a,b⟩:=Z.CY e;have⟨j,m,c,d⟩:=Z.CY f;obtain⟨rfl,rfl⟩:=Z.Ck a c;exact soInj (b.symm.trans d)
lemma Bt.Step.bounds {b:sT V}{r q:Bt Z Y b}
  (h:r.Step q) {w} (edge:Z.edge r.Aa w):
  (∀i k,Y.Ay i k w->k<=q.top i)/\∀i k,Y.Ay i k q.Aa->k< q.top i:=by
 obtain⟨v,e,_,d|⟨j,m,f,lt,Aa,eq,other⟩⟩:=h
 ·grind [EM,edge]
 ·constructor
  ·intro i k g;obtain⟨rfl,rfl⟩:=Y.Ck (EM edge e ▸g) f;exact eq.ge
  ·intro i k n;obtain⟨rfl,rfl⟩:=Y.Ck (Aa▸n) (r.position j);exact eq▸lt
structure Bt.Covered {a:sT V} (r:Bt Z Y a):Prop where
 finite:r.used.Finite
 Bp:∀i k,Y.Ay i k r.Aa->k< r.top i
 AZ:∀x∈r.used,∀y,Z.edge x y->∀i k,Y.Ay i k x->k< r.top i
 AY:∀x∈r.used,∀y,Z.edge x y->∀i k,Y.Ay i k y->k<=r.top i
lemma Bt.Covered.step {h:sT V}{r q:Bt Z Y h}
  (c:r.Covered) (b:r.Step q):q.Covered:=by
 have⟨w,e,a,m⟩:=b;have d (i):r.top i<=q.top i:=by
  rcases m with⟨_,eq,_⟩|⟨j,k,_,lt,_,eq,other⟩
  ·exact eq▸lR
  ·by_cases l:i=j
   ·subst j;exact eq▸lt.le
   ·exact(other i l).ge
 refine⟨a▸c.finite.insert _,(b.bounds e).2,?_,?_⟩
 ·intro x n y f i k o;rw[a] at n;rcases n with rfl|old
  ·exact(c.Bp i k o).trans_le (d i)
  ·exact(c.AZ x old y f i k o).trans_le (d i)
 ·intro x n y f i k o;rw[a] at n;rcases n with rfl|old
  ·exact(b.bounds f).1 i k o
  ·exact(c.AY x old y f i k o).trans (d i)
lemma Bt.Covered.Cs {b:sT V}{r:ℕ->Bt Z Y b}
  (c:(r 0).Covered) {n} (a:FWp.Bt.Run r n):(r n).Covered:=by
 induction n with
 | zero=>exact c
 | succ n ih=>exact(ih (λj h=>a j (by omega))).step (a n (by omega))
lemma Bt.routeSources [Finite Y.Ix] (F:fT V) (a:↑F⊆ran Z.sx)
  (f:Dj (F:sT V) Y.vx) (z:ran Y.sx⊆ran Z.sx)
  (s:Z.TC Y) (nonempty:F.Nonempty):
  ∃(q:Bt Z Y (F:sT V)) (T:fT V),T.card=F.card/\↑T⊆ran Z.AF \Y.vx/\q.Aa∈T/\(∀v∈T,v=q.Aa\/v∈q.used)/\(∀d∈q.used,d∈T\/∃w,Z.edge d w)/\q.Covered:=by
 induction F using Finset.induction_on with
 | empty=>simp at nonempty
 | @insert u F fresh ih=>
  have J:=a (jaj u F);have B:=dm f (jaj u F);rw[Finset.coe_insert] at a f ⊢;have sub:(F:sT V)⊆insert u (F:sT V):=Set.subset_insert ..;by_cases D:F.Nonempty
  ·have⟨p,T,card,l,Aa,E,A,g⟩:=ih (sub.trans a) (f.mono_left sub) D;let b:=p.Ea (l Aa).1 J B fresh;have⟨q,t,used,r,n,H,G,c⟩:=b.FH a z s;have j {v} (I:v∈T):=used (E v I);have C:q.Aa∉T:=λh=>q.fresh (j h)
   refine⟨q,insert q.Aa T,by simp[C,fresh,card],?_,by simp,?_,?_,?_⟩
   ·grind
   ·grind
   ·intro d K;rcases Bt.HB c (G.symm▸K) with h|e
    ·rw[H] at h;rcases h with rfl|done
     ·exact .inl (jai Aa)
     ·exact(A d done).imp_left jai
    ·exact .inr e
   ·rw[←G];apply Bt.Covered.Cs (r:=r) _ c;rw[H];refine⟨g.finite.insert _,λi k o=>(B ⟨i,jbd o⟩).elim,?_,?_⟩
    ·rintro x (rfl|j) y e i k o
     ·exact(Fk (l Aa).1 e).elim
     ·exact g.AZ x j y e i k o
    ·rintro x (rfl|j) y e i k o
     ·exact(Fk (l Aa).1 e).elim
     ·exact g.AY x j y e i k o
  ·obtain rfl:=jao.1 D;have⟨q,t,_,r,n,H,G,c⟩:=(BS.ia J B z).FH (jbt.2 J) z s;rw[Finset.coe_empty,insert_empty_eq];refine⟨q,_,by simp,by simpa using t,by simp,λ_ h=>.inl (Finset.mem_singleton.1 h),?_,?_⟩
   ·intro d K;rcases Bt.HB c (G.symm▸K) with j|e
    ·exact(λh=>h) (H▸j) |>.elim
    ·exact .inr e
   ·rw[←G];apply Bt.Covered.Cs (r:=r) _ c;rw[H];exact⟨fE,λi k o=>(B ⟨i,jbd o⟩).elim,
     λ_ h=>h.elim,λ_ h=>h.elim⟩
lemma Kl {d a l h:Prop} (e:h\/d↔l\/a)
  (c:d->¬h) (b:a->¬l):
  (d/\¬a↔l/\¬h)/\(a/\¬d↔h/\¬l):=by tauto
lemma Bt.boundary {a T:sT V} (q:Bt Z Y a)
  (j:a⊆ran Z.sx) (o:ran Y.sx⊆ran Z.sx)
  (ends:T⊆ran Z.AF) (n:q.Aa∈T)
  (r:∀t∈T,t=q.Aa\/t∈q.used)
  (k:∀d∈q.used,d∈T\/∃w,Z.edge d w):
  let s:={x|x∈q.used/\∃w,Z.edge x w};let u:={w | ∃d∈q.used,Z.edge d w};let lo:=a∪ran Y.sx;let hi:=T∪ran q.hold
  s \u=lo \hi/\u \s=hi \lo:=by
 dsimp only
 have i (x:V):(x∈T\/x∈ran q.hold\/x∈q.used/\∃w,Z.edge x w)↔
   ((x∈a\/x∈ran Y.sx)\/∃d∈q.used,Z.edge d x):=by
  have inv:=eI.1 q.AM x;simp only[mII,mU,mOE] at inv;grind (splits := 3)
 have g (x:V) (e:∃w,Z.edge x w) (used:x∈q.used):x∉T∪ran q.hold:=by
  have⟨w,v⟩:=e;rintro(Aa|held)
  ·exact Fk (ends Aa) v
  ·exact dm q.Bq held used
 have b (x:V) (h:∃d∈q.used,Z.edge d x):x∉a∪ran Y.sx:=by
  grind [Ew]
 have c (x:V):=Kl (h:=x∈T\/x∈ran q.hold)
  (or_assoc.trans (i x))
  (λd=>g x d.2 d.1) (b x)
 exact⟨Set.ext (λx=>(c x).1),Set.ext (λx=>(c x).2)⟩
lemma BS.At {u:V}{r:ℕ->BS Z Y u}{n}
  (steps:FWp.Bt.Run r n) {i j} (lt:i< j) (le:j<=n):
  (r i).Aa≠(r j).Aa:=Bt.At steps lt le
lemma BS.Ka {u w:V} (s:u∈ran Z.sx)
  (o:ran Y.sx⊆ran Z.sx) {r:ℕ->BS Z Y u} {n}
  (f:FWp.Bt.Run r n) (zero:∀i,(r 0).top i=0)
  (e:Z.edge (r n).Aa w) {i k} (q:Y.Ay i k w) (c:k<=(r n).top i):
  ∃j< n,(r j).top i< k/\k< (r (j+1)).top i:=by
 have a:=(r n).Fj (jbt.2 s) o e;rw[(r n).AM] at a;have b (j) (t:j<=n):(r j).top i≠k:=by
  intro eq;have mem:w∈insert (r j).Aa (ran (r j).hold∪(r j).used):=.inr (.inl ⟨i,(soInj ((eq▸(r j).position i).symm.trans q))⟩);rw[(r j).AM] at mem;rcases mem with hu|hs|⟨d,hd,ed⟩
  ·exact a (.inl hu)
  ·exact a (.inr (.inl hs))
  ·exact a (.inr (.inr ⟨d,Bt.EQ f t lR hd,ed⟩))
 have p:∃j,k< (r j).top i:=⟨n,ltOfNe c (b n lR).symm⟩;have le:=fM p (ltOfNe c (b n lR).symm);have g:=fS p;generalize hJ:Nat.find p=m at le g;cases m with
 | zero=>rw[zero] at g;omega
 | succ j=>
  exact⟨j,by omega,ltOfNe (leNotGt (fM' p (show j< Nat.find p by omega))) (b j (by omega)),g⟩
end FWp
namespace AB
open Set
variable {Z Y:FWp G}
def Eu (R Q:AB Z Y) (m:ℕ):=
 ∀j< m,R.back j=Q.back j/\(wS (R.link j))=wS (Q.link j)
lemma KI (Q:AB Z Y) (w:Q.size=none)
  (g:∀n,∃(R:AB Z Y) (m:ℕ),n< m/\R.size=some m/\R.Eu Q m/\NE R.AP):NE Q.AP:=by
 have p {R:AB Z Y} {m} (c:R.Eu Q m) {j} (lt:j< m):
   (wS (R.link j).reverse)=wS (Q.link j).reverse:=by
  simpa only[sR''] using cArg rev' (c j lt).2
 have q (R:AB Z Y) {m j} (size:R.size=some m) (lt:j< m):
   ∀k,R.size=some k->j< k:=by
  intro k h;exact soInj (size.symm.trans h)▸lt
 have d {R:AB Z Y} {m} (size:R.size=some m) (c:R.Eu Q m)
   {i k} (h:R.CE i k):Q.CE i k:=by
  have⟨x,y,a,b,j,D,A,e⟩:=h;have lt:=D m size;exact⟨x,y,a,b,j,by simp[liveAt,w],(c j lt).1▸A,p c lt▸e⟩
 have v {i k} (h:Q.CE i k):∃j,∀(R:AB Z Y) m,
   j< m->R.size=some m->R.Eu Q m->R.CE i k:=by
  have⟨x,y,a,b,j,_,A,e⟩:=h;exact⟨j,λR m lt z c=>⟨x,y,a,b,j,q R z lt,(c j lt).1.trans A,
   (p c lt).symm▸e⟩⟩
 have u (i a b k) (ha:Q.CE i a) (hb:Q.CE i b) (H:a<=k) (C:k<=b):
   Q.CE i k:=by
  have⟨r,G⟩:=v ha;have⟨s,F⟩:=v hb;obtain⟨R,m,lt,z,c,⟨o⟩⟩:=g (max r s);exact d z c ((o.interval i k).mpr ⟨((o.interval i a).mp (G R m (lL (leMaxL ..) lt) z c)).1.trans H,C.trans_lt (((o.interval i b).mp (F R m (lL (leMaxR ..) lt) z c)).2)⟩)
 let E (i):=(ran'' (wS (Y.px i)).length).filter (Q.CE i);have mem (i k):k∈E i↔Q.CE i k:=by
  simp only[E,jag,jal,and_iff_right_iff_imp];rintro⟨x,_,h,_⟩;exact(jav.mp h).1
 let lo (i):=if h:_ then (E i).min' h else 0;let hi (i):=if h:_ then (E i).max' h + 1 else 0;have t (i) (h:(E i).Nonempty):lo i<=(E i).max' h:=by
  rw[show lo i=(E i).min' h from dP h];exact Finset.min'_le _ _ (Finset.max'_mem ..)
 refine⟨lo,hi,λi=>?_,λi k=>?_,?_,?_⟩
 ·by_cases h:(E i).Nonempty
  ·grind
  ·simp[lo,hi,h]
 ·by_cases h:(E i).Nonempty
  ·simp only[lo,hi,dP h,Nat.lt_succ_iff];constructor
   ·intro B;exact⟨Finset.min'_le _ _ ((mem ..).mpr B),Finset.le_max' _ _ ((mem ..).mpr B)⟩
   ·exact λ⟨a,b⟩=>u i _ _ k ((mem ..).mp (Finset.min'_mem ..))
     ((mem ..).mp (Finset.max'_mem ..)) a b
  ·simp[lo,hi,←mem,jao.mp h]
 ·rintro i k x y ⟨j,_,fw,e⟩ hy;obtain⟨R,m,lt,z,c,⟨o⟩⟩:=g j;have⟨b,eq,h⟩:=o.AY ⟨j,q R z lt,(c j lt).1.trans fw,(c j lt).2.symm▸e⟩ hy;exact⟨b,eq,d z c h⟩
 ·rintro i k x y ⟨j,_,fw,e⟩ hx;obtain⟨R,m,lt,z,c,⟨o⟩⟩:=g j;exact d z c (o.AZ ⟨j,q R z lt,(c j lt).1.trans fw,(c j lt).2.symm▸e⟩ hx)
def FR (W:FWp G) (x:V):sT (List V):=
 {l | ∃i,x∈wS (W.px i)/\l.Sublist (wS (W.px i))}
lemma Hl (W:FWp G) (x:V):(FR W x).Finite:=by
 by_cases h:x∈W.vx
 ·have⟨i,a⟩:=h;apply(wS (W.px i)).sublists.fs.subset;rintro l ⟨j,hj,sub⟩;exact List.mem_sublists.2 ((jab λne=>dm (W.Aj ne) hj a)▸sub)
 ·apply fE.subset;exact λ_ ⟨i,a,_⟩=>(h ⟨i,a⟩).elim
def Fh (Z Y:FWp G) (x:V):=
 FR Z x∪rev' '' FR Y x
lemma Hk (x:V):(Fh Z Y x).Finite:=
 (Hl Z x).union ((Hl Y x).image _)
lemma FM (Q:AB Z Y) {j} (a:Q.liveAt j):
  (wS (Q.link j))∈Fh Z Y (Q.Ba j):=by
 cases b:Q.back j with
 | false=>
  have⟨i,h⟩:=Q.ff j a b;exact .inl ⟨i,h.subset (Q.link j).sm,h.sublist⟩
 | true=>
  have⟨i,h⟩:=Q.rf j a b;exact .inr ⟨_,⟨i,h.subset (Q.link j).reverse.em,h.sublist⟩,by simp[sR'']⟩
private def ball (Z Y:FWp G) (u:V):ℕ->sT V
 | 0=>{u}
 | j+1=>ball Z Y u j∪⋃ x∈ball Z Y u j,⋃ l∈Fh Z Y x,{v|v∈l}
lemma FF (u:V) (n):(ball Z Y u n).Finite:=by
 induction n with
 | zero=>exact fS' _
 | succ n ih=>
  exact ih.union (ih.biUnion (λx _=>(Hk x).biUnion (λl _=>l.fs)))
lemma Hg (Q:AB Z Y) {n} (a:Q.size=some n) {j}
  (le:j<=n):Q.Ba j∈ball Z Y (Q.Ba 0) j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  apply oIr;exact jbs (ih (by omega)) (jbs (FM Q (λk h=>
   soInj (a.symm.trans h)▸le)) (Q.link j).em)
def DB (Q:AB Z Y) (m:ℕ):=
 ∀j< m,∃(R:AB Z Y) (k:ℕ),j< k/\k<=j+2/\k<=m/\R.size=some k/\R.Eu Q k/\NE R.AP
lemma Ks {u:V} (P:ℕ->AB Z Y) (r:ℕ->ℕ)
  (sz:∀i,(P i).size=some (r i)) (L:∀i,i< r i)
  (y:∀i,(P i).Ba 0=u) (M:∀i,(P i).DB (r i)):
  ∃Q:AB Z Y,NE Q.AP/\Q.size=none/\Q.Ba 0=u:=by
 let U:=Filter.hyperfilter ℕ;have o (j:ℕ):∀ᶠ i in U,j< r i:=by
  have h:∀ᶠ i in U,j<=i:=Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop j);exact h.mono λi hi=>hi.trans_lt (L i)
 have c {A:Type} (f:ℕ->A) {s:sT A} (small:s.Finite)
   (h:∀ᶠ i in U,f i∈s):∃a,∀ᶠ i in U,f i=a:=by
  have⟨a,_,ha⟩:=(U.eventually_exists_mem_iff (P:=λa i=>f i=a) small).mp
   (h.mono (λi hi=>⟨f i,hi,rfl⟩))
  exact⟨a,ha⟩
 choose v hv using λj=>c _
  (FF (Z:=Z) (Y:=Y) u j) ((o j).mono λi hi=>y i▸Hg _ (sz i) hi.le)
 choose b hb using λj=>c (λi=>(P i).back j) Set.finite_univ (.of_forall λ_=>trivial)
 have n (i j) (lt:j< r i) (k) (h:(P i).size=some k):=
  soInj ((sz i).symm.trans h)▸lt
 choose l hl using λj=>c (λi=>(wS ((P i).link j)))
  (Hk (Z:=Z) (Y:=Y) (v j))
  (((hv j).and (o j)).mono λi ⟨eq,lt⟩=>eq▸FM (P i) (n i j lt))
 have z (j):∃w:wk G (v j) (v (j+1)),wS w=l j:=by
  have⟨i,eq,O,el⟩:=((hv j).and ((hv (j+1)).and (hl j))).exists;grind (splits := 3)
 choose w hw using z
 have m (j):=
  (o j).and ((hv j).and ((hv (j+1)).and ((hb j).and ((hl j).mono λi=>(λ i j (limit:(wS ((P i).link j))=l j)=>limit.trans (hw j).symm) i j))))
 let Q:AB Z Y:={
  size:=none,Ba:=v,back:=b,link:=w
  nt:=by
   intro j _ eq;have⟨i,h,e,f,_⟩:=(m j).exists;exact(P i).nt j (n i j h) (e.trans (eq.trans f.symm))
  alt:=by
   intro j _ eq;obtain⟨i,⟨_,_,_,a,_⟩,h,_,_,a',_⟩:=((m j).and (m _)).exists;exact(P i).alt j (n i _ h) (a.trans (eq.trans a'.symm))
  ff:=by
   intro j _ W;have⟨i,h,_,_,e,f⟩:=(m j).exists;exact f▸(P i).ff j (n i j h) (e.trans W)
  rf:=by
   intro j _ X;have⟨i,h,_,_,e,f⟩:=(m j).exists;have⟨k,N⟩:=(P i).rf j (n i j h) (e.trans X);exact⟨k,by simpa only[sR'',f] using N⟩
  first:=by
   intro _ W;have⟨i,h,e,_,X,_⟩:=(m 0).exists;exact e▸(P i).first (n i 0 h) (X.trans W)
  last:=by simp
  ov:=by
   intro j k _ _ ne eq x a d;obtain⟨i,⟨t,A,B,C,D⟩,s,E,F,H,I⟩:=((m j).and (m k)).exists;simpa only[A,B,E,F] using(P i).ov j k (n i j t) (n i k s) ne
    (C.trans (eq.trans H.symm)) x (D.symm▸a) (I.symm▸d)
  cross:=by
   intro j k _ _ f g x a d;obtain⟨i,⟨t,A,B,C,D⟩,s,E,F,H,I⟩:=((m j).and (m k)).exists;simpa only[A,B,E,F] using(P i).cross j k (n i j t) (n i k s)
    (C.trans f) (H.trans g) x (D.symm▸a) (I.symm▸d) }
 have⟨i,e⟩:=(hv 0).exists;refine⟨Q,KI Q rfl ?_,rfl,e.symm.trans (y i)⟩;intro j;have⟨t,lt,q⟩:=((o j).and ((Filter.eventually_all_finset (ran'' (j+2))).2
  (λk _=>m k))).exists;have⟨R,k,jk,S,_,s,p,hR⟩:=M t j lt;refine⟨R,k,jk,s,λa ha=>?_,hR⟩
 have K:=q a (jal.mpr (ha.trans_le S));exact⟨(p a ha).1.trans K.2.2.2.1,(p a ha).2.trans K.2.2.2.2⟩
lemma Hi (u:V)
  (b:¬∃Q:AB Z Y,NE Q.AP/\Q.size=none/\Q.Ba 0=u):
  ∃k:ℕ,∀(Q:AB Z Y) n,Q.size=some n->Q.Ba 0=u->Q.DB n->n<=k:=by
 by_contra! a
 choose P len sz sx normal long using a
 exact b (Ks P len sz long sx normal)
def PT (Z Y:FWp G) (u:V):sT V:=
 {v|v∈ran Z.AF \Y.vx/\∃(Q:AB Z Y) (n:ℕ),
   Q.size=some n/\Q.Ba 0=u/\Q.Ba n=v/\Q.DB n/\NE Q.AP}
lemma FI (u:V)
  (a:¬∃Q:AB Z Y,NE Q.AP/\Q.size=none/\Q.Ba 0=u):
  (PT Z Y u).Finite:=by
 have⟨k,bound⟩:=Hi u a;apply((ran'' (k+1)).fs.biUnion (λn _=>FF (Z:=Z) (Y:=Y) u n)).subset
 rintro v ⟨_,Q,n,sz,root,Aa,normal,_⟩;exact jbs (jal.2 (lSOL' (bound Q n sz root normal)))
  (Aa▸root▸Hg Q sz lR)
open scoped Classical in
lemma Kg (S:sT V)
  (a:∀F:fT {x // x∈S/\¬AV Z Y x},
   F.card<=(F.biUnion (λu=>(FI u.1 u.property.2).toFinset)).card):
  EZ Z Y S:=by
 apply Kf S _ _ _ a
 rintro u v ⟨Aa,Q,n,sz,root,last,_,safe⟩;exact⟨Aa,Q,n,safe,sz,root,last⟩
end AB
section
open Set
variable {Z Y:FWp G}
def FWp.subfamily (Y:FWp G) (I:sT Y.Ix):FWp G where
 Ix:=I
 sx i:=Y.sx i.1
 AF i:=Y.AF i.1
 px i:=Y.px i.1
 CH i:=Y.CH i.1
 Aj:=λ_ _ ne=>Y.Aj (λeq=>ne (sEx eq))
namespace AB
variable {I:sT Y.Ix}
def EJ (Q:AB Z (Y.subfamily I)):=
 ∀j,Q.liveAt j->∀x∈wS (Q.link j),
  ∀i,x∈wS (Y.px i)->i∈I
def Ec (Q:AB Z (Y.subfamily I)) (c:Q.EJ):AB Z Y:=
 { Q with
  rf:=by
   intro j d b;have⟨i,h⟩:=Q.rf j d b;exact⟨i.1,h⟩
  first:=by
   rintro a fw ⟨i,hi⟩;exact Q.first a fw ⟨⟨i,c 0 a _ (Q.link 0).sm i hi⟩,hi⟩
  last:=by
   rintro j sz fw ⟨i,hi⟩;exact Q.last j sz fw ⟨⟨i,c j (λ k (e:Q.size=some k)=>soInj (sz.symm.trans e)▸jbo j) _ (Q.link j).em i hi⟩,hi⟩ }
def AP.Ec {Q:AB Z (Y.subfamily I)} (a:Q.EJ) (s:Q.AP):
  (Q.Ec a).AP:=by
 have c (i) (l:i∉I) (k):¬(Q.Ec a).CE i k:=by
  rintro⟨x,y,hx,_,j,g,_,e⟩;exact l (a j g x (by
   have b:=e.subset (show x∈[x,y] by simp)
   change x∈wS (Q.link j).reverse at b;simpa only[sR'',jbf] using b) i (jbd hx))
 refine⟨λi=>if h:_ then s.lo ⟨i,h⟩ else 0,
  λi=>if h:_ then s.hi ⟨i,h⟩ else 0,?_,?_,?_,?_⟩
 ·intro i;by_cases h:i∈I
  ·simpa only[dP h] using s.ordered ⟨i,h⟩
  ·simp[h]
 ·intro i k;by_cases h:i∈I
  ·simp only[dP h];exact s.interval ⟨i,h⟩ k
  ·simp[h,c i h k]
 ·intro i k x y f p;have⟨j,g,_,e⟩:=f;exact s.AY (i:=⟨i,(a j g y (e.subset (by simp)) i (jbd p))⟩) f p
 ·intro i k x y f p;have⟨j,g,_,e⟩:=f;exact s.AZ (i:=⟨i,(a j g x (e.subset (by simp)) i (jbd p))⟩) f p
end AB
end
namespace AB
open Set
variable {Z Y:FWp G}
lemma DB.clip {P Q:AB Z Y}{l m:ℕ}
  (c:Q.DB l) (e:P.size=some m) (f:NE P.AP)
  (le:m<=l) (b:P.Eu Q m):P.DB m:=by
 intro j g;have⟨R,k,n,d,_,i,p,o⟩:=c j (g.trans_le le);by_cases h:k<=m
 ·exact⟨R,k,n,d,h,i,λa ha=>⟨(p a ha).1.trans (b a (ha.trans_le h)).1.symm,
   (p a ha).2.trans (b a (ha.trans_le h)).2.symm⟩,o⟩
 ·exact⟨P,m,g,by omega,lR,e,λ_ _=>⟨rfl,rfl⟩,f⟩
lemma DB.up {I:sT Y.Ix}{Q:AB Z (Y.subfamily I)}{m}
  (d:Q.DB m) (f:Q.size=some m) (a:Q.EJ):
  (Q.Ec a).DB m:=by
 intro j q;have⟨R,k,g,b,le,e,p,r⟩:=d j q;exact⟨_,k,g,b,le,e,p,⟨r.some.Ec (by
  intro n o x l i hi;have lt:=o k e;exact a n (λt h=>soInj (f.symm.trans h)▸lt.trans_le le) x
   ((p n lt).2▸l) i hi)⟩⟩
lemma Ho {I:sT Y.Ix} (P:AB Z (Y.subfamily I)) {m}
  (d:P.size=some m) {u} (c:P.Ba 0=u):
  ∀n< m,∀x∈wS (P.link n),x∈ball Z Y u (n+1):=by
 have b (n) (lt:n< m):(wS (P.link n))∈Fh Z Y (P.Ba n):=by
  rcases FM P (λt h=>soInj (d.symm.trans h)▸lt) with f|⟨l,⟨i,hi,sub⟩,eq⟩
  ·exact .inl f
  ·exact .inr ⟨l,⟨i.1,hi,sub⟩,eq⟩
 have a (n) (le:n<=m):P.Ba n∈ball Z Y u n:=by
  induction n with
  | zero=>exact c
  | succ n ih=>exact .inr (jbs (ih (by omega))
    (jbs (b n le) (P.link n).em))
 exact λn lt _ hx=>.inr (jbs (a n lt.le) (jbs (b n lt) hx))
lemma KK (D:fT V) (K:ℕ):∃I:fT Y.Ix,
  ∀u∈D,∀n≤ K,∀x∈ball Z Y u n,∀i,x∈wS (Y.px i)->i∈I:=by
 let R:=⋃ u∈(D:sT V),⋃ n∈(ran'' (K+1):sT ℕ),ball Z Y u n;have b:R.Finite:=D.fs.biUnion λu _=>(ran'' _).fs.biUnion
  λn _=>FF u n
 have c (x):({i|x∈wS (Y.px i)}).Finite:=Set.Subsingleton.finite (λi hi j hj=>
  jab λne=>dm (Y.Aj ne) hi hj)
 have finite:=b.biUnion (λx _=>c x)
 refine⟨finite.toFinset,?_⟩;intro u e n f x d i hi;exact finite.mem_toFinset.2 (jbs (jbs e (jbs
  (jal.2 (lSOL' f)) d)) hi)
open scoped Classical in
lemma Kr (D:fT V) (z:∀u∈D,¬AV Z Y u)
  (d:∀I:fT Y.Ix,∃T:fT V,D.card<=T.card/\∀v∈T,∃u∈D,v∈PT Z (Y.subfamily I) u):
  ∃T:fT V,D.card<=T.card/\∀v∈T,∃u∈D,v∈PT Z Y u:=by
 choose b bounded using λu:D=>Hi u.1 (z u.1 u.2)
 let K:=D.attach.sup b;have J (u:D):=Finset.le_sup (f:=b) (D.mem_attach u);have⟨I,e⟩:=KK (Y:=Y) (Z:=Z) D (K+3);have⟨T,C,L⟩:=d I;refine⟨T,C,?_⟩;intro v U;have⟨u,M,E,Q,m,N,a,j,h,F⟩:=L v U;have o (R:AB Z (Y.subfamily I)) {l} (s:R.size=some l) (r:R.Ba 0=u)
   (le:l<=K+2):R.EJ:=by
  intro n W x S i hi;have lt:=W l s;exact e u M _ (by omega) x (Ho R s r n lt x S) i hi
 have P:m<=K:=by
  by_contra! lt
  have⟨R,k,X,H,le,O,p,hR⟩:=h K lt;have B {x y} (w:wk G x y):(wS w).head?=some x:=by cases w<;>rfl
  have t:R.Ba 0=u:=by simpa only[B,soEq,a] using cArg List.head? (p 0 (by omega)).2
  have c:=o R O t H;exact X.not_ge ((bounded ⟨u,M⟩ (R.Ec c) k O t ((h.clip O hR le p).up O c)).trans (J _))
 have c:=o Q N a (by omega)
 exact⟨u,M,⟨E.1,(by
  rintro⟨i,hi⟩;exact E.2 ⟨⟨i,e u M m (by omega) _ (by
   cases m with
   | zero=>exact j▸a
   | succ n=>exact j▸Ho Q N a n (jbo n) _ (Q.link n).em) i hi⟩,hi⟩)⟩,_,m,N,a,j,h.up N c,⟨F.some.Ec c⟩⟩
lemma Ke (S:sT V)
  (a:∀(D:fT V),↑D⊆S->(∀u∈D,¬AV Z Y u)->∀I:fT Y.Ix,∃T:fT V,D.card<=T.card/\∀v∈T,∃u∈D,v∈PT Z (Y.subfamily I) u):
  EZ Z Y S:=by
 apply Kg;intro F;let D:=F.map (Function.Embedding.subtype _);have c {u}:u∈D↔∃x∈F,val x=u:=jak;have g (u) (f:u∈D):¬AV Z Y u:=by
  obtain⟨x,_,rfl⟩:=c.1 f;exact x.property.2
 have⟨T,card,d⟩:=Kr D g (a D (by
  grind (splits := 4)) g);have le:F.card<=T.card:=by simpa[D] using card
 apply le.trans (cLC ?_);intro v i;have⟨u,f,e⟩:=d v i;obtain⟨x,h,rfl⟩:=c.1 f;exact jae.2 ⟨x,h,(FI _ x.property.2).mem_toFinset.2 e⟩
end AB
namespace FWp
open Set
variable (W:FWp G) (M:Bo V)
def Bz (i:W.Ix) (k:ℕ):=k< (W.px i).length/\M ((W.px i).getVert k) ((W.px i).getVert (k+1))
structure Ap where
 idx:W.Ix
 lo:ℕ
 hi:ℕ
 nt:lo< hi
 interior:∀k,lo<=k->k< hi->W.Bz M idx k
 before:lo=0\/¬W.Bz M idx (lo-1)
 after:¬W.Bz M idx hi
variable {W M}
lemma Ap.cover {i k} (l:W.Bz M i k):
  ∃r:W.Ap M,r.idx=i/\r.lo<=k/\k< r.hi:=by
 have n:∃a,(a<=k/\∀t,a<=t->t<=k->W.Bz M i t):=⟨k,lR,λt h g=>h.antisymm g▸l⟩
 let a:=Nat.find n;have f:=fS n;have c:∃b,k<=b/\¬W.Bz M i b:=
  ⟨_,l.1.le,λe=>lt_irrefl _ e.1 ⟩
 have d:=fS c;have o:=ltOfNe d.1 (λe=>d.2 ((cArg (W.Bz M i) e).mp l))
 refine⟨⟨i,a,Nat.find c,lL f.1 o,?_,?_,d.2⟩,rfl,f.1,o⟩
 ·intro t p q;by_cases m:t<=k
  ·exact f.2 t p m
  ·exact jab (λno=>fM' c q ⟨by omega,no⟩)
 ·by_cases zero:a=0
  ·exact .inl zero
  ·right
   intro h;apply fM' n (show a-1< a by omega)
   grind (splits := 3)
def Ap.walk (r:W.Ap M):=((W.px r.idx).drop r.lo).take (r.hi-r.lo)
lemma Ap.bounded (r:W.Ap M):r.hi<=(W.px r.idx).length:=by
 have lt:=r.nt;have h:=(r.interior (r.hi-1) (by omega) (by omega)).1
 omega
lemma Ap.length (r:W.Ap M):r.walk.length=r.hi-r.lo:=by
 simp only[walk,tL,dL];exact Nat.min_eq_left (Nat.sub_le_sub_right r.bounded _)
lemma Ap.BY (r:W.Ap M) {n} (a:n<=r.hi-r.lo):
  r.walk.getVert n=(W.px r.idx).getVert (r.lo+n):=by
 simp only[walk,tG,dG,mER a]
lemma Ap.locate (r:W.Ap M) {x} (c:x∈wS r.walk):
  ∃k,r.lo<=k/\k<=r.hi/\W.Ay r.idx k x:=by
 have⟨n,b,h⟩:=atElem.mp c;have bound:n<=r.hi-r.lo:=by rw[wLen,r.length] at b;omega
 have lt:=r.nt;have a:=(r.walk.support_getElem_eq_getVert b).symm.trans h;refine⟨r.lo+n,by omega,by omega,?_⟩
 exact((W.px r.idx).gp (by have:=r.bounded;omega)).symm.trans
  (cArg some ((r.BY bound).symm.trans a))
def Ek (W:FWp G) (M:Bo V):FWp G where
 Ix:=W.Ap M
 sx r:=(W.px r.idx).getVert r.lo
 AF r:=((W.px r.idx).drop r.lo).getVert (r.hi-r.lo)
 px r:=r.walk
 CH r:=((W.CH r.idx).drop _).take _
 Aj:=by
  intro r s ne;apply dr;intro x f e;have⟨k,l,h,d⟩:=r.locate f;have⟨m,a,b,c⟩:=s.locate e;obtain⟨eq,rfl⟩:=W.Ck d c;exact ne ((by
    have a (r s:W.Ap M) (eq:r.idx=s.idx) (h:r.lo< s.lo) (c:s.lo<=r.hi):False:=by
     have b:=s.before.rl (by omega)
     exact b (eq▸r.interior _ (by omega) (by omega))
    have lo:=lA (leNotGt (λh=>a s r eq.symm h (by omega)))
      (leNotGt (λh=>a r s eq h (by omega)))
    have hi:=lA (leNotGt (λh=>s.after (eq▸r.interior s.hi (by omega) h)))
      (leNotGt (λh=>r.after (eq.symm▸s.interior r.hi (by omega) h)))
    cases r;cases s;simp_all))
lemma Dp {x y}:
  W.edge x y↔∃i k,k< (W.px i).length/\(W.px i).getVert k=x/\(W.px i).getVert (k+1)=y:=by
 constructor
 ·intro e;have⟨i,k,a,b⟩:=W.CY e;have c:=(jav.mp b).1;rw[wLen] at c;exact⟨i,k,by omega,soInj (((W.px i).gp (by omega)).trans a),
   soInj (((W.px i).gp (by omega)).trans b)⟩
 ·rintro⟨i,k,lt,rfl,rfl⟩;refine⟨i,jax.mpr ⟨k,by simp;omega,?_⟩⟩
  rintro(_|_|n) hn
  ·simpa using((W.px i).gp lt.le).symm
  ·simpa[jbk] using((W.px i).gp lt).symm
  ·simp at hn
lemma maskEdges_edge {x y}:(W.Ek M).edge x y↔W.edge x y/\M x y:=by
 constructor
 ·rintro e;have⟨r,n,lt,a,b⟩:=Dp.1 e;change n< r.walk.length at lt;rw[r.length] at lt;change r.walk.getVert n=x at a;change r.walk.getVert (n+1)=y at b;rw[r.BY (by omega)] at a
  rw[r.BY (by omega)] at b
  have⟨c,m⟩:=r.interior (r.lo+n) (by omega) (by omega)
  exact⟨Dp.2 ⟨_,_,c,a,b⟩,a▸b▸m⟩
 ·rintro⟨e,m⟩;obtain⟨i,k,h,rfl,rfl⟩:=Dp.1 e;have⟨r,eq,lo,hi⟩:=Ap.cover ⟨h,m⟩;apply Dp.2;refine⟨r,k-r.lo,?_,?_,?_⟩
  ·change k-r.lo< r.walk.length;rw[r.length];omega
  ·change r.walk.getVert _=_;rw[r.BY (by omega),jbl lo,eq]
  ·change r.walk.getVert _=_;rw[r.BY (by omega),←jbj,jbl lo,eq]
def flip (W:FWp G):FWp G where
 Ix:=W.Ix
 sx:=W.AF
 AF:=W.sx
 px i:=(W.px i).reverse
 CH i:=(W.CH i).reverse
 Aj:=by simpa only[sR'',jbf] using W.Aj
lemma Fe {x y}:W.flip.edge x y↔W.edge y x:=by
 constructor
 ·rintro⟨i,a,b,h⟩;refine⟨i,b.reverse,a.reverse,?_⟩;simpa[flip,jas] using cArg rev' h
 ·rintro⟨i,a,b,h⟩;refine⟨i,b.reverse,a.reverse,?_⟩;simpa[flip,jas] using cArg rev' h
lemma FK:W.flip.vx=W.vx:=by
 ext x;simp[vx,flip]
lemma EO {x}:x∈ran W.sx↔x∈W.vx/\¬∃y,W.edge y x:=by
 constructor
 ·rintro⟨j,rfl⟩;refine⟨⟨j,(W.px j).sm⟩,?_⟩;rintro⟨y,e⟩;have⟨i,k,_,o⟩:=W.CY e;have z:W.Ay j 0 (W.sx j):=by simp[Ay]
  exact Nat.succ_ne_zero _ (W.Ck o z).2
 ·rintro⟨⟨i,h⟩,no⟩;obtain⟨n,b,rfl⟩:=atElem.mp h;cases n with
  | zero=>exact⟨i,by simp⟩
  | succ n=>
   exfalso;have a:=b;rw[wLen] at a;apply no;exact⟨_,Dp.mpr ⟨i,n,by omega,rfl,((W.px i).support_getElem_eq_getVert b).symm⟩⟩
lemma FN {x}:x∈ran W.AF↔x∈W.vx/\¬∃y,W.edge x y:=by
 have h:=EO (W:=W.flip) (x:=x);change (x∈ran W.AF↔x∈W.flip.vx/\¬∃y,W.flip.edge y x) at h;simpa only[FK,Fe] using h
lemma Hp (x:V):
  (x∈ran (W.Ek M).sx↔(∃y,W.edge x y/\M x y)/\¬∃y,W.edge y x/\M y x)/\(x∈ran (W.Ek M).AF↔(∃y,W.edge y x/\M y x)/\¬∃y,W.edge x y/\M x y):=by
 simp only[←maskEdges_edge];constructor
 ·constructor
  ·intro h;obtain⟨r,rfl⟩:=h;exact⟨(by
    have lt:0< r.walk.length:=by rw[r.length];exact sPOL r.nt
    exact⟨_,Dp.2 ⟨r,0,lt,Walk.getVert_zero _,rfl⟩⟩),(EO.1 ⟨r,rfl⟩).2⟩
  ·rintro⟨⟨y,e⟩,none⟩;have⟨i,h⟩:=e;exact EO.2 ⟨⟨i,h.subset (by simp)⟩,none⟩
 ·constructor
  ·rintro⟨r,rfl⟩;exact⟨(by
    have lt:0< r.walk.length:=by rw[r.length];exact sPOL r.nt
    refine⟨_,Dp.2 ⟨r,r.walk.length-1,by change _< r.walk.length;omega,rfl,?_⟩⟩
    change r.walk.getVert _=_;rw[subAdd lt];exact gL ..),(FN.1 ⟨r,rfl⟩).2⟩
  ·rintro⟨⟨y,e⟩,none⟩;have⟨i,h⟩:=e;exact FN.2 ⟨⟨i,h.subset (by simp)⟩,none⟩
end FWp
namespace FWp
open Set
variable {Z Y:FWp G}{F:sT V}
def Bt.prefixes (q:Bt Z Y F):FWp G where
 Ix:={i:Y.Ix // 0< q.top i}
 sx i:=Y.sx i
 AF i:=(Y.px i).getVert (q.top i)
 px i:=(Y.px i).take _
 CH i:=(Y.CH i).take _
 Aj:=by
  intro i j ne;apply(Y.Aj (λeq=>ne (sEx eq))).mono
  all_goals intro x hx;rw[sT'] at hx;exact List.mem_of_mem_take hx
lemma Bt.CD (q:Bt Z Y F) (i:Y.Ix):
  (Y.px i).getVert (q.top i)=q.hold i:=by
 have a:=(jav.mp (q.position i)).1;rw[wLen] at a;exact soInj (((Y.px i).gp (by omega)).trans (q.position i))
lemma Bt.Dr (q:Bt Z Y F) {i j} (h:Y.sx i=q.hold j):
  i=j/\q.top j=0:=by
 have a:Y.Ay i 0 (Y.sx i):=by simp[Ay]
 have eq:=Y.Ck (h▸a) (q.position j);exact⟨eq.1,eq.2.symm⟩
lemma Bt.Dt (q:Bt Z Y F) {i} (h:q.top i=0):
  q.hold i=Y.sx i:=by simpa[h] using(q.CD i).symm
lemma Bt.KC (q:Bt Z Y F):q.prefixes.vx⊆Y.vx:=by
 rintro x ⟨i,h⟩;refine⟨i.1,?_⟩;change x∈wS ((Y.px i.1).take _) at h;rw[sT'] at h;exact List.mem_of_mem_take h
def Bt.FL (q:Bt Z Y F):=Z.Ek (λx _=>x∈q.used)
lemma Bt.cutBounds (q:Bt Z Y F) {T:sT V}
  (k:F⊆ran Z.sx) (p:Dj F Y.vx) (s:ran Y.sx⊆ran Z.sx)
  (c:T⊆ran Z.AF \Y.vx) (r:q.Aa∈T)
  (l:∀t∈T,t=q.Aa\/t∈q.used)
  (m:∀d∈q.used,d∈T\/∃w,Z.edge d w):
  ran q.FL.sx=(F \T)∪ran q.prefixes.sx/\ran q.FL.AF=(T \F)∪ran q.prefixes.AF:=by
 have⟨lo,hi⟩:=q.boundary k s (λ_ h=>(c h).1) r l m
 have b (i):Y.sx i∈Y.vx:=⟨i,(Y.px i).sm⟩;have n (i):q.hold i∈Y.vx:=⟨i,jbd (q.position i)⟩;have a:(F∪ran Y.sx) \(T∪ran q.hold)=(F \T)∪ran q.prefixes.sx:=by
  ext x;constructor
  ·rintro⟨h,no⟩;rcases h with f|⟨i,rfl⟩
   ·grind
   ·have z:=jbq (λh=>no (.inr ⟨i,q.Dt h⟩))
    exact .inr ⟨⟨i,z⟩,rfl⟩
  ·rintro(⟨f,nt⟩|⟨i,rfl⟩)
   ·grind
   ·refine⟨.inr ⟨i.1,rfl⟩,?_⟩;rintro(t|⟨j,eq⟩)
    ·exact(c t).2 (b i.1)
    ·have⟨o,zero⟩:=q.Dr eq.symm;exact(Nat.ne_of_gt i.2) (o▸zero)
 have g:(T∪ran q.hold) \(F∪ran Y.sx)=(T \F)∪ran q.prefixes.AF:=by
  ext x;constructor
  ·rintro⟨h,no⟩;rcases h with t|⟨i,rfl⟩
   ·grind
   ·have z:=jbq (λh=>no (.inr ⟨i,(q.Dt h).symm⟩))
    exact .inr ⟨⟨i,z⟩,q.CD i⟩
  ·rintro(⟨t,nf⟩|⟨i,rfl⟩)
   ·grind
   ·
    have eq:q.prefixes.AF i=q.hold i.1:=q.CD _;rw[eq];refine⟨.inr ⟨_,rfl⟩,?_⟩;rintro(f|⟨j,o⟩)
    ·exact dm p f (n i.1)
    ·exact Nat.ne_of_gt i.2 (q.Dr o).2
 have u (x:V):(∃y,Z.edge x y/\x∈q.used)↔x∈q.used/\∃y,Z.edge x y:=
  ⟨λ⟨y,e,h⟩=>⟨h,y,e⟩,λ⟨h,y,e⟩=>⟨y,e,h⟩⟩
 have v (x:V):(∃y,Z.edge y x/\y∈q.used)↔∃y∈q.used,Z.edge y x:=
  ⟨λ⟨y,e,h⟩=>⟨y,h,e⟩,λ⟨y,h,e⟩=>⟨y,e,h⟩⟩
 constructor
 ·rw[←a,←lo];ext x;exact(Z.Hp (M:=λd _=>d∈q.used) x).1.trans ((u x).and (not_congr (v x)))
 ·rw[←g,←hi];ext x;exact(Z.Hp (M:=λd _=>d∈q.used) x).2.trans ((v x).and (not_congr (u x)))
lemma Bt.Hs (q:Bt Z Y F) {i k x} (o:Y.Ay i k x)
  (b:0< q.top i) (le:k<=q.top i):x∈q.prefixes.vx:=by
 refine⟨⟨i,b⟩,?_⟩;change x∈wS ((Y.px i).take (q.top i));rw[sT'];have⟨a,eq⟩:=jav.mp o;have c:=a;rw[wLen] at c;exact atElem.mpr ⟨k,by simp;omega,by simpa using eq⟩
structure Eh (Z Y:FWp G) (F T:sT V) where
 blue:FWp G
 red:FWp G
 Ct:Finite red.Ix
 starts:ran blue.sx=T \F∪ran red.sx
 terminals:ran blue.AF=F \T∪ran red.AF
 CA:red.vx⊆Y.vx
 parent:red.Ix ↪ Y.Ix
 CP:∀i,lIf (wS (red.px i).reverse) (wS (Y.px (parent i)))
 Ci:∀{x y},blue.edge x y->Z.edge y x
 EX:∀{x y},red.edge x y->Y.edge y x
 covered:∀{x y},blue.edge x y->(x∈Y.vx->x∈red.vx)/\(y∈Y.vx->y∈red.vx)
lemma finiteReverseCut [Finite Y.Ix] (F:fT V) (a:↑F⊆ran Z.sx)
  (h:Dj (F:sT V) Y.vx) (d:ran Y.sx⊆ran Z.sx)
  (c:Z.TC Y) (nonempty:F.Nonempty):
  ∃T:fT V,T.card=F.card/\(↑T⊆ran Z.AF \Y.vx)/\NE (Eh Z Y (F:sT V) (T:sT V)):=by
 have⟨q,T,f,e,i,g,b,j⟩:=Bt.routeSources F a h d c nonempty;exact⟨T,f,e,(by
   have⟨m,l⟩:=q.cutBounds a h d e i g b;refine⟨⟨q.FL.flip,q.prefixes.flip,?_,l,m,?_,⟨_,Subtype.val_injective⟩,?_,?_,?_,?_⟩⟩
   ·change Finite {i:Y.Ix // 0< q.top i}
    infer_instance
   ·rw[FK];exact q.KC
   ·intro i;change lIf (wS ((Y.px i.1).take _).reverse.reverse) _;rw[Walk.reverse_reverse,sT'];exact(tP ..).isInfix
   ·intro x y e;exact(maskEdges_edge.mp (Fe.mp e)).1
   ·intro x y e;have⟨i,f⟩:=Fe.mp e;refine⟨i.1,f.trans ?_⟩;change lIf (wS ((Y.px i.1).take _)) _;rw[sT'];exact(tP ..).isInfix
   ·intro x y e;rw[FK];have⟨edge,used⟩:=maskEdges_edge.mp (Fe.mp e);have a {i k} (o:Y.Ay i k x):0< k:=by
     apply jbq;rintro rfl;have eq:=(by simp[Ay] at o;exact cArg some o)
     exact(EO.mp (d ⟨i,soInj eq⟩)).2 ⟨y,edge⟩
    constructor
    ·rintro⟨i,h⟩;have⟨k,u,eq⟩:=atElem.mp h;have o:=(jau u).trans (cArg some eq);have le:=j.AY y used x edge i k o;exact q.Hs o ((a o).trans_le le) le
    ·rintro⟨i,h⟩;have⟨k,u,eq⟩:=atElem.mp h;have o:=(jau u).trans (cArg some eq);have lt:=j.AZ y used x edge i k o;exact q.Hs o (jbr k |>.trans_lt lt) lt.le)⟩
namespace Eh
variable {T:sT V} (C:Eh Z Y F T)
lemma ready (b:Dj F Y.vx):
  ran C.red.sx⊆ran C.blue.sx/\C.blue.TC C.red:=by
 constructor
 ·rw[C.starts];exact sR
 ·intro x h m;rw[C.terminals] at h;exact h.rl (λa=>dm b a.1 (C.CA m))
lemma Hr {v} (b:v∈T \F) (a:v∉Y.vx):
  v∈ran C.blue.sx/\v∉C.red.vx:=by
 exact⟨C.starts▸oIl b,λh=>a (C.CA h)⟩
lemma returnCut (k:Dj F Y.vx) {v} (m:v∈T \F) (i:v∉Y.vx):
  ∃u∈F \T,NE (Eh C.blue C.red {v} {u}):=by
 let:=C.Ct;have⟨g,a⟩:=C.ready k;have⟨b,c⟩:=C.Hr m i;have⟨U,e,h,l⟩:=finiteReverseCut (Z:=C.blue) (Y:=C.red) {v}
  (by simpa using b) (by simpa using c) g a (by simp)
 obtain⟨u,rfl⟩:=Finset.card_eq_one.1 (e.trans (Finset.card_singleton v));have d:=h (Finset.mem_singleton_self u);exact⟨u,((C.terminals▸d.1).rr
  (λ⟨j,eq⟩=>d.2 ⟨j,eq▸(C.red.px j).em⟩)),by simpa only[Finset.coe_singleton] using l⟩
end Eh
structure EL (Z Y:FWp G) (u v:V) where
 blue:FWp G
 red:FWp G
 parent:red.Ix ↪ Y.Ix
 EY:∀i,lIf (wS (red.px i)) (wS (Y.px (parent i)))
 CL:∀{x y},blue.edge x y->Z.edge x y
 covered:∀{x y},blue.edge x y->(x∈Y.vx->x∈red.vx)/\(y∈Y.vx->y∈red.vx)
 source:u∈ran blue.sx
 outside:u∉red.vx
 included:ran red.sx⊆ran blue.sx
 history:ℕ->BS blue red u
 length:ℕ
 ia:history 0=BS.ia source outside included
 tm:(history length).Aa=v
 steps:∀j< length,(history j).Step (history (j+1))
lemma Eh.lastPass {T:sT V} (C:Eh Z Y F T) (s:Dj F Y.vx)
  {v} (w:v∈T \F) (t:v∉Y.vx):
  ∃u∈F,NE (EL Z Y u v):=by
 obtain⟨u,g,⟨D⟩⟩:=C.returnCut s w t;have⟨c,d⟩:=D.ready (Set.disjoint_singleton_left.mpr (λh=>t (C.CA h)));have⟨f,a⟩:=D.Hr (v:=u) ⟨rfl,λeq=>g.2 (eq▸w.1)⟩ (λh=>dm s g.1 (C.CA h));let:=D.Ct;have⟨q,o,_,r,n,B,A,p⟩:=(BS.ia f a c).FH (jbt.mpr f) c d;refine⟨u,g.1,⟨⟨D.blue,D.red,D.parent.trans C.parent,?_,λe=>C.Ci (D.Ci e),
  ?_,f,a,c,r,n,B,A▸(((D.terminals▸o.1).rr
   (λ⟨j,eq⟩=>o.2 ⟨j,eq▸(D.red.px j).em⟩)).1),p⟩⟩⟩
 ·intro i;have h:=(D.CP i).reverse;simp only[sR'',List.reverse_reverse] at h;change lIf (wS (D.red.px i)) (wS (Y.px (C.parent (D.parent i))));exact h.trans (by simpa only[sR''] using C.CP (D.parent i))
 ·intro x y e;have⟨H,I⟩:=C.covered (D.Ci e);have⟨G,E⟩:=D.covered e;exact⟨λh=>G (I h),λh=>E (H h)⟩
lemma threePass [Finite Y.Ix] (F:fT V) (a:↑F⊆ran Z.sx)
  (e:Dj (F:sT V) Y.vx) (f:ran Y.sx⊆ran Z.sx)
  (b:Z.TC Y):
  ∃T:fT V,T.card=F.card/\(↑T⊆ran Z.AF \Y.vx)/\∀v∈T,v∈F\/∃u∈F,NE (EL Z Y u v):=by
 by_cases h:F.Nonempty
 ·have⟨T,card,d,⟨C⟩⟩:=finiteReverseCut F a e f b h;refine⟨T,card,d,λv hv=>?_⟩
  by_cases c:v∈F
  ·exact .inl c
  ·exact .inr (C.lastPass e ⟨hv,c⟩ (d hv).2)
 ·grind
end FWp
namespace FWp.EL
open Set
variable {Z Y:FWp G}{u v:V}
variable (S:EL Z Y u v)
lemma JY {L:List V}{z} (c:1< L.length) (h:z∈L):
  ∃x y,lIf [x,y] L/\(z=x\/z=y):=by
 have a (k) (d:k+1< L.length):lIf [L[k],L[k+1]] L:=by
  refine jax.2 ⟨k,by simp;omega,?_⟩
  rintro(_|_|n) b
  ·simp
  ·simp[jbk]
  ·simp at b
 have⟨n,b,eq⟩:=atElem.1 h;by_cases next:n+1< L.length
 ·grind
 ·cases n with
  | zero=>omega
  | succ k=>exact⟨_,_,a k b,.inr eq.symm⟩
lemma EN (Q:AB S.blue S.red) {x y} (e:Q.CL x y):S.blue.edge x y:=by
 have⟨n,a,b,f⟩:=e;have⟨i,p⟩:=Q.ff n a b;exact⟨i,f.trans p⟩
lemma Hq (Q:AB S.blue S.red) {n}
  (c:Q.liveAt n) (f:Q.back n=false)
  {x} (mem:x∈wS (Q.link n)) (d:x∈Y.vx):x∈S.red.vx:=by
 obtain⟨a,b,p,rfl|rfl⟩:=JY (by
  rw[wLen];have ne:=Q.nt n c;grind (splits := 3)) mem
 ·exact(S.covered (S.EN Q ⟨n,c,f,p⟩)).1 d
 ·exact(S.covered (S.EN Q ⟨n,c,f,p⟩)).2 d
def lift (Q:AB S.blue S.red):AB Z Y:=
 { Q with
  ff:=(Q.Kv (W:=Z) (λ_ _ e=>S.CL (S.EN Q e))).ff
  rf:=by
   intro n f b;have⟨i,p⟩:=Q.rf n f b;exact⟨_,p.trans (S.EY i)⟩
  first:=λa d c=>Q.first a d (S.Hq Q a d (Q.link 0).sm c)
  last:=by
   intro n size d c;have a k (h:Q.size=some k):n< k:=soInj (size.symm.trans h)▸jbo n;exact Q.last n size d (S.Hq Q a d (Q.link n).em c) }
private def offset (i:S.red.Ix):=(jax.1 (S.EY i)).choose
lemma Fc {i k x} (o:S.red.Ay i k x):Y.Ay (S.parent i) (S.offset i + k) x:=by
 grind [Ay,offset]
lemma FU (Q:AB S.blue S.red) {j t}:
  (S.lift Q).CE j t↔∃i k,S.parent i=j/\S.offset i + k=t/\Q.CE i k:=by
 constructor
 ·rintro⟨x,y,p,_,n,hn,b,e⟩;have⟨i,a⟩:=Q.rf n hn b;have⟨l,k,c,d⟩:=S.red.CY ⟨i,e.trans a⟩;have⟨id,eq⟩:=Y.Ck (S.Fc c) p;exact⟨l,k,id,eq,x,y,c,d,n,hn,b,e⟩
 ·rintro⟨i,k,rfl,rfl,x,y,p,q,n,hn,b,e⟩;exact⟨x,y,S.Fc p,by simpa only[jbj] using S.Fc q,n,hn,b,e⟩
lemma Hj {x i k} (b:x∈S.red.vx) (p:Y.Ay i k x):
  ∃j n,S.parent j=i/\S.offset j+n=k/\S.red.Ay j n x:=by
 have⟨j,c⟩:=b;have⟨n,h,eq⟩:=atElem.1 c;have o:=(jau h).trans (cArg some eq);have a:=Y.Ck (S.Fc o) p;exact⟨j,n,a.1,a.2,o⟩
def liftSafe (Q:AB S.blue S.red) (s:Q.AP):(S.lift Q).AP:=by
 let a (f:S.red.Ix->ℕ) (j):=if h:j∈ran S.parent then
  S.offset h.choose + f h.choose else 0
 have b (f) (i):a f (S.parent i)=S.offset i + f i:=by
  grind (splits := 4)
 refine⟨a s.lo,a s.hi,?_,?_,?_,?_⟩
 ·intro j;by_cases h:j∈ran S.parent
  ·obtain⟨i,rfl⟩:=h;simpa only[b,Nat.add_le_add_iff_left] using s.ordered i
  ·simp only[a,dN h,le_refl]
 ·intro j t;rw[S.FU];by_cases h:j∈ran S.parent
  ·obtain⟨i,rfl⟩:=h;rw[b,b];constructor
   ·rintro⟨l,k,eq,rfl,c⟩;obtain rfl:=S.parent.injective eq;have⟨lo,hi⟩:=(s.interval l k).1 c;omega
   ·rintro⟨lo,hi⟩;exact⟨i,t-S.offset i,rfl,by omega,(s.interval _ _).2 ⟨by omega,by omega⟩⟩
  ·grind
 ·intro i k x y f p;obtain⟨j,n,rfl,rfl,o⟩:=S.Hj ((S.covered (S.EN Q f)).2 ⟨i,jbd p⟩) p;obtain⟨m,rfl,c⟩:=s.AY f o;exact⟨_,by omega,(S.FU Q).2 ⟨j,m,rfl,rfl,c⟩⟩
 ·intro i k x y f p;obtain⟨j,n,rfl,rfl,o⟩:=S.Hj ((S.covered (S.EN Q f)).1 ⟨i,jbd p⟩) p;exact(S.FU Q).2 ⟨j,n,rfl,rfl,s.AZ f o⟩
lemma liftPrefix {Q:AB S.blue S.red}{n} (p:Q.DB n):
  (S.lift Q).DB n:=by
 intro j e;have⟨R,k,lt,c,le,d,a,⟨b⟩⟩:=p j e;exact⟨_,k,lt,c,le,d,a,⟨S.liftSafe R b⟩⟩
end FWp.EL
namespace AB
open FWp Set
variable {Z Y:FWp G}
def FiniteItineraryTraces (G:UG V):Prop:=
 ∀{B R:FWp G} {u:V} (sx:u∈ran B.sx) (a:u∉R.vx)
  (b:ran R.sx⊆ran B.sx) (r:ℕ->BS B R u) (n:ℕ),
  r 0=BS.ia sx a b->FWp.Bt.Run r n->(r n).Aa∉R.vx->∃(Q:AB B R) (m:ℕ),
   Q.size=some m/\Q.Ba 0=u/\Q.Ba m=(r n).Aa/\Q.DB m/\NE Q.AP
lemma KN {x:V} (a:x∈ran Z.AF \Y.vx):
  x∈PT Z Y x:=by
 let q:AB Z Y:=zero x;refine⟨a,q,0,rfl,rfl,rfl,λ_ h=>(jbp _ h).elim,
  ⟨⟨λ_=>0,λ_=>0,λ_=>lR,?_,?_,?_⟩⟩⟩
 ·intro i n;simp[CE,q,zero]
 ·rintro _ _ _ _ ⟨n,hn,_⟩;exact(jbp _ (hn 0 rfl)).elim
 ·rintro _ _ _ _ ⟨n,hn,_⟩;exact(jbp _ (hn 0 rfl)).elim
lemma choicesOfFiniteItineraries (f:FiniteItineraryTraces G)
  (c:ran Y.sx⊆ran Z.sx)
  (l:Dj (ran Z.sx \ran Y.sx) Y.vx)
  (q:Z.TC Y):
  EZ Z Y (ran Z.sx \ran Y.sx):=by
 apply Ke;intro F o _ I;let R:=Y.subfamily (I:sT Y.Ix);have r:R.vx⊆Y.vx:=λ_ ⟨i,h⟩=>⟨i.1,h⟩
 let:Finite R.Ix:=inferInstanceAs (Finite ↥I);have⟨T,e,b,d⟩:=threePass (Z:=Z) (Y:=R) F
  (λx hx=>(o hx).1) ((l.mono_left o).mono_right r) (λ_ ⟨i,h⟩=>c ⟨i.1,h⟩) (by
   rintro x Aa ⟨i,hit⟩;have⟨j,eq⟩:=q x Aa ⟨i.1,hit⟩;exact⟨i,(cArg Y.AF (jab λne=>
    dm (Y.Aj ne) hit (eq▸(Y.px j).em))).trans eq⟩)
 refine⟨T,e.ge,λv hv=>?_⟩
 rcases d v hv with stationary|⟨u,hu,⟨S⟩⟩
 ·grind [KN]
 ·have⟨Q,m,y,k,n,p,⟨s⟩⟩:=f _ _ _ S.history _ S.ia S.steps (by
   rw[S.tm];rintro⟨i,h⟩;exact(b hv).2 ⟨_,(S.EY i).subset h⟩);exact⟨u,hu,b hv,_,m,y,k,n.trans S.tm,S.liftPrefix p,⟨S.liftSafe Q s⟩⟩
end AB
section
open Cardinal Set Order Function Filter
namespace Ladder
variable {I:Type}[LinOrd I]{y:I->V}
variable (L:Ladder G A B y)
lemma KH {a b c:I} (g:a<=b) (f:b<=c) {x:V}
  (ha:x∈L.T a) (e:x∈L.T c):x∈L.T b:=by
 by_contra hb
 exact(Eg (by
  simpa only[←L.trim c] using L.mono f) ⟨L.mono g (Ac ha),hb⟩).2 (L.trim c▸e)
lemma FV {x t:V}{j:I} (h:t∈L.track x) (a:t∈L.T j):
  L.s j ⟨t,a⟩ = x:=by
 have b:t∈L.track (L.s j ⟨t,a⟩):=⟨j,⟨t,a⟩,rfl,(L.p j ⟨t,a⟩).end_mem_support⟩;exact jab λne=>dm (L.De ne) b h
lemma Kq {J:Type}[LinOrd J][NE J]{d:J->I} (mono:mT d)
  {S:sT V} (finite:S.Finite) (g:∀j,∃x∈S,x∈L.T (d j)):
  ∃x∈S,x∈Ad (L.T ∘ d):=by
 have⟨x,h,f⟩:=finite.frequently_exists.1 (Eventually.of_forall g:∀ᶠ j in atTop,_).frequently;have e:=frequently_atTop.1 f;have⟨a,_,ha⟩:=e (jaa J);refine⟨x,h,a,λb ab=>?_⟩
 have⟨c,k,i⟩:=e b;exact L.KH (mono ab) (mono k) ha i
end Ladder
end
namespace Ladder
open Set Order Cardinal Filter
variable {I:Type}[LinOrd I][WfLT I][RegOrder I]
    {y:I->V} (L:Ladder G A B y)
def Fi (a b:I):sT V:=
 {z | ∃k:L.T a,L.s a k∉ran (L.s b)/\z∈L.track (L.s a k)}
def Ei (a b:I):=L.Fi a b∪L.Fi b a
lemma Kd {κ:Bl} (d:az0<=κ) (e:cof I=succ κ)
  (c:L.DC) (a b:I):#(L.Ei a b)<=κ:=by
 have bound (i j:I):#(L.Fi i j)<=κ:=by
  have small:=lt_succ_iff.1 (e▸L.GJ (d.trans_lt (e▸lt_succ κ)) c i j);have sub:L.Fi i j⊆⋃ k:({k:L.T i|L.s i k∉ran (L.s j)}),L.track (L.s i k.1):=by
   rintro z ⟨k,miss,hz⟩;exact sUn.2 ⟨⟨k,miss⟩,hz⟩
  exact(cardSub sub).trans (Ce d small _ λk=>
   (cardCount.2 (L.FD _)).trans d)
 exact CF d (bound a b) (bound b a)
lemma Kc (v:az0< cof I) (d:L.DC) (a:I):
  ∃C:sT I,IsClub C/\∀(f:ℕ->I) β,(∀n,f n∈C)->StrictMono f ->IsLUB (ran f) β->L.Ei a β⊆⋃ n,L.Ei a (f n):=by
 have⟨C,g,q⟩:=L.AA v d;refine⟨C,g,?_⟩;intro f β inside t j z p;have lt (n:ℕ):=(t (jbo n)).trans_le (j.1 ⟨_,rfl⟩);have AH (i:I) (hi:i< β):∃n,i< f n:=by
  obtain⟨_,⟨n,rfl⟩,le,_⟩:=j.exists_between hi;exact⟨n,le⟩
 rcases p with⟨k,miss,p⟩|⟨k,miss,p⟩
 ·have drop:∃n,L.s a k∉ran (L.s (f n)):=by
   by_contra! r
   exact miss (q β (g.isLUB_mem (by rintro _ ⟨n,rfl⟩;exact inside n) (rN f) j) _ ⟨f 0,lt 0,r 0⟩ (λi hi=>by
    have⟨n,le⟩:=AH i hi;exact⟨f n,le.le,lt n,r n⟩))
  have⟨n,u⟩:=drop;exact sUn.2 ⟨n,oIl ⟨k,u,p⟩⟩
 ·have o:∃n,L.s β k∈A∪y '' Iio (f n):=by
   rcases L.src β k with h|⟨b,hb,eq⟩
   ·exact⟨0,oIl h⟩
   ·grind
  have⟨n,u⟩:=o;have c:=jab λabsent=>
   L.El (lt n).le ((L.wave _).AC u) absent ⟨k,rfl⟩
  have⟨m,e⟩:=c;exact sUn.2 ⟨n,oIr ⟨m,e▸miss,e▸p⟩⟩
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I]{y:I->V} (L:Ladder G A B y)
def earlier (j:I):Set V:=⋃ k:Iio j,L.track (y k.1)
lemma earlier_small [WfLT I][RegOrder I] {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (j:I):
 #(L.earlier j)<=κ:=by
 apply Ce inf _ (λk:Iio j=>L.track (y k.1)) (λk=>(cardCount.2 (L.FD (y k.1))).trans inf)
 exact lt_succ_iff.1 (((mk_Iio_lt j (ord_cardinalMk (α:=I))).trans_eq cardCof.symm).trans_eq cf)
lemma earlier_limit {f:ℕ->I}{j:I} (lub:IsLUB (ran f) j):L.earlier j⊆⋃ n,L.earlier (f n):=by
 intro x h;have⟨k,h⟩:=sUn.1 h
 obtain⟨_,⟨n,rfl⟩,lt,_⟩:=lub.exists_between k.2
 exact sUn.2 ⟨n,sUn.2 ⟨⟨k.1,lt⟩,h⟩⟩
end Ladder
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I][WfLT I][RegOrder I]
    {y:I->V} (L:Ladder G A B y)
lemma DS [nM I]{κ:Bl} (n:az0<=κ) (E:cof I=succ κ)
  (d:L.DC) (a:I) {K:Set I} (club:IsClub K) (Z c:sT V) (small:#c<=κ) (m:c⊆Z)
  (Bs:∀x∈Z,∃i,x∈Rf G B (L.T i))
  (e:∀i,L.Ei a i⊆Z) (aux:∀i,L.earlier i⊆Z)
  (b:V->V->sT V) (r:∀u v,#(b u v)<=κ)
  (g:∀u∈Z,∀v∈Z,b u v⊆Z):
  ∃β > a,β∈K/\∃X:sT V,c⊆X/\#X<=κ/\X⊆Z∩Rf G B (L.T β)/\X∩L.T β⊆Ad L.T/\L.Ei a β⊆X/\L.earlier β⊆X/\∀u∈X,∀v∈X,b u v⊆X:=by
 have rank (x:V):∃i,∀j≥ i,x∈Z ->x∈Rf G B (L.T j)/\(x∈L.T j->x∈Ad L.T):=by
  by_cases f:x∈Z
  ·have⟨i,y⟩:=Bs x f;by_cases p:x∈Ad L.T
   ·exact⟨i,λ_ le _=>⟨L.mono le y,λ_=>p⟩⟩
   ·have o:∃k≥ i,x∉L.T k:=by
     by_contra! h
     exact p ⟨i,h⟩
    have⟨k,A,F⟩:=o;refine⟨k,λj kj _=>⟨L.mono (A.trans kj) y,λhj=>?_⟩⟩
    exact((Eg (by
     simpa only[←L.trim j] using L.mono kj) ⟨L.mono A y,F⟩).2 (L.trim j▸hj)).elim
  ·exact⟨a,λ_ _ h=>(f h).elim⟩
 choose birth later using rank
 have q:=E▸lt_succ κ;have⟨C,t,s⟩:=L.Kc (n.trans_lt q) d a;have⟨β,inC,H,D,sub,bound,z,w,l⟩:=Jd n q (t.inter (n.trans_lt q).ne' club) a birth
  _ (λi=>CF n (L.Kd n E d a i) (L.earlier_small n E i)) (by
   intro f β h lt lub x hx;rcases hx with h'|h'
   ·have⟨k,m⟩:=sUn.1 (s f β (λn=>(h n).1) lt lub h');exact sUn.2 ⟨k,oIl m⟩
   ·have⟨k,m⟩:=sUn.1 (L.earlier_limit lub h');exact sUn.2 ⟨k,oIr m⟩) b r c small
 refine⟨β,H,inC.2,_,subset_inter sub m,(cardSub iL).trans bound,
  λx f=>⟨f.2,(later x β (w x f.1).le f.2).1⟩,
  λx f=>(later x β (w x f.1.1).le f.1.2).2 f.2,
  subset_inter (sL.trans z) (e β),subset_inter (sR.trans z) (aux β),?_⟩
 grind (splits := 3)
end Ladder
namespace FWp
open Set
variable {Z Y:FWp G}{u:V}
  {r:ℕ->BS Z Y u}
lemma Bt.Step.Hz {a:sT V}{p q:Bt Z Y a} (s:p.Step q) (i):
  p.top i<=q.top i:=by
 obtain⟨_,_,_,⟨_,eq,_⟩|⟨j,_,_,lt,_,eq,other⟩⟩:=s
 ·exact eq▸lR
 ·by_cases h:i=j
  ·subst j;exact eq▸lt.le
  ·exact(other i h).ge
lemma BS.KF {n} (steps:FWp.Bt.Run r n)
  (zero:∀i,(r 0).top i=0) (i:Y.Ix) (k:ℕ):
  (∃j< n,(r j).top i<=k/\k< (r (j+1)).top i)↔k< (r n).top i:=by
 induction n with
 | zero=>simp[zero]
 | succ n ih=>
  have a:=ih (λj hj=>steps j (by omega))
  have mono:=(steps n (by omega)).Hz i
  grind (splits := 3)
lemma BS.safeOfBlocks (sx:u∈ran Z.sx) (c:u∉Y.vx)
  (d:ran Y.sx⊆ran Z.sx) {n} (a:r 0=BS.ia sx c d)
  (steps:FWp.Bt.Run r n) (Q:AB Z Y)
  (blue:∀{x y},Q.CL x y->x∈(r n).used/\Z.edge x y)
  (red:∀i k,Q.CE i k↔∃j< n,(r j).top i<=k/\k< (r (j+1)).top i):
  NE Q.AP:=by
 have base:(r 0).Covered:=by
  rw[a];exact⟨fE,λi _ h=>(c ⟨i,jbd h⟩).elim,
   λ_ h=>h.elim,λ_ h=>h.elim⟩
 have interval (i k):=(red i k).trans (KF steps (λi=>a▸rfl) i k)
 refine⟨⟨λ_=>0,(r n).top,λ_=>jbr _,λi k=>by simp[interval],?_,?_⟩⟩
 ·intro i k x y f p;have⟨b,e⟩:=blue f;cases k with
  | zero=>
   have h:Y.Ay i 0 (Y.sx i):=by simp[Ay]
   exact(Ew e (d ⟨i,soInj (h.symm.trans p)⟩)).elim
  | succ k=>
   exact⟨k,rfl,(interval i k).mpr ((base.Cs steps).AY x b y e i _ p)⟩
 ·intro i k x y f p;have⟨b,e⟩:=blue f;exact(interval i k).mpr ((base.Cs steps).AZ x b y e i k p)
end FWp
namespace AB
open Set FWp
variable {Z Y:FWp G}
lemma Hm {n:ℕ} (p:ℕ->V) (c:0< n)
  (chain:∀j< n,Z.edge (p j) (p (j+1))):
  ∃w:wk G (p 0) (p n),wS w=jbi (λj:Fin (n+1)=>p j.1)/\∃i,lIf (wS w) (wS (Z.px i)):=by
 let v (j:Fin (n+1)):=p j.1;let s:=jbi v;have ne:s≠[]:=by simp[s]
 let w:=(Walk.ofSupport s ne (List.isChain_ofFn.mpr (λj hj=>by
  have⟨i,e⟩:=chain j (by omega)
  exact aOIS e))).copy (List.head_ofFn ne) (List.getLast_ofFn ne);have b:(wS w)=s:=by simp only[w,wCopy,Walk.support_ofSupport]
 refine⟨w,b,Hn (by rw[b];simp[s];omega) ?_⟩
 intro x y e;rw[b] at e;have⟨j,d,BY⟩:=jax.mp e;have lt:j< n:=by simpa[s,jbk] using d
 have a (i:ℕ) (h:i< n+1):s[i]? = some (p i):=by
  simp only[s,List.getElem?_ofFn,dP h,v]
 have g:=BY 0 (by simp)
 grind (splits := 3)
end AB
namespace FWp
open Set
variable {Z Y:FWp G}
  {u:V} {r:ℕ->BS Z Y u} {n:ℕ}
lemma BS.top_le (steps:FWp.Bt.Run r n)
  {a b:ℕ} (c:a<=b) (d:b<=n) (i:Y.Ix):(r a).top i<=(r b).top i:=by
 induction c with
 | refl=>exact lR
 | @step b c ih=>exact(ih (by omega)).trans ((steps b (by omega)).Hz i)
lemma BS.reverse_overlap (steps:FWp.Bt.Run r n)
  {a b:ℕ} (order:a< b) (live:b< n) {i j:Y.Ix} {k m:ℕ} {x:V}
  (p:Y.Ay i k x) (q:Y.Ay j m x)
  (before:k<=(r (a+1)).top i) (after:(r b).top j<=m):
  x=(r (a+1)).hold i/\x=(r b).hold j:=by
 obtain⟨rfl,rfl⟩:=Y.Ck p q;have le:=top_le steps order live.le i;exact⟨soInj (p.symm.trans ((lA before (le.trans after)).symm▸(r (a+1)).position i)),
  soInj (p.symm.trans ((lA (before.trans le) after).symm▸(r b).position i))⟩
end FWp
namespace Ladder
open Set Relation Order Cardinal
variable {I:Type}[LinOrd I]{y:I->V}
  (L:Ladder G A B y)
def trackDiagram:DG V where
 vx:=⋃ u,L.track u
 edge x y:=∃i k,lIf [x,y] (wS (L.p i k))
 BL _ _:=True
lemma HA {u x:V} (h:x∈L.track u):
  EqvGen L.trackDiagram.edge u x:=by
 obtain⟨i,k,rfl,mem⟩:=h;have walk {a b} (p:wk G a b) (d:lIf (wS p) (wS (L.p i k))):
   ∀z∈wS p,EqvGen L.trackDiagram.edge a z:=by
  induction p with
  | nil=>intro z f;exact lSg.1 f ▸EqvGen.refl _
  | @cons a b c e q ih=>
   have s:=q.ct;have first:lIf [a,b] (a :: (wS q)):=⟨[],(wS q).tail,by grind (splits := 3)⟩
   intro z f;rcases lCs.1 f with rfl|f
   ·exact .refl _
   ·exact .trans _ _ _ (.rel _ _ ⟨i,k,first.trans d⟩) (ih ((List.infix_cons List.infix_rfl).trans d) _ f)
 exact walk _ List.infix_rfl _ mem
lemma EP {x u:V} (j:x∈L.track u) (S:sT V):
  x∈L.trackDiagram.AG S↔∃t∈L.track u,t∈S:=by
 have f {x z} (e:L.trackDiagram.edge x z):x∈L.track u↔z∈L.track u:=by
  have⟨i,k,d⟩:=e;have left:x∈L.track (L.s i k):=⟨i,k,rfl,d.subset (by simp)⟩
  have right:z∈L.track (L.s i k):=⟨i,k,rfl,d.subset (by simp)⟩
  by_cases eq:L.s i k=u
  ·grind
  ·exact⟨λh=>(dm (L.De eq) left h).elim,
    λh=>(dm (L.De eq) right h).elim⟩
 have c {a b:V} (p:EqvGen L.trackDiagram.edge a b):a∈L.track u↔b∈L.track u:=by
  induction p with
  | refl=>rfl
  | rel _ _ e=>exact f e
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ h g=>exact h.trans g
 constructor
 ·rintro⟨_,t,ht,p⟩;exact⟨t,(c p).1 j,ht⟩
 ·rintro⟨t,member,ht⟩;exact⟨sUn.2 ⟨u,j⟩,t,ht,.trans _ _ _ (.symm _ _ (L.HA j)) (L.HA member)⟩
lemma diagram_hits_limits [WfLT I][RegOrder I]
  (y:az0< cof I) (g:L.DC):
  ∃C:sT I,IsClub C/\∀β∈C,∀{J:Type} [LinOrd J] [NE J]
   (d:J->I),mT d->(∀j,d j< β)->(∀i< β,∃j,i<=d j) ->∀x,(∀j,x∈L.trackDiagram.AG (L.T (d j))) ->
    x∈L.trackDiagram.AG (L.T β)/\x∈L.trackDiagram.AG (Ad (L.T ∘ d)):=by
 have⟨C,m,h⟩:=(show ∃C:sT I,IsClub C/\∀β∈C,∀{x:V} {J:Type} [NE J]
     (d:J->I),(∀j,d j< β)->(∀i< β,∃j,i<=d j) ->(∀j,∃t∈L.track x,t∈L.T (d j))->∃t∈L.track x,t∈L.T β from by
   have⟨C,g,f⟩:=L.AA y g;refine⟨C,g,?_⟩;intro β r x J o d b c m;have a (j:J):x∈ran (L.s (d j)):=by
    have⟨t,h,q⟩:=m j;exact⟨_,L.FV h q⟩
   let j:=jaa J;have⟨k,eq⟩:=f β r x ⟨d j,b j,a j⟩ (λi hi=>by
    have⟨l,le⟩:=c i hi;exact⟨d l,le,b l,a l⟩)
   exact⟨k.1,⟨β,k,eq,(L.p β k).end_mem_support⟩,k.property⟩);refine⟨C,m,?_⟩;intro β A J z nonempty d mono a b x n;have⟨u,w⟩:=sUn.1 (n (jaa J)).1;have l (j:J):=(L.EP w _).1 (n j);have⟨t,track,k⟩:=h β A d a b l;have source:=L.FV track k;let p:=L.p β ⟨t,k⟩;have f (j:J):∃v∈wS p,v∈L.T (d j):=by
  have⟨v,r,Aa⟩:=l j;let q:=L.p (d j) ⟨v,Aa⟩;have eq:=(L.FV r Aa).trans source.symm;have c:L.s (d j) ⟨v,Aa⟩∈wS p:=by rw[eq];exact p.start_mem_support
  have⟨tail,e⟩:=L.Em (a j).le q.start_mem_support c;exact⟨v,by change v∈wS (L.p β ⟨t,k⟩);rw[e];exact jbb _ q.end_mem_support,Aa⟩
 have⟨v,r,o⟩:=L.Kq mono (wS p).fs f;exact⟨(L.EP w _).2 ⟨t,track,k⟩,
  (L.EP w _).2 ⟨v,⟨β,⟨t,k⟩,source,r⟩,o⟩⟩
end Ladder
namespace Ladder
open Set Cardinal Order DG
variable {I:Type}[LinOrd I][WfLT I][RegOrder I]
    {y:I->V} (L:Ladder G A B y)
lemma stable_at_actual_limits (u:az0< cof I) (q:L.DC):
  ∃C:sT I,IsClub C/\∀β∈C,∀{J:Type} [LinOrd J] [NE J]
   (d:J->I) (F:J->DG V) {f s e:Bo V}
   {Z a top:sT V} {κ:Bl},mT d ->(∀j,d j< β)->(∀i< β,∃j,i<=d j)->az0<=κ->#J<=κ ->(∀j,DD (F j) L.trackDiagram f s e A B (L.T (d j)) Z a G κ) ->
   (∀j,(F j).Fb (L.T (d j)) top) ->(∀j k,j<=k->Ch f A B (F j) (F k)) ->(∀j b,b∈B->∀v,¬(F j).edge b v)->top⊆a->B∩L.T β⊆top ->
   DD (AR F) L.trackDiagram f s e A B (L.T β) Z a G κ/\(AR F).Fb (L.T β) top/\∀j,Ch f A B (F j) (AR F):=by
 have⟨C,D,y⟩:=L.diagram_hits_limits u q;refine⟨C,D,?_⟩;intro β M J ord nonempty d F f s e Z a top κ mono c AH E t g p chain sink n o;have r:=y β M d mono c AH;have⟨w,H,ext⟩:=KM F E t g p chain (L.mono.comp mono)
  (λx _ h=>(r x h).2) sink n (by
   rintro b ⟨hb,i,after⟩;have⟨v,m,Aa⟩:=L.mono (c i).le (Ac (after i lR)) b hb .nil;exact o ⟨hb,lSg.1 m▸Aa⟩)
 refine⟨{ w with Bs:=iU (λj=>(g j).Bs.trans (L.mono (c j).le)),covered:=(Gk F (λi=>(g i).warp) (λi=>(g i).covered)
  (λx _ h=>(r x h).1)),CT:=?_ },?_,ext⟩
 ·intro x z;exact oIl ((w.CT z).elim id (λh=>n (H ⟨z,h⟩)))
 ·rintro x ⟨z,ht⟩;have⟨j,N⟩:=sUn.1 z.1;apply H ⟨z,j,?_⟩;intro k K;exact jab (λmiss=>
   (Eg (by
    simpa only[←L.trim β] using L.mono (c k).le) ⟨L.mono (mono K) ((g j).Bs N),miss⟩).2 (L.trim β▸ht))
def Fn (x:V):sT V:={z | ∃u,x∈L.track u/\z∈L.track u}
omit [WfLT I] [RegOrder I] in
lemma KR (x:V):(L.Fn x).Countable:=by
 by_cases some:∃u,x∈L.track u
 ·have⟨u,a⟩:=some;apply(L.FD u).mono;rintro z ⟨v,hv,hz⟩;exact (jab λne=>dm (L.De ne) hv a)▸hz
 ·apply countable_empty.mono;rintro z ⟨u,a,_⟩;exact(some ⟨u,a⟩).elim
def EK {P:Type} (b:sT P) (inner a:P->sT V)
  (κ:Bl) (X:sT V) (H:sT P):=
 Aq b inner H/\#H<=κ/\(∀p∈H,a p⊆X)/\(Maximal (Aq b inner) H\/(#H=κ/\∃W,Aq b inner W/\#W=succ κ))
lemma EK.fills {P:Type}{b:sT P}{inner a:P->sT V}
  {κ:Bl} {X:sT V} {H:sT P} (h:EK b inner a κ X H)
  (sub:∀p,inner p⊆a p) {q:P} (valid:q∈b) (outside:¬a q⊆X)
  (Aj:Dj (inner q) X):∃W,Aq b inner W/\#W=succ κ:=
 (by
   rcases h.2.2.2 with m|h
   ·have a:Aq b inner (insert q H):=
     ⟨iX valid m.1.1,m.1.2.insert (λp hp _=>Aj.mono_right ((λp hp=>(sub p).trans (h.2.2.1 p hp)) p hp))⟩
    have c:=m.2 a (subset_insert q H) (mI q H);exact((λmember=>outside (h.2.2.1 q member)) c).elim
   ·exact h.2)
lemma existsX_colored_hammocks [nM I]{κ:Bl} (m:az0<=κ) (J:cof I=succ κ)
  (q:L.DC) (a:I) {K:Set I} (club:IsClub K) (Z k:sT V) (small:#k<=κ) (w:k⊆Z)
  (Bs:∀x∈Z,∃i,x∈Rf G B (L.T i))
  (l:∀i,L.Ei a i⊆Z) (aux:∀i,L.earlier i⊆Z) (n:∀x∈Z,L.Fn x⊆Z)
  {P:Type} (f:Bool->V->Option V->sT P) (inner d:P->sT V)
  (s:∀p,#(d p)<=κ)
  (j:∀color,∀u∈Z \Ad L.T,∀v:Option V,(∀z∈v,z∈Z) ->∃H,EK (f color u v) inner d κ Z H):
  ∃β > a,β∈K/\∃X:sT V,k⊆X/\#X<=κ/\X⊆Z∩Rf G B (L.T β)/\X∩L.T β⊆Ad L.T/\L.Ei a β⊆X/\L.earlier β⊆X/\(∀x∈X,L.Fn x⊆X)/\∀color,∀u∈X \Ad L.T,∀v:Option V,(∀z∈v,z∈X) ->
    ∃H,EK (f color u v) inner d κ X H:=by
 let c (u:V) (v:Option V):=u∈Z \Ad L.T/\∀z∈v,z∈Z;let H (color:Bool) (u:V) (v:Option V):=if e:c u v then (j color u e.1 v e.2).choose else ∅;have r color u v (e:c u v):EK (f color u v) inner d κ Z (H color u v):=by
  simpa only[H,dP e] using(j color u e.1 v e.2).cs
 let b (color) (u:V) (v):=⋃ p:H color u v,d p.1;have bounds color u v:#(b color u v)<=κ/\b color u v⊆Z:=by
  by_cases e:c u v
  ·have h:=r color u v e;exact⟨Ce m h.2.1 _ (λp=>s p.1),iU λp=>h.2.2.1 p.1 p.2⟩
  ·simp[b,H,e]
 let both (u:V) (v):=b false u v∪b true u v
 have cap u v:#(both u v)<=κ/\both u v⊆Z:=
  ⟨CF m (bounds false u v).1 (bounds true u v).1,uS (bounds false u v).2 (bounds true u v).2⟩
 let C (u v:V):=(L.Fn u∪both u none)∪both u (some v);have⟨β,lt,inC,X,o,size,inside,CT,D,ear,g⟩:=L.DS m J q a club Z k small w Bs l aux C
  (λu v=>CF m (CF m ((cardCount.2 (L.KR u)).trans m)
   (cap u none).1) (cap u (some v)).1)
  (λu y v _=>uS (uS (n u y) (cap u none).2) (cap u (some v)).2)
 refine⟨β,lt,inC,X,o,size,inside,CT,D,ear,λx hx z A=>g x hx x hx (oIl (oIl A)),?_⟩
 intro color u y v E;have h:=r color u v ⟨⟨(inside y.1).1,y.2⟩,λz A=>(inside (E z A)).1⟩;refine⟨H color u v,h.1,h.2.1,?_,h.2.2.2⟩;intro p F z A;have mem:z∈b color u v:=sUn.2 ⟨⟨p,F⟩,A⟩;have take:z∈both u v:=by cases color with
  | false=>exact oIl mem
  | true=>exact oIr mem
 cases v with
 | none=>exact g u y.1 u y.1 (oIl (oIr take))
 | some t=>exact g u y.1 t (E t rfl) (oIr take)
end Ladder
namespace FWp
open Set
variable (W:FWp G) (X:sT V)
structure Hole where
 idx:W.Ix
 lo:ℕ
 hi:ℕ
 order:lo<=hi
 bound:hi<=(W.px idx).length
 left:lo=0\/(W.px idx).getVert lo∈X
 right:hi=(W.px idx).length\/(W.px idx).getVert hi∈X
 clear:∀k,lo< k->k< hi->(W.px idx).getVert k∉X
 outside:∃k,lo<=k/\k<=hi/\(W.px idx).getVert k∉X
variable {W X}
private def Hole.walk (r:W.Hole X):=((W.px r.idx).drop r.lo).take (r.hi-r.lo)
lemma Hole.locate (r:W.Hole X) {x} (mem:x∈wS r.walk):
  ∃k,r.lo<=k/\k<=r.hi/\W.Ay r.idx k x:=by
 have⟨n,c,eq⟩:=atElem.mp mem;have le:=r.order;have d:=r.bound;have b:r.walk.length=r.hi-r.lo:=by
  simp only[walk,tL,dL];omega
 have e:n<=r.hi-r.lo:=by rw[wLen,b] at c;omega
 have a:r.walk.getVert n=(W.px r.idx).getVert (r.lo+n):=by
  simp only[walk,tG,dG,mER e]
 refine⟨r.lo+n,by omega,by omega,?_⟩
 exact((W.px r.idx).gp (by omega)).symm.trans
  (cArg some (a.symm.trans ((r.walk.support_getElem_eq_getVert c).symm.trans eq)))
lemma Hole.shared (r s:W.Hole X) (idx:r.idx=s.idx) {k:ℕ}
  (lt:r.lo< s.lo) (a:k<=r.hi) (b:s.lo<=k):
  k=s.lo/\(W.px s.idx).getVert k∈X:=by
 have c:=s.left.rl (by omega)
 have sep:=leNotGt λgt=>r.clear s.lo lt gt (idx.symm▸c)
 exact⟨by omega,(show s.lo=k by omega)▸c⟩
private def Hole.tag (r:W.Hole X):G →g G.comap (fst:V × Bool->V):=by
 exact⟨λx=>(x,decide (x∈X/\x=(W.px r.idx).getVert r.lo)),λh=>h⟩
lemma Hole.Hy (r s:W.Hole X) (idx:r.idx=s.idx) {k x}
  (p:W.Ay r.idx k x) (lt:r.lo< s.lo) (a:k<=r.hi) (b:s.lo<=k):
  r.tag x≠s.tag x:=by
 have⟨eq,q⟩:=r.shared s idx lt a b;have l:=r.bound;have f:=soInj
  (((W.px r.idx).gp (by omega)).trans p)
 have AF:x=(W.px s.idx).getVert s.lo:=by rw[←f,idx,eq]
 have o:=r.order;have g:x≠(W.px r.idx).getVert r.lo:=by
  intro e;have d:=(W.Ck (e▸p) (((W.px r.idx).gp (n:=r.lo) (by omega)).symm)).2;omega
 intro d;have c:=cArg Prod.snd d;have inside:=(idx▸f)▸q;change decide (x∈X/\x=(W.px r.idx).getVert r.lo) =
  decide (x∈X/\x=(W.px s.idx).getVert s.lo) at c
 grind (splits := 3)
def Cw (W:FWp G) (X:sT V):
  FWp (G.comap (fst:V × Bool->V)) where
 Ix:=W.Hole X
 sx r:=r.tag ((W.px r.idx).getVert r.lo)
 AF r:=r.tag (((W.px r.idx).drop r.lo).getVert (r.hi-r.lo))
 px r:=r.walk.map r.tag
 CH r:=(((W.CH r.idx).drop _).take _).map (λ_ _ e=>cArg fst e)
 Aj:=by
  intro r s ne;apply dr;intro z c b;change z∈wS (r.walk.map r.tag) at c;change z∈wS (s.walk.map s.tag) at b;rw[wMap,lMp] at c b;obtain⟨x,i,rfl⟩:=c;have⟨v,j,a⟩:=b;obtain rfl:v=x:=cArg fst a;have⟨k,h,g,p⟩:=r.locate i;have⟨m,f,d,q⟩:=s.locate j;obtain⟨idx,rfl⟩:=W.Ck p q;rcases lT' r.lo s.lo with lt|eq|gt
  ·exact r.Hy s idx p lt g f a.symm
  ·exact ne ((by
    have e (a b:W.Hole X) (i:a.idx=b.idx) (l:a.lo=b.lo) (h:a.hi< b.hi):False:=by
     have bound:=b.bound;rcases a.right with endAt|hit
     ·rw[i] at endAt;omega
     ·by_cases d:b.lo< a.hi
      ·exact b.clear a.hi d h (i▸hit)
      ·have⟨k,g,f,c⟩:=a.outside;exact c ((show a.hi=k by omega)▸hit)
    have hi:=lA (leNotGt (e s r idx.symm eq.symm)) (leNotGt (e r s idx eq));cases r;cases s;simp_all))
  ·exact s.Hy r idx.symm q gt d h a
lemma fractured_projection (W:FWp G) (X:sT V) (r:W.Hole X):
  (wS ((W.Cw X).px r)).map fst=wS r.walk:=by
 change (wS (r.walk.map r.tag)).map fst=_;rw[wMap,mM];change (wS r.walk).map id=_;exact mI' _
end FWp
namespace FWp
variable {W:FWp G}{X:sT V}
lemma Hole.cover {i:W.Ix}{k:ℕ} (live:k< (W.px i).length)
  (outside:(W.px i).getVert k∉X\/(W.px i).getVert (k+1)∉X):
  ∃r:W.Hole X,r.idx=i/\r.lo<=k/\k< r.hi:=by
 let left (t:ℕ):=t=0\/(W.px i).getVert t∈X;let lo:=Nat.findGreatest left k;have le:lo<=k:=Nat.findGreatest_le k;have b:left lo:=Nat.findGreatest_spec (m:=0) (jbr k) (oIl rfl:left 0);let right (t:ℕ):=t=(W.px i).length\/(W.px i).getVert t∈X;have last:k< (W.px i).length/\right (W.px i).length:=⟨live,oIl rfl⟩;have e:∃t,k< t/\right t:=⟨_,last⟩;let hi:=Nat.find e;have a:k< hi/\right hi:=fS e;refine⟨⟨i,lo,hi,le.trans a.1.le,fM e last,b,a.2,?_,?_⟩,rfl,le,a.1⟩
 ·intro t lt c d;by_cases prev:t<=k
  ·exact Nat.findGreatest_is_greatest lt prev (oIr d)
  ·exact fM' e c ⟨Nat.lt_of_not_ge prev,oIr d⟩
 grind (splits := 3)
lemma Hole.Kk (r:W.Hole X) {k} (lo:r.lo<=k) (hi:k< r.hi):
  (W.px r.idx).getVert k∉X\/(W.px r.idx).getVert (k+1)∉X:=by
 by_contra! h
 have a:=lo.eq_of_not_lt (λlt=>r.clear k lt hi h.1)
 have b:k+1=r.hi:=by
  by_contra ne
  exact r.clear _ (by omega) (by omega) h.2
 have⟨j,e,d,c⟩:=r.outside;grind (splits := 3)
lemma Hole.singleton {i:W.Ix} (b:(W.px i).length=0) (a:W.sx i∉X):
  ∃r:W.Hole X,r.idx=i/\r.lo=0/\r.hi=0:=
 ⟨⟨i,0,0,lR,jbr _,oIl rfl,oIl b.symm,
  λk _ h=>(jbp k h).elim,⟨0,lR,lR,by simpa using a⟩⟩,rfl,rfl,rfl⟩
lemma Hole.length (r:W.Hole X):((W.Cw X).px r).length=r.hi-r.lo:=by
 change (r.walk.map r.tag).length=_;rw[Walk.length_map];simp only[walk,tL,dL];exact Nat.min_eq_left (Nat.sub_le_sub_right r.bound _)
lemma Hole.Ba (r:W.Hole X) {j} (bound:j<=r.hi-r.lo):
  (((W.Cw X).px r).getVert j).1=(W.px r.idx).getVert (r.lo+j):=by
 change ((r.walk.map r.tag).getVert j).1=_;rw[Walk.getVert_map];change r.walk.getVert j=_;simp only[walk,tG,dG,mER bound]
lemma fractured_edge_iff {x y:V}:
  (∃a b:Bool,(W.Cw X).edge (x,a) (y,b))↔
   W.edge x y/\(x∉X\/y∉X):=by
 constructor
 ·rintro⟨a,b,e⟩;have⟨r,j,h,src,c⟩:=Dp.1 e;change W.Hole X at r;rw[r.length] at h;have le:=r.order;have bound:=r.bound;have u:=(r.Ba h.le).symm.trans (cArg fst src);have v:=(r.Ba h).symm.trans (cArg fst c);refine⟨Dp.2 ⟨r.idx,r.lo+j,by omega,u,v⟩,?_⟩
  simpa only[jbj,u,v] using r.Kk (k:=r.lo+j) (Nat.le_add_right ..) (by omega)
 ·rintro⟨e,d⟩;obtain⟨i,k,h,rfl,rfl⟩:=Dp.1 e;have⟨r,eq,lo,hi⟩:=Hole.cover h d;let j:=k-r.lo;have f:j< ((W.Cw X).px r).length:=by rw[r.length];dsimp[j];omega
  have g:(W.Cw X).edge (((W.Cw X).px r).getVert j) (((W.Cw X).px r).getVert (j+1)):=Dp.2 ⟨r,j,f,rfl,rfl⟩;have src:=r.Ba (j:=j) (r.length▸f).le;have c:=r.Ba (j:=j+1) (r.length▸f);have s:r.lo+j=k:=jbl lo;grind (splits := 3)
end FWp
namespace DG
open Set

def Ex (D:DG V) (b:sT V) (keep add a:Bo V):
  DG V:=
 ⟨b,λx y=>(D.edge x y/\keep x y)\/add x y\/a x y,
  λx y=>(D.edge x y/\keep x y/\D.BL x y)\/add x y⟩
lemma taggedSplice_real {D:DG V}{verts keep add bridge real}{x y:V}
  (b:add<=real):
  ((D.Ex verts keep add bridge).Bh real).edge x y↔
   ((D.Bh real).edge x y/\keep x y)\/add x y:=by
 constructor
 ·rintro⟨_,⟨old,k,mark⟩|a,r⟩
  ·exact oIl ⟨⟨old,mark,r⟩,k⟩
  ·exact oIr a
 ·rintro(⟨⟨e,m,r⟩,k⟩|a)
  ·exact⟨oIl ⟨e,k⟩,oIl ⟨e,k,m⟩,r⟩
  ·exact⟨oIr (oIl a),oIr a,b _ _ a⟩
lemma taggedSplice_ambient {D:DG V}{verts keep add bridge real zcm}
  (d:∀{x y},D.edge x y->(D.BL x y->real x y)/\(¬D.BL x y->zcm x y))
  (c:add<=real) (f:bridge<=zcm) {x y}
  (e:(D.Ex verts keep add bridge).edge x y):
  ((D.Ex verts keep add bridge).BL x y->real x y)/\(¬(D.Ex verts keep add bridge).BL x y->zcm x y):=by
 refine⟨λh=>?_,λno=>?_⟩
 ·rcases h with⟨edge,_,tag⟩|a
  ·exact(d edge).1 tag
  ·exact c _ _ a
 ·rcases e with⟨edge,k⟩|a|b
  ·exact(d edge).2 (λm=>no (oIl ⟨edge,k,m⟩))
  ·exact(no (oIr a)).elim
  ·exact f _ _ b
end DG
namespace FWp
open Set
variable {Z Y:FWp G}{u:V}
  (r:ℕ->BS Z Y u)
def Raised (j:ℕ):=∃i,(r j).top i< (r (j+1)).top i
lemma Kb (n:ℕ):
  ∃m,∃b:Fin (m+1) ↪o ℕ,b 0=0/\b (las m) = n/\∀k,k∈ran b↔k=0\/k=n\/∃j< n,k=j+1/\Raised r j:=by
 let cuts:=(ran'' (n+1)).filter λk=>k=0\/k=n\/Raised r (k-1)
 have zero:0∈cuts:=jag.2 ⟨jal.2 (by omega),oIl rfl⟩
 have c:n∈cuts:=jag.2 ⟨jal.2 (by omega),oIr (oIl rfl)⟩
 have f:=Finset.card_pos.2 ⟨0,zero⟩;let m:=cuts.card-1;have size:cuts.card=m+1:=by dsimp[m];omega
 let b:=cuts.orderEmbOfFin size;have a (k:ℕ):k∈ran b↔k∈cuts:=by
  constructor
  ·rintro⟨i,rfl⟩;exact(cuts.orderIsoOfFin size i).2
  ·intro h;exact⟨_,cArg val ((cuts.orderIsoOfFin size).apply_symm_apply ⟨k,h⟩)⟩
 have⟨i,eq⟩:=(a 0).2 zero;have lo:=jbm ((b.monotone (Fin.zero_le i)).trans_eq eq);have⟨j,eq⟩:=(a n).2 c;have d:=jal.1 (jag.1 ((a _).1 ⟨las m,rfl⟩)).1;have hi:=lA (by omega) (eq.ge.trans (b.monotone (lL' j)))
 refine⟨m,b,lo,hi,λk=>(a k).trans ?_⟩
 rw[jag,jal];constructor
 ·rintro⟨h,z|e|jump⟩
  ·exact oIl z
  ·exact oIr (oIl e)
  ·grind
 ·grind (splits := 3)
lemma Hx {j} (step:(r j).Step (r (j+1))) (a:¬Raised r j):
  Z.edge (r j).Aa (r (j+1)).Aa:=by
 obtain⟨w,e,_,⟨Aa,_,_⟩|⟨i,_,_,lt,_,eq,_⟩⟩:=step
 ·exact Aa.symm▸e
 ·exact(a ⟨i,eq▸lt⟩).elim
lemma Ku {a b:ℕ} (lt:a< b)
  (steps:∀j,a<=j->j< b->(r j).Step (r (j+1)))
  (f:∀j,a<=j->j+1< b->¬Raised r j) {w:V}
  (last:Z.edge (r (b-1)).Aa w):
  ∃p:wk G (r a).Aa w,
   wS p=jbi (λj:Fin (b-a+1)=>if j.1< b-a then (r (a+j.1)).Aa else w)/\∃i,lIf (wS p) (wS (Z.px i)):=by
 let v (j:ℕ):=if j< b-a then (r (a+j)).Aa else w;have chain (j) (e:j< b-a):Z.edge (v j) (v (j+1)):=by
  by_cases before:j+1< b-a
  ·grind [Hx]
  ·grind
 have⟨p,c,d⟩:=AB.Hm v (by omega) chain
 have sx:v 0=(r a).Aa:=by simp[v,sPOL lt]
 have AF:v (b-a) = w:=by simp[v]
 exact⟨p.copy sx AF,(wCopy ..).trans c,
  by simpa only[wCopy] using d⟩
lemma KE {j} (s:(r j).Step (r (j+1))) (d:Raised r j) {w}
  (g:Z.edge (r j).Aa w):
  ∃i,(r j).top i< (r (j+1)).top i/\∃p:wk G (r (j+1)).Aa w,
    wS p=jbi (λk:Fin ((r (j+1)).top i - (r j).top i + 1)=>
     (Y.px i).getVert ((r j).top i + k.1))/\lIf (wS p) (wS (Y.px i)):=by
 obtain⟨v,e,_,⟨_,eq,_⟩|⟨i,k,atV,lt,Aa,eq,_⟩⟩:=s
 ·have⟨i,hi⟩:=d;exact(lt_irrefl _ (eq▸hi)).elim
 ·rw[(EM e g)] at atV;have valid:=(jav.mp atV).1;rw[wLen] at valid;let a:=(r j).top i;let f (t:ℕ):=(Y.px i).getVert (a+t);have⟨p,b,_,_⟩:=AB.Hm f (by omega) (λ(t) (h:t< k-a)=>Dp.mpr ⟨i,a+t,by omega,rfl,rfl⟩)
  refine⟨i,eq▸lt,p.copy (by
   rw[Aa];exact soInj (((Y.px i).gp (by omega)).trans
    (by simpa only[a,Nat.add_zero,Ay] using(r j).position i))) (by
   change (Y.px i).getVert (a+(k-a)) = w;rw[jbl lt.le];exact soInj (((Y.px i).gp (by omega)).trans atV)),?_,?_⟩
  ·rw[wCopy,b];subst k;rfl
  ·rw[wCopy,b];apply jax.mpr;refine⟨a,by simp;omega,?_⟩
   intro n m;have bound:n< k-a+1:=by simpa using m
   simpa only[List.getElem_ofFn,jbk n a] using
    ((Y.px i).gp (by omega)).symm
abbrev He (n a c:ℕ) (w:V):Prop:=
 ∃p:wk G (r a).Aa w,
     (∃z,lIf (wS p) (wS (Z.px z)))/\(wS p)=jbi (λk:Fin (c-a+1)=>if k.1< c-a then (r (a+k.1)).Aa else w)/\
     ((c=n/\w=(r c).Aa)\/(c< n/\∃i,(r (c-1)).top i< (r c).top i/\∃q:wk G (r c).Aa w,lIf (wS q) (wS (Y.px i))/\
       (wS q)=jbi (λk:Fin ((r c).top i - (r (c-1)).top i + 1)=>
        (Y.px i).getVert ((r (c-1)).top i + k.1))))
lemma certifiedBlocks {n:ℕ} (steps:FWp.Bt.Run r n) (B:(r n).Aa∉Y.vx):
  ∃m,∃b:Fin (m+1) ↪o ℕ,b 0=0/\b (las m) = n/\(∀k,k∈ran b↔k=0\/k=n\/∃j< n,k=j+1/\Raised r j)/\∀t:Fin m,let a:=b t.castSucc;let c:=b t.succ
    (∀j,a<=j->j+1< c->¬Raised r j)/\∃w,Z.edge (r (c-1)).Aa w/\He r n a c w:=by
 have⟨m,b,lo,hi,cuts⟩:=Kb r n;refine⟨m,b,lo,hi,cuts,?_⟩;intro t;dsimp only
 let a:=b t.castSucc;let c:=b t.succ;have G:a< c:=b.strictMono Fin.castSucc_lt_succ;have D:c<=n:=(b.monotone (lL' _)).trans_eq hi;have d (j) (H:a<=j) (F:j+1< c):¬Raised r j:=by
  intro h;have⟨v,eq⟩:=(cuts (j+1)).2 (oIr (oIr ⟨j,by omega,rfl,h⟩))
  have l:t.castSucc< v:=b.lt_iff_lt.1 (eq▸(by omega:a< j+1))
  have k:=b.lt_iff_lt.1 (eq▸F);grind (splits := 3)
 have C:=steps (c-1) (by omega)
 have⟨w,e,_⟩:=steps (c-1) (by omega)
 have⟨p,x,A⟩:=Ku r G (λj _ hj=>steps j (hj.trans_le D)) d e
 refine⟨d,w,e,p,A,x,?_⟩;have pred:c-1+1=c:=by omega
 by_cases g:c=n
 ·left
  refine⟨g,?_⟩;obtain⟨v,f,_,⟨Aa,_,_⟩|⟨i,_,_,_,Aa,_,_⟩⟩:=C
  ·grind
  ·rw[pred,g] at Aa;exact(B ⟨i,Aa▸jbd ((r (n-1)).position i)⟩).elim
 ·right
  have u:=KE r C (by
   rcases(cuts c).1 ⟨_,rfl⟩ with z|h|⟨j,_,eq,raised⟩
   ·omega
   ·contradiction
   ·simpa[eq] using raised) e;rw[pred] at u;have⟨i,lt,q,s,inf⟩:=u;exact⟨ltOfNe D g,i,lt,q,inf,s⟩
end FWp
namespace FWp
open Set
variable {Z Y:FWp G}{u:V}
  {r:ℕ->BS Z Y u} {n:ℕ}
def Fd (r:ℕ->BS Z Y u) (a b:ℕ) (w:V):=
 jbi (λk:Fin (b-a+1)=>if k.1< b-a then (r (a+k.1)).Aa else w)
lemma Hh {a b:ℕ}{w x:V} (h:x∈Fd r a b w):
  (∃k,a<=k/\k< b/\(r k).Aa=x)\/w=x:=by
 have⟨k,eq⟩:=List.mem_ofFn.1 h;by_cases before:k.1< b-a
 ·grind
 ·grind
lemma BS.forward_overlap (steps:FWp.Bt.Run r n) (sx:u∈ran Z.sx)
  (g:ran Y.sx⊆ran Z.sx) {a b c d:ℕ} (q:a< b) (p:b<=c)
  (o:c< d) (m:d<=n) {v w x:V} (left:Z.edge (r (b-1)).Aa v)
  (right:Z.edge (r (d-1)).Aa w)
  (l:∀j,c<=j->j+1< d->¬Raised r j)
  (h:x∈Fd r a b v) (k:x∈Fd r c d w):
  x=v/\x=(r c).Aa:=by
 rcases Hh h with⟨i,_,ib,ei⟩|lv <;>
  rcases Hh k with⟨j,cj,jd,ej⟩|rw'
 ·exact(At steps (by omega) (by omega) (ei.trans ej.symm)).elim
 ·subst x;have⟨_,_,used,_⟩:=steps i (by omega)
  exact((r (d-1)).Fj (jbt.2 sx) g right (oIr (oIr (rw'.symm▸Bt.EQ steps (by omega) (by omega) (used▸mI ..))))).elim
 ·refine⟨lv.symm,?_⟩;by_cases eq:j=c
  ·exact eq▸ej.symm
  ·have f:=Hx r (steps (j-1) (by omega)) (l (j-1) (by omega) (by omega))
   rw[show j-1+1=j by omega,ej,←lv] at f
   exact(At steps (by omega) (by omega) (Fg left f)).elim
 ·exact(At steps (by omega) (by omega) (Fg left (rw'.trans lv.symm ▸right))).elim
lemma BS.forward_interior (steps:FWp.Bt.Run r n)
  (sx:u∈ran Z.sx) (m:ran Y.sx⊆ran Z.sx)
  (zero:∀i,(r 0).top i=0) {a j} (t:a<=j) (live:j< n)
  (c:∀s,a<=s->s<=j->¬Raised r s)
  {i k} (f:Y.Ay i k (r (j+1)).Aa):
  ∃l< a,(r l).top i< k/\k< (r (l+1)).top i/\∀b< n,(r b).top i<=k->k<=(r (b+1)).top i->b=l:=by
 obtain⟨w,e,_,⟨Aa,_,pass⟩|⟨s,_,_,lt,_,eq,_⟩⟩:=steps j live
 ·rw[Aa] at f;have⟨l,o,lo,hi⟩:=Ka sx m (λs hs=>steps s (hs.trans live)) zero e f (pass i k f).le
  refine⟨l,ltNotGe λal=>c l al o.le ⟨i,lo.trans hi⟩,lo,hi,?_⟩;intro b q h g;rcases lT' b l with lt|eq|gt
  ·exact(lo.not_ge (g.trans (top_le steps lt (o.trans live).le i))).elim
  ·exact eq
  ·exact(hi.not_ge ((top_le steps gt q.le i).trans h)).elim
 ·exact(c j t lR ⟨s,eq▸lt⟩).elim
lemma BS.forward_end_meeting (steps:FWp.Bt.Run r n)
  {i:Y.Ix} {j b k} (d:j< n) (e:b< n)
  (c:(r j).top i< k) (a:(r (j+1)).top i=k)
  (left:(r b).top i<=k) (right:k<=(r (b+1)).top i):
  b=j\/(j< b/\k=(r b).top i):=by
 rcases lT' b j with lt|eq|gt
 ·exact(c.not_ge (right.trans (top_le steps lt d.le i))).elim
 ·exact oIl eq
 ·exact oIr ⟨gt,lA (a▸top_le steps gt e.le i) left⟩
lemma BS.forward_start_meeting (steps:FWp.Bt.Run r n)
  {i:Y.Ix} {j b k} (d:j< n) (e:b< n)
  (c:(r j).top i=k) (a:k< (r (j+1)).top i)
  (left:(r b).top i<=k) (right:k<=(r (b+1)).top i):
  b=j\/(b< j/\k=(r (b+1)).top i):=by
 rcases lT' b j with lt|eq|gt
 ·exact oIr ⟨lt,lA right ((top_le steps lt d.le i).trans_eq c)⟩
 ·exact oIl eq
 ·exact(a.not_ge ((top_le steps gt e.le i).trans left)).elim
end FWp
namespace AB
open Set
variable {W Y:FWp G}
def Ee (Q:AB W Y) {m:ℕ} (size:Q.size=some m) (k:ℕ)
  (bound:k<=m) (a:∀j,k=j+1->Q.back j=false->Q.Ba (j+1)∉Y.vx):
  AB W Y:=by
 have live {j} (lt:∀s,some k=some s->j< s):Q.liveAt j:=by
  grind (splits := 4)
 exact { Q with
  size:=some k
  nt:=λj h=>Q.nt j (live h)
  alt:=λj h=>Q.alt j (live h)
  ff:=λj h=>Q.ff j (live h)
  rf:=λj h=>Q.rf j (live h)
  first:=λh=>Q.first (live h)
  last:=λj eq=>a j (soInj eq)
  ov:=λi j hi hj=>Q.ov i j (live hi) (live hj)
  cross:=λf r hf hr=>Q.cross f r (live hf) (live hr) }
lemma prefixSafe_of_reverse_cuts (Q:AB W Y) {m:ℕ}
  (size:Q.size=some m) (c:NE Q.AP)
  (cuts:∀j (lt:j< m) (back:Q.back j=true),
   NE (Q.Ee size _ lt (λi eq h=>by
    obtain rfl:=Nat.succ.inj eq;simp[back] at h)).AP):Q.DB m:=by
 intro j f;by_cases b:m<=j+2
 ·exact⟨Q,m,f,b,lR,size,λ_ _=>⟨rfl,rfl⟩,c⟩
 have a (i:ℕ) (hi:i< m) (lo:j<=i) (d:i<=j+1) (back:Q.back i=true):
   ∃(R:AB W Y) (k:ℕ),j< k/\k<=j+2/\k<=m/\R.size=some k/\R.Eu Q k/\NE R.AP:=by
  exact⟨(Q.Ee size _ hi (λj eq h=>by
   obtain rfl:=Nat.succ.inj eq;simp[back] at h)),i+1,by omega,by omega,hi,rfl,λ_ _=>⟨rfl,rfl⟩,cuts i hi back⟩
 cases h:Q.back j with
 | true=>exact a j f lR (lS _) h
 | false=>
  have alt:=Q.alt j (λk eq=>by obtain rfl:=soInj (size.symm.trans eq);omega)
  exact a _ (by omega) (lS _) lR (by cases e:Q.back (j+1)<;>simp_all)
end AB
namespace FWp
open Set
variable {W Y:FWp G}{X:sT V}
lemma Hole.Kp (r:W.Hole X):
  ((W.px r.idx).drop r.lo).getVert (r.hi-r.lo) = (W.px r.idx).getVert r.hi:=by
 rw[dG,jbl r.order]
lemma Ff (r:W.Hole X):
  (W.Cw X).AF r=((W.px r.idx).getVert r.hi,false):=by
 change r.tag _=_;rw[r.Kp];apply Prod.ext
 ·rfl
 change decide (_/\_) = false;apply dEF;rintro⟨hit,eq⟩;have a {k} (d:k<=(W.px r.idx).length):=
  ((W.px r.idx).gp d).symm
 have c:=(W.Ck (a r.bound) (eq▸a (r.order.trans r.bound))).2;have⟨k,lo,hi,b⟩:=r.outside;exact b ((show r.hi=k by omega)▸hit)
lemma fractured_start_outside {s:V × Bool} (h:s∈ran (W.Cw X).sx)
  (a:s.1∉X):s.1∈ran W.sx/\s.2=false:=by
 obtain⟨r,rfl⟩:=h;change (W.px r.idx).getVert r.lo∉X at a;exact⟨⟨r.idx,by change _=(W.px r.idx).getVert r.lo;simp[r.left.rr a]⟩,
  dEF (λh=>a h.1)⟩
lemma fractured_finish_outside {s:V × Bool} (h:s∈ran (W.Cw X).AF)
  (a:s.1∉X):s.1∈ran W.AF:=by
 obtain⟨r,rfl⟩:=h;rw[Ff (W:=W) (X:=X) r] at a ⊢;exact⟨r.idx,by simp[r.right.rr a]⟩
lemma fractured_has_start {x:V} (s:x∈ran W.sx) (b:x∉X):
  (x,false)∈ran (W.Cw X).sx:=by
 obtain⟨i,rfl⟩:=s;have a:∃r:W.Hole X,r.idx=i/\r.lo=0:=by
  by_cases c:(W.px i).length=0
  ·have⟨r,eq,lo,_⟩:=Hole.singleton c b;exact⟨r,eq,lo⟩
  ·have⟨r,eq,lo,_⟩:=Hole.cover (k:=0) (jbq c)
     (oIl (by simpa using b):(W.px i).getVert 0∉X\/_)
   exact⟨r,eq,jbm lo⟩
 have⟨r,eq,lo⟩:=a;refine⟨r,?_⟩;change (_,decide (_/\_)) = _;simp[lo,eq,b]
def Hu (G:UG V):G →g G.comap (fst:V × Bool->V):=
 ⟨λx=>(x,false),λh=>h⟩
def sheet (Y:FWp G):FWp (G.comap (fst:V × Bool->V)) where
 Ix:=Y.Ix
 sx i:=(Y.sx i,false)
 AF i:=(Y.AF i,false)
 px i:=(Y.px i).map (Hu G)
 CH i:=(Y.CH i).map (λ_ _ e=>cArg fst e)
 Aj:=by
  intro i j ne;apply dr;intro v h k;change v∈wS ((Y.px i).map _) at h;change v∈wS ((Y.px j).map _) at k;rw[wMap,lMp] at h k;obtain⟨x,h,rfl⟩:=h;obtain⟨z,k,eq⟩:=k;obtain rfl:z=x:=cArg fst eq;exact dm (Y.Aj ne) h k
lemma Hw {x:V × Bool}{i:Y.Ix} (h:x∈wS (Y.sheet.px i)):
  x.1∈wS (Y.px i)/\x.2=false:=by
 change x∈wS ((Y.px i).map _) at h;rw[wMap,lMp] at h;obtain⟨v,h,rfl⟩:=h;exact⟨h,rfl⟩
lemma fractured_compatible {T:sT V}
  (f:ran Y.sx⊆A) (c:A \X⊆ran W.sx)
  (b:ran W.sx⊆X∪A) (d:ran W.AF⊆X∪T)
  (first:∀i,∀x∈wS (Y.px i),x∈A->x=Y.sx i)
  (last:∀i,∀x∈wS (Y.px i),x∈T->x=Y.AF i):
  let Z:=W.Cw X;let R:=(Y.away X).sheet
  ran R.sx⊆ran Z.sx/\Dj (ran Z.sx \ran R.sx) R.vx/\Z.TC R:=by
 dsimp only
 constructor
 ·rintro _ ⟨i,rfl⟩;have a:=i.2 _ (Y.px i.1).sm;exact fractured_has_start (c ⟨f ⟨i.1,rfl⟩,a⟩) a
 constructor
 ·apply dr;rintro x ⟨src,ne⟩ ⟨i,h⟩;have⟨mem,tag⟩:=Hw h;have a:=i.2 x.1 mem;exact ne ⟨i,Prod.ext (first i.1 _ mem ((b (fractured_start_outside src a).1).rl a)).symm tag.symm⟩
 ·rintro x fin ⟨i,h⟩;have⟨mem,tag⟩:=Hw h;have a:=i.2 x.1 mem;exact⟨i,Prod.ext (last i.1 _ mem ((d (fractured_finish_outside fin a)).rl a)).symm tag.symm⟩
end FWp
namespace FWp
open Set
variable (W:FWp G)
def Ej:DG V:=⟨W.vx,W.edge,λ_ _=>True⟩
lemma Kj:W.Ej.Au:=by
 refine⟨?_,λe f=>EM e f,λe f=>Fg e f,?_⟩
 ·intro x y e;have⟨i,h,k⟩:=W.GB e;exact⟨⟨i,h⟩,⟨i,k⟩⟩
 ·apply wellFounded_iff_isEmpty_descending_chain.2;exact⟨λ⟨p,h⟩=>Jv W p h⟩
lemma Kh:W.Ej.ia=ran W.sx:=by
 ext x;rw[EO];change (_/\∀y,¬W.edge y x)↔(_/\¬∃y,W.edge y x);simp only[not_exists,Ej]
lemma Ki:W.Ej.tm=ran W.AF:=by
 ext x;rw[FN];change (_/\∀y,¬W.edge x y)↔(_/\¬∃y,W.edge x y);simp only[not_exists,Ej]
end FWp
namespace Ladder
open Set Cardinal
variable {I:Type}[LinOrd I]{y:I->V}
  (L:Ladder G A B y)
def FJ (i:I):FWp G:=
 ⟨L.T i,L.s i,val,L.p i,L.simple i,L.Ae i⟩
lemma initialBlueprint [OrderBot I] (free:FW G A B) (S Z:sT V)
  (src:S⊆A) (inside:∀a∈S,L.track a⊆Z)
  (e n c:Bo V) (d:(L.FJ ⊥).edge<=e)
  (b:sT V) (κ:Bl) (size:#S<=κ):
  ∃D:DG V,D.ia=S/\D.tm⊆L.T ⊥/\(∀x y,D.edge x y->D.BL x y)/\(∀x∈B,∀y,¬D.edge x y)/\D.DD L.trackDiagram e n c A B (L.T ⊥) Z b G κ:=by
 let W:=(L.FJ ⊥).subfamily {t|L.s ⊥ t∈S};have starts:W.Ej.ia=S:=by
  rw[W.Kh];ext x;constructor
  ·rintro⟨i,rfl⟩;exact i.2
  ·intro h;have⟨t,eq⟩:=L.EB free (src h);exact⟨⟨t,show L.s ⊥ t∈S from eq.symm▸h⟩,eq⟩
 have CT:W.Ej.tm⊆L.T ⊥:=by
  rw[W.Ki];rintro _ ⟨i,rfl⟩;exact i.1.2
 refine⟨W.Ej,starts,CT,λ_ _ _=>trivial,(by
  rintro x hb y ⟨t,h⟩;have de:=L.edgeBelow t.1
   (show ⟨(x,y),aOIS h⟩ ∈(L.p ⊥ t.1).darts from Walk.mf.2 h) (L.BJ ⊥ t.1 (h.subset (show y∈[x,y] by simp)))
  have⟨b,m,top⟩:=de.1 x hb .nil;exact de.2 (lSg.1 m▸top)),W.Kj,?_,?_,?_,?_,starts▸size,?_,CT.trans sR⟩
 ·rintro x z ⟨t,h⟩;exact⟨λ_=>d _ _ ⟨t.1,h⟩,λno=>(no trivial).elim⟩
 ·rintro z ⟨t,h⟩;exact L.BJ ⊥ t.1 h
 ·intro x u;by_cases f:x∈S
  ·exact oIl (starts▸f)
  right
  have⟨t,eq⟩:=L.EB free u;have m:x∈L.track x:=⟨⊥,t,eq,eq▸(L.p ⊥ t).sm⟩;refine⟨⟨sUn.2 ⟨x,m⟩,?_⟩,(L.EP m _).2 ⟨t,⟨⊥,t,eq,(L.p ⊥ t).em⟩,t.2⟩,?_⟩
  ·rintro z ⟨i,k,h⟩;exact FWp.Ew (Z:=L.FJ i) ⟨k,h⟩ ⟨k,jab λne=>dm (L.De ne) ⟨i,k,rfl,h.subset (by simp)⟩ m ⟩
  ·intro g;have⟨z,q,⟨i,h⟩⟩:=(L.EP m _).1 g;have j:z∈L.track (L.s ⊥ i.1):=⟨⊥,i.1,rfl,h⟩;have ne:L.s ⊥ i.1≠x:=λeq=>f (eq▸ i.2)
   exact dm (L.De ne) j q
 ·rintro z ⟨i,h⟩;exact inside _ i.2 ⟨⊥,i.1,rfl,h⟩
 ·intro r px;exact(W.GK r px).elim
end Ladder
namespace FWp
open Set
variable {Z Y:FWp G}{u:V}
  {r:ℕ->BS Z Y u}
lemma FQ {m:ℕ}{f:Fin (m+1)->V}{x y:V}:
  lIf [x,y] (jbi f)↔∃j:Fin m,f j.castSucc=x/\f j.succ=y:=by
 constructor
 ·intro e;have⟨k,b,a⟩:=jax.1 e;have bound:k< m:=by simp at b;omega
  refine⟨ ⟨k,bound⟩,?_,?_⟩
  ·have h:=a 0 (by simp)
   change (jbi f)[0+k]? = some x at h;rw[Nat.zero_add,List.getElem?_ofFn,dP (by omega)] at h
   exact soInj h
  ·have h:=a 1 (by simp)
   grind (splits := 3)
 ·rintro⟨j,rfl,rfl⟩;have h:j.1+1< (jbi f).length:=by simp
  have p:=AB.Ht h;have fst:(jbi f)[j.1] = f j.castSucc:=List.getElem_ofFn ..;grind (splits := 3)
lemma BS.block_departure {a b c} (steps:∀j< c,(r j).Step (r (j+1)))
  (e:b<=c) {w x y:V} (edge:lIf [x,y] (Fd r a b w)):
  x∈(r c).used:=by
 have⟨j,first,_⟩:=FQ.1 edge;have eq:(r (a+j.1)).Aa=x:=by simpa only[Fin.val_castSucc,if_pos j.isLt] using first
 have⟨_,_,used,_⟩:=steps (a+j.1) (by omega)
 apply Bt.EQ steps (i:=a+j.1+1) (j:=c) (by omega) lR
 rw[used,eq];exact mI ..
lemma BS.block_removed {i h:Y.Ix}{a b k:ℕ}
  (bound:b<=(Y.px i).length):
  (∃x y,Y.Ay h k x/\Y.Ay h (k+1) y/\lIf [x,y] (jbi (λj:Fin (b-a+1)=>(Y.px i).getVert (a+j.1))))↔
   i=h/\a<=k/\k< b:=by
 constructor
 ·rintro⟨x,y,ox,_,edge⟩;have⟨j,first,_⟩:=FQ.1 edge;have⟨eq,d⟩:=Y.Ck (((Y.px i).gp (show a+j.1<=(Y.px i).length by omega)).symm.trans
   (cArg some first)) ox;exact⟨eq,by omega,by omega⟩
 ·rintro⟨rfl,lo,hi⟩;refine⟨_,_,((Y.px i).gp (hi.le.trans bound)).symm,
   ((Y.px i).gp (hi.trans_le bound)).symm,FQ.2 ⟨(⟨k-a,by omega⟩),?_,?_⟩⟩
  ·exact cArg _ (jbl lo)
  ·grind
end FWp
namespace DG
open Set Relation
lemma taggedSplice_predecessors {D:DG V}{c:sT V}{b keep:Bo V}
  (W:FWp G) (e:W.edge<=b)
  (entry:∀i k,k< (W.px i).length->(W.px i).getVert (k+1)∈D.vx ->W.sx i∈A\/D.edge (W.sx i) ((W.px i).getVert (k+1))):
  PF b A D (D.Ex c keep W.edge (λ_ _=>False)):=by
 let E:=D.Ex c keep W.edge (λ_ _=>False)
 have d {x y} (h:W.edge x y):(E.Bh b).edge x y:=
  (taggedSplice_real e).2 (oIr h)
 have a (i:W.Ix) (k:ℕ) (lt:k< (W.px i).length):
   TransGen (E.Bh b).edge (W.sx i) ((W.px i).getVert (k+1)):=by
  induction k with
  | zero=>exact .single (d (FWp.Dp.2 ⟨i,0,lt,Walk.getVert_zero _,rfl⟩))
  | succ k ih=>exact(ih (by omega)).tail (d (FWp.Dp.2 ⟨i,k+1,lt,rfl,rfl⟩))
 intro y f x edge;rcases edge with h|new|bad
 ·exact oIl ⟨x,h.1,oIl (oIl h)⟩
 ·obtain⟨i,k,lt,_,rfl⟩:=FWp.Dp.1 new;rcases entry i k lt f with root|retained
  ·grind
  ·grind
 ·exact bad.elim
end DG
namespace FWp
open Set
variable {W:FWp G}{X:sT V}
lemma KW:Set.InjOn fst (ran (W.Cw X).AF):=by
 rintro _ ⟨r,rfl⟩ _ ⟨s,rfl⟩ h;rw[Ff (W:=W) (X:=X) r,Ff (W:=W) (X:=X) s] at h ⊢;exact Prod.ext h rfl
end FWp
namespace FWp
variable {W Y:FWp G}{X:sT V}
lemma Hv {s t:List (V × Bool)} (h:lIf s t):
  lIf (s.map fst) (t.map fst):=by
 grind (splits := 4)
lemma fractured_forward_fragment {s:List (V × Bool)}{r:W.Hole X}
  (h:lIf s (wS ((W.Cw X).px r))):
  lIf (s.map fst) (wS (W.px r.idx)):=by
 have inf:=Hv h;rw[fractured_projection W X r] at inf;apply inf.trans;rw[Hole.walk,sT',Walk.drop_support_eq_support_drop_min];exact(tP ..).isInfix.trans (List.drop_suffix ..).isInfix
end FWp
namespace FWp
open Set
variable {W:FWp G}{X:sT V}
lemma KV:Set.InjOn fst (ran (W.Cw X).sx):=by
 rintro _ ⟨r,rfl⟩ _ ⟨s,rfl⟩ same;change (W.px r.idx).getVert r.lo=(W.px s.idx).getVert s.lo at same;apply Prod.ext same;change decide (_/\_=_) = decide (_/\_=_);simp only[eq_self,and_true,same]
end FWp
namespace FWp
variable {Z Y:FWp G}{u:V}{r:ℕ->BS Z Y u}
lemma BS.reverse_block_union {n m:ℕ} (h:FWp.Bt.Run r n)
  (u:(r n).Aa∉Y.vx) (b:Fin (m+1) ↪o ℕ)
  (zero:b 0=0) (last:b (las m)=n)
  (p:∀j< n,Raised r j->j+1∈ran b)
  (a:∀t:Fin m,b t.succ< n->Y.Ix)
  (f:∀t l,(r (b t.succ-1)).top (a t l)< (r (b t.succ)).top (a t l))
  (d:Fin (m+1)) (i:Y.Ix) (k:ℕ):
  (∃t:Fin m,t.succ≤ d/\∃l:b t.succ< n,a t l=i/\(r (b t.succ-1)).top i≤ k/\k< (r (b t.succ)).top i)↔
  ∃j< b d,(r j).top i≤ k/\k< (r (j+1)).top i:=by
 constructor
 ·rintro⟨t,td,_,_,lo,hi⟩;have q:0< b t.succ:=zero▸b.strictMono (show (0:Fin (m+1))< t.succ by exact Nat.zero_lt_succ _)
  have le:=b.monotone td;exact⟨_,by omega,lo,by simpa only[subAdd q] using hi⟩
 ·rintro⟨j,jd,lo,hi⟩;have bound:=(b.monotone (lL' d)).trans_eq last;have v:j< n:=jd.trans_le bound;have⟨on,unique⟩:=(show (r (j+1)).Aa∈Y.vx/\∀h,(r j).top h< (r (j+1)).top h->h=i from by
   obtain⟨_,_,_,⟨_,eq,_⟩|⟨c,_,_,_,tip,_,other⟩⟩:=(h j v)
   ·grind
   ·have a {h} (lt:(r j).top h< (r (j+1)).top h):h=c:=by
     grind (splits := 4)
    exact⟨⟨c,tip▸jbd ((r j).position c)⟩,
     λ_ lt=>(a lt).trans (a (lo.trans_lt hi)).symm⟩);have e:j+1< n:=ltOfNe v (λeq=>u (eq▸on))
  have⟨s,es⟩:=p j v ⟨i,lo.trans_lt hi⟩;have w:s≠0:=λeq=>by rw[eq,zero] at es; omega
  obtain⟨t,rfl⟩:=eSEONZ w;have l:=es▸e;have g:b t.succ-1=j:=by omega
  have c:=f t l;rw[g,es] at c;exact⟨t,b.le_iff_le.1 (es▸jd),l,unique _ c,g▸lo,es▸hi⟩
end FWp
namespace FWp
private lemma weave {m:ℕ}
  (a:Fin (m+1)->V) (w:Fin m->V)
  (p:∀t,G.Walk (a t.castSucc) (w t)) (q:∀t,G.Walk (w t) (a t.succ)):
  ∃(v:ℕ->V) (l:∀j,G.Walk (v j) (v (j+1))),
   (∀t:Fin (m+1),v (2*t.1)=a t)/\∀t:Fin m,v (2*t.1+1)=w t/\(wS (l (2*t.1)))=wS (p t)/\(wS (l (2*t.1+1)))=wS (q t):=by
 let v (j:ℕ):=if h:_ then
  if j%2=0 then a ⟨j/2,by omega⟩ else w ⟨j/2,h⟩ else a (las m)
 have c (t:Fin (m+1)):v (2*t.1)=a t:=by
  by_cases h:t.1< m
  ·simp[v,h]
  ·grind
 have f (t):v (2*t.1+1)=w t:=by
  grind (splits := 4)
 have i (j:ℕ):∃l:G.Walk (v j) (v (j+1)),
   (∀t:Fin m,j=2*t.1->(wS l)=wS (p t))/\∀t:Fin m,j=2*t.1+1->(wS l)=wS (q t):=by
  by_cases e:∃t:Fin m,j=2*t.1
  ·obtain⟨t,rfl⟩:=e;refine⟨(p t).copy (c t.castSucc).symm (f t).symm,?_,?_⟩
   ·intro s eq;obtain rfl:s=t:=Fin.ext (by omega)
    simp
   ·intro s eq;omega
  by_cases o:∃t:Fin m,j=2*t.1+1
  ·obtain⟨t,rfl⟩:=o;have g:v (2*t.1+1+1)=a t.succ:=by
    rw[show 2*t.1+1+1=2*t.succ.1 by change _=2*(t.1+1); omega]
    exact c _
   refine⟨(q t).copy (f t).symm g.symm,?_,?_⟩
   ·intro s eq;omega
   ·intro s eq;obtain rfl:s=t:=Fin.ext (by omega)
    simp
  have k:m≤ j/2:=by
   by_contra! lt
   let t:Fin m:=⟨j/2,lt⟩;have alt:j=2*t.1\/j=2*t.1+1:=by dsimp[t]; omega
   exact alt.elim (λh=>e ⟨t,h⟩) (λh=>o ⟨t,h⟩)
  have eq:v (j+1)=v j:=by
   grind (splits := 4)
  exact⟨wk.nil.copy rfl eq.symm,λt h=>(e ⟨t,h⟩).elim,
   λt h=>(o ⟨t,h⟩).elim⟩
 choose l h using i
 exact⟨v,l,c,λt=>⟨f t,(h _).1 t rfl,(h _).2 t rfl⟩⟩
variable {Z Y:FWp G}{u:V}
structure xB (r:ℕ->BS Z Y u) (n:ℕ) where
 nb:ℕ
 cut:Fin (nb+1) ↪o ℕ
 xC:cut 0=0
 xD:cut (las nb)=n
 xE:∀k,k∈ran cut↔k=0\/k=n\/∃j< n,k=j+1/\Raised r j
 vx:ℕ->V
 lp:∀j,G.Walk (vx j) (vx (j+1))
 xF:∀t,vx (2*t.1)=(r (cut t)).Aa
 finish:vx (2*nb-1)=(r n).Aa
 xG:∀t:Fin nb,let a:=cut t.castSucc; let c:=cut t.succ
  let w:=vx (2*t.1+1)
  (∀j,a≤ j->j+1< c->¬Raised r j)/\Z.edge (r (c-1)).Aa w/\(∃i,wS (lp (2*t.1)) <:+: (wS (Z.px i)))/\(wS (lp (2*t.1))) =
   jbi (λk:Fin (c-a+1)=>if k.1< c-a then (r (a+k.1)).Aa else w)
 xH:∀t:Fin nb,let c:=cut t.succ
  (c=n/\vx (2*t.1+1)=(r c).Aa)\/(c< n/\∃i,(r (c-1)).top i< (r c).top i/\(wS (lp (2*t.1+1)).reverse) <:+: (wS (Y.px i))/\
   (wS (lp (2*t.1+1)).reverse) =
    jbi (λk:Fin ((r c).top i - (r (c-1)).top i + 1)=>
     (Y.px i).getVert ((r (c-1)).top i + k.1)))
lemma indexedBlocks (r:ℕ->BS Z Y u) {n} (f:FWp.Bt.Run r n)
  (o:(r n).Aa∉Y.vx):NE (xB r n):=by
 classical
 have⟨m,b,lo,hi,cuts,rows⟩:=certifiedBlocks r f o;let a (t:Fin (m+1)):=(r (b t)).Aa;let w (t):=(rows t).2.choose;have e (t):=(rows t).2.cs;let p (t):=(e t).2.choose;have d (t):=(e t).2.cs;have back (t):∃q:G.Walk (w t) (a t.succ),let c:=b t.succ
   (c=n/\w t=(r c).Aa)\/(c< n/\∃i,(r (c-1)).top i< (r c).top i/\(wS q.reverse) <:+: (wS (Y.px i))/\(wS q.reverse) =
     jbi (λk:Fin ((r c).top i - (r (c-1)).top i + 1)=>
      (Y.px i).getVert ((r (c-1)).top i + k.1))):=by
  rcases (d t).2.2 with h|⟨lt,i,up,q,frag,supp⟩
  ·exact⟨wk.nil.copy rfl h.2,oIl h⟩
  ·exact⟨q.reverse,oIr ⟨lt,i,up,by simpa using frag,by simpa using supp⟩⟩
 choose q hq using back
 have⟨v,l,ev,odd⟩:=weave a w p q;refine⟨⟨m,b,lo,hi,cuts,v,l,ev,?_,?_,?_⟩⟩
 ·by_cases s:0< m
  ·let t:Fin m:=⟨m-1,by omega⟩
   have last:t.succ=las m:=Fin.ext (by change m-1+1=m; omega)
   have eq:=last▸hi;have g:=(hq t).rr (λh=>h.1.ne eq)
   rw[show 2*m-1=2*t.1+1 by dsimp[t]; omega,(odd t).1,g.2,eq]
  ·grind
 ·intro t;dsimp only
  rw[(odd t).2.1,(odd t).1];exact⟨(rows t).1,(e t).1,(d t).1,(d t).2.1⟩
 ·intro t;dsimp only
  rw[wRev,(odd t).2.2,←wRev,(odd t).1];exact hq t
end FWp
namespace FWp
variable {Z Y:FWp G}{u:V}{r:ℕ->BS Z Y u}{n:ℕ}
namespace xB
variable (C:xB r n)
lemma forwardMeeting (b:FWp.Bt.Run r n)
  (c:u∈ran Z.sx) (d:ran Y.sx⊆ran Z.sx)
  {t s:Fin C.nb} (lt:t< s) {x:V}
  (h:x∈wS (C.lp (2*t.1))) (e:x∈wS (C.lp (2*s.1))):
  x=C.vx (2*t.1+1)/\x=C.vx (2*s.1):=by
 have f:=C.xG t;have g:=C.xG s;rw[f.2.2.2] at h;rw[g.2.2.2] at e;have a:=BS.forward_overlap b c d (C.cut.strictMono t.castSucc_lt_succ)
  (C.cut.monotone lt) (C.cut.strictMono s.castSucc_lt_succ)
  ((C.cut.monotone (lL' _)).trans_eq C.xD)
  f.2.1 g.2.1 g.1 h e
 exact⟨a.1,a.2.trans (C.xF s.castSucc).symm⟩
lemma xI {i:Y.Ix}{lo hi:ℕ}{a b:V} (p:G.Walk a b)
  (le:lo≤ hi) (bound:hi≤ (Y.px i).length)
  (c:(wS p)=jbi (λk:Fin (hi-lo+1)=>(Y.px i).getVert (lo+k.1))):
  Y.Ay i lo a/\Y.Ay i hi b/\∀x∈wS p,∃k,lo≤ k/\k≤ hi/\Y.Ay i k x:=by
 have e:p.length=hi-lo:=by simpa using cArg List.length c
 have d (k:ℕ) (f:k≤ hi-lo):p.getVert k=(Y.px i).getVert (lo+k):=by
  apply soInj;rw[p.gp (e▸f),c,List.getElem?_ofFn,dP (by omega)]
 have first:=d 0 (jbr _);have last:=d p.length (by omega)
 simp only[wk.getVert_zero,Nat.add_zero] at first;rw[wk.getVert_length,show lo+p.length=hi by omega] at last
 refine⟨first▸((Y.px i).gp (le.trans bound)).symm,
  last▸((Y.px i).gp bound).symm,?_⟩
 intro x mem;rw[c,List.mem_ofFn] at mem;have⟨k,eq⟩:=mem;refine⟨lo+k.1,by omega,by omega,?_⟩
 exact((Y.px i).gp (by omega)).symm.trans
  (cArg some eq)
end xB
end FWp
namespace FWp.xB
variable {Z Y:FWp G}{u:V}{r:ℕ->BS Z Y u}{n:ℕ}
variable (C:xB r n)
private lemma positive (t:Fin C.nb):0< C.cut t.succ:=
 C.xC▸C.cut.strictMono (Nat.zero_lt_succ _)
lemma xJ (t:Fin C.nb) (a:C.cut t.succ< n):
  let c:=C.cut t.succ;let j:=2*t.1+1
  ∃i,(r (c-1)).top i< (r c).top i/\Y.Ay i ((r (c-1)).top i) (C.vx (j+1))/\Y.Ay i ((r c).top i) (C.vx j)/\
   ∀x∈wS (C.lp j),∃k,(r (c-1)).top i≤ k/\k≤ (r c).top i/\Y.Ay i k x:=by
 have⟨_,i,up,_,supp⟩:=(C.xH t).rl (λh=>a.ne h.1)
 have bound:=(jav.mp ((r (C.cut t.succ)).position i)).1;rw[wLen] at bound;have⟨lo,hi,points⟩:=xI _ up.le (by omega) supp
 exact⟨i,up,lo,hi,λx hx=>points x (by simpa using hx)⟩
lemma reverseMeeting (e:FWp.Bt.Run r n)
  {t s:Fin C.nb} (lt:t< s) (d:C.cut s.succ< n) {x:V}
  (o:x∈wS (C.lp (2*t.1+1))) (l:x∈wS (C.lp (2*s.1+1))):
  x=C.vx (2*t.1+1)/\x=C.vx (2*s.1+1+1):=by
 have f:=C.cut.strictMono (Fin.succ_lt_succ_iff.2 lt);have g:=C.positive t;have⟨i,_,_,hi,p⟩:=C.xJ t (f.trans d);have⟨h,_,lo,_,q⟩:=C.xJ s d;have⟨k,_,khi,ox⟩:=p x o;have⟨m,mlo,_,oy⟩:=q x l;have c:=BS.reverse_overlap (a:=C.cut t.succ-1) (b:=C.cut s.succ-1)
  e (by omega) (by omega) ox oy (by simpa only[subAdd g] using khi) mlo
 rw[subAdd g] at c;exact⟨c.1.trans (soInj (((r _).position i).symm.trans hi)),
  c.2.trans (soInj (((r _).position h).symm.trans lo))⟩
lemma xK {i:Y.Ix} {k x y} (p:Y.Ay i k x) (q:Y.Ay i k y):x=y:=
 soInj (p.symm.trans q)
lemma mixedMeeting (c:FWp.Bt.Run r n)
  (A:u∈ran Z.sx) (D:(r 0).Aa∉Y.vx) (E:ran Y.sx⊆ran Z.sx)
  (zero:∀i,(r 0).top i=0) (B:(r n).Aa∉Y.vx)
  (t s:Fin C.nb) (v:C.cut s.succ< n) {x:V}
  (H:x∈wS (C.lp (2*t.1))) (N:x∈wS (C.lp (2*s.1+1))):
  JX (2*t.1) (2*s.1+1) (C.vx (2*t.1)) (C.vx (2*t.1+1))
   (C.vx (2*s.1+1)) (C.vx (2*s.1+1+1)) x:=by
 have⟨i,_,bot,top,points⟩:=C.xJ s v;have⟨k,left,right,ox⟩:=points x N;have ps:=C.positive s;have J:=C.positive t;have I:=(C.cut.monotone (lL' t.succ)).trans_eq C.xD;have G:x∈Y.vx:=⟨i,jbd ox⟩;by_cases g:x=C.vx (2*t.1)
 ·have y:=g.trans (C.xF t.castSucc);by_cases z:t.castSucc=0
  ·rw[z,C.xC] at y;exact(D (y▸G)).elim
  have⟨p,ep⟩:=eSEONZ z;have R:p.1+1=t.1:=cArg Fin.val ep;have M:C.cut p.succ< n:=ep▸(C.cut.strictMono t.castSucc_lt_succ).trans_le I;have K:=C.positive p;have⟨h,up,low,_,_⟩:=C.xJ p M;rw[show 2*p.1+1+1=2*t.1 by omega,←g] at low
  obtain⟨rfl,pos⟩:=Y.Ck low ox;have m:=BS.forward_start_meeting (j:=C.cut p.succ-1) (b:=C.cut s.succ-1)
   c (by omega) (by omega) pos (by simpa only[subAdd K,←pos] using up)
    left (by simpa only[subAdd ps] using right)
  rcases m with eq|⟨_,eq⟩
  ·have F:s=p:=Fin.succ_injective _ (C.cut.injective (by omega:C.cut s.succ=C.cut p.succ))
   subst s;exact oIr (oIl ⟨by omega,g⟩)
  ·grind [xK]
 by_cases o:x=C.vx (2*t.1+1)
 ·by_cases d:C.cut t.succ=n
  ·exact(B (d▸(o.trans ((C.xH t).rr (λh=>h.1.ne d)).2▸G))).elim
  have⟨h,up,_,high,_⟩:=C.xJ t (ltOfNe I d);rw[←o] at high;obtain⟨rfl,pos⟩:=Y.Ck high ox;rcases (BS.forward_end_meeting (j:=C.cut t.succ-1) (b:=C.cut s.succ-1)
   c (by omega) (by omega) (pos▸up) (by simpa only[subAdd J] using pos)
    left (by simpa only[subAdd ps] using right)) with eq|⟨_,eq⟩
  ·have F:s=t:=Fin.succ_injective _ (C.cut.injective (by omega:C.cut s.succ=C.cut t.succ))
   subst s;exact oIl ⟨rfl,o⟩
  ·grind [xK]
 have f:=C.xG t;rw[f.2.2.2] at H;have⟨j,aj,jc,atJ⟩:=(Hh (r:=r) H).rr (Ne.symm o);have P:=ltOfNe aj (λeq=>
  g (atJ.symm.trans (eq▸(C.xF t.castSucc).symm)))
 have L:j-1+1=j:=by omega
 have⟨l,la,lo,hi,unique⟩:=BS.forward_interior (a:=C.cut t.castSucc) (j:=j-1)
  c A E zero (by omega) (by omega) (λz a b=>f.1 z a (by omega))
  (i:=i) (k:=k) (by rwa [L,atJ])
 have O:=unique _ (by omega) left (by simpa only[subAdd ps] using right)
 subst l;rw[subAdd ps] at hi;have w:s.1+1≤ t.1:=(C.cut.le_iff_le.1 (show C.cut s.succ≤ C.cut t.castSucc by omega));exact oIr (oIr (oIr (oIr ⟨by omega,g,o,
  λe=>hi.ne (Y.Ck (e▸ox) top).2,λe=>lo.ne (Y.Ck bot (e▸ox)).2⟩)))
def xL (j:ℕ):=decide (j%2=1)
lemma xM {j:ℕ} (lt:j< 2*C.nb-1) (a:xL j=false):
  ∃t:Fin C.nb,j=2*t.1:=by
 have b:j%2≠1:=by simpa[xL] using a
 exact⟨⟨j/2,by omega⟩,by change j=2*(j/2); omega⟩
lemma xN {j:ℕ} (lt:j< 2*C.nb-1) (a:xL j=true):
  ∃t:Fin C.nb,j=2*t.1+1/\C.cut t.succ< n:=by
 have c:j%2=1:=by simpa[xL] using a
 let t:Fin C.nb:=⟨j/2,by omega⟩
 exact⟨t,by dsimp[t]; omega,(C.cut.strictMono (show j/2+1< C.nb by omega)).trans_eq C.xD⟩
private lemma proper {x y:V} (p:G.Walk x y) {i:Z.Ix}
  (b:(wS p) <:+: (wS (Z.px i))) (c:1< (wS p).length):x≠y:=by
 rintro rfl;simp[(wk.isPath_iff_nil.1 (p.isPath_def.2 ((Z.CH i).support_nodup.sublist b.sublist))).eq_nil] at c
def trace (c:FWp.Bt.Run r n) (g:u∈ran Z.sx)
  (o:(r 0).Aa∉Y.vx) (p:ran Y.sx⊆ran Z.sx)
  (zero:∀i,(r 0).top i=0) (m:(r n).Aa∉Y.vx):AB Z Y where
 size:=some (2*C.nb-1)
 Ba:=C.vx
 back:=xL
 link:=C.lp
 nt j live:=by
  have lt:=live _ rfl;cases b:xL j with
  | false=>
   obtain⟨t,rfl⟩:=C.xM lt b;have l:=C.xG t;have⟨i,frag⟩:=l.2.2.1;apply proper _ frag;rw[l.2.2.2,List.length_ofFn];have:=C.cut.strictMono t.castSucc_lt_succ;omega
  | true=>
   obtain⟨t,rfl,ht⟩:=C.xN lt b;have⟨i,up,lo,hi,_⟩:=C.xJ t ht;intro eq;exact up.ne (Y.Ck lo (eq▸hi)).2
 alt j _:=by
  grind [xL]
 ff j live fw:=by
  obtain⟨t,rfl⟩:=C.xM (live _ rfl) fw;exact(C.xG t).2.2.1
 rf j live rev:=by
  obtain⟨t,rfl,ht⟩:=C.xN (live _ rfl) rev;have⟨_,i,_,frag,_⟩:=(C.xH t).rl (λh=>ht.ne h.1)
  exact⟨i,frag⟩
 first _ _:=by
  exact (C.xF 0).trans (cArg (λk=>(r k).Aa) C.xC)▸o
 last j size _:=soInj size▸C.finish▸m
 ov i j hi hj ne eq x hx hy:=by
  suffices ordered:∀i j,i< j->j< 2*C.nb-1->xL i=xL j →
    ∀x∈wS (C.lp i),x∈wS (C.lp j) →
     (x=C.vx i/\x=C.vx (j+1))\/(x=C.vx (i+1)/\x=C.vx j) by
   rcases lOGON ne with lt|gt
   ·grind
   ·grind
  intro a b lt q d z w v;cases dir:xL a with
  | false=>
   obtain⟨t,rfl⟩:=C.xM (lt.trans q) dir;obtain⟨s,rfl⟩:=C.xM q (d▸dir);exact oIr (C.forwardMeeting c g p (by omega) w v)
  | true=>
   obtain⟨t,rfl,_⟩:=C.xN (lt.trans q) dir;obtain⟨s,rfl,live⟩:=C.xN q (d▸dir);exact oIl (C.reverseMeeting c (by omega) live w v)
 cross f s hf hs fw rev x hx hy:=by
  obtain⟨t,rfl⟩:=C.xM (hf _ rfl) fw;obtain⟨j,rfl,live⟩:=C.xN (hs _ rfl) rev;exact C.mixedMeeting c g o p zero m t j live hx hy
end FWp.xB
namespace FWp.xB
variable {Z Y:FWp G}{u:V}{r:ℕ->BS Z Y u}{n:ℕ}
lemma xO (C:xB r n) (v:u∈ran Z.sx) (A:u∉Y.vx)
  (F:ran Y.sx⊆ran Z.sx) (D:r 0=BS.ia v A F)
  (m:FWp.Bt.Run r n) (I:(r n).Aa∉Y.vx)
  (Q:AB Z Y) {k:ℕ} (H:Q.size=some k) (le:k≤ 2*C.nb-1)
  (p:∀j,Q.back j=xL j)
  (o:∀j,wS (Q.link j)=wS (C.lp j))
  (d:Fin (C.nb+1)) (G:∀t:Fin C.nb,2*t.1< k->t.succ≤ d)
  (z:∀t:Fin C.nb,2*t.1+1< k↔t.succ≤ d/\C.cut t.succ< n):
  NE Q.AP:=by
 have f (j) (K:j< C.cut d):=m j (K.trans_le ((C.cut.monotone (lL' d)).trans_eq C.xD));apply BS.safeOfBlocks v A F D f Q
 ·rintro x y ⟨j,live,fw,edge⟩;have B:=live _ H;obtain⟨t,rfl⟩:=C.xM (B.trans_le le) (p j ▸fw);rw[o] at edge;have w:=C.xG t;have⟨i,frag⟩:=w.2.2.1;exact⟨BS.block_departure f (C.cut.monotone (G t B)) (w.2.2.2▸edge),
   i,edge.trans frag⟩
 ·intro h l;have s (t) (g:C.cut t.succ< n):=
   ((C.xH t).rl (λe=>g.ne e.1)).2
  let c (t) (g:C.cut t.succ< n):=(s t g).choose;have q (t) (g:C.cut t.succ< n):
    (∃x y,Y.Ay h l x/\Y.Ay h (l+1) y/\[x,y] <:+: (wS (Q.link (2*t.1+1)).reverse))↔
    c t g=h/\(r (C.cut t.succ-1)).top h≤ l/\l< (r (C.cut t.succ)).top h:=by
   rw[wRev,o,←wRev,((s t g).cs).2.2];have bound:=(jav.mp ((r (C.cut t.succ)).position (c t g))).1;rw[wLen] at bound;refine (BS.block_removed (Y:=Y) (i:=c t g) (h:=h) (k:=l)
    (a:=(r (C.cut t.succ-1)).top (c t g)) (b:=(r (C.cut t.succ)).top (c t g))
    (by omega)).trans ⟨?_,?_⟩<;>rintro⟨rfl,a,b⟩<;>exact⟨rfl,a,b⟩
  refine Iff.trans ?_ (BS.reverse_block_union m I _ C.xC C.xD
   (λj K jump=>(C.xE _).2 (oIr (oIr ⟨j,K,rfl,jump⟩)))
   c (λt g=>(s t g).cs.1) d h l)
  constructor
  ·rintro⟨x,y,ox,oy,j,live,rev,edge⟩;have B:=live _ H;obtain⟨t,rfl,g⟩:=C.xN (B.trans_le le) (p j ▸rev);exact⟨t,((z t).mp B).1,g,(q t g).mp ⟨x,y,ox,oy,edge⟩⟩
  ·rintro⟨t,td,g,interval⟩;have⟨x,y,ox,oy,edge⟩:=(q t g).mpr interval;refine⟨x,y,ox,oy,_,λj eq=>soInj (H.symm.trans eq) ▸
    (z t).mpr ⟨td,g⟩,?_,edge⟩
   rw[p];simp[xL,Nat.add_mod]
end FWp.xB
namespace AB
open FWp
lemma finiteItineraryTraces (G:UG V):FiniteItineraryTraces G:=by
 intro Z Y u l m o r n b a e;have⟨C⟩:=indexedBlocks r a e;have c:(r 0).Aa=u:=b▸rfl;let Q:=C.trace a l (by rw[c]; exact m) o (λ_=>b▸rfl) e
 let k:=2*C.nb-1;have g:NE Q.AP:=by
  apply xB.xO C l m o b a e Q rfl le_rfl
   (λ_=>rfl) (λ_=>rfl) _ (λt _=>lL' _)
  intro t;have p:C.cut t.succ< n↔t.succ< las C.nb:=
   ⟨λh=>C.cut.lt_iff_lt.1 (h.trans_eq C.xD.symm),λh=>(C.cut.strictMono h).trans_eq C.xD⟩
  grind (splits := 3)
 refine⟨Q,k,rfl,(C.xF 0).trans ((cArg (λj=>(r j).Aa) C.xC).trans c),
  C.finish,prefixSafe_of_reverse_cuts Q rfl g ?_,g⟩
 intro j f back;obtain⟨s,rfl,ht⟩:=xB.xN C f back;apply xB.xO C l m o b a e _ rfl f (λ_=>rfl) (λ_=>rfl) s.succ
 ·grind
 ·intro t;have d:t.succ≤ s.succ↔t.1≤ s.1:=Fin.succ_le_succ_iff;constructor
  ·intro lt;have ts:=d.2 (by omega)
   exact⟨ts,(C.cut.monotone ts).trans_lt ht⟩
  ·intro h;have:=d.1 h.1;omega
lemma compatibleChoices {Z Y:FWp G}
  (c:ran Y.sx⊆ran Z.sx)
  (b:Disjoint (ran Z.sx \ ran Y.sx) Y.vx) (a:Z.TC Y):
  EZ Z Y (ran Z.sx \ ran Y.sx):=
 choicesOfFiniteItineraries (finiteItineraryTraces G) c b a
end AB
namespace FWp
variable {W Y:FWp G}{X:Set V}
lemma xP (r:W.Hole X) {z:V × Bool} (mem:z∈wS ((W.Cw X).px r)):
  z.2=decide (z.1∈X/\z.1=(W.px r.idx).getVert r.lo):=by
 change z∈wS (wk.map _ _) at mem;rw[wMap,lMp] at mem;obtain⟨x,_,rfl⟩:=mem;rfl
lemma xQ (r:W.Hole X) {z:V × Bool} (mem:z∈wS ((W.Cw X).px r))
  (a:z.1∈X):
  (z.2=true->z=(W.Cw X).sx r)/\(z.2=false->z=(W.Cw X).AF r):=by
 have g:=xP r mem;constructor
 ·intro d;have eq:=(of_decide_eq_true (g.symm.trans d)).2;apply Prod.ext eq;change z.2=decide (_∈X/\_=_);rw[←eq];simp[d,a]
 ·intro h;have p:=List.mem_map_of_mem (f:=fst) mem;rw[fractured_projection W X r] at p;have⟨k,lo,hi,occ⟩:=r.locate p;have vx:=soInj (((W.px r.idx).gp (hi.trans r.bound)).trans occ);have b:k≠r.lo:=λeq=>by
   grind (splits := 3)
  have c:k=r.hi:=by
   by_contra ne
   exact r.clear k (ltOfNe lo (Ne.symm b)) (ltOfNe hi ne) (vx▸a)
  rw[Ff r];exact Prod.ext (c▸vx.symm) h
lemma xR {U:Type}{H:SimpleGraph U}{a b c d:U}
  {p:H.Walk a b} {q:H.Walk c d} (f:(wS p) <:+: (wS q)) (e:q.IsPath) :
  (c∈wS p->a=c)/\(d∈wS p->b=d):=by
 constructor
 ·intro mem;have⟨l,eq⟩:=List.Nodup.prefix_of_head_mem_of_infix f
   (hne:=q.support_ne_nil) (by simpa using mem) e.support_nodup
  simpa[List.head?_append,List.head?_eq_some_head p.support_ne_nil,List.head?_eq_some_head q.support_ne_nil] using cArg List.head? eq
 ·intro mem;have⟨l,eq⟩:=List.Nodup.suffix_of_getLast_mem_of_infix f
   (hne:=q.support_ne_nil) (by simpa using mem) e.support_nodup
  simpa[List.getLast?_append,jaw p.support_ne_nil,jaw q.support_ne_nil] using cArg List.getLast? eq
lemma xS {a b z:V × Bool}
  {p:(G.comap (fst:V × Bool->V)).Walk a b} {r:W.Hole X}
  (d:(wS p) <:+: (wS ((W.Cw X).px r))) (mem:z∈wS p) (c:z.1∈X) :
  (z.2=true->z=a)/\(z.2=false->z=b):=by
 have⟨start,finish⟩:=xQ r (d.subset mem) c;have e:=xR d ((W.Cw X).CH r);grind (splits := 3)
end FWp
namespace FWp
variable {W R:FWp G}{X:Set V}
abbrev xT (G:UG V):G.comap (fst:V × Bool->V) →g G:=
 ⟨fst,λh=>h⟩
lemma xU (R:FWp G) (i:R.Ix):
  (wS (R.sheet.px i))=(wS (R.px i)).map (λx=>(x,false)):=
 wMap ..
lemma xV {a b} (p:(G.comap (fst:V × Bool->V)).Walk a b):
  (wS (p.map (xT G)))=(wS p).map fst:=wMap ..
lemma xW {a b} (p:(G.comap (fst:V × Bool->V)).Walk a b):
  (wS (p.map (xT G)).reverse)=(wS p.reverse).map fst:=by
 rw[wRev,wMap,wRev,List.map_reverse];rfl
lemma xX {z:V × Bool} (mem:z.1∈R.vx) (a:z.2=false):z∈R.sheet.vx:=by
 have⟨i,h⟩:=mem;exact⟨i,xU R i▸lr ⟨z.1,h,Prod.ext rfl a.symm⟩⟩
variable (Q:AB (W.Cw X) R.sheet)
lemma xY {j} (a:Q.liveAt j) (b:Q.back j=true)
  {z} (mem:z∈wS (Q.link j)):∃i,z.1∈wS (R.px i)/\z.2=false:=by
 have⟨i,frag⟩:=Q.rf j a b;exact⟨i,Hw (frag.subset (by simpa using mem))⟩
lemma xZ {j} (a:Q.liveAt j) {z}
  (mem:z∈wS (Q.link j)) (clear:z.1∉X):z.2=false:=by
 cases dir:Q.back j with
 | false=>
  have⟨i,frag⟩:=Q.ff j a dir;classical
  simpa[clear] using xP i (frag.subset mem)
 | true=>exact(xY Q a dir mem).cs.2
lemma yA {i j} (hi:Q.liveAt i) (d:Q.liveAt j)
  {a b} (f:a∈wS (Q.link i)) (e:b∈wS (Q.link j))
  (c:a.1∉X) (eq:a.1=b.1):a=b:=
 Prod.ext eq ((xZ Q hi f c).trans (xZ Q d e (eq▸c)).symm)
def project (g:∀i,∀x∈wS (R.px i),x∉X):AB W R where
 size:=Q.size
 Ba j:=(Q.Ba j).1
 back:=Q.back
 link j:=(Q.link j).map (xT G)
 nt j c eq:=by
  apply Q.nt j c;cases dir:Q.back j with
  | false=>
   have⟨i,f⟩:=Q.ff j c dir;exact Prod.ext eq (by rw[xP i (f.subset (Q.link j).sm),xP i (f.subset (Q.link j).em),eq])
  | true=>
   exact Prod.ext eq ((xY Q c dir (Q.link j).sm).cs.2.trans ((xY Q c dir (Q.link j).em).cs.2).symm)
 alt:=Q.alt
 ff j c dir:=by
  have⟨i,f⟩:=Q.ff j c dir;refine⟨i.idx,?_⟩;rw[xV (Q.link j)];exact fractured_forward_fragment f
 rf j c dir:=by
  have⟨i,f⟩:=Q.rf j c dir;have p:=Hv f;rw[xU R i,mM] at p;change _ <:+: List.map id _ at p;rw[mI'] at p;exact⟨i,xW _▸p⟩
 first c dir mem:=by
  have⟨i,h⟩:=mem;exact Q.first c dir (xX mem (xZ Q c (Q.link 0).sm (g i _ h)))
 last j sz dir mem:=by
  have⟨i,h⟩:=mem;exact Q.last j sz dir (xX mem (xZ Q (by
   grind (splits := 4)) (Q.link j).em (g i _ h)))
 ov i j hi hj ne dir x hx hy:=by
  rw[xV (Q.link i),lMp] at hx;rw[xV (Q.link j),lMp] at hy;obtain⟨a,ha,rfl⟩:=hx;have⟨b,hb,eq⟩:=hy;change b.1=a.1 at eq;by_cases m:a=b
  ·subst b;rcases Q.ov i j hi hj ne dir a ha hb with h|h
   ·grind
   ·grind
  have d:=by_contra (λl=>m (yA Q hi hj ha hb l eq.symm))
  have n:a.2≠b.2:=λh=>m (Prod.ext eq.symm h)
  cases f:Q.back i with
  | true=>
   have⟨h,mem,_⟩:=xY Q hi f ha;exact(g h _ mem d).elim
  | false=>
   have⟨s,fs⟩:=Q.ff i hi f;have⟨t,ft⟩:=Q.ff j hj (dir▸f);have p:=xS fs ha d;have q:=xS ft hb (eq▸d);cases ta:a.2<;>cases tb:b.2
   ·grind
   ·grind
   ·grind
   ·grind
 cross f s hf hs fw rev x hx hy:=by
  rw[xV (Q.link f),lMp] at hx;rw[xV (Q.link s),lMp] at hy;obtain⟨a,ha,rfl⟩:=hx;have⟨b,hb,eq⟩:=hy;change b.1=a.1 at eq;have⟨i,mem,_⟩:=xY Q hs rev hb;have l:=g i _ mem;have m:=yA Q hs hf hb ha l eq;subst b;rcases Q.cross f s hf hs fw rev a ha hb with h|h|h|h|⟨lt,p,q,v,w⟩
  ·grind
  ·grind
  ·grind
  ·grind
  ·exact oIr (oIr (oIr (oIr ⟨lt,
    λe=>p (yA Q hf hf ha (Q.link f).sm l e),
    λe=>q (yA Q hf hf ha (Q.link f).em l e),
    λe=>v (yA Q hf hs ha (Q.link s).sm l e),
    λe=>w (yA Q hf hs ha (Q.link s).em l e)⟩)))
end FWp
namespace FWp
variable {W R:FWp G}{X:Set V}
lemma yD {U:Type} (f:U->V) {l:List U}{x y}
  (h:[x,y] <:+: l.map f):∃a b,[a,b] <:+: l/\f a=x/\f b=y:=by
 have⟨k,len,atK⟩:=jax.1 h;have c:k+1< l.length:=by simp at len; omega
 refine⟨l[k],_,AB.Ht c,?_,?_⟩
 ·simpa[jau (by omega:k< l.length)] using atK 0 (by simp)
 ·simpa[jbk 1 k,jau c] using atK 1 (by simp)
lemma yC (R:FWp G) (i:R.Ix) (k:ℕ) (z:V × Bool):
  R.sheet.Ay i k z↔R.Ay i k z.1/\z.2=false:=by
 change (wS (R.sheet.px i))[k]?=some z↔(wS (R.px i))[k]?=some z.1/\_;rw[xU R i,List.getElem?_map];cases z;cases (wS (R.px i))[k]?<;>simp[eq_comm (a:=false)]
variable (Q:AB (W.Cw X) R.sheet) (avoid:∀i,∀x∈wS (R.px i),x∉X)
lemma yB {x y} (f:(project Q avoid).CL x y):
  ∃a b,Q.CL a b/\a.1=x/\b.1=y/\(a.1∉X->a.2=false)/\(b.1∉X->b.2=false):=by
 have⟨j,live,dir,edge⟩:=f;rw[show (wS ((project Q avoid).link j))=_ from xV _] at edge;have⟨a,b,inf,ea,eb⟩:=yD fst edge;exact⟨a,b,⟨j,live,dir,inf⟩,ea,eb,xZ Q live (inf.subset (by simp)),xZ Q live (inf.subset (by simp))⟩
lemma projectRemoved (i:R.Ix) (k:ℕ):(project Q avoid).CE i k↔Q.CE i k:=by
 constructor
 ·rintro⟨x,y,ox,oy,j,live,dir,edge⟩;rw[show (wS ((project Q avoid).link j).reverse)=_ from xW _] at edge;obtain⟨a,b,h,ax,by'⟩:=yD fst edge
  exact⟨a,b,(yC R i k a).2 ⟨ax▸ox,(xY Q live dir (z:=a) (by simpa using h.subset (by simp))).cs.2 ⟩,(yC R i (k+1) b).2 ⟨by'▸oy,(xY Q live dir (z:=b) (by simpa using h.subset (by simp))).cs.2 ⟩,j,live,dir,h⟩
 ·rintro⟨a,b,oa,ob,j,live,dir,edge⟩;refine⟨a.1,b.1,((yC R i k a).1 oa).1,((yC R i (k+1) b).1 ob).1,j,live,dir,?_⟩;rw[show (wS ((project Q avoid).link j).reverse)=_ from xW _];exact Hv edge
def projectSafe (c:Q.AP):(project Q avoid).AP where
 lo:=c.lo
 hi:=c.hi
 ordered:=c.ordered
 interval i k:=(projectRemoved Q avoid i k).trans (c.interval i k)
 AY:=by
  intro i k x y f p;have⟨a,b,edge,_,hb,_,plain⟩:=yB Q _ f;have⟨n,eq,rm⟩:=c.AY edge ((yC R i k b).2 ⟨hb▸p,plain (hb▸avoid i y (jbd p))⟩);exact⟨n,eq,(projectRemoved Q avoid i n).2 rm⟩
 AZ:=by
  intro i k x y f p;have⟨a,b,edge,ha,_,plain,_⟩:=yB Q _ f;exact(projectRemoved Q avoid i k).2 (c.AZ edge ((yC R i k a).2 ⟨ha▸p,plain (ha▸avoid i x (jbd p))⟩))
end FWp
namespace FWp
variable {W Y R:FWp G}{X:Set V}
variable (Q:AB (W.Cw X) R.sheet) (avoid:∀i,∀x∈wS (R.px i),x∉X)
include avoid in
lemma yE {j} (b:Q.liveAt j)
  {z} (mem:z∈wS (Q.link j)) (g:z.1∈X):
  z=Q.Ba 0\/∃k,Q.size=some k/\z=Q.Ba k:=by
 have a (s) (m:Q.liveAt s) (c:Q.back s=true)
   (n:z∈wS (Q.link s)):False:=by
  have⟨i,p,_⟩:=xY Q m c n;exact avoid i _ p g
 cases dir:Q.back j with
 | true=>exact(a j b dir mem).elim
 | false=>
  have⟨t,f⟩:=Q.ff j b dir;have⟨start,finish⟩:=xS f mem g;cases tag:z.2 with
  | true=>
   have eq:=start tag;cases j with
   | zero=>exact oIl eq
   | succ j=>
    have alt:=Q.alt j b;exact(a j (λk l=>Nat.lt_of_succ_lt (b k l)) (by cases h:Q.back j<;>simp_all)
     (eq▸(Q.link j).em)).elim
  | false=>
   have eq:=finish tag;by_cases l:Q.size=some (j+1)
   ·exact oIr ⟨j+1,l,eq⟩
   have d (k) (h:Q.size=some k):j+1< k:=by
    grind (splits := 4)
   have alt:=Q.alt j d;exact(a _ d (by cases h:Q.back (j+1)<;>simp_all) (eq▸(Q.link (j+1)).sm)).elim
lemma yF (Y:FWp G) (X:Set V):
  ∀i,∀x∈wS ((Y.away X).px i),x∉X:=λi=>i.property
variable (P:AB (W.Cw X) (Y.away X).sheet)
lemma projectedChoicesBoundary {S:Set (V × Bool)} (c:AB.EZ (W.Cw X) (Y.away X).sheet S):
  ∃q:S->AB W (Y.away X),(∀a,NE (q a).AP/\(q a).Ba 0=a.1.1/\∀n,(q a).size=some n->(q a).Ba n∈
    (fst '' ran (W.Cw X).AF) \ (Y.away X).vx)/\(∀a b n m,(q a).size=some n->(q b).size=some m →
    (q a).Ba n=(q b).Ba m->a=b)/\(∀a j,(∀k,(q a).size=some k->j<k)->∀x∈wS ((q a).link j),
    x∈X->x=(q a).Ba 0\/∃k,(q a).size=some k/\x=(q a).Ba k)/\∀a,(q a).size=some 0->a.1∈ran (W.Cw X).AF:=by
 have⟨p,h,inj⟩:=c;refine⟨λa=>project (p a) (yF Y X),?_,?_,?_,?_⟩
 ·intro a;have⟨⟨safe⟩,start,finish⟩:=h a;refine⟨⟨projectSafe _ _ safe⟩,cArg fst start,?_⟩;intro n e;have⟨atEnd,off⟩:=finish n e;have⟨t,eq⟩:=atEnd;exact⟨⟨_,⟨t,eq⟩,rfl⟩,λmem=>off (xX mem (by rw[←eq,Ff t]))⟩
 ·intro a b n m sn sm eq;exact inj a b n m sn sm (KW ((h a).2.2 n sn).1 ((h b).2.2 m sm).1 eq)
 ·intro a j live x mem hit;change x∈wS (((p a).link j).map (xT G)) at mem;rw[xV] at mem;obtain⟨z,h,rfl⟩:=lm mem
  rcases yE _ (yF Y X) live h hit with eq|⟨k,sz,eq⟩
  ·exact oIl (cArg fst eq)
  ·exact oIr ⟨k,sz,cArg fst eq⟩
 ·intro a sz;exact (h a).2.1▸((h a).2.2 0 sz).1
abbrev holeSources (W Y:FWp G) (X:Set V):Set (V × Bool):=
 ran (W.Cw X).sx \ ran (Y.away X).sheet.sx
structure HoleRouting (W Y:FWp G) (X:Set V) where
 trace:W.holeSources Y X->AB W (Y.away X)
 live:∀a:W.holeSources Y X,a.1.1∈X->(trace a).size≠some 0
 off:∀a:W.holeSources Y X,a.1.1∉(Y.away X).vx
 safe:∀a,NE (trace a).AP
 start:∀a,(trace a).Ba 0=a.1.1
 finish:∀a n,(trace a).size=some n->(trace a).Ba n∈
  (fst '' ran (W.Cw X).AF) \ (Y.away X).vx
 distinct:∀a b n m,(trace a).size=some n->(trace b).size=some m->(trace a).Ba n=(trace b).Ba m->a=b
 boundary:∀a j,(∀k,(trace a).size=some k->j<k)->∀x∈wS ((trace a).link j),
  x∈X->x=(trace a).Ba 0\/∃k,(trace a).size=some k/\x=(trace a).Ba k
lemma routeHoles {T:Set V}
  (src:ran Y.sx⊆A) (cover:A \X⊆ran W.sx)
  (starts:ran W.sx⊆X∪A) (ends:ran W.AF⊆X∪T)
  (first:∀i,∀x∈wS (Y.px i),x∈A->x=Y.sx i)
  (last:∀i,∀x∈wS (Y.px i),x∈T->x=Y.AF i):
  NE (HoleRouting W Y X):=by
 have⟨s,d,t⟩:=fractured_compatible src cover starts ends first last
 have⟨q,h,inj,b,zero⟩:=projectedChoicesBoundary (AB.compatibleChoices s d t)
 refine⟨⟨q,?_,?_,λa=>(h a).1,λa=>(h a).2.1,λa=>(h a).2.2,inj,b⟩⟩
 ·intro a hit sz;have⟨r,eq⟩:=a.2.1;have⟨t,fin⟩:=zero a sz
  have both:=eq.trans fin.symm;rw[Ff (W:=W) (X:=X) t] at both
  have tag:=cArg Prod.snd both;change decide (_∈X/\_=_)=false at tag
  have ins:(W.px r.idx).getVert r.lo∈X:=show ((W.Cw X).sx r).1∈X from eq▸hit
  simp[ins] at tag
 ·intro a mem;have⟨i,v⟩:=mem;exact dm d a.2 (xX ⟨i,v⟩ (fractured_start_outside a.2.1 (i.2 _ v)).2)
def kept (W:FWp G) (X:Set V) (x y:V):=W.edge x y/\x∈X/\y∈X
lemma hole_no_kept_out {z:V × Bool} (src:z∈ran (W.Cw X).sx) {v}
  (e:W.kept X z.1 v):False:=by
 obtain⟨r,rfl⟩:=src
 change W.kept X ((W.px r.idx).getVert r.lo) v at e
 have⟨j,l,h,out⟩:=r.outside
 have lt:r.lo<r.hi:=by by_contra! le;exact out ((show r.lo=j by omega)▸e.2.1)
 exact (r.Kk lR lt).rl (λn=>n e.2.1) (EM (Dp.2 ⟨r.idx,r.lo,lt.trans_le r.bound,rfl,rfl⟩) e.1 ▸ e.2.2)
lemma hole_no_kept_in {z:V × Bool} (fin:z∈ran (W.Cw X).AF) {u}
  (e:W.kept X u z.1):False:=by
 obtain⟨r,rfl⟩:=fin;rw[Ff (W:=W) (X:=X) r] at e
 have⟨j,l,h,out⟩:=r.outside
 have lt:r.lo<r.hi:=by by_contra! le;exact out ((show r.hi=j by omega)▸e.2.2)
 have succ:r.hi-1+1=r.hi:=by omega
 have bad:=r.Kk (k:=r.hi-1) (by omega) (by omega)
 rw[succ] at bad
 exact bad.elim (λn=>n (Fg (Dp.2 ⟨r.idx,_,by have:=r.bound;omega,rfl,cArg _ succ⟩) e.1 ▸ e.2.1)) (λn=>n e.2.2)

namespace HoleRouting
variable (H:HoleRouting W Y X)
def connector (x y:V):=∃a n,(H.trace a).size=some n/\a.1.1=x/\(H.trace a).Ba n=y
def strong (x y:V):=∃a n,(H.trace a).size=some n/\a.1.1=x/\(H.trace a).Ba n=y/\¬Steps (H.trace a).Fo x y
def edge (x y:V):=W.kept X x y\/H.connector x y
lemma next {u v w} (e:H.edge u v) (f:H.edge u w):v=w:=by
 rcases e with e|⟨a,n,s,rfl,rfl⟩
 ·rcases f with f|⟨a,n,s,rfl,rfl⟩
  ·exact EM e.1 f.1
  ·grind [hole_no_kept_out]
 rcases f with f|⟨b,m,t,same,rfl⟩
 ·grind [hole_no_kept_out]
 obtain rfl:b=a:=sEx (KV b.2.1 a.2.1 same)
 exact cArg _ (soInj (s.symm.trans t))
lemma prev {u v w} (e:H.edge v u) (f:H.edge w u):v=w:=by
 have clash {a n x} (s:(H.trace a).size=some n) (k:W.kept X x ((H.trace a).Ba n)):False:=by
  have⟨z,t,eq⟩:=(H.finish a n s).1;exact hole_no_kept_in t (eq▸k)
 rcases e with e|⟨a,n,s,rfl,rfl⟩
 ·rcases f with f|⟨a,n,s,rfl,rfl⟩
  ·exact Fg e.1 f.1
  ·exact(clash s e).elim
 rcases f with f|⟨b,m,t,rfl,eq⟩
 ·exact(clash s f).elim
 exact cArg (λi:W.holeSources Y X=>i.1.1) (H.distinct a b n m s t eq.symm)
lemma rays
  (r:ℕ ↪ V) (path:∀n,H.edge (r n) (r (n+1))):
  ∀n,∃k≥n,H.strong (r k) (r (k+1)):=by
 apply IB W r;intro n weak
 rcases path n with keep|⟨a,m,s,start,fin⟩
 ·exact W.GB keep.1
 have⟨i,eq⟩:=a.2.1
 exact ((jac (H.safe a)).FB (start▸H.off a) (fin▸(H.finish a m s).2) (start▸ ⟨i.idx,cArg fst eq▸(W.px i.idx).getVert_mem_support i.lo⟩) (jab λno=>weak ⟨a,m,s,start,fin,no⟩)).2
end HoleRouting
lemma start_at_exit {x y} (hit:x∈X) (out:y∉X) (e:W.edge x y):
  ∃a:W.holeSources Y X,a.1.1=x:=by
 have⟨b,c,f⟩:=fractured_edge_iff.2 (int e (oIr out))
 have⟨i,p⟩:=f
 have h:=xQ i (p.subset (show (x,b)∈[(x,b),(y,c)] by simp)) hit
 refine⟨⟨(x,b),⟨i,(h.1 (by
  cases b with
  | true=>rfl
  | false=>exact ((FN.1 ⟨i,(h.2 rfl).symm⟩).2 ⟨_,f⟩).elim)).symm⟩,?_⟩,rfl⟩
 rintro⟨j,eq⟩;have e:Y.sx j.1=x:=cArg fst eq;exact j.2 _ (Y.px j.1).sm (e▸hit)
lemma finish_at_entry {z:V × Bool} (fin:z∈ran (W.Cw X).AF) (hit:z.1∈X):
  ∃v∉X,W.edge v z.1:=by
 obtain⟨i,rfl⟩:=fin;rw[Ff (W:=W) (X:=X) i] at hit ⊢
 have⟨j,l,h,out⟩:=i.outside
 have lt:i.lo< i.hi:=by by_contra! le;exact out ((show i.hi=j by omega)▸hit)
 have eq:i.hi-1+1=i.hi:=by omega
 have bound:=i.bound
 have clear:=i.Kk (k:=i.hi-1) (by omega) (by omega)
 rw[eq] at clear
 exact⟨_,clear.rr (λn=>n hit),Dp.2 ⟨i.idx,_,by omega,rfl,cArg _ eq⟩⟩
namespace HoleRouting
variable (H:HoleRouting W Y X)
def roots:=X∩ran W.sx
def reached:Set V:={x | ∃s∈(roots (W:=W) (X:=X)),Steps H.edge s x}
def diagram:DG V:=⟨H.reached,λx y=>x∈H.reached/\H.edge x y,W.kept X⟩
lemma reaches {x y} (a:x∈H.reached) (e:H.edge x y):y∈H.reached:=by
 have⟨s,m,p⟩:=a;exact⟨s,m,p.tail e⟩
lemma root_free {x} (m:x∈roots (W:=W) (X:=X)) {u} (e:H.edge u x):False:=by
 have no:=(EO.1 m.2).2
 rcases e with k|⟨a,n,sz,_,fin⟩
 ·exact no ⟨_,k.1⟩
 have⟨z,h,eq⟩:=(H.finish a n sz).1
 have en:=eq.trans fin
 have⟨v,_,p⟩:=finish_at_entry h (en▸m.1);exact no ⟨v,en▸p⟩
lemma diagram_warp:H.diagram.Au:=by
 refine⟨λe=>⟨e.1,H.reaches e.1 e.2⟩,λe f=>H.next e.2 f.2,λe f=>H.prev e.2 f.2,?_⟩
 constructor;intro x
 by_cases h:x∈H.reached
 ·obtain⟨s,m,p⟩:=h
  induction p with
  | refl=>exact .intro _ (λ_ e=>(H.root_free m e.2).elim)
  | tail _ e ih=>exact .intro _ (λ_ f=>H.prev e f.2▸ih)
 ·exact .intro _ (λ_ e=>(h (H.reaches e.1 e.2)).elim)
lemma diagram_starts:H.diagram.ia=roots (W:=W) (X:=X):=by
 ext x;constructor
 ·intro h;have⟨s,m,p⟩:=h.1
  rcases p.cases_tail with rfl|⟨u,q,e⟩
  ·exact m
  ·exact(h.2 u ⟨⟨s,m,q⟩,e⟩).elim
 ·exact λm=>⟨⟨x,m,.refl⟩,λ_ e=>H.root_free m e.2⟩
lemma location {x} (h:x∈H.diagram.vx):x∈W.vx∩X∨x∈ran W.AF:=by
 have⟨s,root,p⟩:=h
 rcases p.cases_tail with rfl|⟨u,_,e⟩
 ·exact oIl ⟨(EO.1 root.2).1,root.1⟩
 ·rcases e with k|⟨a,n,sz,_,eq⟩
  ·exact oIl ⟨(W.Kj.Ar k.1).2,k.2.2⟩
  have⟨z,h,fin⟩:=(H.finish a n sz).1;have ex:=fin.trans eq
  by_cases hit:z.1∈X
  ·have⟨_,_,e⟩:=finish_at_entry h hit;exact oIl ⟨ex▸(W.Kj.Ar e).2,ex▸hit⟩
  ·exact oIr (ex▸fractured_finish_outside h hit)
lemma diagram_sinks {x} (m:x∈H.diagram.tm):
 x∈ran W.AF\/∃a:W.holeSources Y X,a.1.1=x/\(H.trace a).size=none:=by
 rcases H.location m.1 with inside|done
 ·by_cases t:x∈ran W.AF
  ·exact oIl t
  have⟨y,e⟩:∃y,W.edge x y:=jab (λno=>t (FN.2 ⟨inside.1,no⟩))
  have⟨a,eq⟩:=start_at_exit (Y:=Y) inside.2 (λhit=>m.2 y ⟨m.1,oIl ⟨e,inside.2,hit⟩⟩) e
  refine oIr ⟨a,eq,?_⟩
  cases h:(H.trace a).size with
  | none=>rfl
  | some n=>exact(m.2 _ ⟨m.1,oIr ⟨a,n,h,eq,rfl⟩⟩).elim
 ·exact oIl done
lemma diagram_rays (r:ℕ ↪ V) (path:∀n,H.diagram.edge (r n) (r (n+1))):
  ∀n,∃k≥n,H.strong (r k) (r (k+1))/\¬H.diagram.BL (r k) (r (k+1)):=by
 intro n;have⟨k,le,h⟩:=H.rays r (λj=>(path j).2) n;refine⟨k,le,h,?_⟩
 have⟨a,_,_,eq,_⟩:=h;intro mark;exact hole_no_kept_out a.2.1 (eq▸mark)
end HoleRouting
end FWp
namespace Ladder
variable {I:Type}[LinOrd I]{y:I->V} (L:Ladder G A B y)
structure Sliced (i j:I) (X:Set V) (Y:FWp G):Prop where
 starts:ran Y.sx=L.T i \X
 avoids:∀l,∀x∈wS (Y.px l),x∉X
 rows:∀l,∃(k:L.T i) (t:L.T j),Y.sx l=k.1 ∧ L.s j t=L.s i k ∧
   (wS (L.p j t))=(wS (L.p i k)).dropLast ++ (wS (Y.px l))
lemma intervalGuide {i j:I} (le:i<=j) {X:Set V}
  (chg:L.Ei i j⊆X) (close:∀x∈X,L.Fn x⊆X):
  ∃Y:FWp G,L.Sliced i j X Y/\ran Y.sx=L.T i \X/\ran Y.AF=L.T j \X/\(∀t,∀x∈wS (Y.px t),x∉X)/\∀t,∀x∈wS (Y.px t),x∈(Rf G B (L.T i) \L.T i)ᶜ∩Rf G B (L.T j):=by
 obtain⟨b,w,h,d⟩:=L.Ir le
 let K:={t:L.T i // t.1∉X}
 let Y:FWp G:=⟨K,λk=>k.1.1,_,_,λk=>(h k.1).1,
   λa c ne=>d (λe=>ne (sEx e))⟩
 have track (t) (k:L.T t):k.1∈L.track (L.s t k):=⟨t,k,rfl,(L.p t k).em⟩
 have ps (k:K):=jab λno=>
  k.2 (chg (oIl ⟨k.1,no,track i k.1⟩))
 have off (t:K) (x) (m:x∈wS (w t.1)):x∉X:=λhx=>
  t.2 (close x hx ⟨_,((h t.1).2.2 x m).1,track i t.1⟩)
 have starts:ran Y.sx=L.T i \X:=Set.ext (λx=>⟨λ⟨k,e⟩=>e▸⟨k.1.2,k.2⟩,λm=>⟨⟨⟨x,m.1⟩,m.2⟩,rfl⟩⟩)
 refine⟨Y,⟨starts,off,(λ(l:K)=>by
  obtain⟨t,_,same,eq⟩:=(h l.1).2.1 (ps l)
  refine⟨l.1,t,rfl,same,?_⟩;change _=_ ++ (wS (w l.1))
  conv_rhs=>rw[←(w l.1).ct]
  rw[eq,←List.singleton_append,←List.append_assoc,(L.p i l.1).dropLast_support_concat])⟩,starts,?_,off,?_⟩
 swap
 ·intro t x hx;grind (splits := 3)
 ext x;constructor
 ·rintro⟨k,rfl⟩;obtain⟨t,eq,_,_⟩:=(h k.1).2.1 (ps k)
  exact⟨show b k.1∈L.T j from eq▸t.2,off k _ (w k.1).em⟩
 ·rintro⟨mem,out⟩;let t:L.T j:=⟨x,mem⟩
  obtain⟨k,eq⟩:=(jab λno=>out (chg (oIr ⟨t,no,track j t⟩)))
  have notin:k.1∉X:=λhit=>out (close _ hit ⟨_,eq▸track i k,track j t⟩)
  obtain⟨v,atV,same,_⟩:=(h k).2.1 ⟨t,eq.symm⟩
  have ident:v=t:=jab λne=>dm (L.Ae j ne) (L.p j v).sm (by rw[same.trans eq];exact(L.p j t).sm)
  exact⟨⟨k,notin⟩,atV.trans (cArg val ident)⟩
lemma intervalRouting {i j:I} (le:i<=j) {X:Set V}
  (chg:L.Ei i j⊆X) (close:∀x∈X,L.Fn x⊆X)
  (W:FWp G) (src:ran W.sx=L.T i) (sink:ran W.AF⊆L.T j):
  ∃(Y:FWp G) (H:FWp.HoleRouting W Y X),
   L.Sliced i j X Y/\ran Y.sx=L.T i \X/\ran Y.AF=L.T j \X/\(∀a:W.holeSources Y X,a.1.1∈X)/\(∀a n,(H.trace a).size=some n->(H.trace a).Ba n∈X)/\H.diagram.vx⊆X:=by
 have⟨Y,slice,ys,yt,avoid,_⟩:=L.intervalGuide le chg close
 have⟨H⟩:=FWp.routeHoles (W:=W) (Y:=Y) (X:=X) (λ_ m=>(ys.le m).1) (λ_ m=>src.ge m.1)
  (λ_ m=>oIr (src.le m)) (λ_ m=>oIr (sink m)) (λ t x (mem:x∈wS (Y.px t)) (hx:x∈L.T i)=>by
   have⟨u,e⟩:=ys.ge (int hx (avoid t x mem))
   exact e.symm.trans (cArg Y.sx (jab λne=>dm (Y.Aj ne) (Y.px u).sm (e▸mem)))) (λ t x (mem:x∈wS (Y.px t)) (hx:x∈L.T j)=>by
   have⟨u,e⟩:=yt.ge (int hx (avoid t x mem))
   exact e.symm.trans (cArg Y.AF (jab λne=>dm (Y.Aj ne) (Y.px u).em (e▸mem))))
 have ends (a n) (sz:(H.trace a).size=some n):(H.trace a).Ba n∈X:=by
  by_contra no
  have⟨⟨z,h,eq⟩,off⟩:=H.finish a n sz
  have⟨u,e⟩:=yt.ge (int (sink (FWp.fractured_finish_outside h (eq▸no))) (eq▸no))
  exact off ⟨⟨u,avoid u⟩,e.trans eq▸(Y.px u).em⟩
 refine⟨Y,H,slice,ys,yt,(λ(a:W.holeSources Y X)=>by
  by_contra no
  have⟨m,tag⟩:=FWp.fractured_start_outside a.2.1 no
  have⟨u,e⟩:=ys.ge (int (src.le m) no)
  exact a.2.2 ⟨⟨u,avoid u⟩,Prod.ext e tag.symm⟩),ends,?_⟩
 rintro x ⟨r,start,p⟩;rcases p.cases_tail with rfl|⟨_,_,e⟩
 ·exact start.1
 ·rcases e with kept|⟨a,n,sz,_,eq⟩
  ·exact kept.2.2
  ·exact eq▸ends a n sz
end Ladder
namespace Fa
variable {W Y:FWp G} (Q:Fa W Y)
lemma retained_edge {x y} (e:Q.retained x y):Y.edge x y:=by
 have⟨i,n,h,k,_⟩:=e
 have lt:=(jav.mp k).1;rw[wLen] at lt
 exact FWp.Dp.mpr ⟨i,n,by omega,soInj (((Y.px i).gp (by omega)).trans h),
   soInj (((Y.px i).gp (by omega)).trans k)⟩
lemma different_out {x y z} (a:Q.CL x y) (b:Q.retained x z):False:=by
 have⟨_,_,h,_,c⟩:=b;have d:=Q.AZ a h;omega
lemma different_in {x y z} (a:Q.CL y x) (b:Q.retained z x):False:=by
 have⟨_,_,_,h,c⟩:=b;have d:=Q.AY a h;omega
lemma next {x y z} (e:Q.Fl x y) (f:Q.Fl x z):y=z:=by
 rcases e with e|e <;>rcases f with f|f
 ·exact FWp.EM (Q.Cs e) (Q.Cs f)
 ·exact(Q.different_out e f).elim
 ·exact(Q.different_out f e).elim
 ·exact FWp.EM (Q.retained_edge e) (Q.retained_edge f)
lemma prev {x y z} (e:Q.Fl y x) (f:Q.Fl z x):y=z:=by
 rcases e with e|e <;>rcases f with f|f
 ·exact FWp.Fg (Q.Cs e) (Q.Cs f)
 ·exact(Q.different_in e f).elim
 ·exact(Q.different_in f e).elim
 ·exact FWp.Fg (Q.retained_edge e) (Q.retained_edge f)
private lemma finite_phases {P R S:Bo V} {locked:V->Prop}
 (finiteP:∀f:ℕ->V,(∀n,P (f n) (f (n+1)))->False)
 (finiteR:∀f:ℕ->V,(∀n,R (f n) (f (n+1)))->False)
 (pieces:∀{x y},S x y->P x y\/R x y)
 (lock:∀{x y},locked x->S x y->locked y/\R x y)
 (turn:∀{x y z},P x y->S y z->¬P y z->locked z)
 (f:ℕ->V) (edges:∀n,S (f n) (f (n+1))):False:=by
 have free (n):¬locked (f n):=by
  intro h;have later (k:ℕ):locked (f (n+k)):=by
   induction k with
   | zero=>exact h
   | succ k ih=>exact(lock ih (edges _)).1
  exact finiteR _ (λk=>(lock (later k) (edges _)).2)
 by_cases some:∃n,P (f n) (f (n+1))
 ·have⟨n,h⟩:=some;apply finiteP (λk=>f (n+k));intro k
  induction k with
  | zero=>exact h
  | succ k ih=>exact jab λno=>free _ (turn ih (edges _) no)
 ·exact finiteR f (λn=>(pieces (edges n)).rl (λp=>some ⟨n,p⟩))
lemma finite_forward (f:ℕ->V) (p:∀n,Q.Fl (f n) (f (n+1))):False:=by
 apply finite_phases (P:=Q.CL) (R:=Y.edge) (locked:=Q.suffix)
  (λa h=>W.GK a (λn=>Q.Cs (h n))) Y.GK (λe=>e.imp_right Q.retained_edge) _ _ f p
 ·intro x y h e;refine⟨Q.KP h e,?_⟩;rcases e with a|b
  ·have⟨_,_,k,le⟩:=h;exact((Q.AZ a k).2.not_ge le).elim
  ·exact Q.retained_edge b
 ·intro x y z e f n
  obtain⟨i,k,atY,az,lt|le⟩:=f.rl n
  ·exact(lt.not_ge (Q.AY e atY).1.le).elim
  ·exact⟨i,k+1,az,le.trans (lS _)⟩
lemma finite_backward (f:ℕ->V) (p:∀n,Q.Fl (f (n+1)) (f n)):False:=by
 let locked (x:V):=∃i k,Y.Ay i k x/\k<=Q.lo i
 apply finite_phases (P:=λx y=>Q.CL y x) (R:=λx y=>Y.edge y x)
  (S:=λx y=>Q.Fl y x) (locked:=locked)
  (λa h=>Jv W a (λn=>Q.Cs (h n))) (Jv Y) (λe=>e.imp_right Q.retained_edge) _ _ f p
 ·intro x y h e;have⟨i,k,atX,le⟩:=h;rcases e with a|a
  ·exact((Q.AY a atX).1.not_ge le).elim
  ·refine⟨?_,Q.retained_edge a⟩;have⟨j,n,atY,h,_⟩:=a
   obtain⟨rfl,rfl⟩:=Y.Ck atX h;exact⟨_,n,atY,(lS _).trans le⟩
 ·intro x y z e f n;obtain⟨i,k,az,atY,lt|le⟩:=f.rl n
  ·exact⟨i,k,az,lt.le⟩
  ·have d:=(Q.AZ e atY).2;omega
end Fa
namespace AB
variable {W Y:FWp G} (Q:AB W Y)
def switched:DG V:=⟨Y.vx∪{x|x=Q.Ba 0\/∃j,Q.liveAt j/\x∈wS (Q.link j)},
 Q.Fo,λ_ _=>True⟩
lemma switched_warp (s:Q.AP):Q.switched.Au:=by
 refine⟨?_,λe f=>s.FX.next (s.JZ.1 e) (s.JZ.1 f),
  λe f=>s.FX.prev (s.JZ.1 e) (s.JZ.1 f),?_⟩
 ·intro x y e;rcases e with ⟨j,live,_,h⟩|⟨i,n,a,b,_⟩
  ·exact⟨oIr (oIr ⟨j,live,h.subset (by simp)⟩),oIr (oIr ⟨j,live,h.subset (by simp)⟩)⟩
  ·exact⟨oIl ⟨i,jbd a⟩,oIl ⟨i,jbd b⟩⟩
 ·exact wellFounded_iff_isEmpty_descending_chain.2 ⟨λ⟨f,h⟩=>s.FX.finite_backward f (λn=>s.JZ.1 (h n))⟩
lemma switched_terminates (s:Q.AP):wF (λx y=>Q.switched.edge y x):=
 wellFounded_iff_isEmpty_descending_chain.2 ⟨λ⟨f,h⟩=>s.FX.finite_forward f (λn=>s.JZ.1 (h n))⟩
def ends:Set V:={x|x=Q.Ba 0\/∃n,Q.size=some n/\x=Q.Ba n}
def vertices:Set V:={x|x=Q.Ba 0\/∃j,Q.liveAt j/\x∈wS (Q.link j)}
def interior:=Q.vertices \ Q.ends
end AB
namespace FWp.HoleRouting
open Relation
variable {W Y:FWp G}{X:Set V} (H:HoleRouting W Y X)
lemma clear_interior (a):Dj (H.trace a).interior X:=by
 apply dr;rintro x ⟨h,notEnd⟩ hit;rcases h with eq|⟨j,live,mem⟩
 ·exact notEnd (oIl eq)
 ·exact notEnd (H.boundary a j live x mem hit)
lemma leaves (a) (hit:a.1.1∈X):¬(H.trace a).vertices⊆X:=by
 let q:=H.trace a
 have go (k) (sz:q.size=some k):0<k:=jbq (λeq=>H.live a hit (eq▸sz))
 have⟨i,link⟩:=q.ff 0 go (by
  cases h:q.back 0 with
  | false=>rfl
  | true=>
   have⟨i,m⟩:=q.rf 0 go h
   have atS:q.Ba 0∈wS (q.link 0).reverse:=by simp
   exact(H.off a (H.start a ▸ ⟨i,m.subset atS⟩)).elim)
 have pos:0<(q.link 0).length:=by
  by_contra! h;exact q.nt 0 go (walkZero.1 ⟨_,jbm h⟩)
 let p:=q.link 0
 have one:1<(wS p).length:=by dsimp only[p];rw[wLen];omega
 have first:(wS p)[0]=a.1.1:=by simpa only[Walk.support_getElem_zero] using H.start a
 intro sub
 have inX:(wS p)[1]∈X:=sub (oIr ⟨0,go,List.getElem_mem ..⟩)
 exact hole_no_kept_out a.2.1 ⟨first▸ ⟨i,(AB.Ht (s:=wS p) (k:=0) one).trans link⟩,hit,inX⟩
lemma hole_row (a:W.holeSources Y X) (hit:a.1.1∈X):
 ∃k:W.Ix,a.1.1∈wS (W.px k) ∧ (∃u∈wS (W.px k),u∉X) ∧ ∃v,W.edge a.1.1 v:=by
 have⟨r,m⟩:=a.2.1
 have eq:(W.px r.idx).getVert r.lo=a.1.1:=cArg fst m
 have⟨k,l,b,out⟩:=r.outside
 have lt:r.lo<r.hi:=by by_contra! le;exact out ((show k=r.lo by omega)▸eq▸hit)
 exact⟨r.idx,eq▸(W.px r.idx).getVert_mem_support _,⟨_,(W.px r.idx).getVert_mem_support k,out⟩,
  _,Dp.2 ⟨_,r.lo,lt.trans_le r.bound,eq,rfl⟩⟩
lemma terminal {x} (hit:x∈X) (tm:x∈ran W.AF) {v} (e:H.edge x v):False:=by
 rcases e with e|⟨a,_,_,eq,_⟩
 ·exact(FN.1 tm).2 ⟨_,e.1⟩
 have⟨_,_,_,out⟩:=hole_row a (eq▸hit);exact(FN.1 tm).2 (eq▸out)
lemma serves (i:W.Ix) (inside:∀x∈wS (W.px i),x∈X):
  W.sx i∈(H.diagram.Bh W.edge).AG {W.AF i}:=by
 have root:W.sx i∈H.reached:=⟨_,⟨inside _ (W.px i).sm,⟨i,rfl⟩⟩,.refl⟩
 have path (k) (le:k<=(W.px i).length):
   (W.px i).getVert k∈H.reached/\EqvGen (H.diagram.Bh W.edge).edge (W.sx i) ((W.px i).getVert k):=by
  induction k with
  | zero=>simpa using int root (EqvGen.refl (r:=(H.diagram.Bh W.edge).edge) (W.sx i))
  | succ k ih=>
   have⟨old,walk⟩:=ih (Nat.le_of_succ_le le)
   have kept:W.kept X ((W.px i).getVert k) ((W.px i).getVert (k+1)):=⟨Dp.2 ⟨i,k,le,rfl,rfl⟩,
    inside _ ((W.px i).getVert_mem_support _),inside _ ((W.px i).getVert_mem_support _)⟩
   exact⟨H.reaches old (oIl kept),.trans _ _ _ walk (.rel _ _ ⟨⟨old,oIl kept⟩,kept,kept.1⟩)⟩
 refine⟨root,_,Set.mem_singleton _,?_⟩
 simpa using (path _ lR).2
end FWp.HoleRouting
namespace DG
open Relation
variable {D R:DG V}
def joined (D R:DG V):DG V:=
 ⟨D.vx∪R.vx,λx y=>D.edge x y\/R.edge x y,
   λx y=>(D.edge x y/\D.BL x y)\/(R.edge x y/\R.BL x y)⟩
variable (d:D.Au) (r:R.Au)
  (meet:D.vx∩R.vx⊆D.tm∩R.ia)
include d r meet
lemma separate_out {x y z} (e:D.edge x y) (f:R.edge x z):False:=
 (meet ⟨(d.Ar e).1,(r.Ar f).1⟩).1.2 _ e
lemma separate_in {x y z} (e:D.edge y x) (f:R.edge z x):False:=
 (meet ⟨(d.Ar e).2,(r.Ar f).2⟩).2.2 _ f
lemma joined_warp:(D.joined R).Au:=by
 refine⟨?_,?_,?_,?_⟩
 ·rintro x y (e|e)
  ·exact⟨oIl (d.Ar e).1,oIl (d.Ar e).2⟩
  ·exact⟨oIr (r.Ar e).1,oIr (r.Ar e).2⟩
 ·rintro x y z (e|e) (f|f)
  ·exact d.next e f
  ·grind [separate_out]
  ·grind [separate_out]
  ·exact r.next e f
 ·rintro x y z (e|e) (f|f)
  ·exact d.prev e f
  ·grind [separate_in]
  ·grind [separate_in]
  ·exact r.prev e f
 ·have left (x) (hx:x∈D.vx):Acc (D.joined R).edge x:=by
   induction x using d.Dl.induction with
   | h x ih=>
    constructor; rintro y (e|e)
    ·exact ih y e (d.Ar e).1
    ·exact((meet ⟨hx,(r.Ar e).2⟩).2.2 y e).elim
  constructor;intro x
  induction x using r.Dl.induction with
  | h x ih=>exact .intro _ (λy e=>e.elim (λf=>left y (d.Ar f).1) (ih y))
lemma joined_anchor {real:Bo V}
 (served:∀x∈D.tm,x∈R.vx->(∃y,R.edge x y)->x∈(R.Bh real).AG B):
 Ch real A B D (D.joined R):=by
 refine⟨ λ_ h=>oIl h,λ_ _ e=>⟨oIl e.1,oIl ⟨e.1,e.2.1⟩,e.2.2⟩,?_,?_⟩
 ·intro x hx;by_cases left:∃y,D.edge x y
  ·have⟨y,e⟩:=left;refine oIr (oIl ⟨y,e,oIl e,λtag=>oIl ⟨e,tag⟩,?_⟩)
   exact λtag=>tag.elim And.right (λf=>(separate_out d r meet e f.1).elim)
  have term:x∈D.tm:=⟨hx,λy e=>left ⟨y,e⟩⟩
  by_cases next:∃y,R.edge x y
  ·have⟨_,b,hb,p⟩:=served x term (r.Ar next.cs).1 next
   exact oIr (oIr ⟨oIl hx,b,hb,EqvGen.mono (λ_ _ e=>⟨oIr e.1,oIr ⟨e.1,e.2.1⟩,e.2.2⟩) _ _ p⟩)
  ·exact oIl ⟨term,oIl hx,λy e=>e.elim (term.2 y) (λf=>next ⟨y,f⟩)⟩
 ·intro y hy x e;rcases e with old|new
  ·exact oIl ⟨x,old,oIl (oIl old)⟩
  ·exact((meet ⟨hy,(r.Ar new).2⟩).2.2 x new).elim
lemma joined_rays {strong:Bo V}
 (old:∀p:ℕ ↪ V,(∀k,D.edge (p k) (p (k+1)))->∀n,∃k≥n,strong (p k) (p (k+1))/\¬D.BL (p k) (p (k+1)))
 (new:∀p:ℕ ↪ V,(∀k,R.edge (p k) (p (k+1)))->∀n,∃k≥n,strong (p k) (p (k+1))/\¬R.BL (p k) (p (k+1)))
 (p:ℕ ↪ V) (edges:∀k,(D.joined R).edge (p k) (p (k+1))):
 ∀n,∃k≥n,strong (p k) (p (k+1))/\¬(D.joined R).BL (p k) (p (k+1)):=by
 by_cases hit:∃k,p k∈R.vx
 ·have⟨k,hk⟩:=hit
  have step {n} (h:p n∈R.vx):R.edge (p n) (p (n+1)):=by
   rcases edges n with e|e
   ·exact((meet ⟨(d.Ar e).1,h⟩).1.2 _ e).elim
   ·exact e
  have inside (j:ℕ):p (k+j)∈R.vx:=by
   induction j with
   | zero=>exact hk
   | succ j ih=>exact(r.Ar (step ih)).2
  intro n;have⟨j,le,s,b⟩:=new ⟨λj=>p (k+j),λ_ _ eq=>aLC (p.injective eq)⟩ (λj=>step (inside j)) n
  exact⟨k+j,by omega,s,λmark=>mark.elim (λf=>separate_out d r meet f.1 (step (inside j))) (λf=>b f.2)⟩
 ·have w (n):=(edges n).rr (λe=>hit ⟨n,(r.Ar e).1⟩)
  intro n;have⟨k,le,s,b⟩:=old p w n
  exact⟨k,le,s,λmark=>mark.elim (λf=>b f.2) (λf=>hit ⟨k,(r.Ar f.1).1⟩)⟩
end DG
namespace Ladder
variable {I:Type}[LinOrd I]{y:I->V} (L:Ladder G A B y)
lemma intervalBlueprint {i j:I} (le:i<=j) {X Z:Set V}{κ:Bl}
 (changes:L.Ei i j⊆X) (close:∀x∈X,L.Fn x⊆X) (small:mk'' X<=κ)
 (inside:X⊆Z∩Rf G B (L.T j)) (stable:X∩L.T j⊆Ad L.T)
 (W:FWp G) (src:ran W.sx=L.T i) (sink:ran W.AF⊆L.T j):
 ∃(Y:FWp G) (H:FWp.HoleRouting W Y X),
  L.Sliced i j X Y/\H.diagram.DD L.trackDiagram W.edge H.connector H.strong (X∩L.T i) B (L.T j) Z
   {x|∃a:W.holeSources Y X,a.1.1=x/\(H.trace a).size=none} G κ/\H.diagram.Fb (L.T j) (Ad L.T)/\H.diagram.vx⊆X/\
  (∀a:W.holeSources Y X,a.1.1∈X)/\(∀a n,(H.trace a).size=some n->(H.trace a).Ba n∈X)/\
  ∀k:W.Ix,(∀x∈wS (W.px k),x∈X)->W.AF k∈B->W.sx k∈(H.diagram.Bh W.edge).AG B:=by
 have⟨Y,H,slice,_,_,starts,ends,sub⟩:=L.intervalRouting le changes close W src sink
 refine⟨Y,H,slice,⟨H.diagram_warp,?_,λ_ m=>(inside (sub m)).2,λ_ m=>oIl ((H.diagram_starts.trans (cArg (X∩·) src)).ge m),
   λ_ m=>(inside (sub m)).1,(cardSub (λx h=>sub h.1)).trans small,
   H.diagram_rays,?_⟩,λ_ m=>stable ⟨sub m.1.1,m.2⟩,sub,starts,ends,?_⟩
 ·intro x y e;exact⟨lef,λn=>e.2.rl n⟩
 ·intro x m;exact(H.diagram_sinks m).elim (λh=>oIr (sink h)) oIl
 ·intro k on hb;have⟨h,b,eq,p⟩:=H.serves k on
  exact⟨h,b,sSg.1 eq ▸hb,p⟩
open Set Cardinal
def slab (i j:I):Set V:=(Rf G B (L.T i) \L.T i)ᶜ∩Rf G B (L.T j)
lemma slab_free_after {i j:I} (le:i<=j) {P:Set V} (roof:P⊆Rf G B (L.T j))
 (free:let U:=((Rf G B (L.T i) \L.T i)∪P)ᶜ
       FW (G.ind U) (val ⁻¹' L.T i) (val ⁻¹' B)):
 let D:=L.slab i j \P
 FW (G.ind D) (val ⁻¹' L.T i) (val ⁻¹' L.T j):=by
 let F:=(Rf G B (L.T i) \L.T i)∪P;let U:=Fᶜ;let H:=G.ind U
 let T:Set U:=val ⁻¹' L.T j;let D:=L.slab i j \P
 have eq (u:U):=DY (uS (sS.trans (L.mono le)) roof) u
 let e:D ≃ Rf H (val ⁻¹' B) T:={
  toFun:=λd=>let u:U:=⟨d.1,λh=>h.elim d.2.1.1 d.2.2⟩;⟨u,(eq u).2 d.2.1.2⟩
  invFun:=λv=>⟨v.1.1,⟨λh=>v.1.2 (oIl h),(eq _).1 v.2⟩,λh=>v.1.2 (oIr h)⟩
  left_inv:=λ_=>rfl
  right_inv:=λ_=>rfl }
 exact (free.Cc (T:=T) (λu h=>(eq u).2 (L.mono le (Ac h)))).Av ⟨e,Iff.rfl⟩
lemma prescribedInterval {i j:I} (le:i<=j) {X:Set V}{κ:Bl} (inf:az0<=κ)
 (changes:L.Ei i j⊆X) (close:∀x∈X,L.Fn x⊆X) (small:#X<=κ)
 (repair:∀ν,az0<=ν->ν<=κ->Af ν)
 {z b:V} (hz:z∈L.T i) (hb:b∈L.T j) (p:wk G z b) (simple:p.IsPath)
 (on:∀x∈wS p,x∈X∩L.slab i j) (only:∀x∈wS p,x∈L.T i->x=z)
 (free:let U:=((Rf G B (L.T i) \L.T i)∪{x|x∈wS p})ᶜ
       FW (G.ind U) (val ⁻¹' L.T i) (val ⁻¹' B)):
 ∃W:FWp G,ran W.sx=L.T i/\ran W.AF⊆L.T j/\((L.T i∩L.T j) \ {z}⊆ran W.AF)/\(∀k,(∃u∈wS (W.px k),u∉X)->∀x∈wS (W.px k),x∈L.T j->x=W.AF k)/\
  (∀k,∀x∈wS (W.px k),x∈L.slab i j)/\∃k,W.sx k=z/\W.AF k=b/\(wS (W.px k))=wS p:=by
 have⟨Y,_,ys,yt,out,sl⟩:=L.intervalGuide le changes close
 let D:=L.slab i j \ {x|x∈wS p}
 let C:Set D:=val ⁻¹' L.T i
 let T:Set D:=val ⁻¹' L.T j
 let S:Set C:={a|a.1.1∈X}
 let O:=C \ val '' S
 have rows (a:O):∃k:Y.Ix,Y.sx k=a.1.1:=by
  exact ys.ge ⟨a.2.1,λhit=>a.2.2 ⟨⟨a.1,a.2.1⟩,hit,rfl⟩⟩
 let ix (a:O):=(rows a).choose
 have ie (a:O):=(rows a).cs
 have ij:iJ ix:=λa c eq=>sEx (sEx ((ie a).symm.trans ((cArg Y.sx eq).trans (ie c))))
 have fits (k) (x) (m:x∈wS (Y.px k)):x∈D:=⟨sl k x m,λh=>out k x m (on x h).1⟩
 let q (a:O):=
  ((Y.px (ix a)).ind D (fits (ix a))).copy (sEx (ie a)) rfl
 have sub (a:O) {x:D} (m:x∈wS (q a)):x.1∈wS (Y.px (ix a)):=by
  change x∈wS (Walk.copy _ _ _) at m;rw[wCopy] at m;exact Ah m
 have⟨t,w,ends,dis⟩:=repair (max az0 (#S)) (leMaxL ..) (max_le inf ((cardInj (f:=λa:S=>(⟨a.1.1.1,a.2⟩:X))
  (λ_ _ eq=>sEx (sEx (sEx (cArg (λv:X=>v.1) eq))))).trans small))
  D _ C T (L.slab_free_after le (λx h=>(on x h).2.2) free) S rfl (⟨ λ(a:O)=>⟨Y.AF (ix a),fits _ _ (Y.px _).em⟩,q,λa=>(yt.le ⟨ix a,rfl⟩).1,λa c ne=>dr λ_ h k=>
   dm (Y.Aj (λeq=>ne (ij eq))) (sub a h) (sub c k)⟩)
 let f:G.ind D ↪g G:=indEmb _
 choose tip target hit first using (λ(a:C)=>GC (C:=T) (w a).toPath.1 ⟨_,(w a).toPath.1.em,ends a⟩)
 let q' (a:C):=(w a).toPath.1.takeUntil _ (hit a)
 let paths (a:C):wk G a.1.1 (tip a).1:=(q' a).map f.toHom
 have proj (a:C) {x} (m:x∈wS (paths a)):∃v:D,v∈wS (q' a)/\v.1=x:=by
  change x∈wS (Walk.map _ _) at m;rw[wMap,lMp] at m;obtain⟨v,h,rfl⟩:=m;exact⟨v,h,rfl⟩
 have inR (a:C) {x} (m:x∈wS (paths a)):∃v:D,v∈wS (w a)/\v.1=x:=by
  obtain⟨v,h,rfl⟩:=proj a m;exact⟨v,(w a).ps ((w a).toPath.1.ts _ h),rfl⟩
 let s:Option C->V:=fun | none=>z | some a=>a.1.1
 let rows':(k:Option C)->wk G (s k) ((fun | none=>b | some a=>(tip a).1) k):=fun | none=>p | some a=>paths a
 let W:FWp G:=⟨_,s,_,rows',by
   rintro(_|a)
   ·exact simple
   ·exact((w a).toPath.2.takeUntil (hit a)).map f.injective,by
   rintro(_|a) (_|c) ne <;>apply dr <;>intro x h k
   ·exact ne rfl
   ·grind
   ·grind
   ·have⟨v,m,ev⟩:=inR a h;have⟨u,n,eu⟩:=inR c k
    have same:u=v:=sEx (eu.trans ev.symm)
    exact dm (dis (λe=>ne (cArg some e))) m (same▸n)⟩
 refine⟨W,?_,?_,?_,?_,?_,none,rfl,rfl,rfl⟩
 ·ext x;constructor
  ·grind
  ·intro m;by_cases onP:x∈wS p
   ·exact⟨none,(only x onP m).symm⟩
   ·exact⟨some ⟨⟨x,⟨⟨λh=>h.2 m,L.mono le (Ac m)⟩,onP⟩⟩,m⟩,rfl⟩
 ·rintro _ ⟨(_|a),rfl⟩
  ·exact hb
  ·exact target a
 ·rintro x ⟨⟨old,top⟩,ne⟩
  let a:C:=⟨⟨x,⟨⟨λh=>h.2 old,Ac top⟩,λm=>ne (only x m old:x=z)⟩⟩,old⟩
  exact⟨some a,cArg val (first a _ (q' a).sm top).symm ⟩
 ·rintro(_|a) ⟨u,hu,no⟩ x m top
  ·exact(no (on u hu).1).elim
  ·obtain⟨d,h,rfl⟩:=proj a m;exact cArg val (first a d h top)
 ·rintro(_|a) x h
  ·exact(on x h).2
  ·grind
end Ladder
namespace DG
open Set Relation
variable {D E:DG V}
def fromRoots (D:DG V) (S:Set V):DG V:=
 let keep:Set V:={x|∃s∈D.ia∩S,Steps D.edge s x}
 ⟨keep,λx y=>x∈keep/\D.edge x y,D.BL⟩
lemma fromRoots_vx {S:Set V} (d:D.Au):(D.fromRoots S).vx⊆D.vx:=by
 rintro x ⟨s,m,p⟩;rcases p.cases_tail with rfl|⟨_,_,e⟩
 ·exact m.1.1
 ·exact(d.Ar e).2
lemma fromRoots_warp (S:Set V) (d:D.Au):(D.fromRoots S).Au:=by
 refine⟨?_,λe f=>d.next e.2 f.2,λe f=>d.prev e.2 f.2,Subrelation.wf (λe=>e.2) d.Dl⟩
 rintro x y ⟨⟨s,m,p⟩,e⟩;exact⟨⟨s,m,p⟩,s,m,p.tail e⟩
lemma fromRoots_at_initial {S:Set V}{x} (old:x∈D.ia) (mem:x∈(D.fromRoots S).vx):
 x∈S/\x∈(D.fromRoots S).ia:=by
 have⟨s,m,p⟩:=mem;rcases p.cases_tail with rfl|⟨y,_,e⟩
 ·exact⟨m.2,⟨_,m,.refl⟩,λy e=>old.2 y e.2⟩
 ·exact(old.2 y e).elim
lemma fromRoots_tm {S:Set V} (d:D.Au):(D.fromRoots S).tm⊆D.tm:=
 λ_ m=>⟨fromRoots_vx d m.1,λy e=>m.2 y ⟨m.1,e⟩⟩
end DG
namespace Ladder
open Set
variable {I:Type}[LinOrd I]{y:I->V}{L:Ladder G A B y}
lemma attachInterval {X:Set V}{i j:I}{W Y:FWp G} (H:FWp.HoleRouting W Y X)
 {D:DG V} (d:D.Au) (roof:D.vx⊆Rf G B (L.T i))
 (src:ran W.sx=L.T i) (ins:H.diagram.vx⊆X) (sl:H.diagram.vx⊆L.slab i j):
 let R:=H.diagram.fromRoots D.tm
 (D.vx∩R.vx⊆D.tm∩R.ia)/\(D.joined R).Au/\∀real:Bo V,(∀x∈D.tm,x∈R.vx->(∃v,R.edge x v)->x∈(R.Bh real).AG B)->DG.Ch real A B D (D.joined R):=by
 let R:=H.diagram.fromRoots D.tm;let w:=H.diagram_warp;have r:=DG.fromRoots_warp D.tm w
 have meet:D.vx∩R.vx⊆D.tm∩R.ia:=by
  rintro x ⟨old,right⟩;have m:=DG.fromRoots_vx w right
  exact DG.fromRoots_at_initial (H.diagram_starts.ge ⟨ins m,src.ge (jab λno=>(sl m).1 ⟨roof old,no⟩)⟩) right
 exact⟨meet,DG.joined_warp d r meet,λ_=>DG.joined_anchor d r meet⟩
end Ladder
namespace DG
open Relation
lemma DD.weak_termination {D Y:DG V}{real imaginary strong A B T Z popular κ}
 (h:DD D Y real imaginary strong A B T Z popular G κ):
 wF (λx y=>D.edge y x/\¬(strong y x/\¬D.BL y x)):=by
 let:IsWellFounded V D.edge:=⟨h.warp.Dl⟩
 apply wellFounded_iff_isEmpty_descending_chain.2
 constructor;rintro⟨p,c⟩
 have⟨k,_,s,m⟩:=h.Er ⟨p,λ_ _ eq=>(strictMono_nat_of_lt_succ (λn=>rLOR (c n).1)).injective (cArg (ran' D.edge) eq)⟩ (λn=>(c n).1) 0
 exact(c k).2 ⟨s,m⟩
end DG
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][nM I]
  {y:I->V} (L:Ladder G A B y)
lemma stabilizeRight {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ)
 (reg:L.DC) (repair:∀ν,az0<=ν->ν<=κ->Af ν)
 (i:I) {C:Set I} (club:IsClub C) (Z seed:Set V) (small:#seed<=κ) (ins:seed⊆Z)
 (roof:∀x∈Z,∃j,x∈Rf G B (L.T j)) (changes:∀j,L.Ei i j⊆Z) (aux:∀j,L.earlier j⊆Z)
 (close:∀x∈Z,L.Fn x⊆Z)
 {K:Type} (valid:Bool->V->Option V->Set K) (inner verts:K->Set V)
 (size:∀p,#(verts p)<=κ)
 (supply:∀c,∀u∈Z \Ad L.T,∀v:Option V,(∀z∈v,z∈Z)->∃M,EK (valid c u v) inner verts κ Z M)
 {z b:V} (hz:z∈L.T i) (hb:b∈B) (p:wk G z b) (simple:p.IsPath)
 (path:∀x∈wS p,x∈seed/\x∈(Rf G B (L.T i) \L.T i)ᶜ)
 (only:∀x∈wS p,x∈L.T i->x=z)
 (free:let U:=((Rf G B (L.T i) \L.T i)∪{x|x∈wS p})ᶜ
       FW (G.ind U) (val ⁻¹' L.T i) (val ⁻¹' B)):
 ∃j>i,j∈C/\∃(X:Set V) (W Y:FWp G) (H:FWp.HoleRouting W Y X),
  seed⊆X/\#X<=κ/\X⊆Z∩Rf G B (L.T j)/\L.earlier j⊆X/\L.Ei i j⊆X/\(∀x∈X,L.Fn x⊆X)/\L.Sliced i j X Y/\X∩L.T j⊆Ad L.T/\W.vx⊆L.slab i j/\H.diagram.DD L.trackDiagram W.edge H.connector H.strong (X∩L.T i) B (L.T j) Z
   {x|∃a:W.holeSources Y X,a.1.1=x/\(H.trace a).size=none} G κ/\H.diagram.Fb (L.T j) (Ad L.T)/\H.diagram.vx⊆X/\z∈(H.diagram.Bh W.edge).AG B/\
  (∀x∈(L.T i∩L.T j) \ {z},∀v,¬H.diagram.edge x v)/\ran W.sx=L.T i/\H.diagram.vx⊆L.slab i j/\(∀a:W.holeSources Y X,a.1.1∈X \Ad L.T)/\
  (∀a n,(H.trace a).size=some n->(H.trace a).Ba n∈X)/\∀c,∀u∈X \Ad L.T,∀v:Option V,(∀x∈v,x∈X)->∃M,EK (valid c u v) inner verts κ X M:=by
 have⟨j,lt,inC,X,sd,xs,inZ,top,chg,ear,tracks,closed⟩:=
  L.existsX_colored_hammocks inf cf reg i club Z seed small ins roof changes aux close valid _ _ size supply
 have on (x) (m:x∈wS p):x∈X∩L.slab i j:=
  ⟨sd (path x m).1,(path x m).2,(inZ (sd (path x m).1)).2⟩
 have⟨v,mem,hv⟩:=(on b p.em).2.2 b hb .nil
 have⟨W,src,sink,pin,first,sl,t,az,ab,support⟩:=L.prescribedInterval lt.le inf chg tracks xs repair hz
  (lSg.1 mem▸hv) p simple on only free
 have⟨Y,H,slice,good,stable,sub,starts,ends,serves⟩:=L.intervalBlueprint lt.le chg tracks xs inZ top W src sink
 refine⟨j,lt,inC,X,W,Y,H,sd,xs,inZ,ear,chg,tracks,slice,top,(by rintro x ⟨k,h⟩;exact sl k x h),good,stable,sub,az▸serves t (λx m=>(on x (support▸m)).1) (ab▸hb),
  λ_ m _ e=>H.terminal (sub e.1) (pin m) e.2,src,?_,?_,ends,closed⟩
 ·intro x m;obtain⟨k,h⟩:x∈W.vx:=(H.location m).elim lef (λt=>(FWp.FN.1 t).1)
  exact sl k x h
 ·intro a;refine⟨starts a,?_⟩;rintro⟨k,perm⟩
  have⟨r,h,off,out⟩:=FWp.HoleRouting.hole_row a (starts a)
  let l:=max j k
  exact(FWp.FN.1 ⟨r,(first r off _ h (jab λmiss=>(Eg (by
   simpa only[←L.trim l] using L.mono (leMaxL j k)) ⟨(sl r _ h).2,miss⟩).2
   (L.trim l▸perm l (leMaxR j k)))).symm⟩).2 out
end Ladder
namespace DG
open Set Relation
variable {D:DG V}{S:Set V}{real:Bo V}
lemma fromRoots_service (w:D.Au) {x} (h:x∈(D.fromRoots S).vx)
 (served:x∈(D.Bh real).AG B):x∈((D.fromRoots S).Bh real).AG B:=by
 let R:=D.fromRoots S
 have reach {u v} (e:D.edge u v):u∈R.vx↔v∈R.vx:=by
  constructor
  ·rintro⟨s,k,p⟩;exact⟨s,k,p.tail e⟩
  ·rintro⟨s,k,p⟩;rcases p.cases_tail with rfl|⟨t,q,f⟩
   ·exact(k.1.2 u e).elim
   ·exact⟨s,k,w.prev f e▸q⟩
 have lift {u v} (p:EqvGen (D.Bh real).edge u v):
   (u∈R.vx↔v∈R.vx) ∧ (u∈R.vx->EqvGen (R.Bh real).edge u v):=by
  induction p with
  | rel u v e=>exact⟨reach e.1,λm=>.rel _ _ ⟨⟨m,e.1⟩,e.2⟩⟩
  | refl=>exact⟨Iff.rfl,λ_=>.refl _⟩
  | symm _ _ _ ih=>exact⟨ih.1.symm,λm=>.symm _ _ (ih.2 (ih.1.2 m))⟩
  | trans _ _ _ _ _ ih ij=>exact⟨ih.1.trans ij.1,λm=>.trans _ _ _ (ih.2 m) (ij.2 (ih.1.1 m))⟩
 have⟨_,b,hb,p⟩:=served;exact⟨h,b,hb,(lift p).2 h⟩
end DG
namespace Ladder
open Set Cardinal
variable {I:Type}[LinOrd I]{y:I->V} (L:Ladder G A B y)
lemma lowerPrefixes {i j:I}{X:Set V}{D:DG V}{κ:Bl}
 (chg:L.Ei i j⊆X) (close:∀x∈X,L.Fn x⊆X) (small:#X<=κ)
 (cover:∀x∈A,x∈D.ia∨(x∈L.trackDiagram.ia∧x∈L.trackDiagram.AG (L.T i)∧x∉L.trackDiagram.AG D.vx)):
 ∃W:FWp G,Dj W.vx D.vx ∧ W.vx⊆X∩Rf G B (L.T i) ∧W.Ej.tm⊆X∩L.T i ∧ #W.Ej.ia<=κ ∧ W.edge<=L.trackDiagram.edge ∧
  ∀x∈A,x∈D.ia∨x∈W.Ej.ia∨(x∈L.trackDiagram.ia∧x∈L.trackDiagram.AG (L.T j)∧x∉L.trackDiagram.AG (D.vx∪X)):=by
 let F:Set (L.T i):={k|L.s i k∈A∧k.1∈X∧Dj (L.track (L.s i k)) D.vx}
 let W:=(L.FJ i).subfamily F
 have member (t) (k) {x} (mem:x∈wS (L.p t k)):
   x∈L.track (L.s t k):=⟨t,k,rfl,mem⟩
 refine⟨W,dr ?_,?_,?_,?_,λ_ _ ⟨k,h⟩=>⟨i,k.1,h⟩,?_⟩
 ·rintro x ⟨k,h⟩;exact dm k.2.2.2 (member i k.1 h)
 ·rintro x ⟨k,h⟩
  exact⟨close _ k.2.2.1 ⟨_,member i k.1 (L.p i k.1).em,member i k.1 h⟩,L.BJ i k.1 h⟩
 ·rw[W.Ki];rintro _ ⟨k,rfl⟩;exact⟨k.2.2.1,k.1.2⟩
 ·rw[W.Kh];apply mRL.trans
  exact(cardInj (f:=λk:F=>(⟨k.1.1,k.2.2.1⟩:X)) (λ_ _ eq=>sEx (sEx (cArg (λt:X=>t.1) eq)))).trans small
 ·intro x hx;rcases cover x hx with h|⟨root,old,away⟩
  ·exact oIl h
  right
  have⟨u,mem⟩:=sUn.1 root.1
  have⟨t,k,src,on⟩:=mem
  have sourceAt:(x∈ran (L.FJ t).sx):=FWp.EO.2 ⟨⟨k,on⟩,λ⟨v,l,e⟩=>root.2 v ⟨t,l,e⟩⟩
  have⟨l,atX⟩:=sourceAt
  have self:x∈L.track x:=⟨t,l,atX,atX▸(L.p t l).sm⟩
  have⟨v,tr,vi⟩:=(L.EP self _).1 old
  let k:L.T i:=⟨v,vi⟩
  have eq:=L.FV tr vi
  have off:=dr λz m h=>away ((L.EP self _).2 ⟨z,m,h⟩)
  by_cases meets:∃w∈L.track x,w∈X
  ·have⟨w,tw,hw⟩:=meets
   rw[W.Kh];exact oIl ⟨⟨k,eq▸hx,close w hw ⟨x,tw,tr⟩,eq▸off⟩,eq⟩
  ·have⟨b,eb⟩:=(jab λno=>meets ⟨v,tr,chg (oIl ⟨k,no,eq▸tr⟩)⟩);refine oIr ⟨root,(L.EP self _).2 ⟨b,eb.trans eq ▸member j b (L.p j b).em,b.2⟩,?_⟩
   intro hit;have⟨w,tw,hw⟩:=(L.EP self _).1 hit;exact hw.elim (dm off tw) (λh=>meets ⟨w,tw,h⟩)
end Ladder
namespace Ladder
open Set Cardinal Order
lemma hammockReserve {K:Type} (a:Set K) (inner verts:K->Set V) (κ:Bl):
 ∃R:Set K,Aq a inner R ∧ #R<=succ κ ∧((∃N,Aq a inner N ∧ #N=succ κ)->#R=succ κ) ∧∀Z:Set V,(∀p∈R,verts p⊆Z)->∃H,EK a inner verts κ Z H:=by
 by_cases big:∃N,Aq a inner N ∧ #N=succ κ
 ·have⟨R,h,card⟩:=big
  have⟨H,sub,eq⟩:=lMIES.1 (card▸ le_succ κ)
  exact⟨R,h,card.le,λ_=>card,λ_ ins=>⟨H,⟨sub.trans h.1,h.2.subset sub⟩,eq.le,
   λp m=>ins p (sub m),oIr ⟨eq,R,h,card⟩⟩⟩
 ·have⟨R,h,small,pick⟩:=KT a inner (succ κ)
  have⟨H,sub,adm,cap,maximal⟩:=pick κ (le_succ κ)
  exact⟨R,h,small,λm=>(big m).elim,λ_ ins=>⟨H,adm,cap,λp m=>ins p (sub m),maximal⟩⟩
end Ladder
namespace FWp.HoleRouting
open Set Cardinal Order
variable {W Y:FWp G}{X:Set V} (H:HoleRouting W Y X)
abbrev large {K:Type} (a:Set K) (inner:K->Set V) (κ:Bl):=∃M,Aq a inner M ∧ #M=succ κ
lemma fixedLabels {K:Type}{valid:Bool->V->Option V->Set K}{inner verts:K->Set V}
 {κ:Bl} {top T Z:Set V} {guide:DG V}
 (old:H.diagram.DD guide W.edge H.connector H.strong A B T Z
   {x|∃a:W.holeSources Y X,a.1.1=x ∧ (H.trace a).size=none} G κ)
 (starts:∀a:W.holeSources Y X,a.1.1∈X \top)
 (ends:∀a n,(H.trace a).size=some n->(H.trace a).Ba n∈X)
 (closed:∀c,∀u∈X \top,∀v:Option V,(∀x∈v,x∈X)->∃M,Ladder.EK (valid c u v) inner verts κ X M)
 (sub:∀p,inner p⊆verts p) (encode:W.holeSources Y X->K)
 (inter:∀a,inner (encode a)⊆(H.trace a).interior)
 (visit:∀a,(H.trace a).vertices⊆verts (encode a))
 (admissible:∀a c,(c=true->∀n,(H.trace a).size=some n->¬Steps (H.trace a).Fo a.1.1 ((H.trace a).Ba n))->
   encode a∈valid c a.1.1 ((H.trace a).size.map (H.trace a).Ba)):
 H.diagram.DD guide G.Adj (λu v=>large (valid false u (some v)) inner κ)
  (λu v=>large (valid true u (some v)) inner κ) A B T Z
  (top∪{u|large (valid false u none) inner κ}) G κ:=by
 have fill a c (hc:c=true->∀n,(H.trace a).size=some n->¬Steps (H.trace a).Fo a.1.1 ((H.trace a).Ba n)):
    large (valid c a.1.1 ((H.trace a).size.map (H.trace a).Ba)) inner κ:=by
  have ep:∀x∈(H.trace a).size.map (H.trace a).Ba,x∈X:=by
   cases sz:(H.trace a).size with
   | none=>simp
   | some n=>simpa using ends a n sz
  have⟨M,m⟩:=closed c a.1.1 (starts a) _ ep
  exact m.fills sub (admissible a c hc) (λh=>H.leaves a (starts a).1 ((visit a).trans h))
    ((H.clear_interior a).mono_left (inter a))
 have ord a:=fill a false (by simp)
 refine {old with ambient:=?_,Er:=?_,CT:=?_}
 ·intro x y e;constructor
  ·intro mark;obtain⟨i,h⟩:W.edge x y:=(old.ambient e).1 mark;exact aOIS h
  ·intro un;obtain⟨a,n,sz,rfl,rfl⟩:=(old.ambient e).2 un;simpa[sz] using ord a
 ·intro r path n;have⟨k,le,⟨a,l,sz,src,dst,nd⟩,un⟩:=old.Er r path n
  refine⟨k,le,?_,un⟩
  grind (splits := 3)
 ·intro x h;rcases old.CT h with ⟨a,rfl,sz⟩|m
  ·exact .inl (.inr (by simpa[sz] using ord a))
  ·exact .inr m
end FWp.HoleRouting
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I]{y:I->V} (L:Ladder G A B y)
def deep (u:V):Set I:={i|u∈Rf G B (L.T i) \L.T i}
lemma deep_mono {i j:I} (le:i<=j) {u:V} (h:i∈L.deep u):j∈L.deep u:=by
 have sub:Rf G B (L.T i)⊆Rf G B (Es G B (L.T j)):=L.trim j▸L.mono le
 change u∈Rf G B (L.T j) \L.T j
 simpa only[←L.trim j] using Eg sub h
lemma deep_exists {u:V}{i:I} (m:u∈Rf G B (L.T i)) (off:u∉Ad L.T):(L.deep u).Nonempty:=by
 have h:∃j≥i,u∉L.T j:=by by_contra! h;exact off ⟨i,h⟩
 have⟨j,le,h⟩:=h;exact⟨j,L.mono le m,h⟩
variable [WfLT I] [NE I]
def gamma (u:V):I:=if h:(L.deep u).Nonempty then wfLt.min _ h else jaa I
lemma gamma_spec {u:V} (h:(L.deep u).Nonempty):IsLeast (L.deep u) (L.gamma u):=by
 rw[gamma,dP h];exact⟨wfLt.min_mem _ _,λ_ m=>leNotGt (wfLt.not_lt_min _ m)⟩
lemma gamma_between {i j:I}{u:V} (m:u∈L.slab i j) (off:u∉L.T j):i<L.gamma u ∧ L.gamma u<=j:=by
 have g:=L.gamma_spec ⟨j,⟨m.2,off⟩ ⟩;exact⟨ltNotGe (λle=>m.1 (L.deep_mono le g.1)),g.2 ⟨m.2,off⟩ ⟩
end Ladder
structure TraceData (V:Type) where
 u:V
 v:Option V
 verts:Set V
 small:verts.Countable
namespace TraceData
def ends (u:V) (v:Option V):Set V:={x|x=u∨v=some x}
def inner (d:TraceData V):=d.verts \ ends d.u d.v
end TraceData
namespace AB
variable {W Y:FWp G} (Q:AB W Y)
lemma countable_vertices:Q.vertices.Countable:=by
 apply ((cS (Q.Ba 0)).union (Set.countable_iUnion (λj:ℕ=>(wS (Q.link j)).fs.countable))).mono
 rintro x (h|⟨j,_,h⟩)
 ·exact .inl h
 ·exact .inr (sUn.2 ⟨j,h⟩)
def data:TraceData V:=⟨Q.Ba 0,Q.size.map Q.Ba,_,Q.countable_vertices⟩
lemma data_inner:Q.data.inner=Q.interior:=by
 have ends:TraceData.ends (Q.Ba 0) (Q.size.map Q.Ba)=Q.ends:=by
  ext x;cases h:Q.size <;>simp [TraceData.ends,AB.ends,h,eq_comm]
 exact cArg (Q.vertices \ ·) ends
end AB
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I][WfLT I][NE I]{y:I->V} (L:Ladder G A B y)
def punctured (u:V) (v:Option V):=(L.FJ (L.gamma u)).away (TraceData.ends u v)
def valid (c:Bool) (u:V) (v:Option V):Set (TraceData V):={d|d.u=u ∧ d.v=v ∧
 d.verts⊆Rf G B (L.T (L.gamma u)) ∧ ∃(W:FWp G) (Q:AB W (L.punctured u v)),
 Q.data=d ∧ NE Q.AP ∧ (c=true->∀n,Q.size=some n->¬Steps Q.Fo u (Q.Ba n))}
def forbidden (D:DG V) (i j:I):Set V:=((D.vx∪⋃x:D.vx,L.Fn x.1)∪L.Ei i j)∪L.earlier j
omit [NE I] in
lemma forbidden_small [RegOrder I] {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ)
 (reg:L.DC) {D:DG V} (w:D.Au) (sm:#D.ia<=κ) (i j:I):#(L.forbidden D i j)<=κ:=by
 have d:=w.JW inf sm
 exact CF inf (CF inf (CF inf d (Ce inf d _ (λx=>(cardCount.2 (L.KR _)).trans inf))) (L.Kd inf cf reg i j)) (L.earlier_small inf cf j)
lemma choose_clear [RegOrder I] {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ)
 (reg:L.DC) {D:DG V} (w:D.Au) (sm:#D.ia<=κ) (j:I) {c u v}
 (M:Set (TraceData V)) (adm:Aq (L.valid c u v) TraceData.inner M) (card:#M=succ κ):
 ∃d∈M,d∈L.valid c u v ∧ Dj d.inner (L.forbidden D (L.gamma u) j):=by
 obtain⟨d,h,clear⟩:=adm.avoid _ ((L.forbidden_small inf cf reg w sm _ j).trans_lt (card▸lt_succ κ))
 exact⟨d,h,adm.1 h,clear⟩
end Ladder
namespace Bb
open Set Cardinal Order
def admissible (r:Bb G) (B:Set V) (c:Bool) (u:V) (v:Option V):Set (TraceData V):=
 {d|∃(p:∀k,(r.p k).IsPath) (a:Br r.p), let Y:FWp G:=⟨r.T,r.s,val,r.p,p,a⟩
     d.u=u ∧ d.v=v ∧ d.verts⊆Rf G B r.T ∧ ∃(W:FWp G) (Q:AB W (Y.away (TraceData.ends u v))),
       Q.data=d ∧ NE Q.AP ∧ (c=true->∀n,Q.size=some n->¬Steps Q.Fo u (Q.Ba n))}
def reserve (r:Bb G) (B:Set V) (κ:Bl) (c:Bool) (u:V) (v:Option V):Set (TraceData V):=
 (Ladder.hammockReserve (r.admissible B c u v) TraceData.inner TraceData.verts κ).choose
def reserved (r:Bb G) (B:Set V) (κ:Bl) (c:Bool) (u:V) (v:Option V):Set V:=
 ⋃ d:r.reserve B κ c u v,d.1.verts
lemma reserved_small (r:Bb G) (B:Set V) (κ:Bl) (inf:az0<=κ) (c:Bool) (u:V) (v:Option V):
 #(r.reserved B κ c u v)<=succ κ:=
 Ce (inf.trans (le_succ κ)) (Ladder.hammockReserve (r.admissible B c u v) TraceData.inner TraceData.verts κ).cs.2.1 _
  (λd=>(cardCount.2 d.1.small).trans (inf.trans (le_succ κ)))
def safePath (T B:Set V) (u:V) (D:Set V):Prop:=
 ∃b∈B,∃p:wk G u b,p.IsPath ∧ D={x|x∈wS p} ∧ D⊆(Rf G B T \T)ᶜ ∧
 (∀x∈D,x∈T->x=u) ∧ FO G T B ((Rf G B T \T)∪D)
lemma safePath_exists (T B:Set V) (u:V) (h:u∈T)
 (free:let U:=(Rf G B T \T)ᶜ; FW (G.ind U) (val ⁻¹' T) (val ⁻¹' B)):
 ∃D,safePath (G:=G) T B u D:=by
 let F:=Rf G B T \T
 let U:=Fᶜ
 have⟨b,hb,p,sp,only,rem⟩:=free.Et ⟨ ⟨u,λm=>m.2 h⟩,h⟩
 let emb:=indEmb (G:=G) U
 let q:=p.map emb.toHom
 let D:Set V:={x|x∈wS q}
 have eq:D=val '' {z|z∈wS p}:=by ext x;change x∈wS (p.map _)↔_;rw[wMap,lMp];rfl
 refine⟨D,b.1,hb,q,sp.map emb.injective,rfl,?_,?_,?_⟩
 ·rw[eq];rintro _ ⟨t,_,rfl⟩;exact t.2
 ·rw[eq];rintro _ ⟨t,ht,rfl⟩ m;exact cArg val (only _ ht m)
 ·rw[eq];exact rem.Av (Bx G F {z|z∈wS p})
def safeSet (G:UG V) (T B:Set V) (u:V):Set V:=
 if h:∃D,safePath (G:=G) T B u D then h.choose else ∅
lemma safeSet_spec {T:Set V}{u:V} (h:∃D,safePath (G:=G) T B u D):
 safePath (G:=G) T B u (safeSet G T B u):=by simpa only[safeSet,dP h] using h.cs
lemma safeSet_small (T B:Set V) (u:V):(safeSet G T B u).Countable:=by
 by_cases h:∃D,safePath (G:=G) T B u D
 ·have⟨b,_,p,_,eq,_⟩:=safeSet_spec h;exact eq▸(wS p).fs.countable
 ·simp[safeSet,h]
end Bb
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I][WfLT I][NE I]{y:I->V} (L:Ladder G A B y)
lemma valid_at (c:Bool) (u:V) (v:Option V):L.valid c u v=(L.rung (L.gamma u)).admissible B c u v:=by
 ext d;exact⟨λh=>⟨L.simple _,L.Ae _,h⟩,λ⟨_,_,h⟩=>h⟩
end Ladder
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][nM I][OrderBot I][NE V]
structure Ambient {y:I->V} (L:Ladder G A B y) (Z:Set V) (κ:Bl):Prop where
 small:#Z<=succ κ
 roof:∀u∈Z,∃i,u∈Rf G B (L.T i)
 changes:∀i j,L.Ei i j⊆Z
 earlier:∀j,L.earlier j⊆Z
 tracks:∀u∈Z,L.Fn u⊆Z
 safe:∀i u,u∈L.T i->u∈Z->∃D⊆Z,Bb.safePath (G:=G) (L.T i) B u D
 reserved:∀c u,u∈Z->∀v:Option V,(∀x∈v,x∈Z)->((L.rung (L.gamma u)).reserved B κ c u v)⊆Z
lemma ambient_exists  (free:FW G A B) {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ)
 (seed:Set V) (sm:#seed<=succ κ):
 ∃(y:I->V) (L:Ladder G A B y) (Z:Set V),seed⊆Z ∧ Ambient L Z κ ∧
 (∀i,FW (G.ind (L.Ed i)) (val ⁻¹' L.T i) (val ⁻¹' B)) ∧
 ∀i C K,C⊆Rf G B (L.T i)->WE G C B K->Rf G B K⊆Rf G B (L.T i):=by
 let K:=cof I
 have eqK:K=succ κ:=cf
 have hi:az0<K:=inf.trans_lt (eqK▸lt_succ κ)
 let cap (S:Set V):=if #S<=K then S else ∅
 have bound (S:Set V):#(cap S)<=K:=by dsimp[cap];split<;>simp_all
 let path (r:Bb G) (k:r.T):Set V:={z|z∈wS (r.p k)}
 let R (r:Bb G) (u:V) (v:Option V):=r.reserved B κ false u v∪r.reserved B κ true u v
 have rb (r) u v:#(R r u v)<=K:=
  CF hi.le (eqK▸r.reserved_small B κ inf false u v) (eqK▸r.reserved_small B κ inf true u v)
 have⟨y,L,Z,D,sd,zs,yr,_,ds,batch,add,fr,dom⟩:=IT hi G A B seed (cf▸sm) (λ(r t:Bb G) (D:Set V)=>(cap (r.s '' {k|r.s k∉ran t.s})∪cap (Bk (path r) D))∪
  ⋃u:D,(Bb.safeSet G r.T B u.1∪R r u.1 none)∪⋃v:D,R r u.1 (some v.1)) (by
  intro r t D h;exact CF hi.le (CF hi.le (bound _) (bound _)) (Ce hi.le h.le _ (λu=>
    CF hi.le (CF hi.le ((cardCount.2 (Bb.safeSet_small _ _ _)).trans hi.le) (rb ..)) (Ce hi.le h.le _ (λv=>rb ..)))))
 have single {u:V} (h:u∈Z):∃k,u∈D k:=by
  have⟨k,m⟩:=batch {u} (jbt.2 h) ((cardCount.2 (cS u)).trans_lt hi)
  exact⟨k,m rfl⟩
 have row (i) (t) {x} (m:x∈wS (L.p i t)) (h:x∈Z):path (L.rung i) t⊆Z:=by
  have⟨k,hit⟩:=single h
  intro z n;apply add i i k (oIl (oIr ?_));rw[show cap _=_ from if_pos (GN hi.le (ds k).1.le
   (λq=>(cardCount.2 (wS (L.p i q)).fs.countable).trans hi.le) (L.Ae i))]
  exact Gp (paths:=path (L.rung i)) hit m n
 have track {u x} (m:x∈L.track u) (h:x∈Z):L.track u⊆Z:=by
  obtain⟨i,t,rfl,m⟩:=m;rintro z ⟨j,k,eq,hz⟩;exact row j k (L.p j k).sm (eq.symm▸ row i t m h (L.p i t).sm) hz
 have missing (i j:I):L.Fi i j⊆Z:=by
  rintro x ⟨t,off,h⟩;apply track (x:=L.s i t) ⟨i,t,rfl,(L.p i t).sm⟩ _ h
  apply add i j ⊥ (oIl (oIl ?_));rw[show cap _=_ from if_pos (mIL.trans (L.GJ hi (L.Bn free hi) i j).le)];exact⟨t,off,rfl⟩
 refine⟨y,L,Z,sd,⟨cf▸zs,?_,λi j=>uS (missing i j) (missing j i),?_,?_,?_,?_⟩,fr,dom⟩
 ·intro z h;obtain⟨i,rfl⟩:=yr.ge h;have⟨j,lt⟩:=eG i
  exact⟨j,(L.wave j).AC (oIr ⟨i,lt,rfl⟩)⟩
 ·intro j x m;have⟨k,i,t,eq,on⟩:=sUn.1 m
  exact row i t (L.p i t).sm (yr.le ⟨k.1,eq.symm⟩) on
 ·rintro u h x ⟨v,m,n⟩;exact track m h n
 ·intro i u hu hz;have⟨k,hit⟩:=single hz
  refine⟨_,?_,Bb.safeSet_spec (Bb.safePath_exists _ _ _ hu (fr i))⟩
  exact λx m=>add i i k (oIr (sUn.2 ⟨⟨u,hit⟩,oIl (oIl m)⟩))
 ·intro c u hu v hv;let i:=L.gamma u
  have sub:(L.rung i).reserved B κ c u v⊆R (L.rung i) u v:=by cases c <;>first|exact sL|exact sR
  apply sub.trans
  cases v with
  | none=>
   have⟨k,hk⟩:=single hu;intro x m;exact add i i k (oIr (sUn.2 ⟨⟨u,hk⟩,oIl (oIr m)⟩))
  | some v=>
   have⟨k,hk⟩:=batch _ (iX hu (jbt.2 (hv v rfl))) ((cardCount.2 ((cS v).insert u)).trans_lt hi)
   intro x m;exact add i i k (oIr (sUn.2 ⟨⟨u,hk (mI ..)⟩,oIr (sUn.2 ⟨⟨v,hk (Set.mem_insert_of_mem u rfl)⟩,m⟩)⟩))
namespace Ambient
omit [RegOrder I] [nM I] [NE V]
variable {Z:Set V}{y:I->V}{L:Ladder G A B y}{κ:Bl}
lemma supply (a:Ambient L Z κ) (c:Bool) (u:V) (hu:u∈Z) (v:Option V) (hv:∀x∈v,x∈Z):
 ∃M,EK (L.valid c u v) TraceData.inner TraceData.verts κ Z M:=by
 rw[L.valid_at];exact (hammockReserve ((L.rung (L.gamma u)).admissible B c u v) TraceData.inner TraceData.verts κ).cs.2.2.2 Z (λd hd x m=>a.reserved c u hu v hv (sUn.2 ⟨⟨d,hd⟩,m⟩))
lemma large_inside (a:Ambient L Z κ) (c:Bool) (u:V) (hu:u∈Z) (v:Option V) (hv:∀x∈v,x∈Z)
 (big:FWp.HoleRouting.large (L.valid c u v) TraceData.inner κ):
 ∃M,Aq (L.valid c u v) TraceData.inner M ∧ #M=succ κ ∧ ∀d∈M,d.verts⊆Z:=by
 rw[L.valid_at] at big ⊢;have h:=hammockReserve ((L.rung (L.gamma u)).admissible B c u v) TraceData.inner TraceData.verts κ
 exact⟨_,h.cs.1,h.cs.2.2.1 big,λd hd x m=>a.reserved c u hu v hv (sUn.2 ⟨⟨d,hd⟩,m⟩)⟩
end Ambient
end Ladder
namespace AB
open Set
lemma walk_closed {a b:V} (p:wk G a b) (P:Set V) (h:a∈P)
 (step:∀x y,[x,y] <:+: (wS p)->x∈P->y∈P):∀x∈wS p,x∈P:=by
 induction p with
 | nil=>simpa using h
 | @cons a b c e q ih=>
  have sub:(wS q) <:+: a::(wS q):=List.IsSuffix.isInfix ⟨[a],rfl⟩
  have pair:[a,b] <:+: a::(wS q):=by rw[←q.ct];exact List.IsPrefix.isInfix ⟨_,rfl⟩
  intro x hx;rcases lCs.mp hx with rfl|m
  ·exact h
  ·exact ih (step a b pair h) (λx y f=>step x y (f.trans sub)) x m
lemma tail_ne_end {a b x y:V}{p:wk G a b} (h:p.IsPath) (e:[x,y] <:+: (wS p)):x≠b:=by
 have adj:=aOIS e
 have eq: [x,y]=wS adj.toWalk:=rfl
 intro same
 exact adj.ne (same.trans ((FWp.xR (p:=adj.toWalk) (eq▸e) h).2 (same▸adj.toWalk.sm)).symm)
variable {W Y:FWp G} (Q:AB W Y)
lemma roofed {T:Set V} (start:Q.Ba 0∈Rf G B T \T) (s:Q.AP)
 (gate:∀x∈T,x∈Y.vx∨∀z,¬Q.CL x z)
 (backward:∀{x y},Y.edge x y->y∈Rf G B T->x∈Rf G B T \T):
 Q.vertices⊆Rf G B T:=by
 let R:=Rf G B T
 have go (j:ℕ):Q.liveAt j->(∀x∈wS (Q.link j),x∈R) ∧ (Q.back j=true->Q.Ba (j+1)∈R \T):=by
  induction j using Nat.strong_induction_on with
  | h j ih=>
   intro live
   have prior (k) (lt:k<j):=ih k lt (λn sz=>lt.trans (live n sz))
   have fromR:Q.Ba j∈R:=by cases j with
    | zero=>exact start.1
    | succ k=>exact (prior k (jbo _)).1 _ (Q.link k).em
   cases dir:Q.back j with
   | true=>
    obtain⟨i,f⟩:=Q.rf j live dir
    have stayed:=walk_closed _ ({Q.Ba j}∪(R \T)) (oIl rfl) (by
     intro x y e m;have rev:[y,x] <:+: (wS (Q.link j).reverse):=by simpa using e.reverse
     exact oIr (backward ⟨i,rev.trans f⟩ (m.elim (λeq=>eq▸fromR) lef)))
    exact⟨λx m=>(stayed x m).elim (λeq=>eq▸fromR) lef,λ_=>(stayed _ (Q.link j).em).rl (Q.nt j live).symm⟩
   | false=>
    have deep:Q.Ba j∉T:=by cases j with
     | zero=>exact start.2
     | succ k=>
      have alt:=Q.alt k live;exact ((prior k (jbo _)).2 (by cases h:Q.back k<;>simp_all)).2
    obtain⟨t,frag⟩:=Q.ff j live dir
    refine⟨walk_closed _ R fromR ?_,by simp⟩
    intro x y edge old
    have no:x∉T:=by
     intro ht;obtain⟨k,hit⟩:x∈Y.vx:=(gate x ht).rr (λstop=>stop y (⟨j,live,dir,edge⟩))
     obtain⟨n,ok,eq⟩:=atElem.mp hit
     have pos:=jav.mpr ⟨ok,eq⟩
     obtain⟨a,b,oa,ob,r,lr,rb,red⟩:=s.AZ (⟨j,live,dir,edge⟩) pos
     have ax:=soInj (oa.symm.trans pos);subst a
     have redmem (z) (mem:z∈[x,b]):z∈wS (Q.link r):=by simpa using red.subset mem
     have meet:=Q.cross j r live lr dir rb x (edge.subset (by simp)) (redmem _ (by simp))
     have ns:x≠Q.Ba j:=λe=>deep (e▸ht)
     have ne:=tail_ne_end ((iD _).mpr ((W.CH t).nd.sublist frag.sublist)) edge
     exact(backward (by obtain⟨k,p⟩:=Q.rf r lr rb;exact⟨k,red.trans p⟩) ((prior r (by unfold JX at meet;rcases meet with m|m|m|m|m <;> grind)).1 _ (redmem _ (by simp)))).2 ht
    intro b hb p
    obtain⟨v,m,ht⟩:=old b hb (.cons (aOIS edge) p)
    exact⟨v,(lCs.mp m).rl (λeq=>no (eq▸ht)),ht⟩
 rintro x (rfl|⟨j,l,m⟩)
 ·exact start.1
 ·exact(go j l).1 x m
end AB
namespace AB
variable {W Y:FWp G} (Q:AB W Y)
lemma emits_at_end {n z} (sz:Q.size=some n) (off:Q.Ba n∉Y.vx)
 (edge:Q.CL (Q.Ba n) z):Q.Ba n=Q.Ba 0:=by
 have⟨j,live,dir,edge⟩:=edge
 have lt:=live n sz;cases n with
 | zero=>omega
 | succ k=>
  have lk:Q.liveAt k:=by simp[AB.liveAt,sz]
  have last:Q.back k=false:=by
   cases h:Q.back k
   ·rfl
   ·have⟨i,f⟩:=Q.rf k lk h;exact(off ⟨i,f.subset (Q.link k).reverse.sm⟩).elim
  have⟨t,f⟩:=Q.ff j live dir
  have ne:=tail_ne_end ((iD _).2 ((W.CH t).nd.sublist f.sublist)) edge
  have jk:j≠k:=λeq=>ne (eq▸rfl)
  have eq:=((Q.ov j k live lk jk (dir.trans last.symm) _ (edge.subset (by simp)) (Q.link k).em).rr (λm=>ne m.1)).1
  cases j with
  | zero=>exact eq
  | succ j=>
   have alt:=Q.alt j live
   have⟨i,f⟩:=Q.rf j (λn s=>Nat.lt_of_succ_lt (live n s)) (by cases h:Q.back j<;>simp_all)
   exact(off (eq.symm▸ ⟨i,f.subset (Q.link j).reverse.sm⟩)).elim
end AB
namespace FWp.HoleRouting
variable {W Y:FWp G}{X:Set V} (H:HoleRouting W Y X)
lemma emits_in_X (a) {x z} (hx:x∈X) (e:(H.trace a).CL x z):x=a.1.1:=by
 have⟨j,l,_,edge⟩:=e
 rcases H.boundary a j l x (edge.subset (by simp)) hx with eq|⟨n,sz,rfl⟩
 ·exact eq.trans (H.start a)
 ·exact ((H.trace a).emits_at_end sz (H.finish a n sz).2 e).trans (H.start a)
lemma roofed (a) {T:Set V} (h:a.1.1∈Rf G B T \T)
 (gate:T \X⊆(Y.away X).vx)
 (back:∀{x y},(Y.away X).edge x y->y∈Rf G B T->x∈Rf G B T \T):
 (H.trace a).vertices⊆Rf G B T:=by
 apply (H.trace a).roofed ((H.start a).symm▸h) (H.safe a).some _ back
 intro x ht;by_cases hx:x∈X
 ·exact .inr (λv e=>h.2 (H.emits_in_X a hx e ▸ht))
 ·exact .inl (gate ⟨ht,hx⟩)
end FWp.HoleRouting
namespace Ladder
open Set
variable {I:Type}[LinOrd I]{y:I->V}{L:Ladder G A B y}{i j g:I}{X:Set V}{Y:FWp G}
namespace Sliced
variable (s:L.Sliced i j X Y)
include s
lemma back_roof {x v} (e:(Y.away X).edge x v) (m:v∈Rf G B (L.T g)):x∈Rf G B (L.T g) \L.T g:=by
 have⟨l,h⟩:=e;have⟨k,t,_,_,eq⟩:=s.rows l.1
 have sub:(wS (Y.px l.1)) <:+: (wS (L.p j t)):=⟨_,[],by simpa using eq.symm⟩
 have f:=h.trans sub
 exact L.edgeBelow t (show ⟨(x,v),aOIS f⟩ ∈(L.p j t).darts from Walk.mf.2 f) m
lemma commonRow (ig:i<=g) (gj:g<=j) (aux:L.earlier j⊆X) (close:∀x∈X,L.Fn x⊆X)
 (t:L.T g) (out:t.1∉X):∃(l:Y.Ix) (k:L.T i) (r:L.T j) (tail:List V),
 L.s i k=L.s g t ∧ (wS (L.p j r))=(wS (L.p i k)).dropLast ++ (wS (Y.px l)) ∧
 (wS (L.p j r))=wS (L.p g t) ++ tail:=by
 let u:=L.s g t
 obtain⟨k,ek⟩:u∈ran (L.s i):=jab (λno=>L.El ig ((L.wave i).AC (oIl (by
  rcases L.src g t with h|⟨k,lt,eq⟩
  ·exact h
  ·exact(out (aux (sUn.2 ⟨⟨k,lt.trans_le gj⟩,eq.symm▸ ⟨g,t,rfl,(L.p g t).em⟩ ⟩))).elim))) no ⟨t,rfl⟩)
 have⟨l,el⟩:=s.starts.ge ⟨k.2,λh=>out (close _ h ⟨u,⟨i,k,ek,(L.p i k).em⟩,⟨g,t,rfl,(L.p g t).em⟩ ⟩)⟩
 have⟨k',r,el',er,split⟩:=s.rows l
 have kk:=sEx (el'.symm.trans el);subst k'
 obtain⟨tail,pref⟩:=L.Em gj (L.p g t).sm (by rw[←show L.s j r=L.s g t from er.trans ek];exact(L.p j r).sm)
 exact⟨l,k,r,tail,ek,split,pref⟩
omit s in
lemma drop_deep (k:L.T i) {x:V} (mem:x∈(wS (L.p i k)).dropLast):x∈Rf G B (L.T i) \L.T i:=by
 have⟨d,hd,eq⟩:=lm ((L.p i k).map_fst_darts.symm▸mem)
 exact eq▸L.edgeBelow k hd (L.BJ i k ((L.p i k).sn hd))
lemma covers (ig:i<=g) (gj:g<=j) (aux:L.earlier j⊆X) (close:∀x∈X,L.Fn x⊆X):
 L.T g \X⊆(Y.away X).vx:=by
 rintro x ⟨top,out⟩;let t:L.T g:=⟨x,top⟩
 have⟨l,k,r,tail,_,split,pref⟩:=s.commonRow ig gj aux close t out
 exact⟨⟨l,s.avoids l⟩,(lAp.1 (split▸(pref▸jbb _ (L.p g t).em))).rl (by
  intro mem;exact (L.deep_mono ig (drop_deep k mem)).2 top)⟩
end Sliced
lemma stayingwithinroofedtalpha [WfLT I][NE I] {W:FWp G} (H:FWp.HoleRouting W Y X) (a)
 (s:L.Sliced i j X Y) (aux:L.earlier j⊆X) (close:∀x∈X,L.Fn x⊆X)
 (m:a.1.1∈L.slab i j) (off:a.1.1∉L.T j):
 (H.trace a).vertices⊆Rf G B (L.T (L.gamma a.1.1)):=by
 have⟨ig,gj⟩:=L.gamma_between m off
 exact H.roofed a (L.gamma_spec ⟨j,m.2,off⟩).1 (s.covers ig.le gj aux close) (λe h=>s.back_roof e h)
end Ladder
namespace AB
variable {W Y:FWp G} (Q:AB W Y)
def red (x y:V):=∃j,Q.liveAt j ∧ Q.back j=true ∧ [x,y] <:+: (wS (Q.link j).reverse)
lemma red_edge {x y} (h:Q.red x y):Y.edge x y:=by
 have⟨j,l,b,h⟩:=h;have⟨i,f⟩:=Q.rf j l b;exact⟨i,h.trans f⟩
lemma red_at {i n x y} (a:Y.Ay i n x) (b:Y.Ay i (n+1) y):Q.CE i n↔Q.red x y:=
 ⟨λ⟨_,_,a',b',h⟩=>soInj (a'.symm.trans a)▸soInj (b'.symm.trans b)▸h,λh=>⟨x,y,a,b,h⟩⟩
lemma switched_iff {x y}:Q.Fo x y↔Q.CL x y∨(Y.edge x y ∧ ¬Q.red x y):=by
 constructor
 ·rintro(h|⟨i,n,a,b,no⟩)
  ·exact .inl h
  ·refine .inr ⟨⟨i,jax.2 ⟨n,by have h:=(jav.1 b).1;simp only[List.length_cons,List.length_nil];omega,?_⟩⟩,λh=>no ((Q.red_at a b).2 h)⟩
   rintro(_|_|k) l
   ·simpa[FWp.Ay] using a
   ·simpa[FWp.Ay,Nat.add_comm] using b
   ·simp at l
 ·rintro(h|⟨e,no⟩)
  ·exact .inl h
  ·have⟨i,n,a,b⟩:=Y.CY e;exact .inr ⟨i,n,a,b,λh=>no ((Q.red_at a b).1 h)⟩
def rebase (P:FWp G) (rev:∀{x y},Q.red x y->P.edge x y) (start:Q.Ba 0∉P.vx)
 (finish:∀n,Q.size=some n->Q.Ba n∉P.vx):AB W P:={Q with
 first:=λ_ _=>start
 last:=λn sz _=>finish (n+1) sz
 rf:=by
  intro n l b;apply Hn
  ·rw[wLen,Walk.length_reverse];have pos:0<(Q.link n).length:=jbq (λeq=>Q.nt n l (walkZero.mp ⟨_,eq⟩))
   omega
  ·exact λx y e=>rev ⟨n,l,b,e⟩ }
end AB
namespace Ladder.Sliced
open Set
variable {I:Type}[LinOrd I]{y:I->V}{L:Ladder G A B y}{i j g:I}{X:Set V}{Y W:FWp G}
 (s:L.Sliced i j X Y) (Q:AB W (Y.away X))
include s in
lemma reverse_puncture (gj:g<=j) (S:Set V) (ins:S⊆X) (close:∀x∈X,L.Fn x⊆X)
 (roof:Q.vertices⊆Rf G B (L.T g)) {x z} (h:Q.red x z):
 ((L.FJ g).away S).edge x z:=by
 obtain⟨l,edge⟩:=Q.red_edge h
 obtain⟨k,r,_,_,split⟩:=s.rows l.1
 have sub:(wS (Y.px l.1)) <:+: (wS (L.p j r)):=⟨_,[],by simpa using split.symm⟩
 obtain⟨n,live,_,red⟩:=h
 have rz:z∈Rf G B (L.T g):=roof (oIr ⟨n,live,by simpa using red.subset (show z∈[x,z] by simp)⟩)
 obtain⟨t,tail,eq,out⟩:=(L.Cz g j gj r).rl (λno=>no z ((edge.trans sub).subset (by simp)) rz)
 have truncated:=Gz _ _ eq (show ⟨(x,z),aOIS (edge.trans sub)⟩ ∈(L.p j r).darts from Walk.mf.mpr (edge.trans sub)) (λm=>out z m rz)
 exact⟨⟨t,λv m hv=>s.avoids l.1 z (edge.subset (by simp)) (close v (ins hv) ⟨_,⟨g,t,rfl,m⟩,⟨g,t,rfl,(L.p g t).sn truncated⟩ ⟩)⟩,Walk.mf.mp truncated⟩
end Ladder.Sliced
namespace AB
open Set
variable {W Y P:FWp G} {Q:AB W Y}
structure Alignment (Q:AB W Y) (P:FWp G) where
 active:Set P.Ix
 parent:active->Y.Ix
 offset:active->ℕ
 aligned:∀t n x,P.Ay t.1 (offset t+n) x->Y.Ay (parent t) n x
 seen:∀{x},x∈Q.vertices->∀{t n},P.Ay t n x->∃h:t∈active,offset ⟨t,h⟩<=n
namespace Alignment
variable (a:Alignment Q P)
 (rev:∀{x y},Q.red x y->P.edge x y) (src:Q.Ba 0∉P.vx) (fin:∀n,Q.size=some n->Q.Ba n∉P.vx)
private abbrev R:=Q.rebase P rev src fin
lemma old_at {x t n} (mem:x∈Q.vertices) (m:P.Ay t n x):
 ∃(h:t∈a.active) (k:ℕ),n=a.offset ⟨t,h⟩+k ∧ Y.Ay (a.parent ⟨t,h⟩) k x:=by
 have⟨h,le⟩:=a.seen mem m;let d:=a.offset ⟨t,h⟩
 have eq:n=d+(n-d):=by omega
 exact⟨h,n-d,eq,a.aligned _ _ _ (eq▸m)⟩
include a in
def safe (s:Q.AP):(R rev src fin).AP:=by
 let q:=R rev src fin
 have blue {x y} (e:Q.CL x y):x∈Q.vertices ∧ y∈Q.vertices:=by
  obtain⟨j,l,_,m⟩:=e;exact⟨oIr ⟨j,l,m.subset (by simp)⟩,oIr ⟨j,l,m.subset (by simp)⟩⟩
 have index (t n) (h:q.CE t n):∃ht:t∈a.active,a.offset ⟨t,ht⟩<=n:=by
  obtain⟨x,y,ax,_,j,l,_,m⟩:=h;change [x,y] <:+: (wS (Q.link j).reverse) at m;exact a.seen (oIr ⟨j,l,by simpa using m.subset (by simp)⟩) ax
 have interval (t):∃lo hi:ℕ,lo<=hi ∧ ∀n,q.CE t n↔lo<=n ∧ n<hi:=by
  by_cases ht:t∈a.active
  ·let t':a.active:=⟨t,ht⟩;let d:=a.offset t';let l:=a.parent t';let len:=(P.px t).length
   refine⟨min len (d+s.lo l),min len (d+s.hi l),min_le_min_left _ (Nat.add_le_add_left (s.ordered l) d),?_⟩
   intro n
   have atPos (hn:n<len) (hd:d<=n):q.CE t n↔Q.CE l (n-d):=by
    have p:=((P.px t).gp hn.le).symm
    have p':=((P.px t).gp hn).symm
    have en:d+(n-d)=n:=by omega
    have en':d+(n-d+1)=n+1:=by omega
    exact(q.red_at p p').trans ((Q.red_at (a.aligned t' _ _ (en.symm▸p)) (a.aligned t' _ _ (en'.symm▸p'))).symm)
   constructor
   ·intro h;have⟨_,le⟩:=index t n h;have⟨_,_,_,b,_⟩:=h;have bound:=(jav.mp b).1;rw[wLen] at bound
    have hs:=(s.interval l _).mp ((atPos (by dsimp[len];omega) le).mp h)
    change d<=n at le;omega
   ·rintro⟨lo,hi⟩;exact(atPos (by omega) (by omega)).mpr ((s.interval l _).mpr ⟨by omega,by omega⟩)
  ·exact⟨0,0,lR,λn=>⟨λh=>(ht (index t n h).choose).elim,λh=>(Nat.not_lt_zero _ h.2).elim⟩⟩
 choose lo hi ord spec using interval
 refine⟨lo,hi,ord,spec,?_,?_⟩
 ·intro t k x y e p
  obtain⟨ht,m,_,old⟩:=a.old_at (blue e).2 p
  obtain⟨n,rfl,_,_,aa,bb,red⟩:=s.AY e old
  have eq:=soInj (bb.symm.trans old);subst_vars
  obtain⟨i,j,ap,bp⟩:=P.CY (rev red)
  obtain⟨rfl,eq⟩:=P.Ck p bp
  exact⟨j,eq,(q.red_at ap bp).mpr red⟩
 ·intro t k x y e p
  obtain⟨ht,m,_,old⟩:=a.old_at (blue e).1 p
  obtain⟨_,_,aa,bb,red⟩:=s.AZ e old
  have eq:=soInj (aa.symm.trans old);subst_vars
  obtain⟨i,j,ap,bp⟩:=P.CY (rev red)
  obtain⟨rfl,rfl⟩:=P.Ck p ap
  exact(q.red_at ap bp).mpr red
include a in
lemma steps {u v} (start:u∈Q.vertices) (h:Steps (R rev src fin).Fo u v):Steps Q.Fo u v:=by
 suffices Steps Q.Fo u v ∧ ∀{t n},P.Ay t n v->∃h:t∈a.active,a.offset ⟨t,h⟩<=n from this.1
 induction h with
 | refl=>exact⟨.refl,a.seen start⟩
 | tail _ e ih=>
  rcases (R rev src fin).switched_iff.1 e with f|⟨g,no⟩
  ·have⟨j,l,_,m⟩:=f;exact⟨ih.1.tail (.inl (by exact ⟨j,l,by assumption,m⟩)),a.seen (oIr ⟨j,l,m.subset (by simp)⟩)⟩
  ·have⟨t,n,p,b⟩:=P.CY g;have⟨ht,le⟩:=ih.2 p
   let t':a.active:=⟨t,ht⟩;let d:=a.offset t';change d<=n at le
   have eq:d+(n-d)=n:=by omega
   have eq':d+(n-d+1)=n+1:=by omega
   have ap:=a.aligned t' _ _ (eq.symm▸p);have bp:=a.aligned t' _ _ (eq'.symm▸b)
   refine⟨ih.1.tail (oIr ⟨_,_,ap,bp,λh=>no ((Q.red_at ap bp).1 h)⟩),?_⟩
   intro i k m;obtain⟨rfl,rfl⟩:=P.Ck b m;exact⟨ht,Nat.le_succ_of_le le⟩
end Alignment
end AB
namespace Ladder.Sliced
open Set
variable {I:Type}[LinOrd I]{y:I->V}{L:Ladder G A B y}{i j g:I}{X:Set V}{Y W:FWp G}
 (s:L.Sliced i j X Y)
include s in
lemma above (l:Y.Ix) {x} (h:x∈wS (Y.px l)) (ij:i<=j):x∉Rf G B (L.T i) \L.T i:=by
 obtain⟨k,r,_,eq,row⟩:=s.rows l
 obtain⟨t,tail,pref,out⟩:=(L.Cz i j ij r).rl (λno=>no _ (L.p j r).sm (eq.symm▸L.AL i k))
 have tk:t=k:=jab λne=>dm (L.Ae i ne) (L.p i t).sm (((L.Bm pref).symm.trans eq).symm▸(L.p i k).sm)
 subst t
 have same:(wS (Y.px l))=[k.1]++tail:=by
  apply List.append_cancel_left (as:=(wS (L.p i k)).dropLast)
  rw[←row,←List.append_assoc,(L.p i k).dropLast_support_concat,pref]
 rcases lAp.mp (same▸h) with hit|hit
 ·exact λm=>m.2 ((lSg.mp hit).symm▸k.2)
 ·exact λm=>out _ hit m.1
variable (Q:AB W (Y.away X))
include s in
def alignment (ig:i<=g) (gj:g<=j) (aux:L.earlier j⊆X) (close:∀x∈X,L.Fn x⊆X)
 (clear:Dj Q.interior X) (forward:W.vx⊆L.slab i j) (start:Q.Ba 0∈W.vx):
 AB.Alignment Q ((L.FJ g).away Q.ends):=by
 let P:=(L.FJ g).away Q.ends
 let act:Set P.Ix:={t|t.1.1∉X}
 choose l k r tail _ split pref using λt:act=>s.commonRow ig gj aux close t.1.1 t.2
 let pre (t):=(wS (L.p i (k t))).dropLast
 have pos (t:act) {n x} (m:P.Ay t.1 n x):((pre t)++(wS (Y.px (l t))))[n]?=some x:=by
  rw[←split t,pref t]
  exact (List.getElem?_append_left (jav.mp m).1).trans m
 have slab {x} (mem:x∈Q.vertices):x∉Rf G B (L.T i) \L.T i:=by
  rcases mem with eq|⟨n,live,m⟩
  ·exact eq▸(forward start).1
  cases dir:Q.back n with
  | false=>obtain⟨t,h⟩:=Q.ff n live dir;exact(forward ⟨t,h.subset m⟩).1
  | true=>obtain⟨t,h⟩:=Q.rf n live dir;exact s.above t.1 (h.subset (by simpa using m)) (ig.trans gj)
 refine⟨act,λt=>⟨l t,s.avoids _⟩,λt=>(pre t).length,?_,?_⟩
 ·intro t n x m;have h:=pos t m
  rw[List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at h;exact h
 ·intro x mem t n m
  have off:t∈act:=by
   intro hit
   exact dm clear ⟨mem,t.2 x (jbd m)⟩ (close _ hit ⟨_,⟨g,t.1,rfl,(L.p g t.1).em⟩,g,t.1,rfl,(jbd m)⟩)
  refine⟨off,leNotGt (λlt=>?_ )⟩;have h:=pos ⟨t,off⟩ m
  rw[List.getElem?_append_left lt] at h;exact slab mem (drop_deep _ (jbd h))
end Ladder.Sliced
namespace Ladder
open Set Order Cardinal
variable {I:Type}[LinOrd I][WfLT I][NE I]{y:I->V}{L:Ladder G A B y}
lemma admissibleTrace {i j:I} {X:Set V} {W Y:FWp G} (H:FWp.HoleRouting W Y X)
 (s:L.Sliced i j X Y) (aux:L.earlier j⊆X) (close:∀x∈X,L.Fn x⊆X)
 (forward:W.vx⊆L.slab i j) (a:W.holeSources Y X) (inside:a.1.1∈X) (out:a.1.1∉L.T j)
 (ends:∀n,(H.trace a).size=some n->(H.trace a).Ba n∈X) (c:Bool)
 (nd:c=true->∀n,(H.trace a).size=some n->¬Steps (H.trace a).Fo a.1.1 ((H.trace a).Ba n)):
 (H.trace a).data∈L.valid c a.1.1 ((H.trace a).size.map (H.trace a).Ba):=by
 let q:=H.trace a
 let u:=a.1.1
 let v:=q.size.map q.Ba
 have eq:q.Ba 0=u:=H.start a
 have⟨k,m,_,_⟩:=FWp.HoleRouting.hole_row a inside
 have src:u∈W.vx:=⟨k,m⟩
 have⟨ig,gj⟩:=L.gamma_between (forward src) out
 have roof:=stayingwithinroofedtalpha H a s aux close (forward src) out
 let P:=(L.FJ (L.gamma u)).away q.ends
 have rev {x z} (h:q.red x z):P.edge x z:=s.reverse_puncture q gj _ (by rintro x (rfl|⟨n,sz,rfl⟩);exact eq.symm▸inside;exact ends n sz) close roof h
 have off {x} (h:x∈q.ends):x∉P.vx:=λ⟨t,m⟩=>t.2 x m h
 have start:=off (.inl rfl)
 have fin (n) (sz:q.size=some n):=off (.inr ⟨n,sz,rfl⟩)
 let align:=s.alignment q ig.le gj aux close (H.clear_interior a) forward (eq.symm▸src)
 have ee:TraceData.ends u v=q.ends:=by
  ext x;cases h:q.size <;>simp [TraceData.ends,AB.ends,v,h,eq,eq_comm]
 refine⟨eq,rfl,roof,W,?_⟩
 change (∃p:AB W (L.punctured u v),p.data=q.data ∧ NE p.AP ∧ (c=true->∀n,p.size=some n->¬Steps p.Fo u (p.Ba n)));rw[show L.punctured u v=P from cArg _ ee]
 refine⟨q.rebase P rev start fin,rfl,⟨align.safe rev _ fin (H.safe a).some⟩,?_⟩
 intro yes n sz path;exact nd yes n sz (align.steps rev start fin (oIl eq.symm) path)
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][nM I][OrderBot I]{y:I->V} (L:Ladder G A B y)
abbrev imaginary (κ:Bl) (strong:Bool) (u v:V):=FWp.HoleRouting.large (L.valid strong u (some v)) TraceData.inner κ
abbrev popular (κ:Bl):=Ad L.T∪{u|FWp.HoleRouting.large (L.valid false u none) TraceData.inner κ}
abbrev good (κ:Bl) (Z:Set V) (j:I) (D:DG V) (S:Set V):=
 D.DD L.trackDiagram G.Adj (L.imaginary κ false) (L.imaginary κ true) S B (L.T j) Z (L.popular κ) G κ
lemma fixedRight {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC) {Z:Set V} (az:Ambient L Z κ)
 (repair:∀ν,az0<=ν->ν<=κ->Af ν) (i:I) {C:Set I} (club:IsClub C) {seed:Set V} (small:#seed<=κ) (ins:seed⊆Z)
 {z:V} (hz:z∈L.T i) (inz:z∈Z):
 ∃j>i,j∈C/\∃(X:Set V) (W Y:FWp G) (H:FWp.HoleRouting W Y X),seed⊆X ∧ #X<=κ ∧ X⊆Z ∧ X∩L.T j⊆Ad L.T ∧ (∀x∈L.T j,∀y,H.diagram.edge x y->H.diagram.BL x y) ∧
 L.Ei i j⊆X ∧ (∀x∈X,L.Fn x⊆X) ∧ L.good κ Z j H.diagram (X∩L.T i) ∧
 H.diagram.Fb (L.T j) (Ad L.T) ∧ H.diagram.vx⊆X ∧ z∈(H.diagram.Bh G.Adj).AG B ∧
 (∀x∈(L.T i∩L.T j) \ {z},∀v,¬H.diagram.edge x v) ∧ ran W.sx=L.T i ∧ H.diagram.vx⊆L.slab i j:=by
 obtain⟨D,sub,b,hb,p,sp,rfl,above,only,free⟩:=az.safe i z hz inz
 have⟨j,lt,inC,X,W,Y,H,sd,xs,inZ,ear,chg,cl,slice,top,sl,old,stable,loc,serve,pin,src,slab,starts,ends,closed⟩:=
  L.stabilizeRight inf cf reg repair i club Z (seed∪{x|x∈wS p}) (CF inf small ((cardCount.2 (wS p).fs.countable).trans inf))
   (uS ins sub) az.roof (az.changes i) az.earlier az.tracks L.valid TraceData.inner TraceData.verts
   (λd=>(cardCount.2 d.small).trans inf) (λc u h=>az.supply c u h.1) hz hb p sp
   (λx m=>⟨oIr m,above m⟩) only free
 refine⟨j,lt,inC,X,W,Y,H,sL.trans sd,xs,inZ.trans iL,top,(by
  intro x ht y e;exact e.2.rr (λ⟨a,n,sz,src,_⟩=>(starts a).2 (top ⟨(starts a).1,src.symm▸ht⟩))),chg,cl,?_,stable,loc,?_,pin,src,slab⟩
 ·apply H.fixedLabels old starts ends closed (λ_=>sS) (λa=>(H.trace a).data)
  ·intro a;rw[(H.trace a).data_inner]
  ·exact λ_=>sR'
  ·intro a;exact admissibleTrace H slice ear cl sl a (starts a).1 (λh=>(starts a).2 (top ⟨(starts a).1,h⟩)) (ends a)
 ·have⟨m,b,hb,walk⟩:=serve;refine⟨m,b,hb,Relation.EqvGen.eqvGen_le (r':=Relation.EqvGen (H.diagram.Bh G.Adj).edge) ?_ _ _ walk⟩
  rintro x y ⟨e,tag,k,h⟩;exact .rel _ _ ⟨e,tag,aOIS h⟩
end Ladder
namespace Ladder
open Set Cardinal Order
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][nM I][OrderBot I]{y:I->V} {L:Ladder G A B y}
structure Replacement (Z:Set V) (j:I) (D:DG V) (c:Bool) (u:V) (v:Option V) where
 W:FWp G
 q:AB W (L.punctured u v)
 start:q.Ba 0=u
 finish:q.size.map q.Ba=v
 safe:q.AP
 strong:c=true->∀n,q.size=some n->¬Steps q.Fo u (q.Ba n)
 roof:q.vertices⊆Rf G B (L.T (L.gamma u))
 inside:q.vertices⊆Z
 clear:Dj q.interior (L.forbidden D (L.gamma u) j)
omit [nM I] in
lemma replace_from_large {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC)
 {Z:Set V} (az:Ambient L Z κ) {D:DG V} (w:D.Au) (sm:#D.ia<=κ) (j:I) {c u v}
 (hu:u∈Z) (hv:∀x∈v,x∈Z) (big:FWp.HoleRouting.large (L.valid c u v) TraceData.inner κ):
 NE (Replacement (L:=L) Z j D c u v):=by
 have⟨M,adm,card,ins⟩:=az.large_inside c u hu v hv big
 have⟨d,hd,h,cl⟩:=L.choose_clear inf cf reg w sm j M adm card
 have⟨src,dst,roof,W,q,eq,⟨safe⟩,nd⟩:=h
 subst d
 exact⟨⟨W,q,src,dst,safe,nd,roof,ins _ hd,q.data_inner▸cl⟩⟩
omit [nM I] in
lemma demand {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC)
 {Z:Set V} (az:Ambient L Z κ) {D:DG V} {j:I} (d:L.good κ Z j D A)
 {u} (m:u∈(D.Bh G.Adj).tm) (out:u∉L.T j):
 L.gamma u<=j ∧ ∃(c:Bool) (v:Option V),NE (Replacement (L:=L) Z j D c u v) ∧
 (match v with | none=>u∈D.tm | some x=>D.edge u x ∧ ¬D.BL u x ∧ (c=true↔L.imaginary κ true u x)):=by
 have deep:j∈L.deep u:=⟨d.Bs m.1,out⟩
 have mk {c:Bool} {v:Option V}:=replace_from_large (c:=c) (v:=v) inf cf reg az d.warp d.small j (u:=u) (d.inside m.1)
 refine⟨(L.gamma_spec ⟨j,deep⟩).2 deep,?_⟩
 by_cases hit:∃v,D.edge u v
 ·have⟨v,e⟩:=hit;have un:¬D.BL u v:=λtag=>m.2 v ⟨e,tag,(d.ambient e).1 tag⟩
  have inside:∀x∈some v,x∈Z:=λx eq=>soInj eq ▸d.inside (d.warp.Ar e).2
  by_cases strong:L.imaginary κ true u v
  ·exact⟨true,_,mk inside strong,e,un,by simp[strong]⟩
  ·exact⟨_,_,mk inside ((d.ambient e).2 un),e,un,by simp[strong]⟩
 ·have sink:u∈D.tm:=⟨m.1,λv e=>hit ⟨v,e⟩⟩
  exact⟨false,none,mk (by simp) (((d.CT sink).rr out).rl (by
   rintro⟨k,h⟩;exact(L.deep_mono (leMaxL j k) deep).2 (h _ (leMaxR j k)))),sink⟩
namespace Replacement
omit [RegOrder I] [nM I]
variable {κ:Bl} {Z:Set V} {j:I}{D:DG V}{c u v}
 (r:Replacement (L:=L) Z j D c u v)
def touched:Set (L.punctured u v).Ix:={t|∃x∈r.q.interior,x∈wS ((L.punctured u v).px t)}
lemma row_info (t:r.touched):
 let g:=L.gamma u
 let k: L.T g:=t.1.1
 L.s g k∈A ∧ Dj (L.track (L.s g k)) D.vx ∧ L.s g k∈ran (L.s j):=by
 have⟨x,hx,on⟩:=t.2
 have clear:=dm r.clear hx
 have keep:=jab (λno=>clear (oIl (oIr (oIl ⟨_,no,⟨_,_,rfl,on⟩ ⟩))))
 have⟨k,eq⟩:=keep
 rcases L.src j k with m|⟨b,h,e⟩
 ·exact⟨eq▸m,(dr (λz hz old=>
  clear (oIl (oIl (oIr (sUn.2 ⟨⟨z,old⟩,_,hz,⟨_,_,rfl,on⟩ ⟩)))))),keep⟩
 ·exact(clear (oIr (sUn.2 ⟨⟨b,h⟩,(e.trans eq).symm▸ ⟨_,_,rfl,on⟩ ⟩))).elim
lemma countable_touched:r.touched.Countable:=by
 choose x inner mem using λt:r.touched=>t.2
 have f:(Set.range x).Countable:=r.q.countable_vertices.mono (by rintro _ ⟨t,rfl⟩;exact(inner t).1)
 apply Set.countable_coe_iff.1
 have inj:Function.Injective x:=by
  intro a b eq;exact jab (λne=>dm ((L.punctured u v).Aj (λe=>ne (sEx e))) (mem a) (eq.symm▸mem b))
 let _:=f.to_subtype
 exact Function.Injective.countable (f:=λt=>(⟨x t,t,rfl⟩:Set.range x)) (λ_ _ e=>inj (cArg val e))
end Replacement
end Ladder
namespace AB
variable {W Y:FWp G} (Q:AB W Y)
lemma next_in_walk {a b x:V} (p:wk G a b) (m:x∈wS p) (ne:x≠b):
 ∃z,[x,z] <:+: (wS p):=by
 induction p with
 | nil=>exact(ne (lSg.1 m)).elim
 | @cons a d b e q ih=>
  rcases lCs.1 m with rfl|m
  ·exact⟨d,by change [x,d] <:+: x::(wS q);rw[←q.ct];exact List.IsPrefix.isInfix ⟨_,rfl⟩ ⟩
  ·have⟨z,h⟩:=ih m ne;exact⟨z,h.trans (List.IsSuffix.isInfix ⟨[a],rfl⟩)⟩
lemma switched_sink {v:V} (empty:∀y,¬Q.Fo v y)
 (incident:(∃x,Q.Fo x v)∨v∈ran Y.sx∨v=Q.Ba 0)
 (start:Q.Ba 0∉Y.vx):
 v∈ran Y.AF∨∃n,Q.size=some n ∧ Q.Ba n=v:=by
 by_contra! bad
 have continuing {i} (live:Q.liveAt i) (eq:Q.Ba (i+1)=v):Q.liveAt (i+1):=by
  intro k sz;have lt:=live k sz
  have ne:i+1≠k:=λe=>bad.2 k sz (e▸eq)
  omega
 have toward {j} (live:Q.liveAt j) (dir:Q.back j=false) (eq:Q.Ba j=v):False:=by
  obtain⟨z,h⟩:=next_in_walk _ (Q.link j).sm (Q.nt j live)
  exact empty z (oIl ⟨j,live,dir,eq▸h⟩)
 have active:v≠Q.Ba 0:=by
  rintro rfl
  have live:Q.liveAt 0:=λk sz=>jbq (λeq=>bad.2 k sz (eq▸rfl))
  cases d:Q.back 0 with
  | false=>exact toward live d rfl
  | true=>obtain⟨t,h⟩:=Q.rf 0 live d;exact start ⟨t,h.subset (Q.link 0).reverse.em⟩
 have reason:(∃f,Q.liveAt f ∧ Q.back f=true ∧ Q.Ba f=v)∨(∃x,Y.edge x v ∧ ¬Q.red x v)∨v∈ran Y.sx:=by
  rcases incident with ⟨x,arr⟩|src|eq
  ·rcases Q.switched_iff.mp arr with ⟨f,l,b,h⟩|⟨e,no⟩
   ·exact oIl ((λ{f} (live:Q.liveAt f) (dir:Q.back f=false) (on:v∈wS (Q.link f))=>by
    have eq:=jab (λne=>by
     obtain⟨z,h⟩:=next_in_walk _ on (Ne.symm ne);exact empty z (oIl ⟨f,live,dir,h⟩))
    have go:=continuing live eq
    exact⟨f+1,go,by have:=Q.alt f go;cases h:Q.back (f+1)<;>simp_all,eq⟩) l b (h.subset (by simp)))
   ·exact oIr (oIl ⟨_,e,no⟩)
  ·exact oIr (oIr src)
  ·exact(active eq).elim
 have⟨y,e⟩:=not_forall_not.mp (λno=>bad.1 (FWp.FN.mpr ⟨(by
  rcases reason with ⟨f,l,b,eq⟩|⟨x,e,_⟩|⟨t,eq⟩
  ·obtain⟨t,h⟩:=Q.rf f l b;exact eq▸⟨t,h.subset (Q.link f).reverse.em⟩
  ·obtain⟨t,h⟩:=e;exact⟨t,h.subset (by simp)⟩
  ·exact eq▸⟨t,(Y.px t).sm⟩),λ⟨w,m⟩=>no w m⟩))
 obtain⟨j,l,b,h⟩:=(jab (λno=>empty y (Q.switched_iff.mpr (oIr ⟨e,no⟩))))
 have mem:v∈wS (Q.link j):=by simpa using h.subset (by simp)
 have notLast:Q.Ba (j+1)≠v:=λeq=>by
  have go:=continuing l eq;exact toward go (by have:=Q.alt j go;cases h:Q.back (j+1)<;>simp_all) eq
 obtain⟨w,leave⟩:=next_in_walk (Q.link j) mem (Ne.symm notLast)
 have wr:Q.red w v:=⟨j,l,b,by simpa using leave.reverse⟩
 rcases reason with ⟨f,lf,bf,eq⟩|⟨x,incoming,kept⟩|src
 ·have⟨t,frag⟩:=Q.rf j l b
  have ne:=tail_ne_end ((iD _).mpr ((Y.CH t).nd.sublist frag.sublist)) h
  exact (Q.ov j f l lf (λhe=>ne (he.symm▸eq.symm)) (b.trans bf.symm) v mem (eq▸(Q.link f).sm)).elim (λm=>ne m.1) (λm=>notLast m.1.symm)
 ·exact kept (FWp.Fg (Q.red_edge wr) incoming ▸wr)
 ·exact FWp.Ew (Q.red_edge wr) src
end AB
namespace Ladder.Replacement
open Set
variable {I:Type}[LinOrd I][WfLT I][OrderBot I]{Z:Set V}{y:I->V} {L:Ladder G A B y}
 {j:I}{D:DG V}{c u v} (r:Replacement (L:=L) Z j D c u v)
private abbrev P:=L.punctured u v
lemma off_ends {x} (h:x∈r.q.ends):x∉(P (L:=L) (u:=u) (v:=v)).vx:=by
 rintro⟨t,m⟩;apply t.2 x m
 rcases h with eq|⟨n,sz,eq⟩
 ·exact oIl (eq.trans r.start)
 ·exact oIr (by rw[←r.finish,sz];exact cArg some eq.symm)
lemma touched_at {x} (m:x∈r.q.vertices) {k:(L.punctured u v).Ix}
 (h:x∈wS ((L.punctured u v).px k)):k∈r.touched:=
 ⟨x,⟨m,λe=>r.off_ends e ⟨k,h⟩⟩,h⟩
def region:Set V:={x|x∈r.q.vertices∨∃k:r.touched,x∈wS ((L.punctured u v).px k.1)}
lemma reach_region {w x} (start:w∈r.region) (h:Steps r.q.Fo w x):x∈r.region:=by
 induction h with
 | refl=>exact start
 | tail _ e ih=>
  rcases r.q.switched_iff.1 e with ⟨j,l,_,h⟩|⟨⟨k,h⟩,_⟩
  ·exact oIl (oIr ⟨j,l,h.subset (by simp)⟩)
  ·have on:=h.subset (List.mem_cons_self ..)
   exact oIr ⟨⟨k,(by
    rcases ih with m|⟨l,g⟩
    ·exact r.touched_at m on
    ·exact (jab (λne=>dm ((L.punctured u v).Aj ne) on g)).symm▸l.2)⟩,h.subset (by simp)⟩
open Relation
def root:Option r.touched->V
 | none=>u
 | some t=>L.s (L.gamma u) t.1.1
lemma roots_initial (distinct:v≠some u) (t:Option r.touched):r.root t∈r.q.switched.ia:=by
 let P:=L.punctured u v
 cases t with
 | none=>
  have out:u∉P.vx:=r.off_ends (oIl r.start.symm)
  refine⟨oIr (oIl r.start.symm),?_⟩
  intro x e;change r.q.Fo x u at e;rcases r.q.switched_iff.1 e with ⟨f,live,b,h⟩|⟨⟨t,h⟩,_⟩
  ·have eq:r.q.Ba (f+1)=u:=by
    have rootlive:r.q.liveAt 0:=λn sz=>Nat.zero_lt_of_lt (live n sz)
    have rootdir:r.q.back 0=false:=by
     cases h:r.q.back 0
     ·rfl
     ·have⟨t,g⟩:=r.q.rf 0 rootlive h;exact(out (r.start▸⟨t,g.subset (r.q.link 0).reverse.em⟩)).elim
    have⟨t,frag⟩:=r.q.ff f live b
    have simple:=(iD _).2 ((r.W.CH t).nd.sublist frag.sublist)
    have ne:u≠r.q.Ba f:=by
     intro he;let adj:=aOIS h
     have h':(wS adj.toWalk) <:+: (wS (r.q.link f)):=h
     exact adj.ne (((FWp.xR h' simple).1 (he▸adj.toWalk.em)).trans he.symm)
    by_cases ff:f=0
    ·exact(ne (ff.symm▸r.start.symm)).elim
    ·exact (((r.q.ov f 0 live rootlive ff (b.trans rootdir.symm) u (h.subset (by simp)) (eqSub (motive:=λx=>x∈wS (r.q.link 0)) r.start (r.q.link 0).sm)).rl (λm=>ne m.1)).1).symm
   by_cases sz:r.q.size=some (f+1)
   ·exact distinct (by rw[←r.finish,sz];exact cArg some eq)
   ·have next:r.q.liveAt (f+1):=λn m=>by have:=live n m;have ne:f+1≠n:=λh=>sz (h.symm▸m);omega
    have⟨t,p⟩:=r.q.rf _ next (by have:=r.q.alt f next;cases e:r.q.back (f+1)<;>simp_all);exact out (eq▸⟨t,p.subset (r.q.link (f+1)).reverse.em⟩)
  ·exact out ⟨t,h.subset (by simp)⟩
 | some t=>
  have pos:P.Ay t.1 0 (r.root (some t)):=by change (wS (L.p _ _))[0]?=_;simp[root]
  refine⟨oIl ⟨t.1,jbd pos⟩,?_⟩
  intro x e;rcases r.q.switched_iff.1 e with f|⟨g,_⟩
  ·have⟨n,h,_⟩:=r.safe.AY f pos;omega
  ·exact FWp.Ew g ⟨t.1,rfl⟩
lemma root_inj:Function.Injective r.root:=by
 have off:=r.off_ends (oIl r.start.symm)
 have on (t):r.root (some t)∈(L.punctured u v).vx:=⟨t.1,((L.punctured u v).px t.1).sm⟩
 rintro(_|s) (_|t) h
 ·rfl
 ·change u=r.root (some t) at h;exact(off ((cArg (·∈(L.punctured u v).vx) h).mpr (on t))).elim
 ·change r.root (some s)=u at h;exact(off ((cArg (·∈(L.punctured u v).vx) h).mp (on s))).elim
 ·change (L.punctured u v).sx s.1=(L.punctured u v).sx t.1 at h
  apply cArg some;apply sEx;exact jab (λne=>dm ((L.punctured u v).Aj ne)
    ((L.punctured u v).px s.1).sm (h.symm▸((L.punctured u v).px t.1).sm))
include r in
lemma switched_family (distinct:v≠some u):
 ∃(z:Option r.touched->V) (p:∀t,wk G (r.root t) (z t)),(∀t,(p t).IsPath) ∧ Br p ∧
 (∀t,Steps r.q.Fo (r.root t) (z t)) ∧ (∀t y,¬r.q.Fo (z t) y) ∧
 (∀t,z t∈ran (L.punctured u v).AF∨v=some (z t)) ∧
 ∀t x,x∈wS (p t)->Steps r.q.Fo (r.root t) x:=by
 let S:=r.q.switched
 have w:=r.q.switched_warp r.safe
 have endAt (t) (x) (path:Steps r.q.Fo (r.root t) x):
   ∃z,Steps r.q.Fo (r.root t) z ∧ ∀y,¬r.q.Fo z y:=by
  induction x using (r.q.switched_terminates r.safe).induction with
  | h x ih=>
   by_cases yes:∃y,r.q.Fo x y
   ·have⟨y,e⟩:=yes;exact ih y e (path.tail e)
   ·exact⟨x,path,λy e=>yes ⟨y,e⟩⟩
 choose z reach sink using λt=>endAt t _ .refl
 have walk (t) {x} (h:Steps r.q.Fo (r.root t) x):
   ∃p:wk G (r.root t) x,∀y∈wS p,Steps r.q.Fo (r.root t) y:=by
  induction h with
  | refl=>exact⟨.nil,λy m=>lSg.1 m ▸.refl⟩
  | @tail x y h e ih=>
   have⟨p,hp⟩:=ih;have adj:G.Adj x y:=by
    rcases r.q.switched_iff.1 e with ⟨_,_,_,f⟩|⟨⟨_,f⟩,_⟩<;>exact aOIS f
   refine⟨p.append adj.toWalk,λz m=>((wApp ..).1 m).elim (hp z) ?_⟩
   intro m;rcases lCs.1 m with rfl|m
   ·exact h
   ·exact lSg.1 m ▸h.tail e
 choose p hp using λt=>walk t (reach t)
 have loc (t) (x) (h:x∈wS (p t).toPath.1):=hp t x ((p t).ps h)
 refine⟨z,_,λt=>(p t).toPath.2,?_,reach,sink,?_,loc⟩
 ·intro a b diff;apply dr;intro x m n
  have cv {t}:Steps r.q.Fo (r.root t) x->EqvGen S.edge (r.root t) x:=by
   clear m n;intro h;induction h with
   | refl=>exact .refl _
   | tail _ e ih=>exact .trans _ _ _ ih (.rel _ _ e)
  exact diff (r.root_inj (DG.Gw w (r.roots_initial distinct a) (r.roots_initial distinct b)
    (.trans _ _ _ (cv (loc a _ m)) (.symm _ _ (cv (loc b _ n))))))
 ·intro t;rcases r.q.switched_sink (sink t) (by
   rcases (reach t).cases_tail with eq|⟨x,_,e⟩
   ·cases t with
    | none=>exact oIr (oIr (eq.trans r.start.symm))
    | some t=>exact oIr (oIl ⟨t.1,eq.symm⟩)
   ·exact oIl ⟨x,e⟩) (r.off_ends (oIl rfl)) with h|⟨n,sz,eq⟩
  ·exact oIl h
  ·exact oIr (by rw[←r.finish,sz];exact cArg some eq)
open Relation
lemma family (distinct:v≠some u) (le:L.gamma u<=j) (cl:∀x∈Z,L.Fn x⊆Z):
 ∃(b:Option r.touched->V) (w:∀t,wk G (r.root t) (b t)), (∀t,(w t).IsPath) ∧ Br w ∧
 (∀t,b t∈L.T j∨v=some (b t)) ∧ (c=true->b none∈L.T j) ∧
 (v=some (b none)->b none∈D.vx->c=false) ∧
 (∀t,∀x∈wS (w t),x∈Z∩Rf G B (L.T j)) ∧
 (∀t,∀x∈wS (w t),x∈r.q.vertices∨∃k:r.touched,x∈L.track (L.s (L.gamma u) k.1.1)) ∧
 ∀t,∀x∈wS (w t),x∈D.vx->(x=u ∧ t=none)∨(v=some x ∧ x=b t):=by
 let g:=L.gamma u;let P:=L.punctured u v
 obtain⟨z,p,sp,dis,reach,sink,ends,loc⟩:=r.switched_family distinct
 have join {t x} (m:x∈wS (p t)):x∈r.region:=r.reach_region ((by
  cases t with
  | none=>exact oIl (oIl r.start.symm)
  | some t=>exact oIr ⟨t,(P.px t.1).sm⟩)) (loc t x m)
 have onTrack (t:r.touched) {x} (m:x∈L.track (L.s g t.1.1)):x∈Z ∧ x∉D.vx:=by
  obtain⟨z,inner,h⟩:=t.2
  exact⟨cl _ (r.inside inner.1) ⟨_,⟨_,_,rfl,h⟩,m⟩,dm (r.row_info t).2.1 m⟩
 have footprint {t x} (m:x∈wS (p t)):x∈Z∩Rf G B (L.T g) ∧ (x∈D.vx->x=u∨v=some x):=by
  rcases join m with h|⟨k,m⟩
  ·refine⟨⟨r.inside h,r.roof h⟩,λold=>?_⟩
   rcases (jab (λno=>dm r.clear ⟨h,no⟩ (oIl (oIl (oIl old))))) with eq|⟨n,sz,eq⟩
   ·exact oIl (eq.trans r.start)
   ·exact oIr (by rw[←r.finish,sz];exact cArg some eq.symm)
  ·have tr:=onTrack k ⟨_,_,rfl,m⟩;exact⟨⟨tr.1,L.BJ _ _ m⟩,λold=>(tr.2 old).elim⟩
 have selected (t) (k) (eq:P.AF k=z t):k∈r.touched:=by
  have mem:z t∈wS (P.px k):=eq▸(P.px k).em
  rcases join (p t).em with h|⟨l,m⟩
  ·exact r.touched_at h mem
  ·exact (jab (λne=>dm (P.Aj ne) m mem))▸l.2
 obtain⟨tip,q,hq,apart⟩:=L.Ir le
 let qual (t):=z t∈ran P.AF
 let k t (h:qual t):P.Ix:=h.choose
 have eq t (h:qual t):P.AF (k t h)=z t:=h.cs
 have ext t (h):tip (k t h).1∈L.T j:=by
  obtain⟨b,eb,_,_⟩:=(hq (k t h).1).2.1 (r.row_info ⟨_,selected t _ (eq t h)⟩).2.2
  exact eb.symm▸b.2
 let b t:=if h:_ then tip (k t h).1 else z t
 let w (t):(G.Walk (r.root t) (b t)):=if h:_ then
  ((p t).append ((q (k t h).1).copy (eq t h) rfl)).copy rfl (show b t=tip (k t h).1 from dP h).symm
  else (p t).copy rfl (show b t=z t from dN h).symm
 have mem {t x} (m:x∈wS (w t)):x∈wS (p t)∨∃(h:qual t),x∈wS (q (k t h).1) ∧ x∉Rf G B (L.T g):=by
  by_cases h:qual t
  ·simp only[w,dP h,wCopy,wApp] at m
   rcases m with old|new
   ·exact oIl old
   ·have hn:=(cArg (x∈·) (wCopy _ _ rfl)).mp new
    rcases (hq _).2.2 _ hn |>.2.2 with e|out
    ·exact oIl ((e.trans (eq t h)).symm▸(p t).em)
    ·exact oIr ⟨h,hn,out⟩
  ·simpa only[w,dN h,wCopy] using oIl (b:=∃(h:qual t),x∈wS (q (k t h).1) ∧ x∉Rf G B (L.T g)) m
 have ends' (t):b t∈L.T j∨v=some (b t):=by
  dsimp only[b];split
  next h=>exact oIl (ext t h)
  next h=>exact oIr ((ends t).rl h)
 have endpoint {t x} (m:x∈wS (p t)) (e:v=some x):x=z t ∧ ¬qual t:=by
  have atEnd:∃n,r.q.size=some n ∧ r.q.Ba n=x:=by
   have a:=r.finish.trans e;cases sz:r.q.size with
   | none=>simp[sz] at a
   | some n=>exact⟨n,rfl,soInj (by simpa only[sz,Option.map_some] using a)⟩
  obtain⟨n,sz,eq⟩:=atEnd
  have out:=r.off_ends (oIr ⟨n,sz,eq.symm⟩)
  have no {y}:¬r.q.Fo x y:=by
   rintro f;rcases r.q.switched_iff.mp f with cl|⟨⟨l,h⟩,_⟩
   ·exact distinct (e.trans (cArg some (eq.symm.trans ((r.q.emits_at_end sz (eq.symm▸out) (eq.symm▸cl)).trans r.start))))
   ·exact out ⟨l,h.subset (by simp)⟩
  have conn {w} (h:Steps r.q.Fo (r.root t) w):=
   EqvGen.reflTransGen_le_eqvGen _ _ _ h
  have eqz:=DG.EV (D:=r.q.switched) (r.q.switched_warp r.safe).next
   (.trans _ _ _ (.symm _ _ (conn (loc t x m))) (conn (reach t))) (λ_=>no) (sink t)
  exact⟨eqz,λ⟨l,h⟩=>out ((h.trans eqz.symm)▸⟨l,(P.px l).em⟩)⟩
 refine⟨b,_,λt=>(w t).toPath.2,?_,ends',?_,?_,?_,?_,?_⟩
 ·intro s t ne;apply dr;intro x ms mt
  rcases mem ((w s).ps ms) with left|⟨h,a,out⟩<;>rcases mem ((w t).ps mt) with right|⟨h',a',out'⟩
  ·exact dm (dis ne) left right
  ·exact out' (footprint left).1.2
  ·exact out (footprint right).1.2
  ·apply dm (apart (i:=(k s h).1) (j:=(k t h').1) ?_) a a';intro eq'
   exact dm (dis ne) (p s).em (((eq s h).symm.trans ((cArg val eq').trans (eq t h'))).symm▸(p t).em)
 ·intro strong;by_cases h:qual none
  ·exact(show b none=tip (k none h).1 from dP h).symm▸ext none h
  ·apply (ends' none).rr;intro atB
   have a:=r.finish.trans (atB.trans (cArg some (dN h)));cases sz:r.q.size with
   | none=>simp[sz] at a
   | some n=>exact r.strong strong n sz ((soInj (by simpa only[sz,Option.map_some] using a)).symm▸reach none)
 ·intro eqV old
  by_cases h:qual none
  ·exact(((onTrack ⟨_,selected none _ (eq none h)⟩ ((hq _).2.2 _ (q _).em).1).2) ((show b none=tip (k none h).1 from dP h)▸old)).elim
  ·have a:=r.finish.trans (eqV.trans (cArg some (dN h)))
   cases sz:r.q.size with
   | none=>simp[sz] at a
   | some n=>
    cases yes:c
    ·rfl
    ·exact (r.strong yes n sz ((soInj (by simpa only[sz,Option.map_some] using a)).symm▸reach none)).elim
 ·intro t x m;rcases mem ((w t).ps m) with old|⟨h,m,_⟩
  ·exact⟨(footprint old).1.1,L.mono le (footprint old).1.2⟩
  ·have on:=(hq _).2.2 _ m;exact⟨(onTrack ⟨_,selected t _ (eq t h)⟩ on.1).1,on.2.1⟩
 ·intro t x m;rcases mem ((w t).ps m) with m|⟨h,m,_⟩
  ·exact (join m).imp_right (λ⟨k,h⟩=>⟨k,_,_,rfl,h⟩)
  ·exact oIr ⟨⟨_,selected t _ (eq t h)⟩,((hq _).2.2 _ m).1⟩
 ·intro t x m old;rcases mem ((w t).ps m) with hit|⟨h,m,_⟩
  ·rcases (footprint hit).2 old with he|he
   ·exact oIl ⟨he,jab (λne=>dm (dis ne) hit (he.symm▸(p none).sm))⟩
   ·have⟨eqz,no⟩:=endpoint hit he;exact oIr ⟨he,eqz.trans (show b t=z t from dN no).symm⟩
  ·exact ((onTrack ⟨_,selected t _ (eq t h)⟩ ((hq _).2.2 _ m).1).2 old).elim
end Ladder.Replacement
namespace Ladder
open Set
variable {I:Type}[LinOrd I]{y:I->V} {L:Ladder G A B y}
lemma track_on_rung {i} {t:L.T i} {x} (on:x∈L.track (L.s i t)) (m:x∈Rf G B (L.T i)):
 x∈wS (L.p i t):=by
 obtain⟨j,k,e,h⟩:=on
 rcases lT i j with le|le
 ·obtain⟨a,s,eq,out⟩:=(L.Cz i j le k).rl (λno=>no _ h m)
  have same:a=t:=jab (λne=>dm (L.Ae i ne) (L.p i a).sm
   (((L.Bm eq).symm.trans e).symm▸(L.p i t).sm))
  exact same▸(lAp.mp (eq▸h)).rr (λhs=>out _ hs m)
 ·obtain⟨s,eq⟩:=L.Em le (L.p j k).sm (by rw[e];exact (L.p i t).sm);exact eq▸jbb _ h
namespace Replacement
variable [WfLT I][OrderBot I]{j:I}{D:DG V}{Z:Set V}{c u v}
 (r:Replacement (L:=L) Z j D c u v)
lemma captured (le:L.gamma u<=j) (ends:r.q.ends⊆D.vx) {a x:V} (src:a∈A)
 (top:a∈ran (L.s j)) (clear:Dj (L.track a) D.vx) (on:x∈L.track a)
 (hit:x∈r.q.vertices∨∃k:r.touched,x∈L.track (L.s (L.gamma u) k.1.1)):
 ∃k:r.touched,r.root (some k)=a:=by
 rcases hit with h|⟨k,h⟩
 ·let g:=L.gamma u
  obtain⟨t,eq⟩:a∈ran (L.s g):=jab (λno=>L.El le ((L.wave g).AC (oIl src)) no top)
  let t':(L.punctured u v).Ix:=⟨t,(by
   intro w m e
   exact dm clear ⟨g,t,eq,m⟩ (ends (by
    rcases e with he|he
    ·exact oIl (he.trans r.start.symm)
    ·have f:=r.finish.trans he;cases sz:r.q.size with
     | none=>simp[sz] at f
     | some n=>exact oIr ⟨n,sz,(soInj (by simpa only[sz,Option.map_some] using f)).symm⟩)))⟩
  exact⟨⟨t',r.touched_at h (track_on_rung (t:=t) (eq.symm▸on) (r.roof h))⟩,eq⟩
 ·exact⟨k,jab (λne=>dm (L.De ne) h on)⟩
end Replacement
end Ladder
namespace DG
open Set Relation
variable {D:DG V}{W:FWp G}{u:V}{v:Option V}
def replace (D:DG V) (W:FWp G) (u:V):=D.Ex (D.vx∪W.vx) (λx _=>x≠u) W.edge (λ_ _=>False)
structure Ports (D:DG V) (W:FWp G) (u:V) (v:Option V):Prop where
 old:u∈D.vx
 start:u∈ran W.sx
 head:∀x,v=some x->D.edge u x ∧ ¬D.BL u x
 discarded:∀x,D.edge u x->v=some x
 outAt:∀{x y},W.edge x y->x∈D.vx->x=u
 inAt:∀{x y},W.edge x y->y∈D.vx->v=some y
namespace Ports
variable (p:Ports D W u v) (w:D.Au)
private lemma parts {x y} (e:(D.replace W u).edge x y):(D.edge x y ∧ x≠u)∨W.edge x y:=
 e.imp_right (λh=>h.rr id)
include p w in
lemma warp:(D.replace W u).Au:=by
 let E:=D.replace W u
 have split {x y} (e:E.edge x y):=parts e
 refine⟨?_,?_,?_,?_⟩
 ·intro x y e;rcases split e with ⟨f,_⟩|f
  ·exact⟨oIl (w.Ar f).1,oIl (w.Ar f).2⟩
  ·have⟨i,m,n⟩:=W.GB f;exact⟨oIr ⟨i,m⟩,oIr ⟨i,n⟩⟩
 ·intro x y z e f;rcases split e with ⟨e,n⟩|e <;>rcases split f with ⟨f,m⟩|f
  ·exact w.next e f
  ·exact(n (p.outAt f (w.Ar e).1)).elim
  ·exact(m (p.outAt e (w.Ar f).1)).elim
  ·exact FWp.EM e f
 ·intro x y z e f;rcases split e with ⟨e,n⟩|e <;>rcases split f with ⟨f,m⟩|f
  ·exact w.prev e f
  ·exact(n (w.prev e (p.head _ (p.inAt f (w.Ar e).2)).1)).elim
  ·exact(m (w.prev f (p.head _ (p.inAt e (w.Ar f).2)).1)).elim
  ·exact FWp.Fg e f
 ·have outside (root:Acc E.edge u) (x) (off:x∉D.vx):Acc E.edge x:=by
   induction x using W.Kj.Dl.induction with
   | h x ih=>
    refine Acc.intro x (λy h=>?_);rcases split h with ⟨e,_⟩|e
    ·exact(off (w.Ar e).2).elim
    ·by_cases hy:y∈D.vx
     ·exact(p.outAt e hy).symm▸root
     ·exact ih y e hy
  have old (x) (mem:x∈D.vx):Acc E.edge x:=by
   induction x using w.Dl.induction with
   | h x ih=>
    refine Acc.intro x (λy h=>?_);rcases split h with ⟨e,_⟩|e
    ·exact ih y e (w.Ar e).1
    ·have root:=ih u (p.head _ (p.inAt e mem)).1 p.old
     by_cases hy:y∈D.vx
     ·exact(p.outAt e hy).symm▸root
     ·exact outside root y hy
  exact ⟨λx=>by by_cases h:x∈D.vx;exact old x h;exact outside (old u p.old) x h⟩
include p in
lemma anchor  
 (roots:∀k,W.sx k=u∨W.sx k∈A) (served:u∈((D.replace W u).Bh G.Adj).AG B):
 Ch G.Adj A B D (D.replace W u):=by
 refine⟨sL,?_,?_,taggedSplice_predecessors W (λ_ _ ⟨_,h⟩=>aOIS h) ?_⟩
 ·rintro x y ⟨e,t,a⟩;apply (taggedSplice_real (λ_ _ ⟨_,h⟩=>aOIS h)).2;apply oIl
  exact⟨⟨e,t,a⟩,λeq=>(p.head _ (p.discarded _ (eq▸e))).2 (eq▸t)⟩
 ·intro x old;by_cases eq:x=u
  ·exact oIr (oIr (eq.symm▸served))
  by_cases has:∃y,D.edge x y
  ·have⟨y,e⟩:=has
   exact oIr (oIl ⟨y,e,oIl ⟨e,eq⟩,λtag=>oIl ⟨e,eq,tag⟩,λtag=>tag.elim (λm=>m.2.2) (λf=>(eq (p.outAt f old)).elim)⟩)
  ·exact oIl ⟨⟨old,λy e=>has ⟨y,e⟩⟩,oIl old,λy e=>(parts e).elim (λk=>has ⟨y,k.1⟩) (λf=>eq (p.outAt f old))⟩
 ·intro k n bound old;rcases roots k with eq|inA
  ·right;exact (cArg (D.edge · ((W.px k).getVert (n+1))) eq).mpr (p.head _ (p.inAt (FWp.Dp.mpr ⟨k,n,bound,rfl,rfl⟩) old)).1
  ·exact oIl inA
end Ports
end DG
namespace DG.Ports
open Set Relation
variable {D:DG V}{W:FWp G}{u:V}{v:Option V} (p:Ports D W u v)
include p in
lemma rays {strong:Bo V} (w:D.Au)
 (old:∀r:ℕ ↪ V,(∀n,D.edge (r n) (r (n+1)))->∀n,∃k≥n,strong (r k) (r (k+1)) ∧ ¬D.BL (r k) (r (k+1))):
 ∀r:ℕ ↪ V,(∀n,(D.replace W u).edge (r n) (r (n+1)))->∀n,∃k≥n,strong (r k) (r (k+1)) ∧ ¬(D.replace W u).BL (r k) (r (k+1)):=by
 intro r chain n
 have away:∃b≥n,∀k≥b,r k≠u:=by
  by_cases h:∃i,r i=u
  ·have⟨i,eq⟩:=h;exact⟨max n (i+1),leMaxL ..,λk le hit=>by have:=r.injective (hit.trans eq.symm);omega⟩
  ·exact⟨n,lR,λk _ e=>h ⟨k,e⟩⟩
 have⟨b,bn,off⟩:=away
 have enter:∃i≥b,r i∈D.vx:=by
  by_contra! h;exact W.GK (λk=>r (b+k)) (λk=>(parts (chain (b+k))).rl (λe=>h _ (by omega) (w.Ar e.1).1))
 have⟨i,bi,hi⟩:=enter
 have stay k:r (i+k)∈D.vx:=by
  induction k with
  | zero=>simpa using hi
  | succ k ih=>exact(w.Ar ((parts (chain (i+k))).rr (λe=>off _ (by omega) (p.outAt e ih))).1).2
 let t:ℕ ↪ V:=⟨λk=>r (i+k),λa b e=>aLC (r.injective e)⟩
 have step k:=((parts (chain _)).rr (λe=>off _ (by omega) (p.outAt e (stay k)))).1
 have⟨k,_,s,un⟩:=old t step 0
 exact⟨i+k,by omega,s,λtag=>tag.elim (λe=>un e.2.2) (λe=>off _ (by omega) (p.outAt e (stay k)))⟩
include p in
lemma old_roots:D.ia⊆(D.replace W u).ia:=by
 rintro x ⟨m,no⟩;exact⟨oIl m,λy e=>(parts e).elim (λf=>no y f.1) (λf=>no u (p.head _ (p.inAt f m)).1)⟩
include p in
lemma terminals {T S:Set V} (w:D.Au) (old:D.tm⊆S∪T) (finish:∀k,W.AF k∈T∨v=some (W.AF k))
 (distinct:v≠some u):(D.replace W u).tm⊆S∪T:=by
 rintro x ⟨mem,no⟩
 have endW (m:x∈W.vx):x∈T∨v=some x:=by
  have⟨k,eq⟩:=FWp.FN.2 ⟨m,λ⟨y,e⟩=>no y (oIr (oIl e))⟩
  exact eq▸finish k
 by_cases eq:x=u
 ·exact oIr ((endW (by have⟨t,h⟩:=p.start;exact h.trans eq.symm ▸⟨t,(W.px t).sm⟩)).rr (eq.symm▸distinct))
 have oldSink (m:x∈D.vx):=old ⟨m,λy e=>no y (oIl ⟨e,eq⟩)⟩
 rcases mem with m|m
 ·exact oldSink m
 ·rcases endW m with top|vhit
  ·exact oIr top
  ·exact oldSink (by have:=p.head _ vhit;exact w.Ar this.1 |>.2)
end DG.Ports
namespace FWp
open Set
lemma clipWalk {s t:V} (p:wk G s t) (simple:p.IsPath) (B:Set V):
 ∃b,∃q:wk G s b,q.IsPath ∧ (wS q) <:+: (wS p) ∧ (b=t∨b∈B) ∧
 (∀x∈wS q,x∈B->x=b) ∧ (t∈wS q->b=t):=by
 by_cases h:∃x∈wS p,x∈B
 ·have⟨b,hb,m,only⟩:=GC p h
  have f:=(p.support_takeUntil_prefix_support m).isInfix
  exact⟨b,(p.takeUntil b m),simple.takeUntil m,f,oIr hb,only,(xR f simple).2⟩
 ·exact⟨t,p,simple,List.infix_rfl,oIl rfl,λx m b=>(h ⟨x,m,b⟩).elim,λ_=>rfl⟩
end FWp
namespace Ladder.Replacement
open Set
variable {I:Type}[LinOrd I][WfLT I][OrderBot I]{Z:Set V}{y:I->V}{L:Ladder G A B y}
 {j:I}{D:DG V}{c u v} (r:Replacement (L:=L) Z j D c u v)
lemma clipped (distinct:v≠some u) (le:L.gamma u<=j) (cl:∀x∈Z,L.Fn x⊆Z):
 ∃(b:Option r.touched->V) (w:∀t,wk G (r.root t) (b t)), (∀t,(w t).IsPath) ∧ Br w ∧
 (∀t,b t∈L.T j∨v=some (b t)) ∧ (v=some (b none)->b none∈D.vx->c=false) ∧
 (∀t,∀x∈wS (w t),x∈Z∩Rf G B (L.T j)) ∧
 (∀t,∀x∈wS (w t),x∈r.q.vertices∨∃k:r.touched,x∈L.track (L.s (L.gamma u) k.1.1)) ∧
 (∀t,∀x∈wS (w t),x∈D.vx->(x=u ∧ t=none)∨(v=some x ∧ x=b t)) ∧
 ∀t,∀x∈wS (w t),x∈B->x=b t:=by
 have⟨b,w,sp,dis,ends,_,weak,on,wh,shared⟩:=r.family distinct le cl
 choose f p simp pre stop only last using λt=>FWp.clipWalk (w t) (sp t) B
 have sub t:=(pre t).subset
 refine⟨f,p,simp,λa b ne=>(dis ne).mono (sub a) (sub b),?_,?_,λt x h=>on t x (sub t h),
  λt x h=>wh t x (sub t h),(λ t x (m:x∈wS (p t)) (old:x∈D.vx)=>by
   rcases shared t x (sub t m) old with h|⟨h,eq⟩
   ·exact oIl h
   ·exact oIr ⟨h,eq.trans (last t (eq▸m)).symm⟩),only⟩
 ·intro t;rcases stop t with eq|hb
  ·exact eq▸ends t
  ·have⟨z,m,h⟩:=(on t _ (sub t (p t).em)).2 _ hb .nil;exact oIl (lSg.1 m▸h)
 ·intro h old
  rcases shared none _ (sub none (p none).em) old with ⟨eq,_⟩|⟨eq,oldEnd⟩
  ·exact (distinct (h.trans (cArg some eq))).elim
  ·exact weak (eq.trans (cArg some oldEnd)) (oldEnd▸old)
end Ladder.Replacement
namespace Ladder
open Set Order Cardinal Relation
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][OrderBot I]{y:I->V}{L:Ladder G A B y}
lemma install {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC)
 {Z:Set V} (az:Ambient L Z κ) {D:DG V}{j:I} (d:L.good κ Z j D A) {u}
 (m:u∈(D.Bh G.Adj).tm) (out:u∉L.T j):
 ∃(E:DG V) (b:V),L.good κ Z j E A ∧ DG.Ch G.Adj A (insert b B) D E ∧
 EqvGen (E.Bh G.Adj).edge u b ∧ ((b∈L.T j ∧ b∈E.tm)∨(D.edge u b ∧ ¬L.imaginary κ true u b)) ∧
 (∀x∈B,(∀z,¬D.edge x z)->∀z,¬E.edge x z) ∧
 (∀x∈L.T j,(∀z,D.edge x z->D.BL x z)->∀z,E.edge x z->E.BL x z) ∧
 ∀x∈D.vx,x≠u->∀z,(E.edge x z↔D.edge x z) ∧ (E.edge x z->(E.BL x z↔D.BL x z)):=by
 have⟨le,c,v,⟨r⟩,tag⟩:=demand inf cf reg az d m out
 have head (z) (eq:v=some z):D.edge u z ∧ ¬D.BL u z ∧ (c=true↔L.imaginary κ true u z):=by rw[eq] at tag;exact tag
 have distinct:v≠some u:=λeq=>d.warp.Dl.irrefl.irrefl _ (head _ eq).1
 have⟨b,w,sp,dis,ends,weakEnd,on,whereAt,shared,only⟩:=r.clipped distinct le az.tracks
 let W:FWp G:=⟨Option r.touched,r.root,b,w,sp,dis⟩
 let E:=D.replace W u
 have ports:DG.Ports D W u v:=by
  refine⟨m.1,⟨none,rfl⟩,λx e=>⟨(head x e).1,(head x e).2.1⟩,?_,?_,?_⟩
  ·intro x e;cases v with
   | none=>exact(tag.2 x e).elim
   | some t=>exact cArg some (d.warp.next tag.1 e)
  ·rintro x y ⟨k,f⟩ old
   rcases shared k x (f.subset (by simp)) old with eq|⟨_,endAt⟩
   ·exact eq.1
   ·exact(AB.tail_ne_end (sp k) f endAt).elim
  ·rintro x y ⟨k,f⟩ old
   rcases shared k y (f.subset (by simp)) old with ⟨eq,rfl⟩|eq
   ·exact (FWp.Ew (Z:=W) (⟨none,f⟩) ⟨none,eq.symm⟩).elim
   ·exact eq.1
 have newEdge:W.edge<=(E.Bh G.Adj).edge:=λ_ _ f=>⟨oIr (oIl f),oIr f,by have⟨k,h⟩:=f;exact aOIS h⟩
 have path:EqvGen (E.Bh G.Adj).edge u (b none):=by
  let q:=w none
  have go (n) (h:n<=q.length):EqvGen (E.Bh G.Adj).edge u (q.getVert n):=by
   induction n with
   | zero=>rw[Walk.getVert_zero];exact .refl _
   | succ n ih=>exact .trans _ _ _ (ih (by omega)) (.rel _ _ (newEdge _ _ (FWp.Dp.2 ⟨none,n,h,rfl,rfl⟩)))
  simpa only[gL] using go _ lR
 have vertices:E.vx⊆Z∩Rf G B (L.T j):=by
  rintro x (h|⟨k,h⟩)
  ·exact⟨d.inside h,d.Bs h⟩
  ·exact on k x h
 have good:L.good κ Z j E A:=by
  refine⟨(ports.warp d.warp),λe=>DG.taggedSplice_ambient (λh=>d.ambient h) (λ_ _ ⟨_,h⟩=>aOIS h) (λ_ _ h=>h.elim) e,
   λ_ h=>(vertices h).2,?_,λ_ h=>(vertices h).1,?_,ports.rays d.warp d.Er,ports.terminals d.warp d.CT ends distinct⟩
  ·intro a ha;rcases d.covered a ha with old|⟨ia,reach,miss⟩
   ·exact oIl (ports.old_roots old)
   ·by_cases hit:a∈L.trackDiagram.AG E.vx
    ·have self:a∈L.track a:=by
      have⟨s,hs⟩:=sUn.1 ia.1;have⟨i,t,_,on⟩:=hs
      have root:a∈ran (L.FJ i).sx:=FWp.EO.2 ⟨⟨t,on⟩,λ⟨x,k,e⟩=>ia.2 x ⟨i,k,e⟩⟩
      have⟨k,eq⟩:=root;change L.s i k=a at eq
      exact⟨i,k,eq,eq▸(L.p i k).sm⟩
     have⟨t,tr,atT⟩:=(L.EP self _).1 reach
     have live:a∈ran (L.s j):=⟨⟨t,atT⟩,L.FV tr atT⟩
     have disj:=dr λz h m=>miss ((L.EP self _).2 ⟨z,h,m⟩)
     obtain⟨x,tr,old|⟨k,h⟩⟩:=(L.EP self _).1 hit
     ·exact(dm disj tr old).elim
     have⟨l,eq⟩:=r.captured le (by
      rintro x (eq|⟨n,sz,eq⟩)
      ·exact(eq.trans r.start)▸m.1
      ·exact(d.warp.Ar (head x (by rw[←r.finish,sz];exact cArg some eq.symm)).1).2) ha live disj tr (whereAt k x h)
     refine oIl ⟨oIr ⟨some l,eq▸(w (some l)).sm⟩,λx e=>?_⟩
     rcases e with ⟨f,_⟩|f|f
     ·exact (dm disj self) (d.warp.Ar f).2
     ·exact FWp.Ew f ⟨some l,eq⟩
     ·exact f
    ·exact oIr ⟨ia,reach,hit⟩
  ·let _:=r.countable_touched.to_subtype
   exact(cardSub (λ_ h=>h.1)).trans (CF inf (d.warp.JW inf d.small) (W.Kj.JW inf (W.Kh▸mRL.trans ((mLA (α:=Option r.touched)).trans inf))))
 refine⟨E,_,good,ports.anchor (λ k=>by cases k with
  | none=>exact oIl rfl
  | some t=>exact oIr (r.row_info t).1) ⟨oIl m.1,_,oIl rfl,path⟩,path,?_,(by rintro x hb no y (⟨e,_⟩|⟨k,e⟩|f);exact no y e;exact AB.tail_ne_end (sp k) e (only k x (e.subset (by simp)) hb);exact f.elim),(by rintro x _ h z (⟨e,k⟩|e|f);exact oIl ⟨e,k,h _ e⟩;exact oIr e;exact f.elim),(λ(x) (old:x∈D.vx) (ne:x≠u) (z)=>by
   have no:¬W.edge x z:=λe=>ne (ports.outAt e old)
   exact⟨⟨λe=>e.elim lef (λh=>(no (h.rr id)).elim),λe=>oIl ⟨e,ne⟩⟩,λe=>⟨λh=>((h.rr no).2.2),λh=>oIl ⟨e.elim lef (λf=>(no (f.rr id)).elim),ne,h⟩⟩⟩)⟩
 have ne:b none≠u:=λeq=>(ends none).elim (λt=>out (eq▸t)) (λm=>distinct (m.trans (cArg some eq)))
 by_cases old:b none∈D.vx
 ·have eq:=((shared none _ (w none).em old).rl (λh=>ne h.1)).1
  exact oIr ⟨(head _ eq).1,λf=>Bool.noConfusion ((weakEnd eq old).symm.trans ((head _ eq).2.2.2 f))⟩
 ·exact oIl ⟨(ends none).rr (λeq=>old (d.warp.Ar (head _ eq).1).2),oIr ⟨none,(w none).em⟩,λy e=>e.elim
    (λh=>old (d.warp.Ar h.1).1) (λh=>(FWp.FN.1 (show b none∈ran W.AF from ⟨none,rfl⟩)).2 ⟨y,h.rr id⟩)⟩
end Ladder
namespace DG.Ch
open Set Relation
lemma enlarge {D E:DG V}{real A B C} (h:Ch real A B D E) (sub:B⊆C):Ch real A C D E:=
 {h with keep:=λx m=>(h.keep x m).imp_right (Or.imp_right (λ⟨k,b,hb,p⟩=>⟨k,b,sub hb,p⟩))}
end DG.Ch
namespace Ladder
open Set Cardinal Order Relation
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][OrderBot I]{y:I->V}{L:Ladder G A B y}
lemma verygoodtogood {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC)
 {Z:Set V} (az:Ambient L Z κ) {D:DG V}{j:I} (base:L.good κ Z j D A) (clean:∀x∈L.T j,∀z,D.edge x z->D.BL x z) {u} (mem:u∈D.vx):
 ∃(E:DG V) (z:V),L.good κ Z j E A ∧ z∈L.T j ∧ z∈E.tm ∧ (∀x∈B,(∀y,¬D.edge x y)->∀y,¬E.edge x y) ∧ (∀x∈L.T j,∀y,E.edge x y->E.BL x y) ∧ DG.Ch G.Adj A (insert z B) D E ∧ EqvGen (E.Bh G.Adj).edge u z:=by
 let _:IsWellFounded V D.edge:=⟨base.warp.Dl⟩
 let Good:=λE=>L.good κ Z j E A
 let agree (E:DG V) (x:V):=∀y,Steps D.edge x y->∀z,(E.edge y z↔D.edge y z) ∧ (E.edge y z->(E.BL y z↔D.BL y z))
 have go (x:V) (F:DG V) (good:Good F) (sub:D.vx⊆F.vx) (same:agree F x) (realTop:∀x∈L.T j,∀z,F.edge x z->F.BL x z) (hx:x∈D.vx):
   ∃(E:DG V) (z:V),Good E ∧ z∈L.T j ∧ z∈E.tm ∧ (∀x∈B,(∀y,¬F.edge x y)->∀y,¬E.edge x y) ∧ (∀x∈L.T j,∀y,E.edge x y->E.BL x y) ∧ DG.Ch G.Adj A (insert z B) F E ∧ EqvGen (E.Bh G.Adj).edge x z:=by
  induction x using base.weak_termination.induction generalizing F with
  | h x ih=>
   have now:=same x .refl
   by_cases has:∃b,(F.Bh G.Adj).edge x b
   ·have⟨b,e⟩:=has;have old:=(now b).1.1 e.1
    have⟨E,z,d,t,ends,bE,clE,ch,p⟩:=ih b ⟨old,λh=>h.2 ((now b).2 e.1 |>.1 e.2.1)⟩ F good sub
     (λy h=>same y (h.head old)) realTop (base.warp.Ar old).2
    exact⟨E,z,d,t,ends,bE,clE,ch,.trans _ _ _ (.rel _ _ (ch.Aw _ _ e)) p⟩
   have tm:x∈(F.Bh G.Adj).tm:=⟨sub hx,λb e=>has ⟨b,e⟩⟩
   by_cases top:x∈L.T j
   ·exact⟨F,x,good,top,⟨sub hx,λb e=>tm.2 b ⟨e,realTop x top b e,(good.ambient e).1 (realTop x top b e)⟩⟩,(λ_ _ h=>h),realTop,⟨sR',lR,λa ha=>by
      by_cases e:∃b,F.edge a b
      ·have⟨b,h⟩:=e;exact oIr (oIl ⟨b,h,h,Iff.rfl⟩)
      ·exact oIl ⟨⟨ha,λb h=>e ⟨b,h⟩⟩,ha,λb h=>e ⟨b,h⟩⟩,
      λ_ _ b e=>oIl ⟨b,e,oIl e⟩⟩,.refl _⟩
   have⟨H,b,dh,ext,paid,dest,keepB,keepTop,preserved⟩:=install inf cf reg az good tm top
   rcases dest with t|⟨f,weak⟩
   ·exact⟨H,b,dh,t.1,t.2,keepB,(λy hy=>keepTop y hy (realTop y hy)),ext,paid⟩
   have old:=(now b).1.1 f
   have⟨E,z,de,t,ends,bE,clE,cont,p⟩:=ih b ⟨old,λh=>weak h.1⟩ H dh (sub.trans ext.vx) (by
    intro y later z
    have order:ran' D.edge b<=ran' D.edge y:=by
     induction later with
     | refl=>rfl
     | tail _ e ih=>exact ih.trans (rLOR e).le
    have k:=preserved y (sub (by
     rcases later.cases_tail with eq|⟨_,_,e⟩
     ·exact eq.symm▸(base.warp.Ar old).2
     ·exact(base.warp.Ar e).2)) (λeq=>(rLOR old).not_ge (eq▸order)) z;have o:=same y (later.head old) z
    exact⟨k.1.trans o.1,λe=>(k.2 e).trans (o.2 (k.1.1 e))⟩) (λy hy=>keepTop y hy (realTop y hy)) (base.warp.Ar old).2
   exact⟨E,z,de,t,ends,(λy hy h=>bE y hy (keepB y hy h)),clE,(((ext.enlarge (Set.insert_subset_insert (Set.subset_insert ..))).trans_at cont dh.warp
    (⟨cont.vx (ext.vx (good.warp.Ar f).2),z,oIl rfl,p⟩))),.trans _ _ _ (EqvGen.mono cont.Aw _ _ paid) p⟩
 exact go u D base sR' (λ_ _ _=>⟨Iff.rfl,λ_=>Iff.rfl⟩) clean mem
end Ladder
namespace DG
open Set Relation
def stopAt (D:DG V) (S:Set V):DG V:=⟨D.vx,λx y=>D.edge x y ∧ x∉S,D.BL⟩
lemma stop_warp {D:DG V} (d:D.Au) (S:Set V):(D.stopAt S).Au:=
 ⟨λh=>d.Ar h.1,λe f=>d.next e.1 f.1,λe f=>d.prev e.1 f.1,Subrelation.wf (λh=>h.1) d.Dl⟩
lemma stop_service {D:DG V} (d:D.Au) {real:Bo V}{x}
 (root:x∈D.ia) (served:x∈(D.Bh real).AG B):x∈((D.stopAt B).Bh real).AG B:=by
 have⟨m,b,hb,conn⟩:=served
 let Q:=D.Bh real;let R:DG V:=⟨Q.vx,λa b=>Q.edge b a,Q.BL⟩
 have steps:=(GQ (D:=R) (λe f=>d.prev e.1 f.1) (λz e=>root.2 z e.1) (EqvGen.eqvGen_le (r':=EqvGen R.edge) (λa b e=>.symm _ _ (.rel _ _ e)) _ _ conn)).1 .refl
 have go {z} (h:Steps R.edge z x): (∃y∈B,Steps ((D.stopAt B).Bh real).edge x y)∨Steps ((D.stopAt B).Bh real).edge x z:=by
  induction h using ReflTransGen.head_induction_on with
  | refl=>exact oIr .refl
  | @head a c e _ ih=>
   rcases ih with done|p
   ·exact oIl done
   ·by_cases hit:c∈B
    ·exact oIl ⟨_,hit,p⟩
    ·exact oIr (p.tail ⟨⟨e.1,hit⟩,e.2⟩)
 rcases go steps with ⟨y,h,p⟩|p
 ·exact⟨m,y,h,EqvGen.reflTransGen_le_eqvGen _ _ _ p⟩
 ·exact⟨m,b,hb,EqvGen.reflTransGen_le_eqvGen _ _ _ p⟩
variable {D R:DG V}{real imag:Bo V}
lemma joined_ambient (d:D.Au) (r:R.Au) (meet:D.vx∩R.vx⊆D.tm∩R.ia)
 (a:∀{x y},D.edge x y->(D.BL x y->real x y) ∧ (¬D.BL x y->imag x y))
 (b:∀{x y},R.edge x y->(R.BL x y->real x y) ∧ (¬R.BL x y->imag x y))
 {x y} (e:(D.joined R).edge x y):
 ((D.joined R).BL x y->real x y) ∧ (¬(D.joined R).BL x y->imag x y):=by
 rcases e with e|e
 ·exact⟨λtag=>(a e).1 ((tag.rr (λf=>separate_out d r meet e f.1)).2),λno=>(a e).2 (λh=>no (oIl ⟨e,h⟩))⟩
 ·exact⟨λtag=>(b e).1 ((tag.rl (λf=>separate_out d r meet f.1 e)).2),λno=>(b e).2 (λh=>no (oIr ⟨e,h⟩))⟩
lemma joined_left_root (r:R.Au) (meet:D.vx∩R.vx⊆D.tm∩R.ia):D.ia⊆(D.joined R).ia:=by
 rintro x ⟨m,no⟩;exact⟨oIl m,λy e=>e.elim (no y) (λf=>(meet ⟨m,(r.Ar f).2⟩).2.2 y f)⟩
lemma join_paid {F:DG V}{z:V} (old:Ch real A (insert z B) F D)
 (d:D.Au) (r:R.Au) (meet:D.vx∩R.vx⊆D.tm∩R.ia)
 (paid:z∈((D.joined R).Bh real).AG B)
 (pin:∀x∈F.tm,x∈D.tm->(∃y,R.edge x y)->x=z):
 Ch real A B F (D.joined R):=by
 have all:=joined_anchor (A:=A) (B:=univ) (real:=real) d r meet (λx _ m _=>⟨m,x,mem_univ _,.refl _⟩)
 refine⟨old.vx.trans all.vx,old.Aw.trans all.Aw,?_,old.Al.trans all.Al d old.vx all.Aw⟩
 intro x m;rcases old.keep x m with ⟨a,b⟩|⟨y,e,f,tag⟩|⟨mem,v,h,p⟩
 ·by_cases go:∃y,R.edge x y
  ·exact oIr (oIr ((pin x a b go).symm▸paid))
  ·exact oIl ⟨a,oIl b.1,λy k=>k.elim (b.2 y) (λf=>go ⟨y,f⟩)⟩
 ·exact oIr (oIl ⟨y,e,oIl f,tag.trans ⟨λs=>oIl ⟨f,s⟩,λs=>(s.rr (λt=>separate_out d r meet f t.1)).2⟩⟩)
 ·have walk:=EqvGen.mono all.Aw _ _ p
  rcases h with rfl|inB
  ·have⟨_,b,hb,q⟩:=paid;exact oIr (oIr ⟨oIl mem,b,hb,.trans _ _ _ walk q⟩)
  ·exact oIr (oIr ⟨oIl mem,v,inB,walk⟩)
end DG
namespace Ladder
open Set Order Cardinal Relation
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][OrderBot I][nM I]{y:I->V}{L:Ladder G A B y}
omit [RegOrder I] [nM I] in
lemma attach_good {κ:Bl} {Z:Set V} {i j:I} (lt:i<j)
 {D F:DG V} (d:L.good κ Z i D A)
 (f:L.good κ Z i F A) {z} (zt:z∈L.T i) (zm:z∈F.tm)
 (clean:∀x∈L.T i,∀y,F.edge x y->F.BL x y) (ext:DG.Ch G.Adj A (insert z B) D F)
 {X:Set V}{W Y:FWp G} (H:FWp.HoleRouting W Y X) (sd:F.vx⊆X) (sm:#X<=κ) (inZ:X⊆Z)
 (top:X∩L.T j⊆Ad L.T) (realTop:∀x∈L.T j,∀y,H.diagram.edge x y->H.diagram.BL x y)
 (changes:L.Ei i j⊆X) (close:∀x∈X,L.Fn x⊆X)
 (hg:L.good κ Z j H.diagram (X∩L.T i)) (inX:H.diagram.vx⊆X) (serve:z∈(H.diagram.Bh G.Adj).AG B)
 (pin:∀x∈(L.T i∩L.T j) \{z},∀y,¬H.diagram.edge x y) (src:ran W.sx=L.T i)
 (sl:H.diagram.vx⊆L.slab i j):
 ∃E:DG V,L.good κ Z j E A ∧ E.Fb (L.T j) (Ad L.T) ∧
 (∀x∈L.T j,∀y,E.edge x y->E.BL x y) ∧ (D.Fb (L.T i) (Ad L.T)->DG.Ch G.Adj A B D E) ∧ F.vx⊆E.vx ∧ z∈(E.Bh G.Adj).AG B ∧
 (F.Bh G.Adj).edge<=(E.Bh G.Adj).edge ∧ (∀x∈B,(∀y,¬F.edge x y)->∀y,¬E.edge x y):=by
 have⟨P,apart,lower,term,_,trackP,coverage⟩:=L.lowerPrefixes changes close sm f.covered
 let J:=F.joined P.Ej
 have fm:F.vx∩P.Ej.vx⊆F.tm∩P.Ej.ia:=λ_ h=>(dm apart h.2 h.1).elim
 have jw:=DG.joined_warp f.warp P.Kj fm
 have jr:J.vx⊆Rf G B (L.T i):=uS f.Bs (lower.trans Set.inter_subset_right)
 have jx:J.vx⊆X:=uS sd (lower.trans iL)
 have fc:DG.Ch G.Adj A (insert z B) F J:=DG.joined_anchor f.warp P.Kj fm (λ_ m h _=>(dm apart h m.1).elim)
 have zJ:z∈J.tm:=⟨oIl zm.1,λy e=>e.elim (zm.2 y) (λe=>dm apart (P.Kj.Ar e).1 zm.1)⟩
 let R₀:=H.diagram.fromRoots J.tm;let R:=R₀.stopAt B
 have rw₀:R₀.Au:=DG.fromRoots_warp _ hg.warp;have rw':R.Au:=DG.stop_warp rw₀ B
 have rsub:R.vx⊆H.diagram.vx:=DG.fromRoots_vx hg.warp
 have mt:=(attachInterval (L:=L) H jw jr src inX sl).1
 have meet:J.vx∩R.vx⊆J.tm∩R.ia:=λx h=>⟨(mt h).1,(mt h).2.1,λv e=>(mt h).2.2 v e.1⟩
 let E:=J.joined R
 have ex:E.vx⊆X:=uS jx (rsub.trans inX)
 have root {x} (h:x∈J.tm) (t:x∈L.T i):x∈R.vx:=
  ⟨x,⟨H.diagram_starts.ge ⟨jx h.1,src.ge t⟩,h⟩,.refl⟩
 have paid:z∈(E.Bh G.Adj).AG B:=by
  have⟨m,b,h,p⟩:=DG.stop_service rw₀ (⟨root zJ zt,λv e=>(H.diagram_starts.ge ⟨jx zJ.1,src.ge zt⟩).2 v e.2⟩) (DG.fromRoots_service hg.warp (root zJ zt) serve);exact⟨oIr m,b,h,EqvGen.mono (λ_ _ e=>⟨oIr e.1,oIr ⟨e.1,e.2.1⟩,e.2.2⟩) _ _ p⟩
 refine⟨E,⟨(DG.joined_warp jw rw' meet),λe=>DG.joined_ambient jw rw' meet (λh=>(λ{x y} (e:J.edge x y)=>DG.joined_ambient f.warp P.Kj fm (λh=>f.ambient h) (fun {x y} (e:P.Ej.edge x y)=>by
  have⟨k,h⟩:=e;exact⟨λ_=>aOIS h,λno=>(no trivial).elim⟩) e) h) (λh=>hg.ambient h.1.2) e,
  ?_,?_,ex.trans inZ,(cardSub (λx (h)=>ex h.1)).trans sm,?_,?_⟩,
  λx h=>top ⟨ex h.1.1,h.2⟩,?_,(λ(stable:D.Fb (L.T i) (Ad L.T))=>DG.join_paid (ext.trans fc f.warp) jw rw' meet paid (by
   intro x m _ e;have⟨v,h⟩:=e;by_contra ne
   have t:=jab (λno=>(sl (rsub h.1.1)).1 ⟨d.Bs m.1,no⟩)
   have⟨k,p⟩:=stable ⟨m,t⟩
   exact pin x ⟨⟨t,L.KH lt.le (leMaxL j k) t (p _ (leMaxR j k))⟩,ne⟩ v h.1.2)),λx h=>oIl (oIl h),paid,?_,?_⟩
 ·rintro x (h|h)
  ·exact L.mono lt.le (jr h)
  ·exact hg.Bs (rsub h)
 ·intro a ha;rcases coverage a ha with m|m|⟨ia,reach,off⟩
  ·exact oIl ((DG.joined_left_root rw' meet) ((DG.joined_left_root P.Kj fm) m))
  ·exact oIl ((DG.joined_left_root rw' meet) ⟨oIr m.1,λy e=>e.elim (λf'=>dm apart m.1 (f.warp.Ar f').2) (m.2 y)⟩)
  ·exact oIr ⟨ia,reach,λ⟨v,b,h,p⟩=>off ⟨v,b,oIr (ex h),p⟩⟩
 ·apply DG.joined_rays jw rw' meet
  ·exact DG.joined_rays f.warp P.Kj fm f.Er (λp h=>(P.GK p h).elim)
  ·intro p h;exact hg.Er p (λk=>(h k).1.2)
 ·intro x m;by_cases right:x∈R.vx
  ·by_cases b:x∈B
   ·have⟨z,h,top⟩:=hg.Bs (rsub right) x b .nil;exact oIr (lSg.1 h▸top)
   ·exact hg.CT (DG.fromRoots_tm hg.warp ⟨right,λv e=>m.2 v (oIr ⟨e,b⟩)⟩)
  have left:x∈J.tm:=⟨m.1.rr right,λv e=>m.2 v (oIl e)⟩
  have no:x∉L.T i:=λt=>right (root left t)
  rcases left.1 with old|new
  ·exact oIl ((f.CT ⟨old,λv e=>left.2 v (oIl e)⟩).rr no)
  ·exact(no (term ⟨new,λv e=>left.2 v (oIr e)⟩).2).elim
 ·intro x ht y e;rcases e with (h|h)|h
  ·exact oIl ⟨oIl h,oIl ⟨h,clean x (jab (λno=>(L.deep_mono lt.le (⟨f.Bs (f.warp.Ar h).1,no⟩)).2 ht)) y h⟩⟩
  ·exact oIl ⟨oIr h,oIr ⟨h,trivial⟩⟩
  ·exact oIr ⟨h,realTop x ht y h.1.2⟩
 ·intro x y e;have f:=fc.Aw x y e;exact⟨oIl f.1,oIl ⟨f.1,f.2.1⟩,f.2.2⟩
 ·intro x hb no y e;rcases e with (h|h)|h
  ·exact no y h
  ·have⟨t,h⟩:=h
   have⟨z,m,tz⟩:=(lower (show x∈P.vx from ⟨t,h.subset (by simp)⟩)).2 x hb .nil
   -- A lower-prefix edge belongs to the ladder and starts strictly below this rung.
   have⟨l,k,ed⟩:=trackP x y ⟨t,h⟩
   exact (L.edgeBelow k
    (show (⟨(x,y),aOIS ed⟩)∈(L.p l k).darts from Walk.mf.2 ed) (lower (show y∈P.vx from ⟨t,h.subset (by simp)⟩)).2).2 ((lSg.1 m)▸tz)
  ·exact h.2 hb
end Ladder
namespace Ladder
open Set Order Cardinal Relation
variable {I:Type}[LinOrd I][WfLT I][RegOrder I][OrderBot I][nM I]{y:I->V} {L:Ladder G A B y}
lemma verygoodtoverygood {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC) {Z:Set V} (az:Ambient L Z κ)
 (repair:∀ν,az0<=ν->ν<=κ->Af ν) {C:Set I} (club:IsClub C) {i:I} {D:DG V} (d:L.good κ Z i D A)
 (clean:∀x∈L.T i,∀z,D.edge x z->D.BL x z) {u} (mem:u∈D.vx):
 ∃j>i,j∈C ∧ ∃E:DG V,L.good κ Z j E A ∧ E.Fb (L.T j) (Ad L.T) ∧ (∀x∈L.T j,∀y,E.edge x y->E.BL x y) ∧
 (D.Fb (L.T i) (Ad L.T)->DG.Ch G.Adj A B D E) ∧ D.vx⊆E.vx ∧ u∈(E.Bh G.Adj).AG B ∧ ∀x∈B,(∀y,¬D.edge x y)->∀y,¬E.edge x y:=by
 have⟨F,z,f,zt,zm,sinkF,clF,ext,walk⟩:=verygoodtogood inf cf reg az d clean mem
 have⟨j,lt,inC,X,W,Y,H,sd,sm,inZ,top,rt,chg,cl,right,_,inX,serve,pin,src,sl⟩:=
  L.fixedRight inf cf reg az repair i club (f.warp.JW inf f.small) f.inside zt (f.inside zm.1)
 have⟨E,g,st,clean',ch,sub,⟨_,b,hb,p⟩,edges,sink⟩:=attach_good lt d f zt zm clF ext H sd sm inZ top rt chg cl right inX serve pin src sl
 exact⟨j,lt,inC,E,g,st,clean',ch,ext.vx.trans sub,⟨sub (ext.vx mem),b,hb,.trans _ _ _ (EqvGen.mono edges _ _ walk) p⟩,λx h no=>sink x h (sinkF x h no)⟩
open scoped Ordinal
structure Stage (L:Ladder G A B y) (κ:Bl) (Z seed:Set V) where
 level:I
 D:DG V
 good:L.good κ Z level D A
 stable:D.Fb (L.T level) (Ad L.T)
 clean:∀x∈L.T level,∀v,D.edge x v->D.BL x v
 sink:∀x∈B,∀v,¬D.edge x v
 contains:seed⊆D.vx
omit [nM I] in
lemma stage_club {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC) (Z seed:Set V):
 ∃C:Set I,IsClub C ∧ ∀{J:Type} [LinOrd J] [NE J] [nM J] (F:J->Stage L κ Z seed),
 (∀j,(F j).level∈C)->StrictMono (λj=>(F j).level)->#J<=κ->
 (∀a b,a<=b->DG.Ch G.Adj A B (F a).D (F b).D)->
 ∃P:Stage L κ Z seed,P.level∈C ∧ P.D=DG.AR (λj=>(F j).D) ∧
 ∀j,(F j).level<P.level ∧ DG.Ch G.Adj A B (F j).D P.D:=by
 have⟨C,club,limit⟩:=L.stable_at_actual_limits (inf.trans_lt (cf▸lt_succ κ)) reg
 refine⟨C,club,?_⟩
 intro J _ _ _ F incl mono sm chain
 let l (j:J):=(F j).level
 let := WfLT.conditionallyCompleteLinearOrderBot I
 let β:=sSup (ran l)
 have lub:=isLUB_csSup (rN l) (.of_not_isCofinal (λh=>(cL h).not_gt (mRL.trans_lt (sm.trans_lt (cf▸lt_succ κ)))))
 have mem:=club.isLUB_mem (by rintro _ ⟨j,rfl⟩;exact incl j) (rN l) lub
 have lt j:l j<β:=by have⟨k,h⟩:=eG j;exact(mono h).trans_le (lub.1 ⟨k,rfl⟩)
 have⟨good,stable,ext⟩:=limit β mem l (λj=>(F j).D) mono.monotone lt (by
  intro x hx;obtain⟨_,⟨j,rfl⟩,h⟩:=exists_lt_of_lt_csSup (rN l) hx;exact⟨j,h.le⟩) inf sm
  (λj=>(F j).good) (λj=>(F j).stable) chain (λj=>(F j).sink) sL (by
   rintro b ⟨inB,inT⟩;refine⟨β,λj le=>?_⟩
   have⟨z,m,h⟩:=L.mono le (Ac inT) b inB .nil;exact lSg.1 m▸h)
 refine⟨⟨β,_,good,stable,?_,?_,(F (jaa J)).contains.trans (sI (λj=>(F j).D.vx) _)⟩,mem,rfl,λj=>⟨lt j,ext j⟩⟩
 ·rintro x t v ⟨k,h⟩;refine⟨k,λj le=>?_⟩
  have e:=h j le;apply (F j).clean x _ v e
  exact jab (λno=>(L.deep_mono (lt j).le ⟨(F j).good.Bs ((F j).good.warp.Ar e).1,no⟩).2 t)
 ·rintro x b v ⟨k,h⟩;exact (F k).sink x b v (h k lR)
lemma scheduled_diagram {κ:Bl} (inf:az0<=κ) (cf:cof I=succ κ) (reg:L.DC) {Z seed:Set V} (az:Ambient L Z κ)
 (repair:∀ν,az0<=ν->ν<=κ->Af ν) (a:seed) (prep:∀C:Set I,IsClub C->∃P:Stage L κ Z seed,P.level∈C)
 {J:Type}[LinOrd J][WfLT J][NE J][nM J] (initial:typeLT J=κ.ord) (card:#J=κ):
 ∃P:Stage L κ Z seed,P.D.tm⊆B ∧ P.D=P.D.Bh G.Adj:=by
 let e:=Stage L κ Z seed
 let _:NE V:=⟨a.1⟩
 have⟨C,club,lim⟩:=stage_club (L:=L) inf cf reg Z seed
 have⟨base,baseC⟩:=prep C club
 have⟨g,finish⟩:=DG.scheduled_limit (I:=J) (by rw[card,initial]) (card▸inf) G.Adj A B
 let size (P:e):#(P.D.Bh G.Adj).tm<=#J:=(cardSub (λx (h:x∈(P.D.Bh G.Adj).tm)=>h.1)).trans ((P.good.warp.JW inf P.good.small).trans_eq card.symm)
 let job (i:J) (h:Iio i->e):=g i (λk=>⟨((h k).D.Bh G.Adj).tm,size (h k)⟩)
 let spec (i:J) (h:Iio i->e) (P:e):=P.level∈C ∧ ∀k:Iio i,(h k).level<P.level ∧ DG.Ch G.Adj A B (h k).D P.D ∧
   (λ(P Q:e) (x:V)=>x∈(P.D.Bh G.Adj).tm->x∉B->x∈(Q.D.Bh G.Adj).AG B) (h k) P (job k.1 (λv=>h ⟨v.1,v.2.trans k.2⟩))
 have hoist {F H:DG V} (ch:DG.Ch G.Adj A B F H) {x} (m:x∈(F.Bh G.Adj).AG B):x∈(H.Bh G.Adj).AG B:=by
  have⟨v,b,h,p⟩:=m;exact⟨ch.vx v,b,h,EqvGen.mono ch.Aw _ _ p⟩
 have next (i:J) (h:Iio i->e) (prior:∀k,spec k.1 (λv=>h ⟨v.1,v.2.trans k.2⟩) (h k)):
   ∃P,spec i h P:=by
  cases isEmpty_or_nonempty (Iio i) with
  | inl nil=>exact⟨base,baseC,λk=>isEmptyElim k⟩
  | inr nonempty=>
   by_cases last:∃k:Iio i,∀v,v<=k
   ·have⟨k,hi⟩:=last;let P:=h k
    let x:=job k.1 (λv=>h ⟨v.1,v.2.trans k.2⟩)
    let u:=if x∈P.D.vx then x else a.1
    have mem:u∈P.D.vx:=by dsimp[u];split <;>first|assumption|exact P.contains a.2
    have⟨j,lt,inc,D,good,st,clean,ch,sub,paid,sink⟩:=verygoodtoverygood inf cf reg az repair club P.good P.clean mem
    have ext:=ch P.stable
    refine⟨ ⟨j,D,good,st,clean,λb hb=>sink b hb (P.sink b hb),P.contains.trans sub⟩,inc,λv=>?_⟩;rcases (hi v).eq_or_lt with rfl|l
    ·exact⟨lt,ext,λm _=>by have eq:u=x:=if_pos m.1;exact (cArg (·∈(D.Bh G.Adj).AG B) eq).mp paid⟩
    ·have⟨ord,old,o⟩:=(prior k).2 ⟨v.1,l⟩
     exact⟨ord.trans lt,old.trans ext P.good.warp,λm n=>hoist ext (o m n)⟩
   ·let _:nM (Iio i):=⟨λk=>jab (λno=>last ⟨k,λj=>leNotGt (λlt=>no ⟨j,lt⟩)⟩)⟩
    have ord {j k:Iio i} (l:j<k):=((prior k).2 ⟨j.1,l⟩).1
    have chain (j k:Iio i) (le:j<=k):DG.Ch G.Adj A B (h j).D (h k).D:=by
     rcases le.eq_or_lt with rfl|l
     ·exact ⟨sR',lR,λx m=>by by_cases e:∃z,(h j).D.edge x z;exact oIr (oIl ⟨_,e.cs,e.cs,Iff.rfl⟩);exact oIl ⟨⟨m,λz f=>e ⟨z,f⟩⟩,m,λz f=>e ⟨z,f⟩⟩,λ_ _ b e=>oIl ⟨b,e,oIl e⟩⟩
     ·exact ((prior k).2 ⟨j.1,l⟩).2.1
    have⟨P,inC,_,ext⟩:=lim h (λj=>(prior j).1) (λ_ _=>ord) ((mSL _).trans_eq card) chain
    refine⟨P,inC,λv=>⟨(ext v).1,(ext v).2,?_⟩⟩
    have⟨t,lt⟩:=eG v;exact λm n=>hoist (ext t).2 (((prior t).2 ⟨v.1,lt⟩).2.2 m n)
 let build (i:J) (f:∀j:J,j< i->e):e:=if h:∃P,spec i (λk=>f _ k.2) P then h.choose else base
 let F:=wfLt.fix (C:=λ_:J=>e) build
 have valid (i:J):spec i (λk=>F k.1) (F i):=by
  induction i using (wfLt:wF ((· < ·):J->J->Prop)).induction with
  | h i ih=>
   have z:=next i _ (λk=>ih k.1 k.2)
   change spec i _ (F i);rw[show F i=build i (λj _=>F j) from wfLt.fix_eq ..,show build i (λj _=>F j)=z.choose from dP z];exact z.cs
 have ch (i j:J) (le:i<=j):DG.Ch G.Adj A B (F i).D (F j).D:=by
  rcases le.eq_or_lt with rfl|lt
  ·exact⟨sR',lR,λx m=>by by_cases e:∃z,(F i).D.edge x z;exact oIr (oIl ⟨_,e.cs,e.cs,Iff.rfl⟩);exact oIl ⟨⟨m,λz f=>e ⟨z,f⟩⟩,m,λz f=>e ⟨z,f⟩⟩,λ_ _ b e=>oIl ⟨b,e,oIl e⟩⟩
  ·exact ((valid j).2 ⟨i,lt⟩).2.1
 have⟨P,_,eq,_⟩:=lim F (λj=>(valid j).1) (λi j lt=>((valid j).2 ⟨i,lt⟩).1) card.le ch
 refine⟨P,eq▸finish _ (λj=>(F j).good.warp) (λj=>size (F j)) ch (λj=>(F j).sink) ?_⟩
 intro j x m n;have⟨k,lt⟩:=eG j;exact⟨k,((valid k).2 ⟨j,lt⟩).2.2 m n⟩
end Ladder
namespace Ladder
open Set Order Cardinal Relation
variable {I:Type}[LinOrd I]{y:I->V} (L:Ladder G A B y)
lemma root_track {x} (m:x∈L.trackDiagram.ia):x∈L.track x:=by
 have⟨_,i,t,_,on⟩:=sUn.1 m.1
 have root:x∈ran (L.FJ i).sx:=FWp.EO.2 ⟨⟨t,on⟩,λ⟨v,k,e⟩=>m.2 v ⟨i,k,e⟩⟩
 have⟨k,eq⟩:=root;change L.s i k=x at eq;exact⟨i,k,eq,eq▸(L.p i k).sm⟩
lemma halfway_from_stage [WfLT I][RegOrder I][OrderBot I] {κ:Bl} (cf:cof I=succ κ) {seed Z:Set V}
 (P:Stage L κ Z seed) (done:P.D.tm⊆B) (all:P.D=P.D.Bh G.Adj) (S:Set A) (req:∀a∈S,a.1∈seed)
 (free:∀i,FW (G.ind (L.Ed i)) (val ⁻¹' L.T i) (val ⁻¹' B)):NE (HL G A B S κ):=by
 let i:=P.level
 apply P.good.halfway _ (λe=>e) (λ⟨_,_,h⟩=>aOIS h) _ done S (λa h=>P.contains (req a h))
  (sL.trans (L.wave i).AC) (free i) ⟨y '' Iio i,?_,_,L.wave i,Ac⟩
 ·intro a b ma mb p
  have⟨z,h,eq⟩:=(L.EP (L.root_track ma) {b}).1 ⟨ma.1,b,rfl,p⟩
  exact jab (λne=>dm (L.De ne) (sSg.1 eq ▸h) (L.root_track mb))
 ·intro x y e;exact((cArg (λD:DG V=>D.edge x y) all).mp e).2.1
 ·exact mIL.trans (lt_succ_iff.1 (((mk_Iio_lt i (ord_cardinalMk (α:=I))).trans_eq cardCof.symm).trans_eq cf))
end Ladder
open Set Order Cardinal Ordinal
lemma halfway_all (κ:Bl) (inf:az0<=κ) (ih:∀ν,az0<=ν->ν<κ->Af ν ∧ Eo ν) (current:Af κ):Eo κ:=by
 intro V G A B free S size
 by_cases has:A.Nonempty
 swap
 ·have empty:A=∅:=Set.not_nonempty_iff_eq_empty.1 has;subst A
  let T:Set V:=∅;let f (a:(∅:Set V)):=a.1;let p (a:(∅:Set V)):wk G a.1 (f a):=.nil
  apply Cf (L:=∅) (T:=T) (λa _=>a.2.elim) (by simp) f p (λa=>a.2.elim) (λa=>a.2.elim)
   (λa=>a.2.elim) (λa=>a.2.elim) (λa=>a.2.elim) (by simp[BM]) (eS _) _ ⟨∅,by simp,T,?_,eS _⟩
  ·intro _ _ _ _ _ _ _ _ x hx;exact hx.elim
  ·exact⟨val,λ_=>.nil,λk=>k.2.elim,λk=>k.2.elim,λk=>k.2.elim,λk=>k.2.elim,λx hx=>by simp at hx⟩
 have⟨a,ha⟩:=has
 let _:NE V:=⟨a⟩
 let I:=(succ κ).ord.ToType;let J:=κ.ord.ToType
 have cf:cof I=succ κ:=(Ordinal.cof_toType _).trans (isRegular_succ inf).cof_ord
 let _:RegOrder I:=⟨by rw[cf];exact (Ordinal.type_toType _).le⟩
 let _:NE I:=mk_ne_zero_iff.1 ((mk_ord_toType _).symm▸(aP.trans (inf.trans_lt (lt_succ κ))).ne')
 let _:OrderBot I:=WfLT.toOrderBot I
 have card:#J=κ:=mk_ord_toType κ
 let _:NE J:=mk_ne_zero_iff.1 (card▸(aP.trans_le inf).ne')
 have⟨si,gt⟩:=Iu (I:=I) (ord_cardinalMk (α:=I)) (inf.trans ((le_succ κ).trans_eq (cf.symm.trans cardCof)))
 let _:nM I:=⟨λi=>⟨_,gt i i⟩⟩
 have⟨sj,gt⟩:=Iu (I:=J) (by rw[card,type_toType _]) (card▸inf)
 let _:nM J:=⟨λj=>⟨_,gt j j⟩⟩
 let seed:Set V:={a}∪val '' S
 have cap:#seed<=κ:=CF inf ((cardCount.2 (cS a)).trans inf) (mIL.trans ((leMaxR ..).trans_eq size))
 have⟨y,L,Z,sd,az,fr,_⟩:=Ladder.ambient_exists (I:=I) free inf cf seed (cap.trans (le_succ κ))
 have reg:=L.Bn free ((inf.trans_lt (lt_succ κ)).trans_eq cf.symm)
 have repair (ν) (hn:az0<=ν) (le:ν<=κ):=le.eq_or_lt.elim (λeq=>eq▸current) (λlt=>(ih ν hn lt).1)
 have prep (C:Set I) (club:IsClub C):∃P:Ladder.Stage L κ Z seed,P.level∈C:=by
  have⟨D,src,_,mark,sink,d⟩:=L.initialBlueprint free seed Z (uS (jbt.2 ha) (λ_ ⟨k,_,eq⟩=>eq▸k.2)) (λ v (hv:v∈seed)=>by
   intro x m;have⟨i,k,e,h⟩:=m;exact az.tracks v (sd hv) ⟨_,⟨i,k,e,e▸(L.p i k).sm⟩,i,k,e,h⟩) _ (L.imaginary κ false) (L.imaginary κ true)
   (λ_ _ ⟨_,h⟩=>aOIS h) (L.popular κ) κ cap
  have ss:seed⊆D.vx:=λx h=>(src.ge h).1
  have⟨j,_,inC,E,g,stable,clean,_,sub,_,sb⟩:=Ladder.verygoodtoverygood (L:=L) inf cf reg az repair club d (λx _=>mark x) (ss (oIl rfl))
  exact⟨⟨j,E,g,stable,clean,λx h=>sb x h (sink x h),ss.trans sub⟩,inC⟩
 have⟨P,done,all⟩:=Ladder.scheduled_diagram inf cf reg az repair ⟨a,oIl rfl ⟩ prep (type_toType _) card
 exact L.halfway_from_stage cf P done all S (λa h=>oIr ⟨a,h,rfl⟩) fr
end OMA.Web.CardRed
open OMA.Web.CardRed in
theorem OMA.solution : OMA.R_Erdos599_erdos_599_variants_aharoni_berger_R1.H2 := by
 intro V G X B hw;classical
 obtain ⟨ι,a,b,p,S,ha,hb,hp,hd,hS,hu,hsep⟩:=JL Eo (λ_ half V G A B hu S hs=>(half V G A B hu S hs).elim λh=>h.DM) (λ_ _ _ _ h=>h.Et) regular_batch_repair halfway_all V G X B
 choose t ht using hu
 have hrt:ran t=S:=Set.Subset.antisymm (by rintro _ ⟨i,rfl⟩;exact (ht i).1.1) fun v hv=>by obtain ⟨i,hi⟩:=hS hv;exact ⟨i,((ht i).2 v ⟨hv,hi⟩).symm⟩
 have htx:ran t=X:=hw ι a t (fun i=>(p i).takeUntil (t i) (ht i).1.2) ha (fun i=>(hp i).takeUntil (ht i).1.2) (fun i j hij=>(hd hij).mono (fun v hv=>SimpleGraph.Walk.support_takeUntil_subset _ _ hv) (fun v hv=>SimpleGraph.Walk.support_takeUntil_subset _ _ hv)) (fun x hx y hy q hq=>by obtain ⟨v,hvq,hvS⟩:=hsep x hx y hy q hq;exact ⟨v,hvq,hrt.symm ▸ hvS⟩)
 have hat:∀ i,a i=t i:=fun i=>by obtain ⟨j,hj⟩:a i∈ran t:=htx.symm ▸ ha i;have hji:j=i:=(by by_contra hne;exact sDj.1 (hd hne) (hj ▸ (ht j).1.2) (p i).start_mem_support);subst hji;exact hj.symm
 choose idx hidx using fun x:X=>(htx.symm ▸ x.2 : x.1∈ran t)
 exact ⟨fun x=>b (idx x),fun x=>(p (idx x)).copy ((hat (idx x)).trans (hidx x)) rfl,fun x=>hb _,fun x=>by simpa only [SimpleGraph.Walk.isPath_def,wCopy] using hp (idx x),fun x y hxy=>by simpa only [wCopy] using hd fun h=>hxy (sEx ((hidx x).symm.trans (by rw [h];exact hidx y)))⟩
end
